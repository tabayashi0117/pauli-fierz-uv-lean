import PauliFierzUV.PaperI.NeumannLower.ReflectionSpectral
import PauliFierzUV.PaperI.NeumannLower.NonConcentration
import PauliFierzUV.Foundations.Analysis.Neumann.MagneticNeumann
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper I §7.5–§7.9: Weak-Field Floor, Current-Dual Identity, Magnetic Floor & Theorem 7.1

This module completes the full analytical formalization of Paper I Section 7
(`thm:neumann`, `lem:weakfloor`, `lem:current`, `prop:floor`) on open cubes `Q = openCube c s`:

1. **Section 1 — Weak-Field Neumann Lower Bound (`paperI_lemma_7_5_weakfloor`)**:
   For any real `b ∈ L³(Q; ℝ³)` orthogonal to `∇H¹(Q)` with `S_*² ‖b‖₃² ≤ η / 8` (`0 < η ≤ 1`),
   `(1 - η) * (∫_Q ‖b‖² / s³) ≤ E0Neumann Q b`.
2. **Section 2 — Regularized Current-Dual Integration Identity (`paperI_lemma_7_8_current_dual`)**:
   Using the smooth radial weight `h_c(t) = ϕ_c(t) / t` (`ϕ_c = 0` on `t ≤ c²/4`, `ϕ_c = 1` on
   `t ≥ c²`) and the regularized current `W = h_c(|ψ|²) Im(ψ̄ ∇ψ)`, establishes the exact identity
   `∫_{Q_s} W · (η a' + ∇η × g₀) = 0`
   for every `ψ ∈ H¹(Q_s)`, real `η ∈ H¹(Q_s)` with `0 ≤ η ≤ 1` vanishing a.e. on `{|ψ| < c}`,
   and the Agmon dual test field `g₀ = dualField s ahat` — completely avoiding boundary trace
   theorems via smooth tangential-face-vanishing Green's identities.
3. **Section 3 — Universal Magnetic Neumann Floor (`paperI_proposition_7_9_floor_origin`,
   `paperI_proposition_7_9_floor`)**:
   For any `C¹` real vector field `a` on `Q` with Helmholtz curl-concentration bound
   `‖curl a‖_{L²(Q)} ≤ (κ / s) ‖a'‖_{L²(Q)}` (`κ ≥ 1`) and `0 < η ≤ 1`,
   `(1 - η) * min (∫_Q ‖a'‖²) (neumannFloorConst * η * s / κ) ≤ s³ * E0Neumann Q a`,
   where `neumannFloorConst := min (9 / (12800 * cubeSobolevPoincareConst ^ 3)) (1 / (36864 * agmonCA)) > 0`.
4. **Section 4 — Main Magnetic Neumann Lower Bound (`paperI_theorem_7_1_neumann` and
   `paperI_theorem_7_1_neumann_torusPhysField`)**:
   Combines Theorem 7.3 (`paperI_theorem_7_3_nonConcentration`), Proposition 7.9, and the
   algebraic reduction `NonConcentrationAlg.thm_neumann_algebraic` in both scaling and divided
   forms for any `BandLimitedTorusField L B` and directly for `torusPhysFieldReal L τ q`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate ENNReal Real

namespace PauliFierzUV.PaperI.NeumannLower

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.PaperI

/-! ### Section 1: Lemma 7.5 (`lem:weakfloor`) — Weak-Field Magnetic Neumann Lower Bound -/

section WeakFloor

private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, h⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

/-- Pointwise algebraic lower bound `|c + f|² ≥ (1 - η)|c|² - (η⁻¹ - 1)|f|²` for `0 < η ≤ 1`. -/
private lemma norm_add_sq_ge_aux {c f : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (1 - η) * ‖c‖ ^ 2 - (η⁻¹ - 1) * ‖f‖ ^ 2 ≤ ‖c + f‖ ^ 2 := by
  have htri : ‖c‖ - ‖f‖ ≤ ‖c + f‖ := by
    have := norm_sub_norm_le c (-f); simpa using this
  set x := ‖c‖
  set y := ‖f‖
  have hx : 0 ≤ x := norm_nonneg _
  have key : (1 - η) * x ^ 2 - (η⁻¹ - 1) * y ^ 2 ≤ (x - y) ^ 2 := by
    have h : 0 ≤ (η * x - y) ^ 2 / η := by positivity
    have e : (x - y) ^ 2 - ((1 - η) * x ^ 2 - (η⁻¹ - 1) * y ^ 2) = (η * x - y) ^ 2 / η := by
      field_simp [hη.ne']; ring
    linarith
  by_cases hxy : y ≤ x
  · have : (x - y) ^ 2 ≤ ‖c + f‖ ^ 2 := pow_le_pow_left₀ (by linarith) htri 2
    linarith
  · push Not at hxy
    have h1 : (1 - η) * x ^ 2 ≤ (η⁻¹ - 1) * y ^ 2 := by
      have hη' : 1 - η ≤ η⁻¹ - 1 := by
        have : 1 ≤ η⁻¹ := one_le_inv_iff₀.2 ⟨hη, hη1⟩
        nlinarith [mul_inv_cancel₀ hη.ne']
      have hx2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy.le 2
      have h0 : 0 ≤ 1 - η := by linarith
      nlinarith
    nlinarith [sq_nonneg ‖c + f‖]

/-- Pure algebraic combination of Lemma 7.5 (`lem:weakfloor`): when `0 ≤ t ≤ η / 8` and `0 < η ≤ 1`,
`Kin ≥ (1 - η) * μhat`. -/
private lemma weakfloor_conclusion_aux {Kin G P Vf Cb μhat t η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (htη : t ≤ η / 8)
    (hKin : G + P - 2 * Real.sqrt t * G ≤ Kin)
    (hP : (1 - η) * Cb - (η⁻¹ - 1) * Vf ≤ P)
    (hVf : Vf ≤ t * G)
    (hCb : μhat - t * G ≤ Cb) :
    (1 - η) * μhat ≤ Kin := by
  have h1 : 0 ≤ 1 - η := by linarith
  have h2 : 0 ≤ η⁻¹ - 1 := by
    have : 1 ≤ η⁻¹ := one_le_inv_iff₀.2 ⟨hη, hη1⟩
    linarith
  have a1 : (1 - η) * (μhat - t * G) ≤ (1 - η) * Cb := mul_le_mul_of_nonneg_left hCb h1
  have a2 : (η⁻¹ - 1) * Vf ≤ (η⁻¹ - 1) * (t * G) := mul_le_mul_of_nonneg_left hVf h2
  have e : (1 - η) * μhat + (1 - 2 * Real.sqrt t - t / η + η * t) * G =
      G - 2 * Real.sqrt t * G + ((1 - η) * (μhat - t * G) - (η⁻¹ - 1) * (t * G)) := by
    field_simp [hη.ne']; ring
  have hcomb : (1 - η) * μhat + (1 - 2 * Real.sqrt t - t / η + η * t) * G ≤ Kin := by
    rw [e]; linarith
  have h8 : 0 < Real.sqrt 8 := by positivity
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hst : Real.sqrt t ≤ 1 / Real.sqrt 8 := by
    rw [Real.sqrt_le_left (by positivity), div_pow, hs8]; linarith
  have htη' : t / η ≤ 1 / 8 := by rw [div_le_iff₀ hη]; linarith
  have hbr1 : 1 - 2 / Real.sqrt 8 - 1 / 8 ≤ 1 - 2 * Real.sqrt t - t / η + η * t := by
    have h2t : 2 * Real.sqrt t ≤ 2 / Real.sqrt 8 := by
      have := mul_le_mul_of_nonneg_left hst (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [mul_one_div] at this
    nlinarith [mul_nonneg hη.le ht]
  have hbr2 : 0 < 1 - 2 / Real.sqrt 8 - 1 / 8 := by
    have : 2 / Real.sqrt 8 < 7 / 8 := by
      rw [div_lt_iff₀ h8]; nlinarith [Real.sqrt_nonneg 8]
    linarith
  have hGnn : 0 ≤ (1 - 2 * Real.sqrt t - t / η + η * t) * G := mul_nonneg (by linarith) hG
  linarith

/-- Reusable `L²` Cauchy–Schwarz inequality for two nonnegative functions on any domain `Q`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {Q : Set Vec3} {f g : Vec3 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f (volume.restrict Q))
    (hg_meas : AEStronglyMeasurable g (volume.restrict Q))
    (hf2 : IntegrableOn (fun x => f x ^ 2) Q volume)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Q volume) :
    IntegrableOn (fun x => f x * g x) Q volume ∧
      ∫ x in Q, f x * g x ≤
        Real.sqrt (∫ x in Q, f x ^ 2) * Real.sqrt (∫ x in Q, g x ^ 2) := by
  have hint : IntegrableOn (fun x => f x * g x) Q volume := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf_meas.mul hg_meas)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hint, ?_⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ENNReal.ofReal (f x)) (g := fun x => ENNReal.ofReal (g x))
    hf_meas.aemeasurable.ennreal_ofReal hg_meas.aemeasurable.ennreal_ofReal
  have hL : ∫⁻ x in Q, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (∫ x in Q, f x * g x) := by
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (hf_nn x) (hg_nn x))]
    exact lintegral_congr fun x => ENNReal.ofReal_mul (hf_nn x)
  have hR : ∀ {h : Vec3 → ℝ}, (∀ x, 0 ≤ h x) → IntegrableOn (fun x => h x ^ 2) Q volume →
      (∫⁻ x in Q, ENNReal.ofReal (h x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (∫ x in Q, h x ^ 2)) := fun {h} hnn h2 => by
    symm
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (hnn x), ENNReal.rpow_two]
  change ∫⁻ x in Q, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ≤ _ at hcs
  rw [hL, hR hf_nn hf2, hR hg_nn hg2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hcs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs

/-- Reusable `L^{3/2} × L³` Hölder bound for `‖b‖² * ‖u‖²` on `Q` when `b ∈ L³` and `u ∈ L⁶`. -/
private lemma integral_sq_mul_sq_le_L3_L6 {Q : Set Vec3} {b : Vec3 → Vec3} {u : Vec3 → ℂ}
    (hb3 : MemLp b 3 (volume.restrict Q)) (hu6 : MemLp u 6 (volume.restrict Q)) :
    IntegrableOn (fun x => ‖b x‖ ^ 2 * ‖u x‖ ^ 2) Q volume ∧
      ∫ x in Q, ‖b x‖ ^ 2 * ‖u x‖ ^ 2 ≤
        (∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * (∫ x in Q, ‖u x‖ ^ 6) ^ ((1 : ℝ) / 3) := by
  have hb_int3 : IntegrableOn (fun x => ‖b x‖ ^ 3) Q volume := by
    have h := hb3.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hu_int6 : IntegrableOn (fun x => ‖u x‖ ^ 6) Q volume := by
    have h := hu6.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hint : IntegrableOn (fun x => ‖b x‖ ^ 2 * ‖u x‖ ^ 2) Q volume := by
    have hdom := (hb_int3.const_mul (2 / 3 : ℝ)).add (hu_int6.const_mul (1 / 3 : ℝ))
    refine hdom.mono' ((hb3.aestronglyMeasurable.norm.pow 2).mul (hu6.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h := sq_mul_sq_le_scaled_young (a := ‖b x‖) (c := ‖u x‖) (δ := 1)
      (norm_nonneg _) (norm_nonneg _) zero_lt_one
    change _ ≤ (2 / 3 : ℝ) * ‖b x‖ ^ 3 + (1 / 3 : ℝ) * ‖u x‖ ^ 6
    simpa only [one_pow, mul_one, inv_one] using h
  refine ⟨hint, ?_⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
    (p := (3 / 2 : ℝ)) (q := (3 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ‖b x‖ₑ ^ (2 : ℝ)) (g := fun x => ‖u x‖ₑ ^ (2 : ℝ))
    (hb3.aestronglyMeasurable.enorm.pow_const (2 : ℝ))
    (hu6.aestronglyMeasurable.enorm.pow_const (2 : ℝ))
  have hL : ∫⁻ x in Q, ‖b x‖ₑ ^ (2 : ℝ) * ‖u x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in Q, ‖b x‖ ^ 2 * ‖u x‖ ^ 2) := by
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ENNReal.rpow_two, ENNReal.rpow_two]
  have hR1 : (∫⁻ x in Q, (‖b x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
      ENNReal.ofReal ((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3)) := by
    have hp : ∀ x : Vec3, (‖b x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = ‖b x‖ₑ ^ (3 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp]
    rw [show (1 : ℝ) / (3 / 2 : ℝ) = (2 : ℝ) / 3 by norm_num]
    symm
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hb_int3 (Eventually.of_forall fun _ => by positivity)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
  have hR2 : (∫⁻ x in Q, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
      ENNReal.ofReal ((∫ x in Q, ‖u x‖ ^ 6) ^ ((1 : ℝ) / 3)) := by
    have hp : ∀ x : Vec3, (‖u x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖u x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp]
    symm
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hu_int6 (Eventually.of_forall fun _ => by positivity)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
  change ∫⁻ x in Q, ‖b x‖ₑ ^ (2 : ℝ) * ‖u x‖ₑ ^ (2 : ℝ) ≤ _ at hholder
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hholder

/-- **Paper I, Lemma 7.5 (`lem:weakfloor`, Weak-Field Magnetic Neumann Lower Bound)** on ANY open
cube `Q = openCube c s` (`s > 0`):
if `b ∈ L³(Q; ℝ³)` is orthogonal to `∇H¹(Q)` and satisfies
`cubeSobolevPoincareConst ^ 2 * (∫_Q ‖b‖³)^{2/3} ≤ η / 8` (`0 < η ≤ 1`), then
`(1 - η) * ((∫_Q ‖b‖²) / s³) ≤ E0Neumann Q b`. -/
theorem paperI_lemma_7_5_weakfloor (c : Vec3) {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1)
    {b : Vec3 → Vec3} (hb3 : MemLp b 3 (volume.restrict (openCube c s)))
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openCube c s) u gu →
      ∫ x in openCube c s, ∑ i : Fin 3, (b x i : ℂ) * gu x i = 0)
    (hsmall : cubeSobolevPoincareConst ^ 2 *
        (∫ x in openCube c s, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤ η / 8) :
    (1 - η) * ((∫ x in openCube c s, ‖b x‖ ^ 2) / s ^ 3) ≤
      E0Neumann (openCube c s) b := by
  let Q := openCube c s
  have hQ_open : IsOpen Q := isOpen_openCube c s
  have hvol : volume Q = ENNReal.ofReal (s ^ 3) := volume_openCube c hs.le
  have hfin : volume Q < ⊤ := volume_openCube_lt_top c s
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb2 : MemLp b 2 (volume.restrict Q) := hb3.mono_exponent (by norm_num)
  have hb_int2 : IntegrableOn (fun x => ‖b x‖ ^ 2) Q volume := hb2.norm.integrable_sq
  have hb_int3 : IntegrableOn (fun x => ‖b x‖ ^ 3) Q volume := by
    have h := hb3.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  rw [E0Neumann_eq_sInf_hasWeakGradOn hQ_open b]
  -- Nonemptiness of the variational set via the normalized constant trial function `κ ≡ s^{-3/2}`.
  have hne : { E : ℝ | ∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C),
      HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
      Integrable (magGradSq b v gv) (volume.restrict Q) ∧
      E = ∫ x in Q, magGradSq b v gv x }.Nonempty := by
    set κ : ℝ := (Real.sqrt (s ^ 3))⁻¹
    have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hs 3))
    have hκ_sq : κ ^ 2 = (s ^ 3)⁻¹ := by simp only [κ, inv_pow, Real.sq_sqrt (pow_pos hs 3).le]
    let v0 : Vec3 → ℂ := fun _ => (κ : ℂ)
    have hv0 : HasWeakGradOn Q v0 0 := by
      have h0 := (HasWeakGradOn.zero Q).sub_const_of_volume_lt_top hQ_open hfin (-(κ : ℂ))
      simpa only [Pi.zero_apply, zero_sub, neg_neg] using h0
    have hnorm0 : ∫ x in Q, ‖v0 x‖ ^ 2 = 1 := by
      have hpt : (fun x : Vec3 => ‖v0 x‖ ^ 2) = fun _ => κ ^ 2 := by
        ext x; simp only [v0, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]
      rw [hpt, setIntegral_const, smul_eq_mul, Measure.real, hvol,
        ENNReal.toReal_ofReal (pow_nonneg hs.le 3), hκ_sq, mul_inv_cancel₀ (pow_pos hs 3).ne']
    exact ⟨∫ x in Q, magGradSq b v0 0 x, v0, 0, hv0, hnorm0,
      integrable_magGradSq_of_memLp_three hs hb3 hv0, rfl⟩
  refine le_csInf hne ?_
  rintro E ⟨v, gv, hv, hnorm, hint_mag, rfl⟩
  -- Decompose `v = c₀ + f` where `c₀ = s⁻³ ∫_Q v` and `∫_Q f = 0`.
  let c₀ : ℂ := ((s ^ 3)⁻¹ : ℝ) • ∫ x in Q, v x
  let f : Vec3 → ℂ := fun x => v x - c₀
  have hf_wg : HasWeakGradOn Q f gv :=
    hv.sub_const_of_volume_lt_top hQ_open hfin c₀
  obtain ⟨hv6, hsp⟩ := sobolev_poincare_openCube hs hv
  have hf6 : MemLp f 6 (volume.restrict Q) := hv6.sub (memLp_const c₀)
  have hpoinc := poincare_openCube hs hv
  have hv_int1 : IntegrableOn v Q volume := memLp_one_iff_integrable.mp (hv.1.mono_exponent one_le_two)
  have hf_int1 : IntegrableOn f Q volume := memLp_one_iff_integrable.mp (hf_wg.1.mono_exponent one_le_two)
  have hf_mean0 : ∫ x in Q, f x = 0 := by
    rw [integral_sub hv_int1 (integrable_const c₀), setIntegral_const, Measure.real, hvol,
      ENNReal.toReal_ofReal (pow_nonneg hs.le 3)]
    simp only [c₀, smul_smul, mul_inv_cancel₀ (pow_pos hs 3).ne', one_smul, sub_self]
  -- Exact Pythagoras: `1 = ∫_Q ‖v‖² = s³ ‖c₀‖² + ∫_Q ‖f‖²`.
  have hpyth : s ^ 3 * ‖c₀‖ ^ 2 + ∫ x in Q, ‖f x‖ ^ 2 = 1 := by
    have hpt : (fun x => ‖v x‖ ^ 2) = fun x => ‖c₀‖ ^ 2 + 2 * (starRingEnd ℂ c₀ * f x).re + ‖f x‖ ^ 2 := by
      ext x
      have hv_eq : v x = c₀ + f x := by simp [f]
      rw [hv_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre : (c₀ * starRingEnd ℂ (f x)).re = (starRingEnd ℂ c₀ * f x).re := by
        rw [← Complex.conj_re (c₀ * starRingEnd ℂ (f x)), map_mul, Complex.conj_conj, mul_comm]
      rw [hre]; ring
    have hcross_int : IntegrableOn (fun x => 2 * (starRingEnd ℂ c₀ * f x).re) Q volume :=
      (Complex.reCLM.integrable_comp (hf_int1.const_mul (starRingEnd ℂ c₀))).const_mul 2
    have hcross0 : ∫ x in Q, 2 * (starRingEnd ℂ c₀ * f x).re = 0 := by
      rw [integral_const_mul,
        show (∫ x in Q, (starRingEnd ℂ c₀ * f x).re) = (∫ x in Q, starRingEnd ℂ c₀ * f x).re from
          Complex.reCLM.integral_comp_comm (hf_int1.const_mul (starRingEnd ℂ c₀)),
        integral_const_mul, hf_mean0, mul_zero, Complex.zero_re, mul_zero]
    have h12 : IntegrableOn (fun x => ‖c₀‖ ^ 2 + 2 * (starRingEnd ℂ c₀ * f x).re) Q volume :=
      (integrable_const (‖c₀‖ ^ 2)).add hcross_int
    rw [hpt, integral_add h12 hf_wg.1.norm.integrable_sq,
      integral_add (integrable_const (‖c₀‖ ^ 2)) hcross_int, hcross0, add_zero, setIntegral_const,
      smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg hs.le 3)] at hnorm
    exact hnorm
  -- Set up the 5 scalar quantities for `weakfloor_conclusion_aux`.
  set t : ℝ := cubeSobolevPoincareConst ^ 2 * (∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3)
  set G : ℝ := ∫ x in Q, ‖gv x‖ ^ 2
  set P : ℝ := ∫ x in Q, ‖b x‖ ^ 2 * ‖v x‖ ^ 2
  set Vf : ℝ := ∫ x in Q, ‖b x‖ ^ 2 * ‖f x‖ ^ 2
  set Cb : ℝ := ‖c₀‖ ^ 2 * ∫ x in Q, ‖b x‖ ^ 2
  set μhat : ℝ := (∫ x in Q, ‖b x‖ ^ 2) / s ^ 3
  have hG_nn : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  -- Input 1: `Vf ≤ t * G` (Hölder `L^{3/2} × L³` + Sobolev–Poincaré `hsp`).
  obtain ⟨hP_int, _⟩ := integral_sq_mul_sq_le_L3_L6 hb3 hv6
  obtain ⟨hVf_int, hVf_holder⟩ := integral_sq_mul_sq_le_L3_L6 hb3 hf6
  have hVf_le : Vf ≤ t * G := by
    have hf6_pow : (∫ x in Q, ‖f x‖ ^ 6) ^ ((1 : ℝ) / 3) ≤ cubeSobolevPoincareConst ^ 2 * G := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hsp 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
        mul_pow, Real.sq_sqrt hG_nn] at hsq
      simpa only [show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 3 by norm_num] using hsq
    calc Vf ≤ (∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * (∫ x in Q, ‖f x‖ ^ 6) ^ ((1 : ℝ) / 3) := hVf_holder
      _ ≤ (∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * (cubeSobolevPoincareConst ^ 2 * G) :=
          mul_le_mul_of_nonneg_left hf6_pow (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
      _ = t * G := by dsimp only [t]; ring
  -- Input 2: `G + P - 2 * √t * G ≤ ∫_Q magGradSq b v gv`.
  have hKin : G + P - 2 * Real.sqrt t * G ≤ ∫ x in Q, magGradSq b v gv x := by
    -- Pointwise expansion: `magGradSq b v gv x = ‖gv x‖² + ‖b x‖² ‖v x‖² + 2 Re(I * v x * ∑_i b_i * conj(gv_i))`.
    have hpt : ∀ x : Vec3, magGradSq b v gv x =
        ‖gv x‖ ^ 2 + ‖b x‖ ^ 2 * ‖v x‖ ^ 2 +
          2 * (Complex.I * v x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re := fun x => by
      unfold magGradSq
      rw [norm_sq_vecC, norm_sq_vec, Finset.sum_mul, ← Finset.sum_add_distrib,
        Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hre : (gv x i * starRingEnd ℂ (Complex.I * (b x i : ℂ) * v x)).re =
          (Complex.I * v x * ((b x i : ℂ) * starRingEnd ℂ (gv x i))).re := by
        rw [← Complex.conj_re (gv x i * starRingEnd ℂ (Complex.I * (b x i : ℂ) * v x)),
          map_mul, Complex.conj_conj]
        congr 1; ring
      rw [hre]
    -- Split `v x = c₀ + f x` inside the cross term!
    have hbg_int : IntegrableOn (fun x => ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)) Q volume := by
      refine integrable_finsetSum Finset.univ fun i _ => ?_
      have hbi : MemLp (fun x => (b x i : ℂ)) 2 (volume.restrict Q) :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_memLp' hb2
      have hgi : MemLp (fun x => starRingEnd ℂ (gv x i)) 2 (volume.restrict Q) :=
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)).comp_memLp' hv.2.1
      have hprod := hbi.norm.integrable_mul hgi.norm
      refine hprod.mono' (hbi.aestronglyMeasurable.mul hgi.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul]; exact le_rfl)
    have hcross_c0_zero :
        ∫ x in Q, 2 * (Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re = 0 := by
      have hconj_zero : ∫ x in Q, ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i) = 0 := by
        have hrew : (fun x => ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)) =
            fun x => starRingEnd ℂ (∑ i : Fin 3, (b x i : ℂ) * gv x i) := by
          ext x; simp [map_sum, map_mul]
        rw [hrew, integral_conj, hortho hv, map_zero]
      rw [integral_const_mul,
        show (∫ x in Q, (Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re) =
            (∫ x in Q, Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re from
          Complex.reCLM.integral_comp_comm (hbg_int.const_mul (Complex.I * c₀)),
        integral_const_mul, hconj_zero, mul_zero, Complex.zero_re, mul_zero]
    -- Bound the `f`-cross term by `2 * √G * √Vf ≤ 2 * √t * G`!
    have hpt_f_bd : ∀ x : Vec3,
        ‖2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re‖ ≤
          2 * (‖gv x‖ * (‖b x‖ * ‖f x‖)) := fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |(Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re| ≤
          ‖Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)‖ := Complex.abs_re_le_norm _
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at h1
      have h3d : ‖∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)‖ ≤ ‖b x‖ * ‖gv x‖ := by
        have htr : ‖∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)‖ ≤
            ∑ i : Fin 3, |b x i| * ‖gv x i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
        have hsq : (∑ i : Fin 3, |b x i| * ‖gv x i‖) ^ 2 ≤ (‖b x‖ * ‖gv x‖) ^ 2 := by
          rw [mul_pow, norm_sq_vec, norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          have h0 : |b x 0| ^ 2 = b x 0 ^ 2 := sq_abs _
          have h1' : |b x 1| ^ 2 = b x 1 ^ 2 := sq_abs _
          have h2' : |b x 2| ^ 2 = b x 2 ^ 2 := sq_abs _
          nlinarith [sq_nonneg (|b x 0| * ‖gv x 1‖ - |b x 1| * ‖gv x 0‖),
            sq_nonneg (|b x 0| * ‖gv x 2‖ - |b x 2| * ‖gv x 0‖),
            sq_nonneg (|b x 1| * ‖gv x 2‖ - |b x 2| * ‖gv x 1‖), h0, h1', h2']
        have hnn1 : 0 ≤ ∑ i : Fin 3, |b x i| * ‖gv x i‖ := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [norm_nonneg (b x), norm_nonneg (gv x),
          mul_nonneg (norm_nonneg (b x)) (norm_nonneg (gv x))]
      have h2 : ‖f x‖ * ‖∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)‖ ≤
          ‖gv x‖ * (‖b x‖ * ‖f x‖) := by
        calc ‖f x‖ * ‖∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)‖
            ≤ ‖f x‖ * (‖b x‖ * ‖gv x‖) := mul_le_mul_of_nonneg_left h3d (norm_nonneg _)
          _ = ‖gv x‖ * (‖b x‖ * ‖f x‖) := by ring
      linarith
    obtain ⟨hcs_int, hcs_le⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
      (f := fun x => ‖gv x‖) (g := fun x => ‖b x‖ * ‖f x‖)
      (fun _ => norm_nonneg _) (fun _ => by positivity)
      hv.2.1.aestronglyMeasurable.norm (hb3.aestronglyMeasurable.norm.mul hf6.aestronglyMeasurable.norm)
      hv.2.1.norm.integrable_sq (hVf_int.congr (Eventually.of_forall fun x => by dsimp only; ring))
    have hcross_f_int : IntegrableOn (fun x =>
        2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re) Q volume := by
      refine (hcs_int.const_mul 2).mono' ?_ (Eventually.of_forall hpt_f_bd)
      exact (Complex.reCLM.continuous.comp_aestronglyMeasurable
        ((hf_wg.1.aestronglyMeasurable.const_mul Complex.I).mul hbg_int.aestronglyMeasurable)).const_mul 2
    have hcross_c0_int : IntegrableOn (fun x =>
        2 * (Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re) Q volume :=
      (Complex.reCLM.integrable_comp (hbg_int.const_mul (Complex.I * c₀))).const_mul 2
    have hcross_f_lb : -(2 * Real.sqrt t * G) ≤
        ∫ x in Q, 2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re := by
      have habs : |∫ x in Q, 2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re| ≤
          2 * Real.sqrt t * G := by
        calc |∫ x in Q, 2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re|
            ≤ ∫ x in Q, ‖2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re‖ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun x => 2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re)
          _ ≤ ∫ x in Q, 2 * (‖gv x‖ * (‖b x‖ * ‖f x‖)) :=
              integral_mono hcross_f_int.norm (hcs_int.const_mul 2) hpt_f_bd
          _ = 2 * ∫ x in Q, ‖gv x‖ * (‖b x‖ * ‖f x‖) := integral_const_mul _ _
          _ ≤ 2 * (Real.sqrt G * Real.sqrt (∫ x in Q, (‖b x‖ * ‖f x‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs_le (by norm_num)
          _ = 2 * (Real.sqrt G * Real.sqrt Vf) := by
              congr 3; refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
          _ ≤ 2 * (Real.sqrt G * Real.sqrt (t * G)) := by
              gcongr
          _ = 2 * Real.sqrt t * G := by
              rw [Real.sqrt_mul ht_nn]
              have hrt : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG_nn
              calc 2 * (Real.sqrt G * (Real.sqrt t * Real.sqrt G))
                  = 2 * Real.sqrt t * (Real.sqrt G * Real.sqrt G) := by ring
                _ = 2 * Real.sqrt t * G := by rw [hrt]
      linarith [(abs_le.mp habs).1]
    have hrew_mag : (fun x => magGradSq b v gv x) = fun x =>
        (‖gv x‖ ^ 2 + ‖b x‖ ^ 2 * ‖v x‖ ^ 2) +
          (2 * (Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re +
           2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re) := by
      ext x; rw [hpt x]
      have hv_eq : v x = c₀ + f x := by simp [f]
      have hadd : Complex.I * v x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i) =
          Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i) +
          Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i) := by
        rw [hv_eq]; ring
      rw [hadd, Complex.add_re]; ring
    have h12 : IntegrableOn (fun x => ‖gv x‖ ^ 2 + ‖b x‖ ^ 2 * ‖v x‖ ^ 2) Q volume :=
      hv.2.1.norm.integrable_sq.add hP_int
    have h34 : IntegrableOn (fun x =>
        2 * (Complex.I * c₀ * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re +
        2 * (Complex.I * f x * ∑ i : Fin 3, (b x i : ℂ) * starRingEnd ℂ (gv x i)).re) Q volume :=
      hcross_c0_int.add hcross_f_int
    rw [hrew_mag, integral_add h12 h34,
      integral_add hv.2.1.norm.integrable_sq hP_int, integral_add hcross_c0_int hcross_f_int,
      hcross_c0_zero, zero_add]
    linarith
  -- Input 3: `(1 - η) * Cb - (η⁻¹ - 1) * Vf ≤ P`.
  have hP_lb : (1 - η) * Cb - (η⁻¹ - 1) * Vf ≤ P := by
    have hpt : ∀ x : Vec3,
        ((1 - η) * ‖c₀‖ ^ 2) * ‖b x‖ ^ 2 - (η⁻¹ - 1) * (‖b x‖ ^ 2 * ‖f x‖ ^ 2) ≤
          ‖b x‖ ^ 2 * ‖v x‖ ^ 2 := fun x => by
      have h1 := norm_add_sq_ge_aux (c := c₀) (f := f x) hη hη1
      have hv_eq : c₀ + f x = v x := by simp [f]
      rw [hv_eq] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖b x‖)
      linarith
    have hint_lhs : IntegrableOn (fun x =>
        ((1 - η) * ‖c₀‖ ^ 2) * ‖b x‖ ^ 2 - (η⁻¹ - 1) * (‖b x‖ ^ 2 * ‖f x‖ ^ 2)) Q volume :=
      (hb_int2.const_mul _).sub (hVf_int.const_mul _)
    have hmono := integral_mono hint_lhs hP_int hpt
    rw [integral_sub (hb_int2.const_mul _) (hVf_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    dsimp only [Cb, Vf, P] at hmono ⊢
    linarith
  -- Input 4: `μhat - t * G ≤ Cb` (Neumann Poincaré + Hölder `L^{3/2} × L³` + `1 / π ≤ S_*`).
  have hCb_lb : μhat - t * G ≤ Cb := by
    -- Hölder: `∫_Q ‖b‖² ≤ (∫_Q ‖b‖³)^{2/3} * s`.
    have hb2_le : ∫ x in Q, ‖b x‖ ^ 2 ≤ (∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * s := by
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
        (p := (3 / 2 : ℝ)) (q := (3 : ℝ))
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
        (f := fun x => ‖b x‖ₑ ^ (2 : ℝ)) (g := fun _ => (1 : ENNReal))
        (hb3.aestronglyMeasurable.enorm.pow_const (2 : ℝ)) aemeasurable_const
      have hL : ∫⁻ x in Q, ‖b x‖ₑ ^ (2 : ℝ) * 1 = ENNReal.ofReal (∫ x in Q, ‖b x‖ ^ 2) := by
        symm
        rw [ofReal_integral_eq_lintegral_ofReal hb_int2 (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      have hR1 : (∫⁻ x in Q, (‖b x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
          ENNReal.ofReal ((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3)) := by
        have hp : ∀ x : Vec3, (‖b x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = ‖b x‖ₑ ^ (3 : ℝ) := fun x => by
          rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [hp]
        rw [show (1 : ℝ) / (3 / 2 : ℝ) = (2 : ℝ) / 3 by norm_num]
        symm
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hb_int3 (Eventually.of_forall fun _ => by positivity)]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
      have hR2 : (∫⁻ _x in Q, (1 : ENNReal) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = ENNReal.ofReal s := by
        simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ, hvol]
        rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hs.le 3) (by norm_num),
          ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le]
        norm_num
      change ∫⁻ x in Q, ‖b x‖ₑ ^ (2 : ℝ) * 1 ≤ _ at hholder
      rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hholder
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hholder
    have hCb_eq : Cb = μhat - (∫ x in Q, ‖f x‖ ^ 2) * μhat := by
      have hc0_eq : ‖c₀‖ ^ 2 = (1 - ∫ x in Q, ‖f x‖ ^ 2) / s ^ 3 := by
        rw [eq_div_iff (pow_pos hs 3).ne']; linarith [hpyth]
      dsimp only [Cb, μhat]; rw [hc0_eq]; ring
    have hpi_le : (1 / Real.pi) ^ 2 ≤ cubeSobolevPoincareConst ^ 2 :=
      pow_le_pow_left₀ (by positivity) inv_pi_le_cubeSobolevPoincareConst 2
    have hrem : (∫ x in Q, ‖f x‖ ^ 2) * μhat ≤ t * G := by
      have h1 : (∫ x in Q, ‖f x‖ ^ 2) * μhat ≤
          ((s / Real.pi) ^ 2 * G) * (((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * s) / s ^ 3) := by
        refine mul_le_mul hpoinc (div_le_div_of_nonneg_right hb2_le (pow_nonneg hs.le 3))
          (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (pow_nonneg hs.le 3)) (by positivity)
      have h2 : ((s / Real.pi) ^ 2 * G) * (((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * s) / s ^ 3) =
          (1 / Real.pi) ^ 2 * ((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * G) := by
        field_simp [hs.ne', Real.pi_pos.ne']
      rw [h2] at h1
      calc (∫ x in Q, ‖f x‖ ^ 2) * μhat
          ≤ (1 / Real.pi) ^ 2 * ((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * G) := h1
        _ ≤ cubeSobolevPoincareConst ^ 2 * ((∫ x in Q, ‖b x‖ ^ 3) ^ ((2 : ℝ) / 3) * G) :=
            mul_le_mul_of_nonneg_right hpi_le (by positivity)
        _ = t * G := by dsimp only [t]; ring
    linarith
  exact weakfloor_conclusion_aux hη hη1 hG_nn ht_nn hsmall hKin hP_lb hVf_le hCb_lb

end WeakFloor

/-! ### Section 2: Lemma 7.8 (`lem:current`) — Regularized Current-Dual Identity on `Q_s` -/

section CurrentDual

/-- Smooth radial transition `ϕ_c(t) = smoothTransition ((t - c²/4) / (3 c²/4))`:
`0` for `t ≤ c²/4` and `1` for `t ≥ c²`. -/
def currentPhi (c t : ℝ) : ℝ :=
  Real.smoothTransition ((t - c ^ 2 / 4) / (3 * c ^ 2 / 4))

/-- Smooth regularized reciprocal weight `h_c(t) = if t ≤ c²/4 then 0 else ϕ_c(t) / t`. -/
def currentWeight (c t : ℝ) : ℝ :=
  if t ≤ c ^ 2 / 4 then 0 else currentPhi c t / t

/-- Regularized magnetic current `W_c(ψ, gψ) = h_c(|ψ|²) Im(ψ̄ gψ) : Vec3 → Vec3C`. -/
def currentVec (c : ℝ) (ψ : Vec3 → ℂ) (gψ : Vec3 → Vec3C) (x : Vec3) : Vec3C :=
  ((currentWeight c (‖ψ x‖ ^ 2) : ℝ) : ℂ) •
    WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ)

lemma contDiff_currentPhi (c : ℝ) : ContDiff ℝ ∞ (currentPhi c) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)

lemma currentPhi_eq_zero_of_le {c t : ℝ} (hc : 0 < c) (ht : t ≤ c ^ 2 / 4) :
    currentPhi c t = 0 := by
  unfold currentPhi
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma currentPhi_eq_one_of_ge {c t : ℝ} (hc : 0 < c) (ht : c ^ 2 ≤ t) :
    currentPhi c t = 1 := by
  unfold currentPhi
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity : (0 : ℝ) < 3 * c ^ 2 / 4)]
  linarith

lemma currentPhi_nonneg (c t : ℝ) : 0 ≤ currentPhi c t :=
  Real.smoothTransition.nonneg _

lemma currentPhi_le_one (c t : ℝ) : currentPhi c t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma hasDerivAt_currentPhi {c : ℝ} (_hc : 0 < c) (t : ℝ) :
    HasDerivAt (currentPhi c)
      (deriv Real.smoothTransition ((t - c ^ 2 / 4) / (3 * c ^ 2 / 4)) * (3 * c ^ 2 / 4)⁻¹) t := by
  have ha : HasDerivAt (fun r : ℝ => (r - c ^ 2 / 4) / (3 * c ^ 2 / 4)) (3 * c ^ 2 / 4)⁻¹ t := by
    have h1 := ((hasDerivAt_id t).sub_const (c ^ 2 / 4)).div_const (3 * c ^ 2 / 4)
    simpa [one_div] using h1
  exact ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp t ha

lemma deriv_currentPhi_eq_zero_of_ge {c t : ℝ} (hc : 0 < c) (ht : c ^ 2 ≤ t) :
    deriv (currentPhi c) t = 0 := by
  rw [(hasDerivAt_currentPhi hc t).deriv]
  have h1 : 1 ≤ (t - c ^ 2 / 4) / (3 * c ^ 2 / 4) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 3 * c ^ 2 / 4)]; linarith
  rw [deriv_smoothTransition_eq_zero_of_one_le h1, zero_mul]

lemma abs_deriv_currentPhi_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |deriv (currentPhi c) t| ≤ 128 / (3 * c ^ 2) := by
  rw [(hasDerivAt_currentPhi hc t).deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 * c ^ 2 / 4)⁻¹)]
  have h1 := abs_deriv_smoothTransition_le ((t - c ^ 2 / 4) / (3 * c ^ 2 / 4))
  calc |deriv Real.smoothTransition ((t - c ^ 2 / 4) / (3 * c ^ 2 / 4))| * (3 * c ^ 2 / 4)⁻¹
      ≤ 32 * (3 * c ^ 2 / 4)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 128 / (3 * c ^ 2) := by field_simp [hc.ne']; ring

lemma currentWeight_eq_div_on_gt {c t : ℝ} (hc : 0 < c) (_ht : c ^ 2 / 8 < t) :
    currentWeight c t = currentPhi c t / t := by
  unfold currentWeight
  split_ifs with h
  · rw [currentPhi_eq_zero_of_le hc h, zero_div]
  · rfl

lemma currentWeight_eq_inv_of_ge {c t : ℝ} (hc : 0 < c) (ht : c ^ 2 ≤ t) :
    currentWeight c t = t⁻¹ := by
  have hnot : ¬(t ≤ c ^ 2 / 4) := by nlinarith
  simp only [currentWeight, hnot, ↓reduceIte, currentPhi_eq_one_of_ge hc ht, one_div]

lemma contDiff_currentWeight {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (currentWeight c) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < c ^ 2 / 4
  · have hev : currentWeight c =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      simp [currentWeight, le_of_lt (Set.mem_Iio.mp hr)]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hgt : c ^ 2 / 8 < t := by nlinarith
    have hev : currentWeight c =ᶠ[𝓝 t] fun r => currentPhi c r / r := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      exact currentWeight_eq_div_on_gt hc (Set.mem_Ioi.mp hr)
    have hdiv : ContDiffAt ℝ ∞ (fun r : ℝ => currentPhi c r / r) t :=
      (contDiff_currentPhi c).contDiffAt.div contDiffAt_id (by nlinarith)
    exact hdiv.congr_of_eventuallyEq hev

lemma currentWeight_nonneg {c : ℝ} (_hc : 0 < c) (t : ℝ) : 0 ≤ currentWeight c t := by
  unfold currentWeight
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (currentPhi_nonneg c t) (by nlinarith)

lemma currentWeight_mul_self {c : ℝ} (hc : 0 < c) (t : ℝ) :
    currentWeight c t * t = currentPhi c t := by
  unfold currentWeight
  split_ifs with h
  · rw [zero_mul, currentPhi_eq_zero_of_le hc h]
  · exact div_mul_cancel₀ _ (by nlinarith)

/-- Exact radial product identity: `deriv (currentWeight c) t * t + currentWeight c t = deriv (currentPhi c) t`. -/
lemma deriv_currentWeight_mul_add {c : ℝ} (hc : 0 < c) (t : ℝ) :
    deriv (currentWeight c) t * t + currentWeight c t = deriv (currentPhi c) t := by
  have hd_w : HasDerivAt (currentWeight c) (deriv (currentWeight c) t) t :=
    ((contDiff_currentWeight hc).differentiable (by simp) t).hasDerivAt
  have hd_prod : HasDerivAt (fun r : ℝ => currentWeight c r * r)
      (deriv (currentWeight c) t * t + currentWeight c t * 1) t :=
    hd_w.mul (hasDerivAt_id t)
  have hfun : (fun r : ℝ => currentWeight c r * r) = currentPhi c :=
    funext (currentWeight_mul_self hc)
  rw [hfun, mul_one] at hd_prod
  exact hd_prod.deriv.symm

lemma currentWeight_mul_norm_le {c : ℝ} (hc : 0 < c) (z : ℂ) :
    currentWeight c (‖z‖ ^ 2) * ‖z‖ ≤ 2 / c := by
  unfold currentWeight
  split_ifs with h
  · rw [zero_mul]; positivity
  · push Not at h
    have hz_gt : c / 2 < ‖z‖ := by
      have hsq : (c / 2) ^ 2 < ‖z‖ ^ 2 := by linarith
      nlinarith [norm_nonneg z]
    have hz_pos : 0 < ‖z‖ := by linarith
    have hrew : currentPhi c (‖z‖ ^ 2) / ‖z‖ ^ 2 * ‖z‖ = currentPhi c (‖z‖ ^ 2) / ‖z‖ := by
      field_simp [hz_pos.ne']
    rw [hrew]
    calc currentPhi c (‖z‖ ^ 2) / ‖z‖ ≤ 1 / ‖z‖ :=
          div_le_div_of_nonneg_right (currentPhi_le_one c _) hz_pos.le
      _ ≤ 1 / (c / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hz_gt.le
      _ = 2 / c := by field_simp [hc.ne']

lemma norm_currentVec_le {c : ℝ} (hc : 0 < c) (ψ : Vec3 → ℂ) (gψ : Vec3 → Vec3C) (x : Vec3) :
    ‖currentVec c ψ gψ x‖ ≤ (2 / c) * ‖gψ x‖ := by
  have hsq : ‖currentVec c ψ gψ x‖ ^ 2 ≤ ((2 / c) * ‖gψ x‖) ^ 2 := by
    unfold currentVec
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (currentWeight_nonneg hc _), mul_pow,
      norm_sq_vecC, mul_pow, norm_sq_vecC]
    have hw_sq : currentWeight c (‖ψ x‖ ^ 2) ^ 2 * ‖ψ x‖ ^ 2 ≤ (2 / c) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (currentWeight_nonneg hc _) (norm_nonneg _))
        (currentWeight_mul_norm_le hc (ψ x)) 2
    have hsum_le : ∑ i : Fin 3, ‖(((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ)‖ ^ 2 ≤
        ‖ψ x‖ ^ 2 * ∑ i : Fin 3, ‖gψ x i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(starRingEnd ℂ (ψ x) * gψ x i).im| ≤ ‖starRingEnd ℂ (ψ x) * gψ x i‖ :=
        Complex.abs_im_le_norm _
      rw [norm_mul, Complex.norm_conj] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [mul_pow] at h2
    calc currentWeight c (‖ψ x‖ ^ 2) ^ 2 *
            ∑ i : Fin 3, ‖(((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ)‖ ^ 2
        ≤ currentWeight c (‖ψ x‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2 * ∑ i : Fin 3, ‖gψ x i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (currentWeight c (‖ψ x‖ ^ 2) ^ 2 * ‖ψ x‖ ^ 2) * ∑ i : Fin 3, ‖gψ x i‖ ^ 2 := by ring
      _ ≤ (2 / c) ^ 2 * ∑ i : Fin 3, ‖gψ x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (currentVec c ψ gψ x), mul_nonneg (by positivity : 0 ≤ 2 / c) (norm_nonneg (gψ x))]

/-- Real/imaginary cross-product `∇(Re ψ) × ∇(Im ψ)` built from any `gψ : Vec3C`. -/
private def reImCross (g : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => (((g 1).re * (g 2).im - (g 2).re * (g 1).im : ℝ) : ℂ)
    | ⟨1, _⟩ => (((g 2).re * (g 0).im - (g 0).re * (g 2).im : ℝ) : ℂ)
    | ⟨2, _⟩ => (((g 0).re * (g 1).im - (g 1).re * (g 0).im : ℝ) : ℂ)

private lemma norm_reImCross_le (g : Vec3C) : ‖reImCross g‖ ≤ ‖g‖ ^ 2 := by
  have hsq : ‖reImCross g‖ ^ 2 ≤ (‖g‖ ^ 2) ^ 2 := by
    rw [norm_sq_vecC, norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [reImCross, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm (g 0), hnorm (g 1), hnorm (g 2)]
    set a0 := (g 0).re; set b0 := (g 0).im
    set a1 := (g 1).re; set b1 := (g 1).im
    set a2 := (g 2).re; set b2 := (g 2).im
    nlinarith [sq_nonneg (a1 * a2 + b1 * b2), sq_nonneg (a2 * a0 + b2 * b0),
      sq_nonneg (a0 * a1 + b0 * b1), sq_nonneg (a0 ^ 2 + b0 ^ 2),
      sq_nonneg (a1 ^ 2 + b1 ^ 2), sq_nonneg (a2 ^ 2 + b2 ^ 2),
      sq_nonneg (a0 * b0), sq_nonneg (a1 * b1), sq_nonneg (a2 * b2)]
  nlinarith [norm_nonneg (reImCross g), sq_nonneg ‖g‖]

private lemma norm_reImCross_sub_le (g h : Vec3C) :
    ‖reImCross g - reImCross h‖ ≤ 2 * (‖g‖ + ‖h‖) * ‖g - h‖ := by
  have hcomp_bound : ∀ i j : Fin 3,
      |((g i).re * (g j).im - (g j).re * (g i).im) - ((h i).re * (h j).im - (h j).re * (h i).im)| ≤
        ‖g‖ * ‖g - h‖ + ‖h‖ * ‖g - h‖ + ‖g‖ * ‖g - h‖ + ‖h‖ * ‖g - h‖ := fun i j => by
    have hrew : ((g i).re * (g j).im - (g j).re * (g i).im) - ((h i).re * (h j).im - (h j).re * (h i).im) =
        (g i).re * (g j - h j).im + (g i - h i).re * (h j).im -
        ((g j).re * (g i - h i).im + (g j - h j).re * (h i).im) := by
      simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [hrew]
    have hle : ∀ (u : Vec3C) (k : Fin 3), |(u k).re| ≤ ‖u‖ ∧ |(u k).im| ≤ ‖u‖ := fun u k =>
      ⟨(Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le u k),
       (Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le u k)⟩
    have h1 := hle g i; have h2 := hle g j; have h3 := hle h i; have h4 := hle h j
    have hd1 := hle (g - h) i; have hd2 := hle (g - h) j
    have ha1 : |(g i).re * (g j - h j).im| ≤ ‖g‖ * ‖g - h‖ := by
      rw [abs_mul]; exact mul_le_mul h1.1 (by simpa [PiLp.sub_apply] using hd2.2) (abs_nonneg _) (norm_nonneg _)
    have ha2 : |(g i - h i).re * (h j).im| ≤ ‖h‖ * ‖g - h‖ := by
      rw [abs_mul, mul_comm]; exact mul_le_mul h4.2 (by simpa [PiLp.sub_apply] using hd1.1) (abs_nonneg _) (norm_nonneg _)
    have ha3 : |(g j).re * (g i - h i).im| ≤ ‖g‖ * ‖g - h‖ := by
      rw [abs_mul]; exact mul_le_mul h2.1 (by simpa [PiLp.sub_apply] using hd1.2) (abs_nonneg _) (norm_nonneg _)
    have ha4 : |(g j - h j).re * (h i).im| ≤ ‖h‖ * ‖g - h‖ := by
      rw [abs_mul, mul_comm]; exact mul_le_mul h3.2 (by simpa [PiLp.sub_apply] using hd2.1) (abs_nonneg _) (norm_nonneg _)
    calc |(g i).re * (g j - h j).im + (g i - h i).re * (h j).im -
            ((g j).re * (g i - h i).im + (g j - h j).re * (h i).im)|
        ≤ |(g i).re * (g j - h j).im + (g i - h i).re * (h j).im| +
          |(g j).re * (g i - h i).im + (g j - h j).re * (h i).im| := abs_sub _ _
      _ ≤ (|(g i).re * (g j - h j).im| + |(g i - h i).re * (h j).im|) +
          (|(g j).re * (g i - h i).im| + |(g j - h j).re * (h i).im|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ _ := by linarith
  -- Actually `reImCross g - reImCross h = (1/2) * (B(g, g-h) + B(g-h, h))` — use tight bound directly via 3 components!
  have hsq : ‖reImCross g - reImCross h‖ ^ 2 ≤ (2 * (‖g‖ + ‖h‖) * ‖g - h‖) ^ 2 := by
    have hc : ∀ (i j : Fin 3),
        ((g i).re * (g j).im - (g j).re * (g i).im - ((h i).re * (h j).im - (h j).re * (h i).im)) ^ 2 ≤
          2 * ((g i).re * (g j - h j).im - (g j).re * (g i - h i).im) ^ 2 +
          2 * ((g i - h i).re * (h j).im - (g j - h j).re * (h i).im) ^ 2 := fun i j => by
      have hrew : (g i).re * (g j).im - (g j).re * (g i).im - ((h i).re * (h j).im - (h j).re * (h i).im) =
          ((g i).re * (g j - h j).im - (g j).re * (g i - h i).im) +
          ((g i - h i).re * (h j).im - (g j - h j).re * (h i).im) := by
        simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [hrew]; nlinarith [sq_nonneg (((g i).re * (g j - h j).im - (g j).re * (g i - h i).im) -
        ((g i - h i).re * (h j).im - (g j - h j).re * (h i).im))]
    have hlag : ∀ (u v : Vec3C),
        ((u 1).re * (v 2).im - (u 2).re * (v 1).im) ^ 2 +
        ((u 2).re * (v 0).im - (u 0).re * (v 2).im) ^ 2 +
        ((u 0).re * (v 1).im - (u 1).re * (v 0).im) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := fun u v => by
      rw [norm_sq_vecC, norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three]
      have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnorm (u 0), hnorm (u 1), hnorm (u 2), hnorm (v 0), hnorm (v 1), hnorm (v 2)]
      nlinarith [sq_nonneg ((u 0).re * (v 0).im + (u 1).re * (v 1).im + (u 2).re * (v 2).im),
        sq_nonneg ((u 0).im), sq_nonneg ((u 1).im), sq_nonneg ((u 2).im),
        sq_nonneg ((v 0).re), sq_nonneg ((v 1).re), sq_nonneg ((v 2).re),
        sq_nonneg ((u 0).re), sq_nonneg ((u 1).re), sq_nonneg ((u 2).re),
        sq_nonneg ((v 0).im), sq_nonneg ((v 1).im), sq_nonneg ((v 2).im)]
    rw [norm_sq_vecC, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, reImCross, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 := hc 1 2; have h1 := hc 2 0; have h2 := hc 0 1
    have hl1 := hlag g (g - h)
    have hl2 := hlag (g - h) h
    have hflip : ∀ (i j : Fin 3),
        ((g i - h i).re * (h j).im - (g j - h j).re * (h i).im) ^ 2 =
        (((g - h) i).re * (h j).im - ((g - h) j).re * (h i).im) ^ 2 := fun _ _ => by simp [PiLp.sub_apply]
    have hflip2 : ∀ (i j : Fin 3),
        ((g i).re * (g j - h j).im - (g j).re * (g i - h i).im) ^ 2 =
        ((g i).re * ((g - h) j).im - (g j).re * ((g - h) i).im) ^ 2 := fun _ _ => by simp [PiLp.sub_apply]
    simp only [hflip, hflip2] at h0 h1 h2
    have hsum_le : 2 * (‖g‖ ^ 2 * ‖g - h‖ ^ 2) + 2 * (‖g - h‖ ^ 2 * ‖h‖ ^ 2) ≤
        (2 * (‖g‖ + ‖h‖) * ‖g - h‖) ^ 2 := by
      have h1 : 2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2 ≤ 4 * (‖g‖ + ‖h‖) ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg g) (norm_nonneg h)]
      calc 2 * (‖g‖ ^ 2 * ‖g - h‖ ^ 2) + 2 * (‖g - h‖ ^ 2 * ‖h‖ ^ 2)
          = (2 * ‖g‖ ^ 2 + 2 * ‖h‖ ^ 2) * ‖g - h‖ ^ 2 := by ring
        _ ≤ 4 * (‖g‖ + ‖h‖) ^ 2 * ‖g - h‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (2 * (‖g‖ + ‖h‖) * ‖g - h‖) ^ 2 := by ring
    linarith
  nlinarith [norm_nonneg (reImCross g - reImCross h),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg (norm_nonneg g) (norm_nonneg h)))
      (norm_nonneg (g - h))]

/-- **Exact Smooth Curl Identity for `W = h_c(|ψ|²) Im(ψ̄ ∇ψ)`**:
for every `ψ ∈ C^∞(ℝ³; ℂ)` and `c > 0`, `W := currentVec c ψ (gradCComplex ψ)` is `C^∞(ℝ³; ℂ³)` and
satisfies `curlSmooth W x = (2 * deriv (currentPhi c) (‖ψ x‖²)) • reImCross (gradCComplex ψ x)`
at every `x ∈ ℝ³`! -/
private lemma contDiff_and_curlSmooth_currentVec {c : ℝ} (hc : 0 < c) {ψ : Vec3 → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) :
    let W := currentVec c ψ (gradCComplex ψ)
    ContDiff ℝ ∞ W ∧
      ∀ x : Vec3, curlSmooth W x =
        ((2 * deriv (currentPhi c) (‖ψ x‖ ^ 2) : ℝ) : ℂ) • reImCross (gradCComplex ψ x) := by
  intro W
  let ψ₁ : Vec3 → ℝ := fun x => (ψ x).re
  let ψ₂ : Vec3 → ℝ := fun x => (ψ x).im
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := Complex.reCLM.contDiff.comp hψ
  have hψ₂ : ContDiff ℝ ∞ ψ₂ := Complex.imCLM.contDiff.comp hψ
  have hρ2_eq : (fun x : Vec3 => ‖ψ x‖ ^ 2) = fun x => ψ₁ x ^ 2 + ψ₂ x ^ 2 := by
    ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [ψ₁, ψ₂]; ring
  have hρ2_cd : ContDiff ℝ ∞ (fun x : Vec3 => ‖ψ x‖ ^ 2) := by
    rw [hρ2_eq]; exact (hψ₁.pow 2).add (hψ₂.pow 2)
  have hh_cd : ContDiff ℝ ∞ (fun x : Vec3 => currentWeight c (‖ψ x‖ ^ 2)) :=
    (contDiff_currentWeight hc).comp hρ2_cd
  have hdψ₁_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Vec3 => fderiv ℝ ψ₁ x (stdBasis k)) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).contDiff.comp (hψ₁.fderiv_right (by simp))
  have hdψ₂_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Vec3 => fderiv ℝ ψ₂ x (stdBasis k)) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).contDiff.comp (hψ₂.fderiv_right (by simp))
  -- Identify `(gradCComplex ψ x k).re = ∂_k ψ₁ x` and `.im = ∂_k ψ₂ x`.
  have hgrad_re : ∀ (x : Vec3) (k : Fin 3), (gradCComplex ψ x k).re = fderiv ℝ ψ₁ x (stdBasis k) := fun x k => by
    have hd := Complex.reCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
    have hfn : Complex.reCLM ∘ ψ = ψ₁ := rfl
    rw [hfn] at hd
    rw [gradCComplex_apply, ← Complex.reCLM_apply, hd.fderiv]; rfl
  have hgrad_im : ∀ (x : Vec3) (k : Fin 3), (gradCComplex ψ x k).im = fderiv ℝ ψ₂ x (stdBasis k) := fun x k => by
    have hd := Complex.imCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
    have hfn : Complex.imCLM ∘ ψ = ψ₂ := rfl
    rw [hfn] at hd
    rw [gradCComplex_apply, ← Complex.imCLM_apply, hd.fderiv]; rfl
  -- Real coordinate form of `W x k`: `currentWeight c (‖ψ x‖²) * (ψ₁ x * ∂_k ψ₂ x - ψ₂ x * ∂_k ψ₁ x)`.
  let WR : Fin 3 → Vec3 → ℝ := fun k x =>
    currentWeight c (‖ψ x‖ ^ 2) * (ψ₁ x * fderiv ℝ ψ₂ x (stdBasis k) - ψ₂ x * fderiv ℝ ψ₁ x (stdBasis k))
  have hW_eq : ∀ (x : Vec3) (k : Fin 3), W x k = (WR k x : ℂ) := fun x k => by
    dsimp only [W, currentVec, WR, ψ₁, ψ₂]
    simp only [PiLp.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 2
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, hgrad_re, hgrad_im]
    ring
  have hWR_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (WR k) := fun k =>
    hh_cd.mul ((hψ₁.mul (hdψ₂_cd k)).sub (hψ₂.mul (hdψ₁_cd k)))
  have hW_cd : ContDiff ℝ ∞ W := by
    have hrew : W = fun x => ∑ k : Fin 3, (WR k x : ℂ) • stdBasisC k := by
      ext x i; rw [hW_eq x i]
      rcases fin3_cases' i with rfl | rfl | rfl <;> simp [Fin.sum_univ_three, stdBasisC]
    rw [hrew]
    exact ContDiff.sum fun k _ => (Complex.ofRealCLM.contDiff.comp (hWR_cd k)).smul contDiff_const
  refine ⟨hW_cd, fun x => ?_⟩
  -- Compute `∂_j (WR k) x` explicitly using product & chain rules!
  have hdρ2 : ∀ j : Fin 3, fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x (stdBasis j) =
      2 * (ψ₁ x * fderiv ℝ ψ₁ x (stdBasis j) + ψ₂ x * fderiv ℝ ψ₂ x (stdBasis j)) := fun j => by
    have h1 := ((hψ₁.differentiable (by simp) x).hasFDerivAt.pow 2).add
      ((hψ₂.differentiable (by simp) x).hasFDerivAt.pow 2)
    change HasFDerivAt (fun y => ψ₁ y ^ 2 + ψ₂ y ^ 2) _ x at h1
    rw [hρ2_eq, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hdh : ∀ j : Fin 3, fderiv ℝ (fun y => currentWeight c (‖ψ y‖ ^ 2)) x (stdBasis j) =
      deriv (currentWeight c) (‖ψ x‖ ^ 2) *
        (2 * (ψ₁ x * fderiv ℝ ψ₁ x (stdBasis j) + ψ₂ x * fderiv ℝ ψ₂ x (stdBasis j))) := fun j => by
    have h1 := ((contDiff_currentWeight hc).differentiable (by simp) (‖ψ x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hρ2_cd.differentiable (by simp) x).hasFDerivAt
    have hfn : (currentWeight c ∘ fun y => ‖ψ y‖ ^ 2) = fun y => currentWeight c (‖ψ y‖ ^ 2) := rfl
    rw [hfn] at h1
    rw [h1.fderiv, smul_apply, smul_eq_mul, hdρ2 j]
  -- Schwarz symmetry of second derivatives of `ψ₁` and `ψ₂` at `x`!
  have hsymm1 : ∀ j k : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ ψ₁ y (stdBasis k)) x (stdBasis j) =
        fderiv ℝ (fun y => fderiv ℝ ψ₁ y (stdBasis j)) x (stdBasis k) := fun j k => by
    have hsym := ((hψ₁.contDiffAt (x := x)).of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).isSymmSndFDerivAt (by simp)
    have hclm : ∀ a b : Fin 3, fderiv ℝ (fun y => fderiv ℝ ψ₁ y (stdBasis a)) x (stdBasis b) =
        fderiv ℝ (fderiv ℝ ψ₁) x (stdBasis b) (stdBasis a) := fun a b => by
      have hd := (ContinuousLinearMap.apply ℝ ℝ (stdBasis a)).hasFDerivAt.comp x
        ((hψ₁.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x).hasFDerivAt
      have hfn : (ContinuousLinearMap.apply ℝ ℝ (stdBasis a) ∘ fderiv ℝ ψ₁) =
          fun y => fderiv ℝ ψ₁ y (stdBasis a) := rfl
      rw [hfn] at hd
      rw [hd.fderiv]; rfl
    rw [hclm k j, hclm j k]
    exact hsym.eq (stdBasis j) (stdBasis k)
  have hsymm2 : ∀ j k : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ ψ₂ y (stdBasis k)) x (stdBasis j) =
        fderiv ℝ (fun y => fderiv ℝ ψ₂ y (stdBasis j)) x (stdBasis k) := fun j k => by
    have hsym := ((hψ₂.contDiffAt (x := x)).of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).isSymmSndFDerivAt (by simp)
    have hclm : ∀ a b : Fin 3, fderiv ℝ (fun y => fderiv ℝ ψ₂ y (stdBasis a)) x (stdBasis b) =
        fderiv ℝ (fderiv ℝ ψ₂) x (stdBasis b) (stdBasis a) := fun a b => by
      have hd := (ContinuousLinearMap.apply ℝ ℝ (stdBasis a)).hasFDerivAt.comp x
        ((hψ₂.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x).hasFDerivAt
      have hfn : (ContinuousLinearMap.apply ℝ ℝ (stdBasis a) ∘ fderiv ℝ ψ₂) =
          fun y => fderiv ℝ ψ₂ y (stdBasis a) := rfl
      rw [hfn] at hd
      rw [hd.fderiv]; rfl
    rw [hclm k j, hclm j k]
    exact hsym.eq (stdBasis j) (stdBasis k)
  -- Exact curl component formula `∂_j (WR k) - ∂_k (WR j) = 2 ϕ'(ρ²) (∂_j ψ₁ ∂_k ψ₂ - ∂_k ψ₁ ∂_j ψ₂)`!
  have hcurl_pair : ∀ j k : Fin 3,
      fderiv ℝ (WR k) x (stdBasis j) - fderiv ℝ (WR j) x (stdBasis k) =
        (2 * deriv (currentPhi c) (‖ψ x‖ ^ 2)) *
          (fderiv ℝ ψ₁ x (stdBasis j) * fderiv ℝ ψ₂ x (stdBasis k) -
           fderiv ℝ ψ₁ x (stdBasis k) * fderiv ℝ ψ₂ x (stdBasis j)) := fun j k => by
    have hdWR : ∀ a b : Fin 3, fderiv ℝ (WR a) x (stdBasis b) =
        fderiv ℝ (fun y => currentWeight c (‖ψ y‖ ^ 2)) x (stdBasis b) *
            (ψ₁ x * fderiv ℝ ψ₂ x (stdBasis a) - ψ₂ x * fderiv ℝ ψ₁ x (stdBasis a)) +
          currentWeight c (‖ψ x‖ ^ 2) *
            (fderiv ℝ ψ₁ x (stdBasis b) * fderiv ℝ ψ₂ x (stdBasis a) +
             ψ₁ x * fderiv ℝ (fun y => fderiv ℝ ψ₂ y (stdBasis a)) x (stdBasis b) -
             (fderiv ℝ ψ₂ x (stdBasis b) * fderiv ℝ ψ₁ x (stdBasis a) +
              ψ₂ x * fderiv ℝ (fun y => fderiv ℝ ψ₁ y (stdBasis a)) x (stdBasis b))) := fun a b => by
      have h1 := (hh_cd.differentiable (by simp) x).hasFDerivAt.mul
        (((hψ₁.differentiable (by simp) x).hasFDerivAt.mul ((hdψ₂_cd a).differentiable (by simp) x).hasFDerivAt).sub
         ((hψ₂.differentiable (by simp) x).hasFDerivAt.mul ((hdψ₁_cd a).differentiable (by simp) x).hasFDerivAt))
      change HasFDerivAt (WR a) _ x at h1
      rw [h1.fderiv]
      simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hdWR k j, hdWR j k, hdh j, hdh k, hsymm1 j k, hsymm2 j k]
    have hrad := deriv_currentWeight_mul_add hc (‖ψ x‖ ^ 2)
    have hρ2 : ‖ψ x‖ ^ 2 = ψ₁ x ^ 2 + ψ₂ x ^ 2 := congrFun hρ2_eq x
    rw [hρ2] at hrad ⊢
    linear_combination 2 * (fderiv ℝ ψ₁ x (stdBasis j) * fderiv ℝ ψ₂ x (stdBasis k) -
      fderiv ℝ ψ₁ x (stdBasis k) * fderiv ℝ ψ₂ x (stdBasis j)) * hrad
  -- Connect `gradCComplex (fun y => W y k) x j = (fderiv ℝ (WR k) x (stdBasis j) : ℂ)`!
  have hgradW : ∀ k j : Fin 3,
      gradCComplex (fun y => W y k) x j = (fderiv ℝ (WR k) x (stdBasis j) : ℂ) := fun k j => by
    have hfun : (fun y => W y k) = Complex.ofRealCLM ∘ WR k := funext fun y => hW_eq y k
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hWR_cd k).differentiable (by simp) x).hasFDerivAt
    rw [gradCComplex_apply, hfun, hd.fderiv]; rfl
  ext i
  rcases fin3_cases' i with rfl | rfl | rfl
  · simp only [curlSmooth, curlC_apply_0, hgradW, PiLp.smul_apply, smul_eq_mul, reImCross,
      hgrad_re, hgrad_im, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (hcurl_pair 1 2)
  · simp only [curlSmooth, curlC_apply_1, hgradW, PiLp.smul_apply, smul_eq_mul, reImCross,
      hgrad_re, hgrad_im, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (hcurl_pair 2 0)
  · simp only [curlSmooth, curlC_apply_2, hgradW, PiLp.smul_apply, smul_eq_mul, reImCross,
      hgrad_re, hgrad_im, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (hcurl_pair 0 1)

/-- Smooth `H(curl)` Green's identity on `Q_s = openOriginCube s` requiring ONLY tangential
vanishing of `G` on the faces of `Q_s` (generalizing `green_curl_cube_of_contDiff_periodicAxial`
to products `G = η_k • g₀^(M)` with arbitrary smooth `η_k`!). -/
private lemma green_curl_cube_of_contDiff_tan_vanish {s : ℝ} (hs : 0 < s)
    {W G : Vec3 → Vec3C} (hW : ContDiff ℝ 1 W) (hG : ContDiff ℝ 1 G)
    (htan : ∀ {k l : Fin 3}, k ≠ l → ∀ x : Vec3, (x k = 0 ∨ x k = s) → G x l = 0) :
    ∫ x in openOriginCube s, dotVec3C (curlSmooth W x) (G x) =
      ∫ x in openOriginCube s, dotVec3C (W x) (curlSmooth G x) := by
  have hWc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => W x i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hW
  have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => G x i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG
  have hcl : IsCompact (closure (openOriginCube s)) := by
    have hsub : openOriginCube s ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  have hint_pair : ∀ (k j l : Fin 3),
      IntegrableOn (fun x => fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
          W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) (openOriginCube s) volume := fun k j l => by
    have hc : Continuous (fun x => fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
        W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) :=
      ((((hWc j).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (hGc l).continuous).add
        ((hWc j).continuous.mul (((hGc l).continuous_fderiv (by norm_num)).clm_apply continuous_const))
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hibp : ∀ {k l : Fin 3}, k ≠ l → ∀ j : Fin 3,
      ∫ x in openOriginCube s,
        (fderiv ℝ (fun y => W y j) x (stdBasis k) * G x l +
          W x j * fderiv ℝ (fun y => G y l) x (stdBasis k)) = 0 := fun {k l} hkl j =>
    setIntegral_openOriginCube_ibp_vanish hs k (hWc j) (hGc l)
      (fun x hx0 => htan hkl x (Or.inl hx0)) (fun x hxs => htan hkl x (Or.inr hxs))
  have hdiff_eq : (fun x => dotVec3C (curlSmooth W x) (G x) - dotVec3C (W x) (curlSmooth G x)) =
      fun x =>
        ((fderiv ℝ (fun y => W y 2) x (stdBasis 1) * G x 0 + W x 2 * fderiv ℝ (fun y => G y 0) x (stdBasis 1)) -
         (fderiv ℝ (fun y => W y 1) x (stdBasis 2) * G x 0 + W x 1 * fderiv ℝ (fun y => G y 0) x (stdBasis 2))) +
        ((fderiv ℝ (fun y => W y 0) x (stdBasis 2) * G x 1 + W x 0 * fderiv ℝ (fun y => G y 1) x (stdBasis 2)) -
         (fderiv ℝ (fun y => W y 2) x (stdBasis 0) * G x 1 + W x 2 * fderiv ℝ (fun y => G y 1) x (stdBasis 0))) +
        ((fderiv ℝ (fun y => W y 1) x (stdBasis 0) * G x 2 + W x 1 * fderiv ℝ (fun y => G y 2) x (stdBasis 0)) -
         (fderiv ℝ (fun y => W y 0) x (stdBasis 1) * G x 2 + W x 0 * fderiv ℝ (fun y => G y 2) x (stdBasis 1))) := by
    ext x
    simp only [dotVec3C, curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
    ring
  have hint_L : IntegrableOn (fun x => dotVec3C (curlSmooth W x) (G x)) (openOriginCube s) volume := by
    have hc : Continuous (fun x => dotVec3C (curlSmooth W x) (G x)) := by
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => W y i) x (stdBasis k)) := fun i k =>
        ((hWc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      unfold dotVec3C curlSmooth
      simp only [curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
      exact ((((hfd 2 1).sub (hfd 1 2)).mul (hGc 0).continuous).add
        (((hfd 0 2).sub (hfd 2 0)).mul (hGc 1).continuous)).add
        (((hfd 1 0).sub (hfd 0 1)).mul (hGc 2).continuous)
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hint_R : IntegrableOn (fun x => dotVec3C (W x) (curlSmooth G x)) (openOriginCube s) volume := by
    have hc : Continuous (fun x => dotVec3C (W x) (curlSmooth G x)) := by
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => G y i) x (stdBasis k)) := fun i k =>
        ((hGc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      unfold dotVec3C curlSmooth
      simp only [curlC_apply_0, curlC_apply_1, curlC_apply_2, gradCComplex_apply]
      exact (((hWc 0).continuous.mul ((hfd 2 1).sub (hfd 1 2))).add
        ((hWc 1).continuous.mul ((hfd 0 2).sub (hfd 2 0)))).add
        ((hWc 2).continuous.mul ((hfd 1 0).sub (hfd 0 1)))
    exact (hc.continuousOn.integrableOn_compact hcl).mono_set subset_closure
  apply sub_eq_zero.mp
  rw [← integral_sub hint_L hint_R, hdiff_eq]
  rw [integral_add (((hint_pair 1 2 0).fun_sub (hint_pair 2 1 0)).fun_add
        ((hint_pair 2 0 1).fun_sub (hint_pair 0 2 1)))
        ((hint_pair 0 1 2).fun_sub (hint_pair 1 0 2)),
    integral_add ((hint_pair 1 2 0).fun_sub (hint_pair 2 1 0))
      ((hint_pair 2 0 1).fun_sub (hint_pair 0 2 1)),
    integral_sub (hint_pair 1 2 0) (hint_pair 2 1 0),
    integral_sub (hint_pair 2 0 1) (hint_pair 0 2 1),
    integral_sub (hint_pair 0 1 2) (hint_pair 1 0 2)]
  rw [hibp (by decide : (1 : Fin 3) ≠ 0) 2, hibp (by decide : (2 : Fin 3) ≠ 0) 1,
    hibp (by decide : (2 : Fin 3) ≠ 1) 0, hibp (by decide : (0 : Fin 3) ≠ 1) 2,
    hibp (by decide : (0 : Fin 3) ≠ 2) 1, hibp (by decide : (1 : Fin 3) ≠ 2) 0]
  ring

/-- Product rule for smooth 3D curl: `curl (η • G) = η • curl G + (∇η) × G`. -/
private lemma curlSmooth_smul {η : Vec3 → ℂ} {G : Vec3 → Vec3C}
    (hη : ContDiff ℝ 1 η) (hG : ContDiff ℝ 1 G) (x : Vec3) :
    curlSmooth (fun y => η y • G y) x =
      η x • curlSmooth G x + crossC (gradCComplex η x) (G x) := by
  have hGc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => G y i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hG
  have hprod : ∀ (i k : Fin 3),
      gradCComplex (fun y => η y * G y i) x k =
        η x * gradCComplex (fun y => G y i) x k + gradCComplex η x k * G x i := fun i k => by
    have hd : HasFDerivAt (fun y => η y * G y i) _ x :=
      (hη.differentiable (by norm_num) x).hasFDerivAt.mul
        ((hGc i).differentiable (by norm_num) x).hasFDerivAt
    rw [gradCComplex_apply, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, gradCComplex_apply]
    ring
  ext i
  rcases fin3_cases' i with rfl | rfl | rfl
  · simp only [curlSmooth, curlC_apply_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossC_apply_0, hprod]; ring
  · simp only [curlSmooth, curlC_apply_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossC_apply_1, hprod]; ring
  · simp only [curlSmooth, curlC_apply_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossC_apply_2, hprod]; ring

/-- Universal complex cross-product norm bound `‖crossC u v‖ ≤ (3 / 2) * ‖u‖ * ‖v‖`
(in fact `‖crossC u v‖² ≤ 2 ‖u‖² ‖v‖² ≤ (9 / 4) ‖u‖² ‖v‖²`). -/
private lemma norm_crossC_le_three_halves (u v : Vec3C) :
    ‖crossC u v‖ ≤ (3 / 2 : ℝ) * ‖u‖ * ‖v‖ := by
  have hsq : ‖crossC u v‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖u‖ * ‖v‖) ^ 2 := by
    have h2 : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
      have ht := norm_sub_le a b
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]
    rw [norm_sq_vecC, Fin.sum_univ_three]
    have h0 := h2 (u 1 * v 2) (u 2 * v 1)
    have h1 := h2 (u 2 * v 0) (u 0 * v 2)
    have h2' := h2 (u 0 * v 1) (u 1 * v 0)
    simp only [norm_mul, mul_pow] at h0 h1 h2'
    have hsum : ‖u‖ ^ 2 * ‖v‖ ^ 2 =
        (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
      rw [norm_sq_vecC, norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three]
    have hprod_le :
        2 * (‖u 1‖ ^ 2 * ‖v 2‖ ^ 2 + ‖u 2‖ ^ 2 * ‖v 1‖ ^ 2) +
        2 * (‖u 2‖ ^ 2 * ‖v 0‖ ^ 2 + ‖u 0‖ ^ 2 * ‖v 2‖ ^ 2) +
        2 * (‖u 0‖ ^ 2 * ‖v 1‖ ^ 2 + ‖u 1‖ ^ 2 * ‖v 0‖ ^ 2) ≤
          2 * ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)) := by
      nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖, sq_nonneg ‖u 2‖,
        sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
    have hgoal_rhs : ((3 / 2 : ℝ) * ‖u‖ * ‖v‖) ^ 2 = (9 / 4 : ℝ) * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by ring
    rw [hgoal_rhs]
    have hnn : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    change ‖u 1 * v 2 - u 2 * v 1‖ ^ 2 + ‖u 2 * v 0 - u 0 * v 2‖ ^ 2 + ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 ≤ _
    linarith
  nlinarith [norm_nonneg (crossC u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Smooth Green identity against `η • g₀` for ANY smooth `W ∈ C¹(ℝ³; ℂ³)` and ANY `η ∈ H¹(Q_s)`:
`∫_{Q_s} curl W · (η g₀) = ∫_{Q_s} W · (η a' + ∇η × g₀)`. -/
private lemma green_curl_smooth_dual_mul_H1 {s : ℝ} (hs : 0 < s)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0)
    {η : Vec3 → ℂ} {gη : Vec3 → Vec3C} (hη : HasWeakGradOn (openOriginCube s) η gη)
    {W : Vec3 → Vec3C} (hW : ContDiff ℝ 1 W) :
    let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
    let ahat := reflFourierCoeffVec s (reflPolar s a'C)
    let g₀ := dualField s ahat
    ∫ x in openOriginCube s, dotVec3C (curlSmooth W x) (η x • g₀ x) =
      ∫ x in openOriginCube s, dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x)) := by
  intro a'C ahat g₀
  let Q := openOriginCube s
  let T := openCube (0 : Vec3) (2 * s)
  have hQ_sub : Q ⊆ T := fun x hx i => by
    have hi := hx i
    change x i ∈ Set.Ioo (0 : ℝ) s at hi
    change x i ∈ Set.Ioo ((0 : Vec3) i - (2 * s) / 2) ((0 : Vec3) i + (2 * s) / 2)
    simp only [PiLp.zero_apply, Set.mem_Ioo] at hi ⊢
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hcl : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  -- Unpack reflection-Fourier data for `a'` and `g₀`.
  obtain ⟨hmean, _, hrefl, hdiv, hcurl, _, hsumm_a, hsumm_w, hL2_a, hL2_w, _, _⟩ :=
    paperI_lemma_7_2_reflection hs ha_cd ha'_mem hχ_wg ha_split hortho
  obtain ⟨hcont_g₀, _, _, _, _, _, _, _⟩ :=
    paperI_dualField_bridge_origin hs ha_cd ha'_mem hχ_wg ha_split hortho
  let ghat := dualFieldCoeff s ahat
  have hH1_summ : Summable fun n => ((Real.pi / s) ^ 2 * intSqNorm3 n) * ‖ghat n‖ ^ 2 := by
    refine hsumm_a.congr fun n => (norm_sq_grad_dualFieldCoeff hs ahat hmean hdiv n).symm
  have hH2_summ : Summable fun n => ((Real.pi / s) ^ 4 * intSqNorm3 n ^ 2) * ‖ghat n‖ ^ 2 := by
    refine (hsumm_w.congr fun n => by rw [hcurl n]).congr fun n =>
      (norm_sq_lap_dualFieldCoeff hs ahat hmean hdiv n).symm
  obtain ⟨hsumm_g, _, _, _⟩ :=
    paperI_lemma_7_6_agmon hs ghat (dualFieldCoeff_zero s ahat) hH1_summ hH2_summ
  -- Reflection equivariance of `ghat`: `ghat (reflInt σ n) = (reflDet σ) • reflVec3C σ (ghat n)`.
  have hghat_refl : ∀ {σ : Fin 3 → ℤ}, IsReflSign σ → ∀ n : Fin 3 → ℤ,
      ghat (reflInt σ n) = (reflDet σ : ℂ) • reflVec3C σ (ghat n) := fun {σ} hσ n => by
    unfold ghat dualFieldCoeff
    by_cases hn : n = 0
    · subst hn; have h0 : reflInt σ 0 = 0 := by ext i; simp [reflInt]
      ext i; simp [h0, reflVec3C]
    · have hne : reflInt σ n ≠ 0 := fun h0 => hn (by
        have := congrArg (reflInt σ) h0
        have h0' : reflInt σ 0 = 0 := by ext i; simp [reflInt]
        rw [reflInt_involutive hσ, h0'] at this
        exact this)
      simp only [hn, hne, ↓reduceIte]
      have hkn : vecToComplex 3 (reflWaveVec s (reflInt σ n)) =
          reflVec3C σ (vecToComplex 3 (reflWaveVec s n)) := by
        ext i; simp [vecToComplex_apply, reflWaveVec_reflInt, reflVec3C]
      have hkn_norm : ‖reflWaveVec s (reflInt σ n)‖ ^ 2 = ‖reflWaveVec s n‖ ^ 2 := by
        rw [norm_sq_reflWaveVec, norm_sq_reflWaveVec, reflInt_sqNorm hσ]
      have hrefl' : ahat (reflInt σ n) = reflVec3C σ (ahat n) := hrefl σ hσ n
      rw [hkn, hkn_norm, hrefl', crossC_reflVec3C hσ, reflVec3C_smul]
      simp only [smul_smul]; congr 1; ring
  -- Step 1: Prove the identity first for EVERY smooth `φ ∈ C^∞(ℝ³; ℂ)` by passing `M → ∞` on `g₀^(M)`!
  have hsmooth_eta : ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ →
      ∫ x in Q, dotVec3C (curlSmooth W x) (φ x • g₀ x) =
        ∫ x in Q, dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)) := by
    intro φ hφ
    let gM : ℕ → Vec3 → Vec3C := fun M => reflFourierSum s (intBox3 M) ghat
    have hgM_cd : ∀ M, ContDiff ℝ 1 (gM M) := fun M => by
      refine (ContDiff.sum fun n _ => ((contDiff_reflMode s n).smul contDiff_const)).of_le (by simp)
    have hgM_tan : ∀ M {k l : Fin 3}, k ≠ l → ∀ x : Vec3, (x k = 0 ∨ x k = s) → gM M x l = 0 := by
      intro M k l hkl x hx
      have hax : IsPeriodicAxial s (gM M) := by
        refine ⟨fun j y => ?_, fun σ y => ?_⟩
        · unfold gM reflFourierSum
          refine Finset.sum_congr rfl fun n _ => ?_
          congr 1; simpa using reflMode_periodic s (hs := hs.ne') n y j 1
        · let σI : Fin 3 → ℤ := fun i => if σ i then 1 else -1
          have hσI : IsReflSign σI := fun i => by dsimp only [σI]; split_ifs <;> simp
          have hbox_inv : ∀ n ∈ intBox3 M, reflInt σI n ∈ intBox3 M := fun n hn => by
            rw [intBox3, Fintype.mem_piFinset] at hn ⊢
            intro i; have hi := Finset.mem_Icc.mp (hn i)
            rw [Finset.mem_Icc]; dsimp only [reflInt, σI]
            split_ifs <;> constructor <;> linarith
          have hdet : (signDet σ : ℂ) = (reflDet σI : ℂ) := by
            unfold signDet reflDet signVal σI
            cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num
          have hy_eq : reflSignVec σ y = reflVec3 σI y := by
            ext i; simp only [reflSignVec_apply, reflVec3, signVal, σI]
            cases hσi : σ i <;> simp [hσi]
          have hC_eq : ∀ v : Vec3C, reflSignVecC σ v = reflVec3C σI v := fun v => by
            ext i; simp only [reflSignVecC_apply, reflVec3C, signVal, σI]
            cases hσi : σ i <;> simp [hσi]
          rw [hy_eq, hdet, hC_eq]
          unfold gM reflFourierSum
          rw [show reflVec3C σI (∑ n ∈ intBox3 M, reflMode s n y • ghat n) =
              ∑ n ∈ intBox3 M, reflMode s n y • reflVec3C σI (ghat n) by
            ext i; simp only [reflVec3C, WithLp.equiv_symm_apply, WithLp.ofLp_sum, Finset.sum_apply,
              PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring,
            Finset.smul_sum]
          have hdet2 : (reflDet σI : ℂ) * (reflDet σI : ℂ) = 1 := by
            unfold reflDet σI; cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num
          have hinv_v : ∀ v : Vec3C, reflVec3C σI (reflVec3C σI v) = v := fun v => by
            ext i; simp only [reflVec3C, WithLp.equiv_symm_apply, ← mul_assoc]
            have hsq : ((σI i : ℝ) : ℂ) * ((σI i : ℝ) : ℂ) = 1 := by
              have h := hσI.sq_eq_one i; rw [sq] at h; exact_mod_cast h
            rw [hsq, one_mul]
          refine Finset.sum_bij (fun n _ => reflInt σI n) hbox_inv
            (fun n₁ _ n₂ _ h => by have := congrArg (reflInt σI) h; rwa [reflInt_involutive hσI, reflInt_involutive hσI] at this)
            (fun n hn => ⟨reflInt σI n, hbox_inv n hn, reflInt_involutive hσI n⟩) fun n _ => ?_
          rw [reflMode_reflVec3 s σI n y, hghat_refl hσI n, reflVec3C_smul, hinv_v, smul_smul, smul_smul]
          congr 1
          calc reflMode s (reflInt σI n) y
              = ((reflDet σI : ℂ) * (reflDet σI : ℂ)) * reflMode s (reflInt σI n) y := by rw [hdet2, one_mul]
            _ = (reflDet σI : ℂ) * reflMode s (reflInt σI n) y * (reflDet σI : ℂ) := by ring
      exact periodicAxial_vanish_tan_face hax hkl hx
    -- Exact `curlSmooth (gM M) = reflFourierSum s (intBox3 M) ahat`!
    have hcurl_gM : ∀ M x, curlSmooth (gM M) x = reflFourierSum s (intBox3 M) ahat x := fun M x => by
      have hgrad_gM : ∀ c j : Fin 3, gradCComplex (fun y => gM M y c) x j =
          ∑ n ∈ intBox3 M, (Complex.I * (reflWaveVec s n j : ℂ) * reflMode s n x) * ghat n c := fun c j => by
        have hfun : (fun y => gM M y c) = fun y => ∑ n ∈ intBox3 M, reflMode s n y * ghat n c := by
          ext y; simp [gM, reflFourierSum, WithLp.ofLp_sum, Finset.sum_apply]
        have hd : HasFDerivAt (fun y => ∑ n ∈ intBox3 M, reflMode s n y * ghat n c)
            (∑ n ∈ intBox3 M, fderiv ℝ (fun y => reflMode s n y * ghat n c) x) x :=
          HasFDerivAt.fun_sum fun n _ =>
            (((contDiff_reflMode s n).mul contDiff_const).differentiable (by simp) x).hasFDerivAt
        rw [gradCComplex_apply, hfun, hd.fderiv, sum_apply]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hdn := ((contDiff_reflMode s n).differentiable (by simp) x).hasFDerivAt.mul_const (ghat n c)
        rw [hdn.fderiv, smul_apply, fderiv_reflMode_stdBasis, smul_eq_mul]; ring
      ext i
      have hsum_curl : ∀ n : Fin 3 → ℤ,
          (Complex.I • crossC (vecToComplex 3 (reflWaveVec s n)) (ghat n)) i = ahat n i := fun n =>
        congrArg (fun v : Vec3C => v i) (curl_dualFieldCoeff hs ahat hmean hdiv n)
      simp only [reflFourierSum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rcases fin3_cases' i with rfl | rfl | rfl
      · simp only [curlSmooth, curlC_apply_0, hgrad_gM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← hsum_curl n]; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_0, vecToComplex_apply]; ring
      · simp only [curlSmooth, curlC_apply_1, hgrad_gM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← hsum_curl n]; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_1, vecToComplex_apply]; ring
      · simp only [curlSmooth, curlC_apply_2, hgrad_gM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← hsum_curl n]; simp only [PiLp.smul_apply, smul_eq_mul, crossC_apply_2, vecToComplex_apply]; ring
    -- Apply tangential-vanishing Green's formula to `(W, φ • gM M)`!
    have hgreen_M : ∀ M,
        ∫ x in Q, dotVec3C (curlSmooth W x) (φ x • gM M x) =
          ∫ x in Q, dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
            crossC (gradCComplex φ x) (gM M x)) := fun M => by
      have h1 := green_curl_cube_of_contDiff_tan_vanish hs hW (hφ.smul (hgM_cd M))
        (fun hkl x hx => by simp [hgM_tan M hkl x hx])
      refine h1.trans (setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_)
      change dotVec3C (W x) (curlSmooth (fun y => φ y • gM M y) x) = _
      rw [curlSmooth_smul hφ (hgM_cd M) x, hcurl_gM M x]
    -- Uniform convergence `gM M → g₀` on `ℝ³` (from `hsumm_g`)!
    have hgM_unif : Tendsto (fun M => ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖)
        atTop (𝓝 0) := by
      have heq : ∀ M, (∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖) =
          (∑' n, ‖ghat n‖) - ∑ n ∈ intBox3 M, ‖ghat n‖ := fun M => by
        have hsplit : (∑' n, ‖ghat n‖) =
            (∑' n, if n ∈ intBox3 M then ‖ghat n‖ else 0) +
            (∑' n, if n ∈ intBox3 M then 0 else ‖ghat n‖) := by
          rw [← Summable.tsum_add
            (summable_of_ne_finset_zero (s := intBox3 M) fun n hn => by simp [hn])
            (hsumm_g.of_nonneg_of_le (fun n => by split_ifs <;> simp)
              (fun n => by split_ifs <;> simp))]
          exact tsum_congr fun n => by split_ifs <;> ring
        have hfin_sum : (∑' n, if n ∈ intBox3 M then ‖ghat n‖ else 0) = ∑ n ∈ intBox3 M, ‖ghat n‖ := by
          rw [tsum_eq_sum (s := intBox3 M) fun n hn => by simp [hn]]
          exact Finset.sum_congr rfl fun n hn => by simp [hn]
        rw [hfin_sum] at hsplit; linarith
      simp_rw [heq]
      have hcov : Tendsto (fun M => intBox3 M) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro F
        by_cases hF : F.Nonempty
        · let M0 : ℕ := F.sup intLinfNorm3
          refine ⟨M0, fun M hM n hn => mem_intBox3_iff.2 ((Finset.le_sup (f := intLinfNorm3) hn).trans hM)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF; exact ⟨0, fun _ _ => Finset.empty_subset _⟩
      have hlim' : Tendsto (fun M => ∑ n ∈ intBox3 M, ‖ghat n‖) atTop (𝓝 (∑' n, ‖ghat n‖)) :=
        hsumm_g.hasSum.comp hcov
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n, ‖ghat n‖)).sub hlim'
    have hgM_pt_bd : ∀ M x, ‖gM M x - g₀ x‖ ≤
        ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖ := fun M x => by
      have hdiff : g₀ x - gM M x = ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then 0 else reflMode s n x • ghat n := by
        have hsplit : g₀ x = (∑' n, if n ∈ intBox3 M then reflMode s n x • ghat n else 0) +
            (∑' n, if n ∈ intBox3 M then 0 else reflMode s n x • ghat n) := by
          unfold g₀ dualField reflFourierEval
          rw [← Summable.tsum_add
            (summable_of_ne_finset_zero (s := intBox3 M) fun n hn => by simp [hn])
            (Summable.of_norm (hsumm_g.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
              split_ifs <;> simp [norm_smul, norm_reflMode]))]
          exact tsum_congr fun n => by split_ifs <;> simp [ghat]
        have hfin_sum : (∑' n, if n ∈ intBox3 M then reflMode s n x • ghat n else 0) = gM M x := by
          rw [tsum_eq_sum (s := intBox3 M) fun n hn => by simp [hn]]
          exact Finset.sum_congr rfl fun n hn => by simp [hn]
        rw [hfin_sum] at hsplit
        exact (eq_sub_of_add_eq' hsplit.symm).symm
      rw [norm_sub_rev, hdiff]
      refine (norm_tsum_le_tsum_norm (hsumm_g.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [norm_smul, norm_reflMode])).trans (le_of_eq ?_)
      exact tsum_congr fun n => by split_ifs <;> simp [norm_smul, norm_reflMode]
    -- `L²` convergence `reflFourierSum s (intBox3 M) ahat → a'C` on `Q`!
    have hcurl_L2_lim : Tendsto (fun M => ∫ x in Q, ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ ^ 2)
        atTop (𝓝 0) := by
      have ha'C_memQ : MemLp a'C 2 (volume.restrict Q) :=
        MemLp.of_le_mul ha'_mem
          ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
          (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
      have hat_memT : MemLp (reflPolar s a'C) 2 (volume.restrict T) :=
        memLp_reflPolar hs ha'C_memQ
      have hT_lim : Tendsto (fun M => ∫ x in T, ‖reflFourierSum s (intBox3 M) ahat x - reflPolar s a'C x‖ ^ 2)
          atTop (𝓝 0) := by
        have hsum : Tendsto (fun M => ∑ c : Fin 3, ∫ x in T,
            ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - reflPolar s a'C x c‖ ^ 2) atTop (𝓝 0) := by
          have hc_lim : ∀ c : Fin 3, Tendsto (fun M => ∫ x in T,
              ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - reflPolar s a'C x c‖ ^ 2) atTop (𝓝 0) := fun c =>
            tendsto_reflFourierSum_scalar_L2 hs ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_memT)
          simpa using tendsto_finsetSum Finset.univ fun c _ => hc_lim c
        refine hsum.congr fun M => ?_
        have : IsFiniteMeasure (volume.restrict T) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
        have hint_c : ∀ c : Fin 3, IntegrableOn
            (fun x => ‖(∑ n ∈ intBox3 M, reflMode s n x * ahat n c) - reflPolar s a'C x c‖ ^ 2) T volume := fun c => by
          have h1 : MemLp (fun x => ∑ n ∈ intBox3 M, reflMode s n x * ahat n c) 2 (volume.restrict T) := by
            have hc : Continuous (fun x => ∑ n ∈ intBox3 M, reflMode s n x * ahat n c) :=
              continuous_finsetSum _ fun n _ => (continuous_reflMode s n).mul continuous_const
            have hclT : IsCompact (closure T) :=
              (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
                (closure_minimal (openBox_subset_closedBox _ _) (isClosed_closedBox _ _))
            obtain ⟨K, hK⟩ := hclT.exists_bound_of_continuousOn hc.continuousOn
            exact MemLp.of_bound hc.aestronglyMeasurable K
              (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (subset_closure hx))
          exact (h1.sub ((EuclideanSpace.proj (𝕜 := ℂ) c).comp_memLp' hat_memT)).norm.integrable_sq
        rw [← integral_finsetSum Finset.univ fun c _ => hint_c c]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [norm_sq_vecC]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [reflFourierSum, WithLp.ofLp_sum]
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun M => ?_) hT_lim
      have heqQ : ∫ x in Q, ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ ^ 2 =
          ∫ x in Q, ‖reflFourierSum s (intBox3 M) ahat x - reflPolar s a'C x‖ ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx => ?_
        have h1 := reflPolar_reflSignVec hs a'C (fun _ => true) hx
        have hid : reflSignVec (fun _ => true) x = x := by ext j; simp [reflSignVec]
        have hidC : reflSignVecC (fun _ => true) (a'C x) = a'C x := by ext j; simp [reflSignVecC]
        rw [hid, hidC] at h1; rw [h1]
      rw [heqQ]
      have : IsFiniteMeasure (volume.restrict T) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top 0 (2 * s)⟩
      have hS_mem : MemLp (reflFourierSum s (intBox3 M) ahat) 2 (volume.restrict T) := by
        have hc : Continuous (reflFourierSum s (intBox3 M) ahat) :=
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).smul continuous_const
        have hclT : IsCompact (closure T) :=
          (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
            (closure_minimal (openBox_subset_closedBox _ _) (isClosed_closedBox _ _))
        obtain ⟨K, hK⟩ := hclT.exists_bound_of_continuousOn hc.continuousOn
        exact MemLp.of_bound hc.aestronglyMeasurable K
          (ae_restrict_of_forall_mem (measurableSet_openCube 0 (2 * s)) fun x hx => hK x (subset_closure hx))
      exact setIntegral_mono_set (hS_mem.sub hat_memT).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hQ_sub)
    -- Pass `M → ∞` in `hgreen_M` using uniform bounds on `W, curlSmooth W, φ, gradCComplex φ` on `closure Q`!
    have hcurlW_cont : Continuous (curlSmooth W) := by
      have hWc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => W x i) := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hW
      have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => W y i) x (stdBasis k)) := fun i k =>
        ((hWc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact (hfd 2 1).sub (hfd 1 2)
      · exact (hfd 0 2).sub (hfd 2 0)
      · exact (hfd 1 0).sub (hfd 0 1)
    have hgradφ_cont : Continuous (gradCComplex φ) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun j => ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    obtain ⟨MW, hMW⟩ := hcl.exists_bound_of_continuousOn hW.continuous.continuousOn
    obtain ⟨MCW, hMCW⟩ := hcl.exists_bound_of_continuousOn hcurlW_cont.continuousOn
    obtain ⟨Mφ, hMφ⟩ := hcl.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨MGφ, hMGφ⟩ := hcl.exists_bound_of_continuousOn hgradφ_cont.continuousOn
    let K : ℝ := max (max MW MCW) (max (max Mφ MGφ) 1)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    have hMW_le : ∀ x ∈ Q, ‖W x‖ ≤ K := fun x hx =>
      (hMW x (subset_closure hx)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hMCW_le : ∀ x ∈ Q, ‖curlSmooth W x‖ ≤ K := fun x hx =>
      (hMCW x (subset_closure hx)).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hMφ_le : ∀ x ∈ Q, ‖φ x‖ ≤ K := fun x hx =>
      (hMφ x (subset_closure hx)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hMGφ_le : ∀ x ∈ Q, ‖gradCComplex φ x‖ ≤ K := fun x hx =>
      (hMGφ x (subset_closure hx)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have ha'C_memQ : MemLp a'C 2 (volume.restrict Q) :=
      MemLp.of_le_mul ha'_mem
        ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
    -- LHS converges as `M → ∞`
    have hLHS_lim : Tendsto (fun M => ∫ x in Q, dotVec3C (curlSmooth W x) (φ x • gM M x))
        atTop (𝓝 (∫ x in Q, dotVec3C (curlSmooth W x) (φ x • g₀ x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun M => (K ^ 2 * s ^ 3) *
          ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖) atTop (𝓝 0) := by
        simpa using hgM_unif.const_mul (K ^ 2 * s ^ 3)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hdom
      have h1_int : IntegrableOn (fun x => dotVec3C (curlSmooth W x) (φ x • gM M x)) Q volume :=
        (((continuous_finsetSum Finset.univ fun i : Fin 3 => fun _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcurlW_cont).mul
            (hφ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp (hgM_cd M).continuous))).congr
          fun x => by simp [dotVec3C, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]).continuousOn.integrableOn_compact hcl).mono_set
          subset_closure
      have h2_int : IntegrableOn (fun x => dotVec3C (curlSmooth W x) (φ x • g₀ x)) Q volume :=
        (((continuous_finsetSum Finset.univ fun i : Fin 3 => fun _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcurlW_cont).mul
            (hφ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_g₀))).congr
          fun x => by simp [dotVec3C, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]; rfl).continuousOn.integrableOn_compact hcl).mono_set
          subset_closure
      rw [← integral_sub h1_int h2_int]
      refine (norm_integral_le_integral_norm _).trans ?_
      set errM : ℝ := ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖
      have hmono : ∫ x in Q, ‖dotVec3C (curlSmooth W x) (φ x • gM M x) -
            dotVec3C (curlSmooth W x) (φ x • g₀ x)‖ ≤ ∫ _x in Q, K ^ 2 * errM := by
        refine setIntegral_mono_on (h1_int.sub h2_int).norm (integrable_const _)
          (measurableSet_openBox _ _) fun x hx => ?_
        have hsub : dotVec3C (curlSmooth W x) (φ x • gM M x) - dotVec3C (curlSmooth W x) (φ x • g₀ x) =
            dotVec3C (curlSmooth W x) (φ x • (gM M x - g₀ x)) := by
          unfold dotVec3C; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [hsub]
        calc ‖dotVec3C (curlSmooth W x) (φ x • (gM M x - g₀ x))‖
            ≤ ‖curlSmooth W x‖ * ‖φ x • (gM M x - g₀ x)‖ := norm_dotVec3C_le _ _
          _ = ‖curlSmooth W x‖ * (‖φ x‖ * ‖gM M x - g₀ x‖) := by rw [norm_smul]
          _ ≤ K * (K * errM) := mul_le_mul (hMCW_le x hx)
              (mul_le_mul (hMφ_le x hx) (hgM_pt_bd M x) (norm_nonneg _) hK_pos.le)
              (by positivity) hK_pos.le
          _ = K ^ 2 * errM := by ring
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_openOriginCube hs.le,
        ENNReal.toReal_ofReal (pow_nonneg hs.le 3)]
      ring
    -- RHS converges as `M → ∞`
    have hRHS_lim : Tendsto (fun M => ∫ x in Q, dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
            crossC (gradCComplex φ x) (gM M x)))
        atTop (𝓝 (∫ x in Q, dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun M =>
          K ^ 2 * Real.sqrt (s ^ 3) * Real.sqrt (∫ x in Q, ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ ^ 2) +
          ((3 / 2 : ℝ) * K ^ 2 * s ^ 3) *
            ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M => K ^ 2 * Real.sqrt (s ^ 3) *
            Real.sqrt (∫ x in Q, ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ ^ 2)) atTop (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hcurl_L2_lim).const_mul (K ^ 2 * Real.sqrt (s ^ 3))
        have h2 := hgM_unif.const_mul ((3 / 2 : ℝ) * K ^ 2 * s ^ 3)
        simpa using h1.add h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hdom
      have h1_int : IntegrableOn (fun x => dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
          crossC (gradCComplex φ x) (gM M x))) Q volume := by
        have hS_cont : Continuous (reflFourierSum s (intBox3 M) ahat) :=
          continuous_finsetSum _ fun n _ => (continuous_reflMode s n).smul continuous_const
        have hcr_cont : Continuous (fun x => crossC (gradCComplex φ x) (gM M x)) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
          have hg1 : ∀ k : Fin 3, Continuous (fun x => gradCComplex φ x k) := fun k =>
            (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hgradφ_cont
          have hg2 : ∀ k : Fin 3, Continuous (fun x => gM M x k) := fun k =>
            (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp (hgM_cd M).continuous
          fin_cases j
          · exact ((hg1 1).mul (hg2 2)).sub ((hg1 2).mul (hg2 1))
          · exact ((hg1 2).mul (hg2 0)).sub ((hg1 0).mul (hg2 2))
          · exact ((hg1 0).mul (hg2 1)).sub ((hg1 1).mul (hg2 0))
        have hdot_cont : Continuous (fun x => dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
            crossC (gradCComplex φ x) (gM M x))) :=
          (continuous_finsetSum Finset.univ fun i : Fin 3 => fun _ =>
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hW.continuous).mul
              ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
                ((hφ.continuous.smul hS_cont).add hcr_cont))).congr fun x => by
            simp [dotVec3C, Fin.sum_univ_three]
        exact (hdot_cont.continuousOn.integrableOn_compact hcl).mono_set subset_closure
      have h2_int : IntegrableOn (fun x => dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)))
          Q volume := by
        have hcr_cont : Continuous (fun x => crossC (gradCComplex φ x) (g₀ x)) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
          have hg1 : ∀ k : Fin 3, Continuous (fun x => gradCComplex φ x k) := fun k =>
            (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hgradφ_cont
          have hg2 : ∀ k : Fin 3, Continuous (fun x => g₀ x k) := fun k =>
            (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hcont_g₀
          fin_cases j
          · exact ((hg1 1).mul (hg2 2)).sub ((hg1 2).mul (hg2 1))
          · exact ((hg1 2).mul (hg2 0)).sub ((hg1 0).mul (hg2 2))
          · exact ((hg1 0).mul (hg2 1)).sub ((hg1 1).mul (hg2 0))
        have hvec_mem : MemLp (fun x => φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)) 2 (volume.restrict Q) := by
          have h1 : MemLp (fun x => φ x • a'C x) 2 (volume.restrict Q) :=
            (ha'C_memQ.norm.const_mul K).mono'
              (hφ.continuous.aestronglyMeasurable.smul ha'C_memQ.aestronglyMeasurable)
              (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => by
                rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMφ_le x hx) (norm_nonneg _))
          obtain ⟨Mc, hMc⟩ := hcl.exists_bound_of_continuousOn hcr_cont.continuousOn
          have h2 : MemLp (fun x => crossC (gradCComplex φ x) (g₀ x)) 2 (volume.restrict Q) :=
            MemLp.of_bound hcr_cont.aestronglyMeasurable Mc
              (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMc x (subset_closure hx))
          exact h1.add h2
        have hdot_meas : AEStronglyMeasurable
            (fun x => dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x))) (volume.restrict Q) := by
          refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hW.continuous).aestronglyMeasurable.mul
              ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
                hvec_mem.aestronglyMeasurable)).congr (Eventually.of_forall fun x => by
            simp [dotVec3C, Fin.sum_univ_three])
        exact ((memLp_one_iff_integrable.mp (hvec_mem.mono_exponent one_le_two)).norm.const_mul K).mono'
          hdot_meas (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx =>
            (norm_dotVec3C_le _ _).trans (mul_le_mul_of_nonneg_right (hMW_le x hx) (norm_nonneg _)))
      rw [← integral_sub h1_int h2_int]
      refine (norm_integral_le_integral_norm _).trans ?_
      set errM : ℝ := ∑' n : Fin 3 → ℤ, if n ∈ intBox3 M then (0 : ℝ) else ‖ghat n‖
      have hS_cont : Continuous (reflFourierSum s (intBox3 M) ahat) :=
        continuous_finsetSum _ fun n _ => (continuous_reflMode s n).smul continuous_const
      obtain ⟨MS, hMS⟩ := hcl.exists_bound_of_continuousOn hS_cont.continuousOn
      have hS_mem : MemLp (reflFourierSum s (intBox3 M) ahat) 2 (volume.restrict Q) :=
        MemLp.of_bound hS_cont.aestronglyMeasurable MS
          (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMS x (subset_closure hx))
      have hdiff_L1 : IntegrableOn (fun x => ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖) Q volume :=
        (memLp_one_iff_integrable.mp ((hS_mem.sub ha'C_memQ).mono_exponent one_le_two)).norm
      have hmono : ∫ x in Q, ‖dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
            crossC (gradCComplex φ x) (gM M x)) -
          dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x))‖ ≤
          ∫ x in Q, (K ^ 2 * ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ +
            (3 / 2 : ℝ) * K ^ 2 * errM) := by
        refine setIntegral_mono_on (h1_int.sub h2_int).norm
          ((hdiff_L1.const_mul (K ^ 2)).add (integrable_const _))
          (measurableSet_openBox _ _) fun x hx => ?_
        have hsub : dotVec3C (W x) (φ x • reflFourierSum s (intBox3 M) ahat x +
              crossC (gradCComplex φ x) (gM M x)) -
            dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)) =
            dotVec3C (W x) (φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x) +
              crossC (gradCComplex φ x) (gM M x - g₀ x)) := by
          simp only [dotVec3C, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul, crossC_apply_0, crossC_apply_1, crossC_apply_2]; ring
        rw [hsub]
        have htri : ‖dotVec3C (W x) (φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x) +
              crossC (gradCComplex φ x) (gM M x - g₀ x))‖ ≤
            ‖W x‖ * (‖φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x)‖ +
              ‖crossC (gradCComplex φ x) (gM M x - g₀ x)‖) :=
          (norm_dotVec3C_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
        have ht1 : ‖φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x)‖ ≤
            K * ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMφ_le x hx) (norm_nonneg _)
        have ht2 : ‖crossC (gradCComplex φ x) (gM M x - g₀ x)‖ ≤ (3 / 2 : ℝ) * K * errM := by
          refine (norm_crossC_le_three_halves _ _).trans ?_
          have h1 := mul_le_mul (hMGφ_le x hx) (hgM_pt_bd M x) (norm_nonneg _) hK_pos.le
          have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          linarith
        have hW_x := hMW_le x hx
        have hsum_nn : 0 ≤ ‖φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x)‖ +
            ‖crossC (gradCComplex φ x) (gM M x - g₀ x)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        calc ‖dotVec3C (W x) (φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x) +
                crossC (gradCComplex φ x) (gM M x - g₀ x))‖
            ≤ ‖W x‖ * (‖φ x • (reflFourierSum s (intBox3 M) ahat x - a'C x)‖ +
                ‖crossC (gradCComplex φ x) (gM M x - g₀ x)‖) := htri
          _ ≤ K * (K * ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ + (3 / 2 : ℝ) * K * errM) :=
              mul_le_mul hW_x (add_le_add ht1 ht2) hsum_nn hK_pos.le
          _ = K ^ 2 * ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖ + (3 / 2 : ℝ) * K ^ 2 * errM := by ring
      refine hmono.trans ?_
      rw [integral_add (hdiff_L1.const_mul (K ^ 2)) (integrable_const _), integral_const_mul,
        setIntegral_const, smul_eq_mul, Measure.real, volume_openOriginCube hs.le,
        ENNReal.toReal_ofReal (pow_nonneg hs.le 3)]
      have hcs1 := (integral_mul_le_sqrt_mul_sqrt (Q := Q) (f := fun _ => (1 : ℝ))
        (g := fun x => ‖reflFourierSum s (intBox3 M) ahat x - a'C x‖)
        (fun _ => zero_le_one) (fun _ => norm_nonneg _) aestronglyMeasurable_const
        (hS_mem.sub ha'C_memQ).aestronglyMeasurable.norm (integrable_const _)
        (hS_mem.sub ha'C_memQ).norm.integrable_sq).2
      simp only [Q, one_mul, one_pow, setIntegral_const, smul_eq_mul, Measure.real,
        volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3), mul_one] at hcs1
      have hmul := mul_le_mul_of_nonneg_left hcs1 (sq_nonneg K)
      linarith
    exact tendsto_nhds_unique (hLHS_lim.congr hgreen_M) hRHS_lim
  -- Step 2: Pass from smooth `φ_k ∈ C_c^∞(ℝ³; ℂ)` (via `exists_contDiff_approx_H1_openCubeD`) to `η ∈ H¹(Q)`!
  have hQ_eq : openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s = Q := by
    ext x; simp only [Q, openCubeD, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hη_cube : HasWeakGradOn (openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s) η gη := by
    rwa [hQ_eq]
  have hcurlW_cont : Continuous (curlSmooth W) := by
    have hWc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => W x i) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hW
    have hfd : ∀ i k : Fin 3, Continuous (fun x => fderiv ℝ (fun y => W y i) x (stdBasis k)) := fun i k =>
      ((hWc i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (hfd 2 1).sub (hfd 1 2)
    · exact (hfd 0 2).sub (hfd 2 0)
    · exact (hfd 1 0).sub (hfd 0 1)
  obtain ⟨MW, hMW⟩ := hcl.exists_bound_of_continuousOn hW.continuous.continuousOn
  obtain ⟨MCW, hMCW⟩ := hcl.exists_bound_of_continuousOn hcurlW_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := hcl.exists_bound_of_continuousOn hcont_g₀.continuousOn
  let B : ℝ := max (max MW MCW) (max Mg 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hMW_le : ∀ x ∈ Q, ‖W x‖ ≤ B := fun x hx =>
    (hMW x (subset_closure hx)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMCW_le : ∀ x ∈ Q, ‖curlSmooth W x‖ ≤ B := fun x hx =>
    (hMCW x (subset_closure hx)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hMg_le : ∀ x ∈ Q, ‖g₀ x‖ ≤ B := fun x hx =>
    (hMg x (subset_closure hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have ha'C_memQ : MemLp a'C 2 (volume.restrict Q) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  -- Show `‖LHS - RHS‖ < ε` for every `ε > 0` by picking `φ` with `‖φ - η‖_{H¹}² < δ`!
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  let Na : ℝ := Real.sqrt (∫ x in Q, ‖a'C x‖ ^ 2)
  let V : ℝ := Real.sqrt (s ^ 3)
  let Ctot : ℝ := B ^ 2 * V + B * Na + (3 / 2 : ℝ) * B ^ 2 * V
  have hCtot_pos : 0 < Ctot := by
    have hV : 0 < V := Real.sqrt_pos.mpr (pow_pos hs 3)
    have hNa : 0 ≤ Na := Real.sqrt_nonneg _
    dsimp only [Ctot]; positivity
  let δ : ℝ := (ε / (2 * Ctot)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  obtain ⟨φ, hφ_cd, _, hφ_L2, hφ_G2⟩ := exists_contDiff_approx_H1_openCubeD hs hη_cube hδ
  rw [hQ_eq] at hφ_L2 hφ_G2
  have hφ_eq := hsmooth_eta φ (hφ_cd.of_le (by simp))
  have hφ_mem : MemLp φ 2 (volume.restrict Q) := by
    obtain ⟨Mφ, hMφ⟩ := hcl.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    exact MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable Mφ
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMφ x (subset_closure hx))
  have hgφ_cont : Continuous (gradCComplex φ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi fun j => ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hgφ_mem : MemLp (gradCComplex φ) 2 (volume.restrict Q) := by
    obtain ⟨MGφ, hMGφ⟩ := hcl.exists_bound_of_continuousOn hgφ_cont.continuousOn
    exact MemLp.of_bound hgφ_cont.aestronglyMeasurable MGφ
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMGφ x (subset_closure hx))
  -- Integrability of all 4 integrands on `Q`
  have hint_L : ∀ {u : Vec3 → ℂ}, MemLp u 2 (volume.restrict Q) →
      IntegrableOn (fun x => dotVec3C (curlSmooth W x) (u x • g₀ x)) Q volume := fun {u} hu => by
    have hmeas : AEStronglyMeasurable (fun x => dotVec3C (curlSmooth W x) (u x • g₀ x)) (volume.restrict Q) := by
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcurlW_cont).aestronglyMeasurable.mul
          (hu.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_g₀).aestronglyMeasurable)).congr
        (Eventually.of_forall fun x => by
          simp [dotVec3C, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]; rfl)
    exact ((memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two)).norm.const_mul (B ^ 2)).mono' hmeas
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => by
        refine (norm_dotVec3C_le _ _).trans ?_
        rw [norm_smul]
        calc ‖curlSmooth W x‖ * (‖u x‖ * ‖g₀ x‖) ≤ B * (‖u x‖ * B) :=
              mul_le_mul (hMCW_le x hx) (mul_le_mul_of_nonneg_left (hMg_le x hx) (norm_nonneg _))
                (by positivity) hB_pos.le
          _ = B ^ 2 * ‖u x‖ := by ring)
  have hint_R : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      MemLp u 2 (volume.restrict Q) → MemLp gu 2 (volume.restrict Q) →
      IntegrableOn (fun x => dotVec3C (W x) (u x • a'C x + crossC (gu x) (g₀ x))) Q volume := fun {u gu} hu hgu => by
    have hcr_meas : AEStronglyMeasurable (fun x => crossC (gu x) (g₀ x)) (volume.restrict Q) := by
      have hg1 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => gu x k) (volume.restrict Q) := fun k =>
        (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
      have hg2 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => g₀ x k) (volume.restrict Q) := fun k =>
        ((EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hcont_g₀).aestronglyMeasurable
      have heq : (fun x => crossC (gu x) (g₀ x)) = fun x =>
          ((gu x 1 * g₀ x 2 - gu x 2 * g₀ x 1) • stdBasisC 0 +
           (gu x 2 * g₀ x 0 - gu x 0 * g₀ x 2) • stdBasisC 1 +
           (gu x 0 * g₀ x 1 - gu x 1 * g₀ x 0) • stdBasisC 2) := by
        ext x i
        rcases fin3_cases' i with rfl | rfl | rfl <;>
          simp [crossC_apply_0, crossC_apply_1, crossC_apply_2, stdBasisC]
      rw [heq]
      exact ((((hg1 1).mul (hg2 2)).sub ((hg1 2).mul (hg2 1))).smul aestronglyMeasurable_const).add
        ((((hg1 2).mul (hg2 0)).sub ((hg1 0).mul (hg2 2))).smul aestronglyMeasurable_const) |>.add
        ((((hg1 0).mul (hg2 1)).sub ((hg1 1).mul (hg2 0))).smul aestronglyMeasurable_const)
    have hdot_meas : AEStronglyMeasurable
        (fun x => dotVec3C (W x) (u x • a'C x + crossC (gu x) (g₀ x))) (volume.restrict Q) := by
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hW.continuous).aestronglyMeasurable.mul
          ((hu.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable ha'C_memQ.aestronglyMeasurable)).add
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcr_meas))).congr
        (Eventually.of_forall fun x => by
          simp [dotVec3C, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])
    have hdom1 : IntegrableOn (fun x => B * (‖u x‖ * ‖a'C x‖)) Q volume :=
      (hu.norm.integrable_mul ha'C_memQ.norm).const_mul B
    have hdom2 : IntegrableOn (fun x => ((3 / 2 : ℝ) * B ^ 2) * ‖gu x‖) Q volume :=
      (memLp_one_iff_integrable.mp (hgu.mono_exponent one_le_two)).norm.const_mul _
    refine (hdom1.add hdom2).mono' hdot_meas (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => ?_)
    have htri : ‖dotVec3C (W x) (u x • a'C x + crossC (gu x) (g₀ x))‖ ≤
        ‖W x‖ * (‖u x • a'C x‖ + ‖crossC (gu x) (g₀ x)‖) :=
      (norm_dotVec3C_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    have hcr_bd : ‖crossC (gu x) (g₀ x)‖ ≤ (3 / 2 : ℝ) * B * ‖gu x‖ := by
      refine (norm_crossC_le_three_halves _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hMg_le x hx) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (norm_nonneg (gu x)))
      linarith
    have hW_x := hMW_le x hx
    rw [norm_smul] at htri
    change ‖dotVec3C (W x) (u x • a'C x + crossC (gu x) (g₀ x))‖ ≤
      B * (‖u x‖ * ‖a'C x‖) + ((3 / 2 : ℝ) * B ^ 2) * ‖gu x‖
    calc ‖dotVec3C (W x) (u x • a'C x + crossC (gu x) (g₀ x))‖
        ≤ ‖W x‖ * (‖u x‖ * ‖a'C x‖ + ‖crossC (gu x) (g₀ x)‖) := htri
      _ ≤ B * (‖u x‖ * ‖a'C x‖ + (3 / 2 : ℝ) * B * ‖gu x‖) :=
          mul_le_mul hW_x (add_le_add le_rfl hcr_bd) (by positivity) hB_pos.le
      _ = B * (‖u x‖ * ‖a'C x‖) + ((3 / 2 : ℝ) * B ^ 2) * ‖gu x‖ := by ring
  -- Split `LHS(η) - RHS(η) = (LHS(η) - LHS(φ)) + (RHS(φ) - RHS(η))`!
  have hsplit :
      (∫ x in Q, dotVec3C (curlSmooth W x) (η x • g₀ x)) -
      (∫ x in Q, dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x))) =
      ((∫ x in Q, dotVec3C (curlSmooth W x) (η x • g₀ x)) -
       (∫ x in Q, dotVec3C (curlSmooth W x) (φ x • g₀ x))) +
      ((∫ x in Q, dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x))) -
       (∫ x in Q, dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x)))) := by
    rw [hφ_eq]; ring
  rw [hsplit]
  have herr1 : ‖(∫ x in Q, dotVec3C (curlSmooth W x) (η x • g₀ x)) -
      (∫ x in Q, dotVec3C (curlSmooth W x) (φ x • g₀ x))‖ ≤ B ^ 2 * V * Real.sqrt δ := by
    rw [← integral_sub (hint_L hη.1) (hint_L hφ_mem)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Q, ‖dotVec3C (curlSmooth W x) (η x • g₀ x) -
          dotVec3C (curlSmooth W x) (φ x • g₀ x)‖ ≤
        B ^ 2 * ∫ x in Q, ‖φ x - η x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_L hη.1).sub (hint_L hφ_mem)).norm
        ((memLp_one_iff_integrable.mp ((hφ_mem.sub hη.1).mono_exponent one_le_two)).norm.const_mul _)
        (measurableSet_openBox _ _) fun x hx => ?_
      have hsub : dotVec3C (curlSmooth W x) (η x • g₀ x) - dotVec3C (curlSmooth W x) (φ x • g₀ x) =
          dotVec3C (curlSmooth W x) ((η x - φ x) • g₀ x) := by
        unfold dotVec3C; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsub]
      calc ‖dotVec3C (curlSmooth W x) ((η x - φ x) • g₀ x)‖
          ≤ ‖curlSmooth W x‖ * (‖η x - φ x‖ * ‖g₀ x‖) := by
            rw [← norm_smul]; exact norm_dotVec3C_le _ _
        _ ≤ B * (‖φ x - η x‖ * B) := by
            rw [norm_sub_rev]
            exact mul_le_mul (hMCW_le x hx) (mul_le_mul_of_nonneg_left (hMg_le x hx) (norm_nonneg _))
              (by positivity) hB_pos.le
        _ = B ^ 2 * ‖φ x - η x‖ := by ring
    have hcs1 := (integral_mul_le_sqrt_mul_sqrt (Q := Q) (f := fun _ => (1 : ℝ))
      (g := fun x => ‖φ x - η x‖) (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      aestronglyMeasurable_const (hφ_mem.sub hη.1).aestronglyMeasurable.norm
      (integrable_const _) (hφ_mem.sub hη.1).norm.integrable_sq).2
    simp only [Q, one_mul, one_pow, setIntegral_const, smul_eq_mul, Measure.real,
      volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3), mul_one] at hcs1
    calc ∫ x in Q, ‖dotVec3C (curlSmooth W x) (η x • g₀ x) - dotVec3C (curlSmooth W x) (φ x • g₀ x)‖
        ≤ B ^ 2 * (V * Real.sqrt (∫ x in Q, ‖φ x - η x‖ ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hcs1 (sq_nonneg B))
      _ ≤ B ^ 2 * (V * Real.sqrt δ) := by gcongr
      _ = B ^ 2 * V * Real.sqrt δ := by ring
  have herr2 : ‖(∫ x in Q, dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x))) -
      (∫ x in Q, dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x)))‖ ≤
      (B * Na + (3 / 2 : ℝ) * B ^ 2 * V) * Real.sqrt δ := by
    rw [← integral_sub (hint_R hφ_mem hgφ_mem) (hint_R hη.1 hη.2.1)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi1 : IntegrableOn (fun x => B * (‖φ x - η x‖ * ‖a'C x‖)) Q volume :=
      ((hφ_mem.sub hη.1).norm.integrable_mul ha'C_memQ.norm).const_mul B
    have hi2 : IntegrableOn (fun x => ((3 / 2 : ℝ) * B ^ 2) * ‖gradCComplex φ x - gη x‖) Q volume :=
      (memLp_one_iff_integrable.mp ((hgφ_mem.sub hη.2.1).mono_exponent one_le_two)).norm.const_mul _
    have hmono : ∫ x in Q, ‖dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)) -
          dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x))‖ ≤
        ∫ x in Q, (B * (‖φ x - η x‖ * ‖a'C x‖) + ((3 / 2 : ℝ) * B ^ 2) * ‖gradCComplex φ x - gη x‖) := by
      refine setIntegral_mono_on ((hint_R hφ_mem hgφ_mem).sub (hint_R hη.1 hη.2.1)).norm (hi1.add hi2)
        (measurableSet_openBox _ _) fun x hx => ?_
      have hsub : dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x)) -
            dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x)) =
          dotVec3C (W x) ((φ x - η x) • a'C x + crossC (gradCComplex φ x - gη x) (g₀ x)) := by
        simp only [dotVec3C, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, crossC_apply_0, crossC_apply_1, crossC_apply_2]; ring
      rw [hsub]
      have htri : ‖dotVec3C (W x) ((φ x - η x) • a'C x + crossC (gradCComplex φ x - gη x) (g₀ x))‖ ≤
          ‖W x‖ * (‖(φ x - η x) • a'C x‖ + ‖crossC (gradCComplex φ x - gη x) (g₀ x)‖) :=
        (norm_dotVec3C_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      rw [norm_smul] at htri
      have hcr_bd : ‖crossC (gradCComplex φ x - gη x) (g₀ x)‖ ≤
          (3 / 2 : ℝ) * B * ‖gradCComplex φ x - gη x‖ := by
        refine (norm_crossC_le_three_halves _ _).trans ?_
        have := mul_le_mul_of_nonneg_left (hMg_le x hx)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (norm_nonneg (gradCComplex φ x - gη x)))
        linarith
      calc ‖dotVec3C (W x) ((φ x - η x) • a'C x + crossC (gradCComplex φ x - gη x) (g₀ x))‖
          ≤ ‖W x‖ * (‖φ x - η x‖ * ‖a'C x‖ + ‖crossC (gradCComplex φ x - gη x) (g₀ x)‖) := htri
        _ ≤ B * (‖φ x - η x‖ * ‖a'C x‖ + (3 / 2 : ℝ) * B * ‖gradCComplex φ x - gη x‖) :=
            mul_le_mul (hMW_le x hx) (add_le_add le_rfl hcr_bd) (by positivity) hB_pos.le
        _ = B * (‖φ x - η x‖ * ‖a'C x‖) + ((3 / 2 : ℝ) * B ^ 2) * ‖gradCComplex φ x - gη x‖ := by ring
    refine hmono.trans ?_
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hcsA := (integral_mul_le_sqrt_mul_sqrt (Q := Q) (f := fun x => ‖φ x - η x‖)
      (g := fun x => ‖a'C x‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (hφ_mem.sub hη.1).aestronglyMeasurable.norm ha'C_memQ.aestronglyMeasurable.norm
      (hφ_mem.sub hη.1).norm.integrable_sq ha'C_memQ.norm.integrable_sq).2
    have hcsB := (integral_mul_le_sqrt_mul_sqrt (Q := Q) (f := fun _ => (1 : ℝ))
      (g := fun x => ‖gradCComplex φ x - gη x‖) (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      aestronglyMeasurable_const (hgφ_mem.sub hη.2.1).aestronglyMeasurable.norm
      (integrable_const _) (hgφ_mem.sub hη.2.1).norm.integrable_sq).2
    simp only [Q, one_mul, one_pow, setIntegral_const, smul_eq_mul, Measure.real,
      volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3), mul_one] at hcsB
    have h1 : B * ∫ x in Q, ‖φ x - η x‖ * ‖a'C x‖ ≤ B * Na * Real.sqrt δ := by
      calc B * ∫ x in Q, ‖φ x - η x‖ * ‖a'C x‖
          ≤ B * (Real.sqrt (∫ x in Q, ‖φ x - η x‖ ^ 2) * Na) :=
            mul_le_mul_of_nonneg_left hcsA hB_pos.le
        _ ≤ B * (Real.sqrt δ * Na) := by gcongr
        _ = B * Na * Real.sqrt δ := by ring
    have h2 : (3 / 2 : ℝ) * B ^ 2 * ∫ x in Q, ‖gradCComplex φ x - gη x‖ ≤
        (3 / 2 : ℝ) * B ^ 2 * V * Real.sqrt δ := by
      calc (3 / 2 : ℝ) * B ^ 2 * ∫ x in Q, ‖gradCComplex φ x - gη x‖
          ≤ (3 / 2 : ℝ) * B ^ 2 * (V * Real.sqrt (∫ x in Q, ‖gradCComplex φ x - gη x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcsB (by positivity)
        _ ≤ (3 / 2 : ℝ) * B ^ 2 * (V * Real.sqrt δ) := by gcongr
        _ = (3 / 2 : ℝ) * B ^ 2 * V * Real.sqrt δ := by ring
    linarith
  have hrt_δ : Real.sqrt δ = ε / (2 * Ctot) := Real.sqrt_sq (by positivity)
  calc ‖((∫ x in Q, dotVec3C (curlSmooth W x) (η x • g₀ x)) -
          (∫ x in Q, dotVec3C (curlSmooth W x) (φ x • g₀ x))) +
        ((∫ x in Q, dotVec3C (W x) (φ x • a'C x + crossC (gradCComplex φ x) (g₀ x))) -
         (∫ x in Q, dotVec3C (W x) (η x • a'C x + crossC (gη x) (g₀ x))))‖
      ≤ B ^ 2 * V * Real.sqrt δ + (B * Na + (3 / 2 : ℝ) * B ^ 2 * V) * Real.sqrt δ :=
        (norm_add_le _ _).trans (add_le_add herr1 herr2)
    _ = Ctot * Real.sqrt δ := by dsimp only [Ctot]; ring
    _ = ε / 2 := by rw [hrt_δ]; field_simp [hCtot_pos.ne']
    _ ≤ ε := by linarith

/-- **Paper I, Lemma 7.8 (`lem:current`, Regularized Current-Dual Identity on `Q_s`)**:
For any `ψ ∈ H¹(Q_s)`, `c > 0`, real `η ∈ H¹(Q_s)` with `0 ≤ η ≤ 1` vanishing a.e. on
`{x ∈ Q_s | ‖ψ x‖ < c}`, and `C¹` field `a` with Helmholtz decomposition `a = a' + ∇χ` on `Q_s`
and dual test field `g₀ = dualField s ahat`, the regularized current `W := currentVec c ψ gψ` satisfies
`∫_{Q_s} dotVec3C (W x) ((η x : ℂ) • a'C x + crossC (gη x) (g₀ x)) = 0`. -/
theorem paperI_lemma_7_8_current_dual {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    {ψ : Vec3 → ℂ} {gψ : Vec3 → Vec3C} (hψ : HasWeakGradOn (openOriginCube s) ψ gψ)
    {η : Vec3 → ℝ} {gη : Vec3 → Vec3C}
    (hη_wg : HasWeakGradOn (openOriginCube s) (fun x => (η x : ℂ)) gη)
    (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_supp : ∀ᵐ x ∂(volume.restrict (openOriginCube s)), ‖ψ x‖ < c → η x = 0)
    {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0) :
    let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
    let ahat := reflFourierCoeffVec s (reflPolar s a'C)
    let g₀ := dualField s ahat
    ∫ x in openOriginCube s,
      dotVec3C (currentVec c ψ gψ x) ((η x : ℂ) • a'C x + crossC (gη x) (g₀ x)) = 0 := by
  intro a'C ahat g₀
  let Q := openOriginCube s
  have hQ_eq : openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s = Q := by
    ext x; simp only [Q, openCubeD, openOriginCube, openOriginCubeD, openBox, mem_ofPred_eq, mem_Ioo]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hcl : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  obtain ⟨hcont_g₀, _, _, _, _, _, _, _⟩ :=
    paperI_dualField_bridge_origin hs ha_cd ha'_mem hχ_wg ha_split hortho
  obtain ⟨Mg, hMg⟩ := hcl.exists_bound_of_continuousOn hcont_g₀.continuousOn
  let M : ℝ := max Mg 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg_le : ∀ x ∈ Q, ‖g₀ x‖ ≤ M := fun x hx => (hMg x (subset_closure hx)).trans (le_max_left _ _)
  -- Step 1: Choose smooth sequence `φ_n ∈ C_c^∞(ℝ³; ℂ)` approximating `(ψ, gψ)` in `H¹(Q)`.
  have hψ_cube : HasWeakGradOn (openCubeD (WithLp.toLp 2 fun _ : Fin 3 => s / 2) s) ψ gψ := by
    rwa [hQ_eq]
  have hex : ∀ n : ℕ, ∃ φ : Vec3 → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x in Q, ‖φ x - ψ x‖ ^ 2 < 1 / ((n : ℝ) + 1) ∧
      ∫ x in Q, ‖gradCComplex φ x - gψ x‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_contDiff_approx_H1_openCubeD hs hψ_cube
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    rw [hQ_eq] at h3 h4
    exact ⟨φ, h1, h2, h3, h4⟩
  choose φn hφn_cd _ hφn_L2 hφn_G2 using hex
  have hφn_mem : ∀ n, MemLp (φn n) 2 (volume.restrict Q) := fun n => by
    obtain ⟨Mn, hMn⟩ := hcl.exists_bound_of_continuousOn (hφn_cd n).continuous.continuousOn
    exact MemLp.of_bound (hφn_cd n).continuous.aestronglyMeasurable Mn
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMn x (subset_closure hx))
  have hgφn_cont : ∀ n, Continuous (gradCComplex (φn n)) := fun n =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi fun j => (((hφn_cd n).continuous_fderiv (by simp)).clm_apply continuous_const))
  have hgφn_mem : ∀ n, MemLp (gradCComplex (φn n)) 2 (volume.restrict Q) := fun n => by
    obtain ⟨Mn, hMn⟩ := hcl.exists_bound_of_continuousOn (hgφn_cont n).continuousOn
    exact MemLp.of_bound (hgφn_cont n).aestronglyMeasurable Mn
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMn x (subset_closure hx))
  -- Step 2: Extract a subsequence `ns` with `φn (ns k) → ψ` a.e. on `Q`!
  have hφn_eLp : Tendsto (fun n => eLpNorm (φn n - ψ) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.sqrt_zero] at h
        exact h
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom (fun _ => bot_le) (fun n => ?_)
    have hsq : eLpNorm (φn n - ψ) 2 (volume.restrict Q) =
        ENNReal.ofReal (Real.sqrt (∫ x in Q, ‖φn n x - ψ x‖ ^ 2)) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) ((hφn_mem n).sub hψ.1).aestronglyMeasurable,
        eLpNorm'_eq_lintegral_enorm]
      simp only [ENNReal.toReal_ofNat]
      have hlin : ∫⁻ x in Q, ‖(φn n - ψ) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in Q, ‖φn n x - ψ x‖ ^ 2) := by
        change ∫⁻ x in Q, ‖(φn n - ψ) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in Q, ‖(φn n - ψ) x‖ ^ 2)
        rw [ofReal_integral_eq_lintegral_ofReal ((hφn_mem n).sub hψ.1).norm.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        simp only [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
        Real.sqrt_eq_rpow]
    rw [hsq]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hφn_L2 n).le)
  have htm : TendstoInMeasure (volume.restrict Q) φn atTop ψ :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num) hφn_eLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  -- Define `ψk k := φn (ns k)`, `gk k := gradCComplex (ψk k)`, `Wk k := currentVec c (ψk k) (gk k)`.
  let ψk : ℕ → Vec3 → ℂ := fun k => φn (ns k)
  let gk : ℕ → Vec3 → Vec3C := fun k => gradCComplex (ψk k)
  let Wk : ℕ → Vec3 → Vec3C := fun k => currentVec c (ψk k) (gk k)
  let W : Vec3 → Vec3C := currentVec c ψ gψ
  have hgk_lim : Tendsto (fun k => ∫ x in Q, ‖gk k x - gψ x‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun k => (hφn_G2 (ns k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop)
  -- Step 3: For every `k`, `green_curl_smooth_dual_mul_H1` + `contDiff_and_curlSmooth_currentVec` gives:
  -- `∫_Q (2 ϕ'(‖ψk k‖²) • reImCross (gk k)) · (η g₀) = ∫_Q (Wk k) · (η a' + gη × g₀)`.
  let F : Vec3 → Vec3C := fun x => (η x : ℂ) • a'C x + crossC (gη x) (g₀ x)
  have hgreen_k : ∀ k : ℕ,
      ∫ x in Q, dotVec3C (((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ) • reImCross (gk k x))
          ((η x : ℂ) • g₀ x) =
        ∫ x in Q, dotVec3C (Wk k x) (F x) := fun k => by
    obtain ⟨hWk_cd, hcurl_Wk⟩ := contDiff_and_curlSmooth_currentVec hc (hφn_cd (ns k))
    have h1 := green_curl_smooth_dual_mul_H1 hs ha_cd ha'_mem hχ_wg ha_split hortho hη_wg
      (hWk_cd.of_le (by simp))
    refine (setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_).trans h1
    rw [hcurl_Wk x]
  -- Step 4: Show `LHS(k) → 0` as `k → ∞`!
  have hLHS_lim : Tendsto (fun k =>
      ∫ x in Q, dotVec3C (((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ) • reImCross (gk k x))
        ((η x : ℂ) • g₀ x)) atTop (𝓝 0) := by
    -- Split `2 ϕ'(‖ψk‖²) reImCross(gk) = 2 ϕ'(‖ψk‖²) (reImCross(gk) - reImCross(gψ)) + 2 ϕ'(‖ψk‖²) reImCross(gψ)`.
    -- Term 1 → 0 by Cauchy–Schwarz; Term 2 → ∫ 2 ϕ'(‖ψ‖²) reImCross(gψ) · (η g₀) = 0 by DCT + `hη_supp`!
    let T1 : ℕ → Vec3 → ℂ := fun k x =>
      dotVec3C (((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ) •
        (reImCross (gk k x) - reImCross (gψ x))) ((η x : ℂ) • g₀ x)
    let T2 : ℕ → Vec3 → ℂ := fun k x =>
      dotVec3C (((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ) • reImCross (gψ x))
        ((η x : ℂ) • g₀ x)
    have hCφ : ∀ t : ℝ, |2 * deriv (currentPhi c) t| ≤ 256 / (3 * c ^ 2) := fun t => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |deriv (currentPhi c) t| ≤ 2 * (128 / (3 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left (abs_deriv_currentPhi_le hc t) (by norm_num)
        _ = 256 / (3 * c ^ 2) := by ring
    have hderiv_cont : Continuous (fun t : ℝ => deriv (currentPhi c) t) :=
      ((contDiff_currentPhi c).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv (by norm_num)
    have hreIm_meas : ∀ {u : Vec3 → Vec3C}, AEStronglyMeasurable u (volume.restrict Q) →
        AEStronglyMeasurable (fun x => reImCross (u x)) (volume.restrict Q) := fun {u} hu => by
      have hre : ∀ i : Fin 3, AEStronglyMeasurable (fun x => (u x i).re) (volume.restrict Q) := fun i =>
        (Complex.reCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous).comp_aestronglyMeasurable hu
      have him : ∀ i : Fin 3, AEStronglyMeasurable (fun x => (u x i).im) (volume.restrict Q) := fun i =>
        (Complex.imCLM.continuous.comp (EuclideanSpace.proj (𝕜 := ℂ) i).continuous).comp_aestronglyMeasurable hu
      have heq : (fun x => reImCross (u x)) = fun x =>
          ((((u x 1).re * (u x 2).im - (u x 2).re * (u x 1).im : ℝ) : ℂ) • stdBasisC 0 +
           (((u x 2).re * (u x 0).im - (u x 0).re * (u x 2).im : ℝ) : ℂ) • stdBasisC 1 +
           (((u x 0).re * (u x 1).im - (u x 1).re * (u x 0).im : ℝ) : ℂ) • stdBasisC 2) := by
        ext x i; rcases fin3_cases' i with rfl | rfl | rfl <;> simp [reImCross, stdBasisC]
      rw [heq]
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable (((hre 1).mul (him 2)).sub ((hre 2).mul (him 1)))).smul
          aestronglyMeasurable_const).add
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (((hre 2).mul (him 0)).sub ((hre 0).mul (him 2)))).smul
          aestronglyMeasurable_const) |>.add
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (((hre 0).mul (him 1)).sub ((hre 1).mul (him 0)))).smul
          aestronglyMeasurable_const)
    have hη_meas : AEStronglyMeasurable (fun x => (η x : ℂ)) (volume.restrict Q) := hη_wg.1.aestronglyMeasurable
    have hT2_int : ∀ k, IntegrableOn (T2 k) Q volume := fun k => by
      have hmeas : AEStronglyMeasurable (T2 k) (volume.restrict Q) := by
        have hsc : Continuous (fun x => ((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul (hderiv_cont.comp ((hφn_cd (ns k)).continuous.norm.pow 2)))
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (hsc.aestronglyMeasurable.smul (hreIm_meas hψ.2.1.aestronglyMeasurable))).mul
            (hη_meas.mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_g₀).aestronglyMeasurable)).congr
          (Eventually.of_forall fun x => by
            simp [T2, dotVec3C, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]; rfl)
      refine (hψ.2.1.norm.integrable_sq.const_mul ((256 / (3 * c ^ 2)) * M)).mono' hmeas
        (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => ?_)
      dsimp only [T2]
      refine (norm_dotVec3C_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (hη_01 x).1]
      have h1 : |2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gψ x)‖ ≤
          (256 / (3 * c ^ 2)) * ‖gψ x‖ ^ 2 :=
        mul_le_mul (hCφ _) (norm_reImCross_le _) (norm_nonneg _) (by positivity)
      have h2 : η x * ‖g₀ x‖ ≤ M := by
        calc η x * ‖g₀ x‖ ≤ 1 * M := mul_le_mul (hη_01 x).2 (hMg_le x hx) (norm_nonneg _) zero_le_one
          _ = M := one_mul _
      calc (|2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gψ x)‖) * (η x * ‖g₀ x‖)
          ≤ ((256 / (3 * c ^ 2)) * ‖gψ x‖ ^ 2) * M :=
            mul_le_mul h1 h2 (mul_nonneg (hη_01 x).1 (norm_nonneg _)) (by positivity)
        _ = (256 / (3 * c ^ 2)) * M * ‖gψ x‖ ^ 2 := by ring
    have hT1_int : ∀ k, IntegrableOn (T1 k) Q volume := fun k => by
      have hmeas : AEStronglyMeasurable (T1 k) (volume.restrict Q) := by
        have hsc : Continuous (fun x => ((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul (hderiv_cont.comp ((hφn_cd (ns k)).continuous.norm.pow 2)))
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (hsc.aestronglyMeasurable.smul
              ((hreIm_meas (hgφn_mem (ns k)).aestronglyMeasurable).sub
                (hreIm_meas hψ.2.1.aestronglyMeasurable)))).mul
            (hη_meas.mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hcont_g₀).aestronglyMeasurable)).congr
          (Eventually.of_forall fun x => by
            simp [T1, dotVec3C, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]; rfl)
      have hdom : IntegrableOn (fun x => ((512 / (3 * c ^ 2)) * M) *
          ((‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖)) Q volume :=
        (((hgφn_mem (ns k)).norm.add hψ.2.1.norm).integrable_mul ((hgφn_mem (ns k)).sub hψ.2.1).norm).const_mul _
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => ?_)
      dsimp only [T1]
      refine (norm_dotVec3C_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (hη_01 x).1]
      have h1 : |2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gk k x) - reImCross (gψ x)‖ ≤
          (256 / (3 * c ^ 2)) * (2 * (‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖) :=
        mul_le_mul (hCφ _) (norm_reImCross_sub_le _ _) (norm_nonneg _) (by positivity)
      have h2 : η x * ‖g₀ x‖ ≤ M := by
        calc η x * ‖g₀ x‖ ≤ 1 * M := mul_le_mul (hη_01 x).2 (hMg_le x hx) (norm_nonneg _) zero_le_one
          _ = M := one_mul _
      calc (|2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gk k x) - reImCross (gψ x)‖) * (η x * ‖g₀ x‖)
          ≤ ((256 / (3 * c ^ 2)) * (2 * (‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖)) * M :=
            mul_le_mul h1 h2 (mul_nonneg (hη_01 x).1 (norm_nonneg _)) (by positivity)
        _ = (512 / (3 * c ^ 2)) * M * ((‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖) := by ring
    have hT1_lim : Tendsto (fun k => ∫ x in Q, T1 k x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let Ng : ℝ := Real.sqrt (∫ x in Q, ‖gψ x‖ ^ 2)
      have hdom_lim : Tendsto (fun k => ((512 / (3 * c ^ 2)) * M) *
          (Real.sqrt (2 * (2 + 2 * Ng ^ 2) + 2 * Ng ^ 2) * Real.sqrt (∫ x in Q, ‖gk k x - gψ x‖ ^ 2)))
          atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0 |>.comp hgk_lim).const_mul _).const_mul _
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hdom_lim
      refine (norm_integral_le_integral_norm _).trans ?_
      have hsum_sq_int : IntegrableOn (fun x => (‖gk k x‖ + ‖gψ x‖) ^ 2) Q volume := by
        have h := ((hgφn_mem (ns k)).norm.add hψ.2.1.norm).norm.integrable_sq
        exact h.congr (Eventually.of_forall fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
      obtain ⟨hprod_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
        (f := fun x => ‖gk k x‖ + ‖gψ x‖) (g := fun x => ‖gk k x - gψ x‖)
        (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ => norm_nonneg _)
        ((hgφn_mem (ns k)).aestronglyMeasurable.norm.add hψ.2.1.aestronglyMeasurable.norm)
        ((hgφn_mem (ns k)).sub hψ.2.1).aestronglyMeasurable.norm
        hsum_sq_int ((hgφn_mem (ns k)).sub hψ.2.1).norm.integrable_sq
      have hmono : ∫ x in Q, ‖T1 k x‖ ≤ ((512 / (3 * c ^ 2)) * M) *
          ∫ x in Q, (‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hT1_int k).norm (hprod_int.const_mul _)
          (measurableSet_openBox _ _) fun x hx => ?_
        dsimp only [T1]
        refine (norm_dotVec3C_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (hη_01 x).1]
        have h1 : |2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gk k x) - reImCross (gψ x)‖ ≤
            (256 / (3 * c ^ 2)) * (2 * (‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖) :=
          mul_le_mul (hCφ _) (norm_reImCross_sub_le _ _) (norm_nonneg _) (by positivity)
        have h2 : η x * ‖g₀ x‖ ≤ M := by
          calc η x * ‖g₀ x‖ ≤ 1 * M := mul_le_mul (hη_01 x).2 (hMg_le x hx) (norm_nonneg _) zero_le_one
            _ = M := one_mul _
        calc (|2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gk k x) - reImCross (gψ x)‖) * (η x * ‖g₀ x‖)
            ≤ ((256 / (3 * c ^ 2)) * (2 * (‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖)) * M :=
              mul_le_mul h1 h2 (mul_nonneg (hη_01 x).1 (norm_nonneg _)) (by positivity)
          _ = (512 / (3 * c ^ 2)) * M * ((‖gk k x‖ + ‖gψ x‖) * ‖gk k x - gψ x‖) := by ring
      -- Uniform bound on `∫_Q (‖gk k‖ + ‖gψ‖)² ≤ 2 (2 + 2 Ng²) + 2 Ng²`!
      have hgk_bd : ∫ x in Q, (‖gk k x‖ + ‖gψ x‖) ^ 2 ≤ 2 * (2 + 2 * Ng ^ 2) + 2 * Ng ^ 2 := by
        have hgk_diff_int : IntegrableOn (fun x => ‖gk k x - gψ x‖ ^ 2) Q volume :=
          ((hgφn_mem (ns k)).sub hψ.2.1).norm.integrable_sq
        have hgk_sq : ∫ x in Q, ‖gk k x‖ ^ 2 ≤ 2 * (∫ x in Q, ‖gk k x - gψ x‖ ^ 2) + 2 * Ng ^ 2 := by
          have h1 : ∫ x in Q, ‖gk k x‖ ^ 2 ≤ ∫ x in Q, (2 * ‖gk k x - gψ x‖ ^ 2 + 2 * ‖gψ x‖ ^ 2) := by
            refine integral_mono (hgφn_mem (ns k)).norm.integrable_sq
              ((hgk_diff_int.const_mul 2).add (hψ.2.1.norm.integrable_sq.const_mul 2)) fun x => ?_
            have ht := norm_add_le (gk k x - gψ x) (gψ x)
            rw [sub_add_cancel] at ht
            nlinarith [sq_nonneg (‖gk k x - gψ x‖ - ‖gψ x‖), norm_nonneg (gk k x)]
          rw [integral_add (hgk_diff_int.const_mul 2) (hψ.2.1.norm.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul] at h1
          have hNg_sq : Ng ^ 2 = ∫ x in Q, ‖gψ x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          linarith
        have hle1 : ∫ x in Q, ‖gk k x - gψ x‖ ^ 2 ≤ 1 := by
          have h := (hφn_G2 (ns k)).le
          have h1 : (1 : ℝ) / ((ns k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith
        have h2 : ∫ x in Q, (‖gk k x‖ + ‖gψ x‖) ^ 2 ≤ ∫ x in Q, (2 * ‖gk k x‖ ^ 2 + 2 * ‖gψ x‖ ^ 2) :=
          integral_mono hsum_sq_int
            (((hgφn_mem (ns k)).norm.integrable_sq.const_mul 2).add (hψ.2.1.norm.integrable_sq.const_mul 2))
            fun x => by nlinarith [sq_nonneg (‖gk k x‖ - ‖gψ x‖)]
        rw [integral_add ((hgφn_mem (ns k)).norm.integrable_sq.const_mul 2)
          (hψ.2.1.norm.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at h2
        have hNg_sq : Ng ^ 2 = ∫ x in Q, ‖gψ x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
        linarith
      calc ∫ x in Q, ‖T1 k x‖
          ≤ ((512 / (3 * c ^ 2)) * M) * (Real.sqrt (∫ x in Q, (‖gk k x‖ + ‖gψ x‖) ^ 2) *
              Real.sqrt (∫ x in Q, ‖gk k x - gψ x‖ ^ 2)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
        _ ≤ ((512 / (3 * c ^ 2)) * M) * (Real.sqrt (2 * (2 + 2 * Ng ^ 2) + 2 * Ng ^ 2) *
              Real.sqrt (∫ x in Q, ‖gk k x - gψ x‖ ^ 2)) := by gcongr
    have hT2_lim : Tendsto (fun k => ∫ x in Q, T2 k x) atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∫ _x in Q, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x => ((256 / (3 * c ^ 2)) * M) * ‖gψ x‖ ^ 2)
        (fun k => (hT2_int k).aestronglyMeasurable)
        (hψ.2.1.norm.integrable_sq.const_mul _)
        (fun k => ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => ?_) ?_
      · dsimp only [T2]
        refine (norm_dotVec3C_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (hη_01 x).1]
        have h1 : |2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gψ x)‖ ≤
            (256 / (3 * c ^ 2)) * ‖gψ x‖ ^ 2 :=
          mul_le_mul (hCφ _) (norm_reImCross_le _) (norm_nonneg _) (by positivity)
        have h2 : η x * ‖g₀ x‖ ≤ M := by
          calc η x * ‖g₀ x‖ ≤ 1 * M := mul_le_mul (hη_01 x).2 (hMg_le x hx) (norm_nonneg _) zero_le_one
            _ = M := one_mul _
        calc (|2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2)| * ‖reImCross (gψ x)‖) * (η x * ‖g₀ x‖)
            ≤ ((256 / (3 * c ^ 2)) * ‖gψ x‖ ^ 2) * M :=
              mul_le_mul h1 h2 (mul_nonneg (hη_01 x).1 (norm_nonneg _)) (by positivity)
          _ = (256 / (3 * c ^ 2)) * M * ‖gψ x‖ ^ 2 := by ring
      · filter_upwards [hns_ae, hη_supp] with x hx_lim hx_supp
        have hlim_sc : Tendsto (fun k => ((2 * deriv (currentPhi c) (‖ψk k x‖ ^ 2) : ℝ) : ℂ))
            atTop (𝓝 ((2 * deriv (currentPhi c) (‖ψ x‖ ^ 2) : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp
            ((hderiv_cont.tendsto _).comp ((hx_lim.norm.pow 2)) |>.const_mul 2)
        have hlim_dot : Tendsto (fun k => T2 k x) atTop
            (𝓝 (dotVec3C (((2 * deriv (currentPhi c) (‖ψ x‖ ^ 2) : ℝ) : ℂ) • reImCross (gψ x))
              ((η x : ℂ) • g₀ x))) := by
          have hvec := hlim_sc.smul (tendsto_const_nhds (x := reImCross (gψ x)))
          unfold T2 dotVec3C
          exact ((((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous.tendsto _ |>.comp hvec).mul tendsto_const_nhds).add
            (((EuclideanSpace.proj (𝕜 := ℂ) 1).continuous.tendsto _ |>.comp hvec).mul tendsto_const_nhds)).add
            (((EuclideanSpace.proj (𝕜 := ℂ) 2).continuous.tendsto _ |>.comp hvec).mul tendsto_const_nhds)
        have hzero : dotVec3C (((2 * deriv (currentPhi c) (‖ψ x‖ ^ 2) : ℝ) : ℂ) • reImCross (gψ x))
            ((η x : ℂ) • g₀ x) = 0 := by
          by_cases hlt : ‖ψ x‖ < c
          · rw [hx_supp hlt]; simp [dotVec3C]
          · push Not at hlt
            have hsq : c ^ 2 ≤ ‖ψ x‖ ^ 2 := pow_le_pow_left₀ hc.le hlt 2
            rw [deriv_currentPhi_eq_zero_of_ge hc hsq]; simp [dotVec3C]
        rwa [hzero] at hlim_dot
    have hsum_lim : Tendsto (fun k => (∫ x in Q, T1 k x) + (∫ x in Q, T2 k x)) atTop (𝓝 0) := by
      simpa using hT1_lim.add hT2_lim
    refine hsum_lim.congr fun k => ?_
    rw [← integral_add (hT1_int k) (hT2_int k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [T1, T2]; unfold dotVec3C
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  -- Step 5: Show `RHS(k) → ∫_Q dotVec3C (W x) (F x)` as `k → ∞` via `‖Wk k - W‖_{L²} → 0`!
  have ha'C_memQ : MemLp a'C 2 (volume.restrict Q) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  have hF_mem : MemLp F 2 (volume.restrict Q) := by
    have h1 : MemLp (fun x => (η x : ℂ) • a'C x) 2 (volume.restrict Q) :=
      ha'C_memQ.norm.mono' (hη_wg.1.aestronglyMeasurable.smul ha'C_memQ.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hη_01 x).1]
          calc η x * ‖a'C x‖ ≤ 1 * ‖a'C x‖ := mul_le_mul_of_nonneg_right (hη_01 x).2 (norm_nonneg _)
            _ = ‖a'C x‖ := one_mul _)
    have hcr_meas : AEStronglyMeasurable (fun x => crossC (gη x) (g₀ x)) (volume.restrict Q) := by
      have hg1 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => gη x k) (volume.restrict Q) := fun k =>
        (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp_aestronglyMeasurable hη_wg.2.1.aestronglyMeasurable
      have hg2 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => g₀ x k) (volume.restrict Q) := fun k =>
        ((EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hcont_g₀).aestronglyMeasurable
      have heq : (fun x => crossC (gη x) (g₀ x)) = fun x =>
          ((gη x 1 * g₀ x 2 - gη x 2 * g₀ x 1) • stdBasisC 0 +
           (gη x 2 * g₀ x 0 - gη x 0 * g₀ x 2) • stdBasisC 1 +
           (gη x 0 * g₀ x 1 - gη x 1 * g₀ x 0) • stdBasisC 2) := by
        ext x i
        rcases fin3_cases' i with rfl | rfl | rfl <;>
          simp [crossC_apply_0, crossC_apply_1, crossC_apply_2, stdBasisC]
      rw [heq]
      exact ((((hg1 1).mul (hg2 2)).sub ((hg1 2).mul (hg2 1))).smul aestronglyMeasurable_const).add
        ((((hg1 2).mul (hg2 0)).sub ((hg1 0).mul (hg2 2))).smul aestronglyMeasurable_const) |>.add
        ((((hg1 0).mul (hg2 1)).sub ((hg1 1).mul (hg2 0))).smul aestronglyMeasurable_const)
    have h2 : MemLp (fun x => crossC (gη x) (g₀ x)) 2 (volume.restrict Q) :=
      (hη_wg.2.1.norm.const_mul ((3 / 2 : ℝ) * M)).mono' hcr_meas
        (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => by
          refine (norm_crossC_le_three_halves _ _).trans ?_
          have := mul_le_mul_of_nonneg_left (hMg_le x hx)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (norm_nonneg (gη x)))
          linarith)
    exact h1.add h2
  have hW_mem : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      MemLp u 2 (volume.restrict Q) → MemLp gu 2 (volume.restrict Q) →
      MemLp (currentVec c u gu) 2 (volume.restrict Q) := fun {u gu} hu hgu => by
    have hmeas : AEStronglyMeasurable (currentVec c u gu) (volume.restrict Q) := by
      have hw_m : AEStronglyMeasurable (fun x => ((currentWeight c (‖u x‖ ^ 2) : ℝ) : ℂ)) (volume.restrict Q) :=
        (Complex.continuous_ofReal.comp (contDiff_currentWeight hc).continuous).comp_aestronglyMeasurable
          (hu.aestronglyMeasurable.norm.pow 2)
      have hcomp_m : ∀ i : Fin 3,
          AEStronglyMeasurable (fun x => (((starRingEnd ℂ (u x) * gu x i).im : ℝ) : ℂ)) (volume.restrict Q) := fun i =>
        (Complex.continuous_ofReal.comp Complex.imCLM.continuous).comp_aestronglyMeasurable
          ((Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable))
      have heq : (fun x => WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (u x) * gu x i).im : ℝ) : ℂ)) =
          fun x => ∑ i : Fin 3, (((starRingEnd ℂ (u x) * gu x i).im : ℝ) : ℂ) • stdBasisC i := by
        ext x j; rcases fin3_cases' j with rfl | rfl | rfl <;> simp [Fin.sum_univ_three, stdBasisC]
      have hvec_m : AEStronglyMeasurable
          (fun x => WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (u x) * gu x i).im : ℝ) : ℂ))
          (volume.restrict Q) := by
        rw [heq]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          (hcomp_m i).smul aestronglyMeasurable_const
      exact hw_m.smul hvec_m
    exact (hgu.norm.const_mul (2 / c)).mono' hmeas (Eventually.of_forall fun x => norm_currentVec_le hc u gu x)
  have hWk_mem : ∀ k, MemLp (Wk k) 2 (volume.restrict Q) := fun k =>
    hW_mem (hφn_mem (ns k)) (hgφn_mem (ns k))
  have hW0_mem : MemLp W 2 (volume.restrict Q) := hW_mem hψ.1 hψ.2.1
  -- Show `∫_Q ‖Wk k - W‖² → 0` via the 2-term split!
  have hW_L2_lim : Tendsto (fun k => ∫ x in Q, ‖Wk k x - W x‖ ^ 2) atTop (𝓝 0) := by
    let D2 : ℕ → Vec3 → ℝ := fun k x => ‖currentVec c (ψk k) gψ x - W x‖ ^ 2
    have hD2_lim : Tendsto (fun k => ∫ x in Q, D2 k x) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x in Q, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => (4 / c) ^ 2 * ‖gψ x‖ ^ 2)
        (fun k => ((hW_mem (hφn_mem (ns k)) hψ.2.1).sub hW0_mem).aestronglyMeasurable.norm.pow 2)
        (hψ.2.1.norm.integrable_sq.const_mul _)
        (fun k => Eventually.of_forall fun x => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖currentVec c (ψk k) gψ x - W x‖ ≤ (4 / c) * ‖gψ x‖ := by
          have h1 := norm_sub_le (currentVec c (ψk k) gψ x) (W x)
          have h2 := norm_currentVec_le hc (ψk k) gψ x
          have h3 : ‖W x‖ ≤ (2 / c) * ‖gψ x‖ := norm_currentVec_le hc ψ gψ x
          calc ‖currentVec c (ψk k) gψ x - W x‖
              ≤ ‖currentVec c (ψk k) gψ x‖ + ‖W x‖ := h1
            _ ≤ (2 / c) * ‖gψ x‖ + (2 / c) * ‖gψ x‖ := add_le_add h2 h3
            _ = (4 / c) * ‖gψ x‖ := by ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        rwa [mul_pow] at hsq
      · filter_upwards [hns_ae] with x hx_lim
        have hvec_lim : Tendsto (fun k => currentVec c (ψk k) gψ x) atTop (𝓝 (W x)) := by
          have hw_lim : Tendsto (fun k => ((currentWeight c (‖ψk k x‖ ^ 2) : ℝ) : ℂ))
              atTop (𝓝 ((currentWeight c (‖ψ x‖ ^ 2) : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto _).comp
              (((contDiff_currentWeight hc).continuous.tendsto _).comp (hx_lim.norm.pow 2))
          have him_lim : Tendsto (fun k => WithLp.toLp 2 fun i : Fin 3 =>
                (((starRingEnd ℂ (ψk k x) * gψ x i).im : ℝ) : ℂ)) atTop
              (𝓝 (WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ))) :=
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).tendsto _).comp
              (tendsto_pi_nhds.mpr fun i =>
                (Complex.continuous_ofReal.tendsto _).comp
                  ((Complex.imCLM.continuous.tendsto _).comp
                    (((Complex.continuous_conj.tendsto _).comp hx_lim).mul tendsto_const_nhds)))
          exact hw_lim.smul him_lim
        have hsub0 : Tendsto (fun k => ‖currentVec c (ψk k) gψ x - W x‖ ^ 2) atTop (𝓝 (‖W x - W x‖ ^ 2)) :=
          (hvec_lim.sub (tendsto_const_nhds (x := W x))).norm.pow 2
        rw [sub_self, norm_zero, zero_pow (by norm_num)] at hsub0
        exact hsub0
    have hdom_lim : Tendsto (fun k => 2 * (2 / c) ^ 2 * (∫ x in Q, ‖gk k x - gψ x‖ ^ 2) +
        2 * (∫ x in Q, D2 k x)) atTop (𝓝 0) := by
      simpa using (hgk_lim.const_mul (2 * (2 / c) ^ 2)).add (hD2_lim.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hdom_lim
    have hi1 : IntegrableOn (fun x => (2 * (2 / c) ^ 2) * ‖gk k x - gψ x‖ ^ 2) Q volume :=
      ((hgφn_mem (ns k)).sub hψ.2.1).norm.integrable_sq.const_mul _
    have hi2 : IntegrableOn (fun x => 2 * D2 k x) Q volume :=
      ((hW_mem (hφn_mem (ns k)) hψ.2.1).sub hW0_mem).norm.integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_mono ((hWk_mem k).sub hW0_mem).norm.integrable_sq (hi1.add hi2) fun x => ?_
    have hlin : Wk k x - currentVec c (ψk k) gψ x = currentVec c (ψk k) (fun y => gk k y - gψ y) x := by
      ext i
      dsimp only [Wk, currentVec]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sub, ← Complex.ofReal_sub]
      congr 2; rw [mul_sub, Complex.sub_im]
    have htri : ‖Wk k x - W x‖ ≤ (2 / c) * ‖gk k x - gψ x‖ + ‖currentVec c (ψk k) gψ x - W x‖ := by
      have h1 : ‖Wk k x - W x‖ ≤ ‖Wk k x - currentVec c (ψk k) gψ x‖ + ‖currentVec c (ψk k) gψ x - W x‖ := by
        have := norm_add_le (Wk k x - currentVec c (ψk k) gψ x) (currentVec c (ψk k) gψ x - W x)
        rwa [sub_add_sub_cancel] at this
      have h2 : ‖Wk k x - currentVec c (ψk k) gψ x‖ ≤ (2 / c) * ‖gk k x - gψ x‖ := by
        rw [hlin]; exact norm_currentVec_le hc (ψk k) (fun y => gk k y - gψ y) x
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : ((2 / c) * ‖gk k x - gψ x‖ + ‖currentVec c (ψk k) gψ x - W x‖) ^ 2 ≤
        2 * ((2 / c) * ‖gk k x - gψ x‖) ^ 2 + 2 * ‖currentVec c (ψk k) gψ x - W x‖ ^ 2 := by
      nlinarith [sq_nonneg ((2 / c) * ‖gk k x - gψ x‖ - ‖currentVec c (ψk k) gψ x - W x‖)]
    dsimp only [D2]; linarith [show 2 * ((2 / c) * ‖gk k x - gψ x‖) ^ 2 =
      2 * (2 / c) ^ 2 * ‖gk k x - gψ x‖ ^ 2 by ring]
  -- Deduce `RHS(k) → ∫_Q dotVec3C (W x) (F x)`!
  have hRHS_lim : Tendsto (fun k => ∫ x in Q, dotVec3C (Wk k x) (F x)) atTop
      (𝓝 (∫ x in Q, dotVec3C (W x) (F x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hint_dot : ∀ {U : Vec3 → Vec3C}, MemLp U 2 (volume.restrict Q) →
        IntegrableOn (fun x => dotVec3C (U x) (F x)) Q volume := fun {U} hU => by
      have hmeas : AEStronglyMeasurable (fun x => dotVec3C (U x) (F x)) (volume.restrict Q) :=
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hF_mem.aestronglyMeasurable)).congr
          (Eventually.of_forall fun x => by simp [dotVec3C, Fin.sum_univ_three])
      exact (hU.norm.integrable_mul hF_mem.norm).mono' hmeas (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
    have hdom_lim : Tendsto (fun k => Real.sqrt (∫ x in Q, ‖Wk k x - W x‖ ^ 2) *
        Real.sqrt (∫ x in Q, ‖F x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hW_L2_lim).mul_const _
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hdom_lim
    rw [← integral_sub (hint_dot (hWk_mem k)) (hint_dot hW0_mem)]
    refine (norm_integral_le_integral_norm _).trans ?_
    obtain ⟨hprod_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
      (f := fun x => ‖Wk k x - W x‖) (g := fun x => ‖F x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      ((hWk_mem k).sub hW0_mem).aestronglyMeasurable.norm hF_mem.aestronglyMeasurable.norm
      ((hWk_mem k).sub hW0_mem).norm.integrable_sq hF_mem.norm.integrable_sq
    refine (integral_mono ((hint_dot (hWk_mem k)).sub (hint_dot hW0_mem)).norm hprod_int fun x => ?_).trans hcs
    have hsub : dotVec3C (Wk k x) (F x) - dotVec3C (W x) (F x) = dotVec3C (Wk k x - W x) (F x) := by
      unfold dotVec3C; simp only [PiLp.sub_apply]; ring
    dsimp only [Pi.sub_apply]
    rw [hsub]; exact norm_dotVec3C_le _ _
  exact tendsto_nhds_unique hRHS_lim (hLHS_lim.congr hgreen_k)

end CurrentDual

/-! ### Section 3: Proposition 7.9 (`prop:floor`) — Universal Magnetic Neumann Floor on Cubes -/

section MagneticFloor

/-- Explicit universal positive floor constant `c_* > 0` for Paper I Proposition 7.9 (`prop:floor`):
`c_* := min (9 / (12800 * cubeSobolevPoincareConst ^ 3)) (1 / (36864 * agmonCA))`. -/
def neumannFloorConst : ℝ :=
  min (9 / (12800 * cubeSobolevPoincareConst ^ 3)) (1 / (36864 * agmonCA))

lemma neumannFloorConst_pos : 0 < neumannFloorConst := by
  unfold neumannFloorConst
  have hS := cubeSobolevPoincareConst_pos
  have hCA := agmonCA_pos
  exact lt_min (by positivity) (by positivity)

/-- Pointwise bound for `W + a'C` on `{‖ψ x‖ ≥ c}`:
`‖currentVec c ψ gψ x + vecToComplex 3 (a' x)‖ ≤ (1 / c) * √(magGradSq a' ψ gψ x)`. -/
private lemma norm_currentVec_add_le {c : ℝ} (hc : 0 < c) {ψ : Vec3 → ℂ} {gψ : Vec3 → Vec3C}
    {a' : Vec3 → Vec3} {x : Vec3} (hx : c ≤ ‖ψ x‖) :
    ‖currentVec c ψ gψ x + vecToComplex 3 (a' x)‖ ≤
      c⁻¹ * Real.sqrt (magGradSq a' ψ gψ x) := by
  have hρ_pos : 0 < ‖ψ x‖ := lt_of_lt_of_le hc hx
  have hρ2_ge : c ^ 2 ≤ ‖ψ x‖ ^ 2 := pow_le_pow_left₀ hc.le hx 2
  have hw : currentWeight c (‖ψ x‖ ^ 2) = (‖ψ x‖ ^ 2)⁻¹ := currentWeight_eq_inv_of_ge hc hρ2_ge
  have hsq : ‖currentVec c ψ gψ x + vecToComplex 3 (a' x)‖ ^ 2 ≤
      (c⁻¹ * Real.sqrt (magGradSq a' ψ gψ x)) ^ 2 := by
    have hmag_nn : 0 ≤ magGradSq a' ψ gψ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hmag_nn, norm_sq_vecC]
    have hcomp : ∀ i : Fin 3,
        ‖(currentVec c ψ gψ x + vecToComplex 3 (a' x)) i‖ ^ 2 ≤
          (‖ψ x‖ ^ 2)⁻¹ * ‖gψ x i + Complex.I * (a' x i : ℂ) * ψ x‖ ^ 2 := fun i => by
      have hid : (currentVec c ψ gψ x + vecToComplex 3 (a' x)) i =
          (((‖ψ x‖ ^ 2)⁻¹ * (starRingEnd ℂ (ψ x) * (gψ x i + Complex.I * (a' x i : ℂ) * ψ x)).im : ℝ) : ℂ) := by
        simp only [PiLp.add_apply, currentVec, hw, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
        have him_mag : (starRingEnd ℂ (ψ x) * (Complex.I * (a' x i : ℂ) * ψ x)).im =
            a' x i * ‖ψ x‖ ^ 2 := by
          have hmul : starRingEnd ℂ (ψ x) * (Complex.I * (a' x i : ℂ) * ψ x) =
              Complex.I * ((a' x i * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
            have hcc : starRingEnd ℂ (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', Complex.ofReal_pow]
            calc starRingEnd ℂ (ψ x) * (Complex.I * (a' x i : ℂ) * ψ x)
                = Complex.I * (a' x i : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
              _ = Complex.I * (a' x i : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
              _ = Complex.I * ((a' x i * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hmul, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [mul_add, Complex.add_im, him_mag]
        have hρ2_ne : ‖ψ x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
        have hreal : (‖ψ x‖ ^ 2)⁻¹ * (starRingEnd ℂ (ψ x) * gψ x i).im + a' x i =
            (‖ψ x‖ ^ 2)⁻¹ * ((starRingEnd ℂ (ψ x) * gψ x i).im + a' x i * ‖ψ x‖ ^ 2) := by
          field_simp [hρ2_ne]
        exact_mod_cast hreal
      rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hρ_pos)),
        mul_pow]
      have habs : |(starRingEnd ℂ (ψ x) * (gψ x i + Complex.I * (a' x i : ℂ) * ψ x)).im| ≤
          ‖ψ x‖ * ‖gψ x i + Complex.I * (a' x i : ℂ) * ψ x‖ := by
        refine (Complex.abs_im_le_norm _).trans_eq ?_
        rw [norm_mul, Complex.norm_conj]
      have habs2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow] at habs2
      calc ((‖ψ x‖ ^ 2)⁻¹) ^ 2 * |(starRingEnd ℂ (ψ x) * (gψ x i + Complex.I * (a' x i : ℂ) * ψ x)).im| ^ 2
          ≤ ((‖ψ x‖ ^ 2)⁻¹) ^ 2 * (‖ψ x‖ ^ 2 * ‖gψ x i + Complex.I * (a' x i : ℂ) * ψ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left habs2 (sq_nonneg _)
        _ = (‖ψ x‖ ^ 2)⁻¹ * ‖gψ x i + Complex.I * (a' x i : ℂ) * ψ x‖ ^ 2 := by
            have hne : ‖ψ x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
            field_simp [hne]
    calc ∑ i : Fin 3, ‖(currentVec c ψ gψ x + vecToComplex 3 (a' x)) i‖ ^ 2
        ≤ ∑ i : Fin 3, (‖ψ x‖ ^ 2)⁻¹ * ‖gψ x i + Complex.I * (a' x i : ℂ) * ψ x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hcomp i
      _ = (‖ψ x‖ ^ 2)⁻¹ * magGradSq a' ψ gψ x := by rw [← Finset.mul_sum]; rfl
      _ ≤ (c ^ 2)⁻¹ * magGradSq a' ψ gψ x :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hc) hρ2_ge) hmag_nn
      _ = c⁻¹ ^ 2 * magGradSq a' ψ gψ x := by rw [inv_pow]
  nlinarith [norm_nonneg (currentVec c ψ gψ x + vecToComplex 3 (a' x)),
    mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg (magGradSq a' ψ gψ x))]

/-- Helper for Proposition 7.9 Step 3: Sobolev–Poincaré + Hölder estimate
`∫_Q ζ * ‖a'‖² ≤ (1 / 4) * N` on the low-amplitude region `ζ = 1 - η_cut`. -/
private lemma floor_step3_zeta_bound {s η κ mbar X' : ℝ} (hs : 0 < s) (hη1 : η ≤ 1)
    (hκ_pos : 0 < κ) (hmbar_pos : 0 < mbar) (hX'_nn : 0 ≤ X')
    (hX'_S : X' < (9 / (12800 * cubeSobolevPoincareConst ^ 3)) * (η * s / κ))
    (hinv_mbar : mbar⁻¹ ≤ (10 / 9 : ℝ) * Real.sqrt (s ^ 3))
    {a' : Vec3 → Vec3} {ρ : Vec3 → ℝ} {gρ : Vec3 → Vec3C} {ζ : Vec3 → ℝ}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (ha'_mem6 : MemLp a' 6 (volume.restrict (openOriginCube s)))
    (hρ6 : MemLp (fun x => (ρ x : ℂ)) 6 (volume.restrict (openOriginCube s)))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (openOriginCube s)))
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ_zero_ge : ∀ x, mbar / 2 ≤ ρ x → ζ x = 0)
    (hdiam : ∫ x in openOriginCube s, ‖gρ x‖ ^ 2 ≤ X' / s ^ 3)
    (hsp_ρ : (∫ x in openOriginCube s, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      cubeSobolevPoincareConst * Real.sqrt (∫ x in openOriginCube s, ‖gρ x‖ ^ 2))
    (hL6' : (∫ x in openOriginCube s, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
      2 * cubeSobolevPoincareConst * (κ * Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2) / s)) :
    ∫ x in openOriginCube s, ζ x * ‖a' x‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∫ x in openOriginCube s, ‖a' x‖ ^ 2 := by
  let Q := openOriginCube s
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  set N : ℝ := ∫ x in Q, ‖a' x‖ ^ 2
  have hN_nn : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  set Sstar : ℝ := cubeSobolevPoincareConst
  have hS_pos : 0 < Sstar := cubeSobolevPoincareConst_pos
  have hζa_int : IntegrableOn (fun x => ζ x * ‖a' x‖ ^ 2) Q volume := by
    refine ha'_mem.norm.integrable_sq.mono'
      (hζ_meas.mul (ha'_mem.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hζ_01 x).1 (sq_nonneg _))]
    calc ζ x * ‖a' x‖ ^ 2 ≤ 1 * ‖a' x‖ ^ 2 := mul_le_mul_of_nonneg_right (hζ_01 x).2 (sq_nonneg _)
      _ = ‖a' x‖ ^ 2 := one_mul _
  have ha'6_int : IntegrableOn (fun x => ‖a' x‖ ^ 6) Q volume := by
    have h := ha'_mem6.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hρ6_int : IntegrableOn (fun x => ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) Q volume := by
    have h := (hρ6.sub (memLp_const (mbar : ℂ))).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
    (p := (3 / 2 : ℝ)) (q := (3 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => ENNReal.ofReal (ζ x)) (g := fun x => ‖a' x‖ₑ ^ (2 : ℝ))
    hζ_meas.aemeasurable.ennreal_ofReal (ha'_mem6.aestronglyMeasurable.enorm.pow_const (2 : ℝ))
  have hL : ∫⁻ x in Q, ENNReal.ofReal (ζ x) * ‖a' x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in Q, ζ x * ‖a' x‖ ^ 2) := by
    symm
    rw [ofReal_integral_eq_lintegral_ofReal hζa_int
      (Eventually.of_forall fun x => mul_nonneg (hζ_01 x).1 (sq_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hζ_01 x).1, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hR1 : (∫⁻ x in Q, ENNReal.ofReal (ζ x) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (((2 / mbar) ^ 6 * ∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((2 : ℝ) / 3)) := by
    rw [show (1 : ℝ) / (3 / 2 : ℝ) = (2 : ℝ) / 3 by norm_num]
    have hpt : ∀ x : Vec3, ENNReal.ofReal (ζ x) ^ (3 / 2 : ℝ) ≤
        ENNReal.ofReal ((2 / mbar) ^ 6 * ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) := fun x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (hζ_01 x).1 (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hpow1 : ζ x ^ (3 / 2 : ℝ) ≤ ζ x := by
        rcases eq_or_lt_of_le (hζ_01 x).1 with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num)]
        · calc ζ x ^ (3 / 2 : ℝ) ≤ ζ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hpos (hζ_01 x).2 (by norm_num)
            _ = ζ x := Real.rpow_one _
      refine hpow1.trans ?_
      by_cases hge : mbar / 2 ≤ ρ x
      · rw [hζ_zero_ge x hge]; positivity
      · push Not at hge
        have h1 : 1 ≤ (2 / mbar) * ‖(ρ x : ℂ) - (mbar : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          have hlt' : mbar / 2 < mbar - ρ x := by linarith
          have hmul := mul_le_mul_of_nonneg_left hlt'.le (by positivity : 0 ≤ 2 / mbar)
          have hEq : (2 / mbar) * (mbar / 2) = 1 := by field_simp [hmbar_pos.ne']
          linarith
        have h6 : 1 ≤ ((2 / mbar) * ‖(ρ x : ℂ) - (mbar : ℂ)‖) ^ 6 := one_le_pow₀ h1
        rw [mul_pow] at h6
        exact (hζ_01 x).2.trans h6
    have hlin_le : ∫⁻ x in Q, ENNReal.ofReal (ζ x) ^ (3 / 2 : ℝ) ≤
        ENNReal.ofReal ((2 / mbar) ^ 6 * ∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) := by
      refine (lintegral_mono hpt).trans ?_
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hρ6_int.const_mul _)
        (Eventually.of_forall fun _ => by positivity)]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.rpow_le_rpow hlin_le (by norm_num)
  have hR2 : (∫⁻ x in Q, (‖a' x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
      ENNReal.ofReal ((∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3)) := by
    have hp : ∀ x : Vec3, (‖a' x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖a' x‖ₑ ^ (6 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hp]
    symm
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal ha'6_int (Eventually.of_forall fun _ => by positivity)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_cast
  change ∫⁻ x in Q, ENNReal.ofReal (ζ x) * ‖a' x‖ₑ ^ (2 : ℝ) ≤ _ at hholder
  have hcomb : ENNReal.ofReal (∫ x in Q, ζ x * ‖a' x‖ ^ 2) ≤
      ENNReal.ofReal ((((2 / mbar) ^ 6 * ∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((2 : ℝ) / 3)) *
        ((∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3))) := by
    rw [ENNReal.ofReal_mul (by positivity), ← hL, ← hR2]
    exact hholder.trans (mul_le_mul_of_nonneg_right hR1 bot_le)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hA_le : ((2 / mbar) ^ 6 * ∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((2 : ℝ) / 3) ≤
      ((20 / 9 : ℝ) ^ 4) * Sstar ^ 4 * X' ^ 2 := by
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity)]
    have h1 : ((2 / mbar) ^ 6) ^ ((2 : ℝ) / 3) = (2 / mbar) ^ 4 := by
      rw [← Real.rpow_natCast (2 / mbar) 6, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2 : (∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((2 : ℝ) / 3) =
        ((∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((1 : ℝ) / 6)) ^ 4 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
      norm_num
    rw [h1, h2]
    have hm4 : (2 / mbar) ^ 4 ≤ (20 / 9 : ℝ) ^ 4 * s ^ 6 := by
      have hb : 2 / mbar ≤ (20 / 9 : ℝ) * Real.sqrt (s ^ 3) := by
        rw [div_eq_mul_inv]; linarith
      have hp4 := pow_le_pow_left₀ (by positivity) hb 4
      refine hp4.trans_eq ?_
      rw [mul_pow, show Real.sqrt (s ^ 3) ^ 4 = (Real.sqrt (s ^ 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (pow_nonneg hs.le 3)]
      ring
    have hsp4 : ((∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((1 : ℝ) / 6)) ^ 4 ≤
        Sstar ^ 4 * (X' / s ^ 3) ^ 2 := by
      have hsp' : (∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((1 : ℝ) / 6) ≤
          Sstar * Real.sqrt (X' / s ^ 3) :=
        hsp_ρ.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiam) hS_pos.le)
      have hp4 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hsp' 4
      refine hp4.trans_eq ?_
      rw [mul_pow, show Real.sqrt (X' / s ^ 3) ^ 4 = (Real.sqrt (X' / s ^ 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
    calc (2 / mbar) ^ 4 * ((∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((1 : ℝ) / 6)) ^ 4
        ≤ ((20 / 9 : ℝ) ^ 4 * s ^ 6) * (Sstar ^ 4 * (X' / s ^ 3) ^ 2) :=
          mul_le_mul hm4 hsp4 (by positivity) (by positivity)
      _ = (20 / 9 : ℝ) ^ 4 * Sstar ^ 4 * X' ^ 2 := by field_simp [hs.ne']
  have hB_le : (∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3) ≤ 4 * Sstar ^ 2 * κ ^ 2 * N / s ^ 2 := by
    have h2 : (∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3) =
        ((∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
      norm_num
    rw [h2]
    have hp2 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hL6' 2
    refine hp2.trans_eq ?_
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hN_nn]; ring
  have hS3X : Sstar ^ 3 * (κ * X' / s) ≤ 9 / 12800 := by
    have h1 : κ * X' / s ≤ (9 / (12800 * Sstar ^ 3)) * η := by
      have hmul := mul_le_mul_of_nonneg_left hX'_S.le (by positivity : 0 ≤ κ / s)
      have hL' : κ / s * X' = κ * X' / s := by ring
      have hR' : κ / s * ((9 / (12800 * Sstar ^ 3)) * (η * s / κ)) = (9 / (12800 * Sstar ^ 3)) * η := by
        field_simp [hs.ne', hκ_pos.ne']
      rw [hL', hR'] at hmul; exact hmul
    have h2 : Sstar ^ 3 * (κ * X' / s) ≤ (9 / 12800 : ℝ) * η := by
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hS_pos.le 3)
      have hR' : Sstar ^ 3 * ((9 / (12800 * Sstar ^ 3)) * η) = (9 / 12800 : ℝ) * η := by
        field_simp [hS_pos.ne']
      rw [hR'] at hmul; exact hmul
    exact h2.trans (mul_le_of_le_one_right (by norm_num) hη1)
  calc ∫ x in Q, ζ x * ‖a' x‖ ^ 2
      ≤ (((2 / mbar) ^ 6 * ∫ x in Q, ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 6) ^ ((2 : ℝ) / 3)) *
          ((∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 3)) := hreal
    _ ≤ ((20 / 9 : ℝ) ^ 4 * Sstar ^ 4 * X' ^ 2) * (4 * Sstar ^ 2 * κ ^ 2 * N / s ^ 2) :=
        mul_le_mul hA_le hB_le (by positivity) (by positivity)
    _ = (4 * (20 / 9 : ℝ) ^ 4) * (Sstar ^ 3 * (κ * X' / s)) ^ 2 * N := by field_simp [hs.ne']
    _ ≤ (4 * (20 / 9 : ℝ) ^ 4) * (9 / 12800 : ℝ) ^ 2 * N := by gcongr
    _ ≤ (1 / 4 : ℝ) * N := mul_le_mul_of_nonneg_right (by norm_num) hN_nn

/-- Helper for Proposition 7.9 Step 5: upper bound
`∫_Q η_cut * ‖a'‖² ≤ (11 / 30 + 11 / 192 + 5 / 32) * N < (3 / 4) * N`
from the current-dual identity (Lemma 7.8) and Agmon `L^∞` bound for `g₀`. -/
private lemma floor_step5_upper_bound {s η κ mbar X' : ℝ} (hs : 0 < s) (hη1 : η ≤ 1)
    (hκ_pos : 0 < κ) (hmbar_pos : 0 < mbar) (hX'_nn : 0 ≤ X')
    (hX'_CA : X' < (1 / (36864 * agmonCA)) * (η * s / κ))
    (hrt_s3_mbar : (9 / 10 : ℝ) ≤ Real.sqrt (s ^ 3) * mbar)
    {a a' : Vec3 → Vec3} {ψ : Vec3 → ℂ} {gψ gρ : Vec3 → Vec3C}
    {η_cut : Vec3 → ℝ} {gη : Vec3 → Vec3C} {g₀ : Vec3 → Vec3C}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hψ : HasWeakGradOn (openOriginCube s) ψ gψ)
    (hρ_wg : HasWeakGradOn (openOriginCube s) (fun x => (‖ψ x‖ : ℂ)) gρ)
    (hη_wg : HasWeakGradOn (openOriginCube s) (fun x => (η_cut x : ℂ)) gη)
    (hη_01 : ∀ x, 0 ≤ η_cut x ∧ η_cut x ≤ 1)
    (hη_zero_lt : ∀ x, ‖ψ x‖ < mbar / 3 → η_cut x = 0)
    (hgη_norm : ∀ x, ‖gη x‖ ≤ (6 / mbar) * ‖gρ x‖)
    (hgη_supp : ∀ x, gη x ≠ 0 → mbar / 3 ≤ ‖ψ x‖)
    (hmag_int : Integrable (magGradSq a' ψ gψ) (volume.restrict (openOriginCube s)))
    (hX'_eq : X' = s ^ 3 * ∫ x in openOriginCube s, magGradSq a' ψ gψ x)
    (hdiam : ∫ x in openOriginCube s, ‖gρ x‖ ^ 2 ≤ X' / s ^ 3)
    (hrtX'_le : Real.sqrt X' ≤ (11 / 100 : ℝ) * Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2))
    (hkappa : Real.sqrt (∫ x in openOriginCube s, ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) ≤
      κ * Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2) / s)
    (hcont_g₀ : Continuous g₀)
    (hAgmon_g₀ : ∀ x : Vec3, ‖g₀ x‖ ^ 2 ≤ 8 * agmonCA *
      Real.sqrt (∫ y in openOriginCube s, ‖a' y‖ ^ 2) *
      Real.sqrt (∫ y in openOriginCube s, ‖curlSmooth (fun z => vecToComplex 3 (a z)) y‖ ^ 2))
    (hcur0 : ∫ x in openOriginCube s, dotVec3C (currentVec (mbar / 3) ψ gψ x)
        ((η_cut x : ℂ) • vecToComplex 3 (a' x) + crossC (gη x) (g₀ x)) = 0) :
    ∫ x in openOriginCube s, η_cut x * ‖a' x‖ ^ 2 ≤
      (11 / 30 + (11 / 192 + 5 / 32) : ℝ) * ∫ x in openOriginCube s, ‖a' x‖ ^ 2 := by
  let Q := openOriginCube s
  let c0 : ℝ := mbar / 3
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let a'C : Vec3 → Vec3C := fun x => vecToComplex 3 (a' x)
  let W : Vec3 → Vec3C := currentVec c0 ψ gψ
  set N : ℝ := ∫ x in Q, ‖a' x‖ ^ 2
  have hN_nn : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  set Mg : ℝ := Real.sqrt (8 * agmonCA * κ * N / s)
  have hMg_nn : 0 ≤ Mg := Real.sqrt_nonneg _
  have hg₀_le : ∀ x : Vec3, ‖g₀ x‖ ≤ Mg := fun x => by
    have hsq : ‖g₀ x‖ ^ 2 ≤ 8 * agmonCA * κ * N / s := by
      calc ‖g₀ x‖ ^ 2
          ≤ 8 * agmonCA * Real.sqrt N *
              Real.sqrt (∫ y in Q, ‖curlSmooth (fun z => vecToComplex 3 (a z)) y‖ ^ 2) := hAgmon_g₀ x
        _ ≤ 8 * agmonCA * Real.sqrt N * (κ * Real.sqrt N / s) :=
            mul_le_mul_of_nonneg_left hkappa (by have := agmonCA_pos; positivity)
        _ = 8 * agmonCA * κ * (Real.sqrt N * Real.sqrt N) / s := by ring
        _ = 8 * agmonCA * κ * N / s := by rw [Real.mul_self_sqrt hN_nn]
    exact (Real.sqrt_le_sqrt hsq).trans_eq rfl |>.trans' (by rw [Real.sqrt_sq (norm_nonneg _)])
  have hMg_rtX' : Mg * Real.sqrt X' ≤ (1 / 64 : ℝ) * Real.sqrt N := by
    have hsq : (Mg * Real.sqrt X') ^ 2 ≤ ((1 / 64 : ℝ) * Real.sqrt N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by have := agmonCA_pos; positivity),
        Real.sq_sqrt hX'_nn, Real.sq_sqrt hN_nn]
      have h1 : 8 * agmonCA * (κ * X' / s) ≤ 8 / 36864 := by
        have hCA := agmonCA_pos
        have hmul := mul_le_mul_of_nonneg_left hX'_CA.le (by positivity : 0 ≤ 8 * agmonCA * κ / s)
        have hL' : 8 * agmonCA * κ / s * X' = 8 * agmonCA * (κ * X' / s) := by ring
        have hR' : 8 * agmonCA * κ / s * ((1 / (36864 * agmonCA)) * (η * s / κ)) = (8 / 36864 : ℝ) * η := by
          field_simp [hs.ne', hCA.ne', hκ_pos.ne']
        rw [hL', hR'] at hmul
        exact hmul.trans (mul_le_of_le_one_right (by norm_num) hη1)
      have hrew : 8 * agmonCA * κ * N / s * X' = (8 * agmonCA * (κ * X' / s)) * N := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (h1.trans (by norm_num)) hN_nn
    nlinarith [mul_nonneg hMg_nn (Real.sqrt_nonneg X'),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (Real.sqrt_nonneg N)]
  have ha'C_memQ : MemLp a'C 2 (volume.restrict Q) :=
    MemLp.of_le_mul ha'_mem
      ((vecToComplex 3).continuous.comp_aestronglyMeasurable ha'_mem.aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by simp [a'C, (vecToComplex 3).norm_map])
  have hW_memQ : MemLp W 2 (volume.restrict Q) := by
    have hmeas : AEStronglyMeasurable W (volume.restrict Q) := by
      have hw_m : AEStronglyMeasurable (fun x => ((currentWeight c0 (‖ψ x‖ ^ 2) : ℝ) : ℂ)) (volume.restrict Q) :=
        (Complex.continuous_ofReal.comp (contDiff_currentWeight hc0_pos).continuous).comp_aestronglyMeasurable
          (hψ.1.aestronglyMeasurable.norm.pow 2)
      have hcomp_m : ∀ i : Fin 3,
          AEStronglyMeasurable (fun x => (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ)) (volume.restrict Q) := fun i =>
        (Complex.continuous_ofReal.comp Complex.imCLM.continuous).comp_aestronglyMeasurable
          ((Complex.continuous_conj.comp_aestronglyMeasurable hψ.1.aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hψ.2.1.aestronglyMeasurable))
      have heq : (fun x => WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ)) =
          fun x => ∑ i : Fin 3, (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ) • stdBasisC i := by
        ext x j; rcases fin3_cases' j with rfl | rfl | rfl <;> simp [Fin.sum_univ_three, stdBasisC]
      have hvec_m : AEStronglyMeasurable
          (fun x => WithLp.toLp 2 fun i : Fin 3 => (((starRingEnd ℂ (ψ x) * gψ x i).im : ℝ) : ℂ))
          (volume.restrict Q) := by
        rw [heq]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          (hcomp_m i).smul aestronglyMeasurable_const
      exact hw_m.smul hvec_m
    exact (hψ.2.1.norm.const_mul (2 / c0)).mono' hmeas (Eventually.of_forall fun x => norm_currentVec_le hc0_pos ψ gψ x)
  have hη_meas : AEStronglyMeasurable η_cut (volume.restrict Q) :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable hη_wg.1.aestronglyMeasurable
  have hηa_int : IntegrableOn (fun x => η_cut x * ‖a' x‖ ^ 2) Q volume := by
    refine ha'_mem.norm.integrable_sq.mono' (hη_meas.mul (ha'_mem.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hη_01 x).1 (sq_nonneg _))]
    calc η_cut x * ‖a' x‖ ^ 2 ≤ 1 * ‖a' x‖ ^ 2 := mul_le_mul_of_nonneg_right (hη_01 x).2 (sq_nonneg _)
      _ = ‖a' x‖ ^ 2 := one_mul _
  have hcr_mem : MemLp (fun x => crossC (gη x) (g₀ x)) 2 (volume.restrict Q) := by
    have hmeas : AEStronglyMeasurable (fun x => crossC (gη x) (g₀ x)) (volume.restrict Q) := by
      have hg1 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => gη x k) (volume.restrict Q) := fun k =>
        (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp_aestronglyMeasurable hη_wg.2.1.aestronglyMeasurable
      have hg2 : ∀ k : Fin 3, AEStronglyMeasurable (fun x => g₀ x k) (volume.restrict Q) := fun k =>
        ((EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hcont_g₀).aestronglyMeasurable
      have heq : (fun x => crossC (gη x) (g₀ x)) = fun x =>
          ((gη x 1 * g₀ x 2 - gη x 2 * g₀ x 1) • stdBasisC 0 +
           (gη x 2 * g₀ x 0 - gη x 0 * g₀ x 2) • stdBasisC 1 +
           (gη x 0 * g₀ x 1 - gη x 1 * g₀ x 0) • stdBasisC 2) := by
        ext x i
        rcases fin3_cases' i with rfl | rfl | rfl <;>
          simp [crossC_apply_0, crossC_apply_1, crossC_apply_2, stdBasisC]
      rw [heq]
      exact ((((hg1 1).mul (hg2 2)).sub ((hg1 2).mul (hg2 1))).smul aestronglyMeasurable_const).add
        ((((hg1 2).mul (hg2 0)).sub ((hg1 0).mul (hg2 2))).smul aestronglyMeasurable_const) |>.add
        ((((hg1 0).mul (hg2 1)).sub ((hg1 1).mul (hg2 0))).smul aestronglyMeasurable_const)
    exact (hη_wg.2.1.norm.const_mul ((3 / 2 : ℝ) * Mg)).mono' hmeas (Eventually.of_forall fun x => by
      refine (norm_crossC_le_three_halves _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hg₀_le x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (norm_nonneg (gη x)))
      linarith)
  have hint_A : IntegrableOn (fun x => (η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)) Q volume := by
    have hmeas : AEStronglyMeasurable (fun x => (η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)) (volume.restrict Q) :=
      hη_wg.1.aestronglyMeasurable.mul
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
            (hW_memQ.add ha'C_memQ).aestronglyMeasurable).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
              ha'C_memQ.aestronglyMeasurable)).congr (Eventually.of_forall fun x => by
          simp [dotVec3C, Fin.sum_univ_three]))
    exact ((hW_memQ.add ha'C_memQ).norm.integrable_mul ha'C_memQ.norm).mono' hmeas (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_01 x).1]
      calc η_cut x * ‖dotVec3C (W x + a'C x) (a'C x)‖
          ≤ 1 * (‖W x + a'C x‖ * ‖a'C x‖) :=
            mul_le_mul (hη_01 x).2 (norm_dotVec3C_le _ _) (norm_nonneg _) zero_le_one
        _ = ‖W x + a'C x‖ * ‖a'C x‖ := one_mul _)
  have hint_B : IntegrableOn (fun x => dotVec3C (W x) ((η_cut x : ℂ) • a'C x + crossC (gη x) (g₀ x))) Q volume := by
    have hF_mem : MemLp (fun x => (η_cut x : ℂ) • a'C x + crossC (gη x) (g₀ x)) 2 (volume.restrict Q) := by
      have h1 : MemLp (fun x => (η_cut x : ℂ) • a'C x) 2 (volume.restrict Q) :=
        ha'C_memQ.norm.mono' (hη_wg.1.aestronglyMeasurable.smul ha'C_memQ.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hη_01 x).1]
            calc η_cut x * ‖a'C x‖ ≤ 1 * ‖a'C x‖ := mul_le_mul_of_nonneg_right (hη_01 x).2 (norm_nonneg _)
              _ = ‖a'C x‖ := one_mul _)
      exact h1.add hcr_mem
    have hmeas : AEStronglyMeasurable (fun x => dotVec3C (W x) ((η_cut x : ℂ) • a'C x + crossC (gη x) (g₀ x)))
        (volume.restrict Q) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hW_memQ.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hF_mem.aestronglyMeasurable)).congr
        (Eventually.of_forall fun x => by simp [dotVec3C, Fin.sum_univ_three])
    exact (hW_memQ.norm.integrable_mul hF_mem.norm).mono' hmeas (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
  have hint_C : IntegrableOn (fun x => dotVec3C (W x) (crossC (gη x) (g₀ x))) Q volume := by
    have hmeas : AEStronglyMeasurable (fun x => dotVec3C (W x) (crossC (gη x) (g₀ x))) (volume.restrict Q) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hW_memQ.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hcr_mem.aestronglyMeasurable)).congr
        (Eventually.of_forall fun x => by simp [dotVec3C, Fin.sum_univ_three])
    exact (hW_memQ.norm.integrable_mul hcr_mem.norm).mono' hmeas (Eventually.of_forall fun x => norm_dotVec3C_le _ _)
  have hmaster : ((∫ x in Q, η_cut x * ‖a' x‖ ^ 2 : ℝ) : ℂ) =
      (∫ x in Q, (η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)) +
      (∫ x in Q, dotVec3C (W x) (crossC (gη x) (g₀ x))) := by
    have hio : ∫ x in Q, ((η_cut x * ‖a' x‖ ^ 2 : ℝ) : ℂ) = ((∫ x in Q, η_cut x * ‖a' x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hηa_int
    rw [← hio]
    have hint_AB : IntegrableOn (fun x =>
        (η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x) -
        dotVec3C (W x) ((η_cut x : ℂ) • a'C x + crossC (gη x) (g₀ x))) Q volume := hint_A.sub hint_B
    have hsub_eq : (∫ x in Q, ((η_cut x * ‖a' x‖ ^ 2 : ℝ) : ℂ)) =
        (∫ x in Q, (η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)) -
        (∫ x in Q, dotVec3C (W x) ((η_cut x : ℂ) • a'C x + crossC (gη x) (g₀ x))) +
        (∫ x in Q, dotVec3C (W x) (crossC (gη x) (g₀ x))) := by
      rw [← integral_sub hint_A hint_B, ← integral_add hint_AB hint_C]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [a'C]; unfold dotVec3C
      rw [norm_sq_vec, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
      push_cast; ring
    rw [hsub_eq, hcur0, sub_zero]
  have hmaster_le : ∫ x in Q, η_cut x * ‖a' x‖ ^ 2 ≤
      (∫ x in Q, ‖(η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)‖) +
      (∫ x in Q, ‖dotVec3C (W x) (crossC (gη x) (g₀ x))‖) := by
    have hnn : 0 ≤ ∫ x in Q, η_cut x * ‖a' x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (hη_01 x).1 (sq_nonneg _)
    have hnorm_eq : ‖((∫ x in Q, η_cut x * ‖a' x‖ ^ 2 : ℝ) : ℂ)‖ = ∫ x in Q, η_cut x * ‖a' x‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [← hnorm_eq, hmaster]
    exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
  have hmag_meas : AEStronglyMeasurable (fun x => Real.sqrt (magGradSq a' ψ gψ x)) (volume.restrict Q) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hmag_int.aestronglyMeasurable
  have hmag_sq_int : IntegrableOn (fun x => Real.sqrt (magGradSq a' ψ gψ x) ^ 2) Q volume :=
    hmag_int.congr (Eventually.of_forall fun x =>
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)
  have hmag_sq_val : ∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) ^ 2 = X' / s ^ 3 := by
    have heq : (fun x => Real.sqrt (magGradSq a' ψ gψ x) ^ 2) = fun x => magGradSq a' ψ gψ x :=
      funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [Q]; rw [heq, hX'_eq]; field_simp [hs.ne']
  have h3m : (3 / mbar) * Real.sqrt (X' / s ^ 3) ≤ (10 / 3 : ℝ) * Real.sqrt X' := by
    rw [Real.sqrt_div hX'_nn]
    have h1 : (3 / mbar) / Real.sqrt (s ^ 3) ≤ 10 / 3 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (pow_pos hs 3)), div_le_iff₀ hmbar_pos]
      linarith [hrt_s3_mbar]
    have hrew : 3 / mbar * (Real.sqrt X' / Real.sqrt (s ^ 3)) =
        (3 / mbar / Real.sqrt (s ^ 3)) * Real.sqrt X' := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have h6m : (6 / mbar) * Real.sqrt (X' / s ^ 3) ≤ (20 / 3 : ℝ) * Real.sqrt X' := by
    have hrew : (6 / mbar) * Real.sqrt (X' / s ^ 3) = 2 * ((3 / mbar) * Real.sqrt (X' / s ^ 3)) := by ring
    rw [hrew]; linarith
  have hTermI : ∫ x in Q, ‖(η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)‖ ≤ (11 / 30 : ℝ) * N := by
    obtain ⟨hprod_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
      (f := fun x => Real.sqrt (magGradSq a' ψ gψ x)) (g := fun x => ‖a' x‖)
      (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
      hmag_meas ha'_mem.aestronglyMeasurable.norm hmag_sq_int ha'_mem.norm.integrable_sq
    have hmono : ∫ x in Q, ‖(η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)‖ ≤
        (3 / mbar) * ∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖a' x‖ := by
      rw [← integral_const_mul]
      refine integral_mono hint_A.norm (hprod_int.const_mul _) fun x => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_01 x).1]
      by_cases hlt_ρ : ‖ψ x‖ < mbar / 3
      · rw [hη_zero_lt x hlt_ρ, zero_mul]; positivity
      · push Not at hlt_ρ
        have hWa := norm_currentVec_add_le hc0_pos (gψ := gψ) (a' := a') hlt_ρ
        have hc0_inv : c0⁻¹ = 3 / mbar := by dsimp only [c0]; field_simp [hmbar_pos.ne']
        rw [hc0_inv] at hWa
        calc η_cut x * ‖dotVec3C (W x + a'C x) (a'C x)‖
            ≤ 1 * (‖W x + a'C x‖ * ‖a'C x‖) :=
              mul_le_mul (hη_01 x).2 (norm_dotVec3C_le _ _) (norm_nonneg _) zero_le_one
          _ = ‖W x + a'C x‖ * ‖a' x‖ := by rw [one_mul]; simp [a'C, (vecToComplex 3).norm_map]
          _ ≤ (3 / mbar * Real.sqrt (magGradSq a' ψ gψ x)) * ‖a' x‖ :=
              mul_le_mul_of_nonneg_right hWa (norm_nonneg _)
          _ = 3 / mbar * (Real.sqrt (magGradSq a' ψ gψ x) * ‖a' x‖) := by ring
    calc ∫ x in Q, ‖(η_cut x : ℂ) * dotVec3C (W x + a'C x) (a'C x)‖
        ≤ (3 / mbar) * (Real.sqrt (X' / s ^ 3) * Real.sqrt N) := by
          rw [← hmag_sq_val]; exact hmono.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = ((3 / mbar) * Real.sqrt (X' / s ^ 3)) * Real.sqrt N := by ring
      _ ≤ ((10 / 3 : ℝ) * Real.sqrt X') * Real.sqrt N :=
          mul_le_mul_of_nonneg_right h3m (Real.sqrt_nonneg _)
      _ ≤ ((10 / 3 : ℝ) * ((11 / 100 : ℝ) * Real.sqrt N)) * Real.sqrt N := by gcongr
      _ = (11 / 30 : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
      _ = (11 / 30 : ℝ) * N := by rw [Real.mul_self_sqrt hN_nn]
  have hTermII : ∫ x in Q, ‖dotVec3C (W x) (crossC (gη x) (g₀ x))‖ ≤ (11 / 192 + 5 / 32 : ℝ) * N := by
    obtain ⟨hp1_int, hcs1⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
      (f := fun x => Real.sqrt (magGradSq a' ψ gψ x)) (g := fun x => ‖gη x‖)
      (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
      hmag_meas hη_wg.2.1.aestronglyMeasurable.norm hmag_sq_int hη_wg.2.1.norm.integrable_sq
    obtain ⟨hp2_int, hcs2⟩ := integral_mul_le_sqrt_mul_sqrt (Q := Q)
      (f := fun x => ‖a' x‖) (g := fun x => ‖gη x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      ha'_mem.aestronglyMeasurable.norm hη_wg.2.1.aestronglyMeasurable.norm
      ha'_mem.norm.integrable_sq hη_wg.2.1.norm.integrable_sq
    have hgη_L2 : Real.sqrt (∫ x in Q, ‖gη x‖ ^ 2) ≤ (6 / mbar) * Real.sqrt (X' / s ^ 3) := by
      have hsq : ∫ x in Q, ‖gη x‖ ^ 2 ≤ (6 / mbar) ^ 2 * (X' / s ^ 3) := by
        have h1 : ∫ x in Q, ‖gη x‖ ^ 2 ≤ ∫ x in Q, (6 / mbar) ^ 2 * ‖gρ x‖ ^ 2 :=
          integral_mono hη_wg.2.1.norm.integrable_sq (hρ_wg.2.1.norm.integrable_sq.const_mul _) fun x => by
            have h := pow_le_pow_left₀ (norm_nonneg _) (hgη_norm x) 2; rwa [mul_pow] at h
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hdiam (sq_nonneg _))
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hmono : ∫ x in Q, ‖dotVec3C (W x) (crossC (gη x) (g₀ x))‖ ≤
        ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖) +
        ((3 / 2 : ℝ) * Mg) * (∫ x in Q, ‖a' x‖ * ‖gη x‖) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hp1_int.const_mul _) (hp2_int.const_mul _)]
      refine integral_mono hint_C.norm ((hp1_int.const_mul _).add (hp2_int.const_mul _)) fun x => ?_
      change ‖dotVec3C (W x) (crossC (gη x) (g₀ x))‖ ≤
        ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖) +
        ((3 / 2 : ℝ) * Mg) * (‖a' x‖ * ‖gη x‖)
      by_cases hg0 : gη x = 0
      · have hcr0 : crossC (gη x) (g₀ x) = 0 := by
          rw [hg0]; ext j
          rcases fin3_cases' j with rfl | rfl | rfl <;>
            simp [crossC_apply_0, crossC_apply_1, crossC_apply_2]
        rw [hcr0]; simp only [dotVec3C, PiLp.zero_apply, mul_zero, add_zero, norm_zero]
        positivity
      · have hge_ρ : c0 ≤ ‖ψ x‖ := hgη_supp x hg0
        have hWa := norm_currentVec_add_le hc0_pos (gψ := gψ) (a' := a') hge_ρ
        have hc0_inv : c0⁻¹ = 3 / mbar := by dsimp only [c0]; field_simp [hmbar_pos.ne']
        rw [hc0_inv] at hWa
        have hW_tri : ‖W x‖ ≤ (3 / mbar) * Real.sqrt (magGradSq a' ψ gψ x) + ‖a' x‖ := by
          have ht := norm_add_le (W x + a'C x) (-a'C x)
          rw [add_neg_cancel_right, norm_neg] at ht
          have ha'n : ‖a'C x‖ = ‖a' x‖ := by simp [a'C, (vecToComplex 3).norm_map]
          linarith
        have hcr_bd : ‖crossC (gη x) (g₀ x)‖ ≤ (3 / 2 : ℝ) * Mg * ‖gη x‖ := by
          refine (norm_crossC_le_three_halves _ _).trans ?_
          have := mul_le_mul_of_nonneg_left (hg₀_le x)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (norm_nonneg (gη x)))
          linarith
        calc ‖dotVec3C (W x) (crossC (gη x) (g₀ x))‖
            ≤ ‖W x‖ * ‖crossC (gη x) (g₀ x)‖ := norm_dotVec3C_le _ _
          _ ≤ ((3 / mbar) * Real.sqrt (magGradSq a' ψ gψ x) + ‖a' x‖) * ((3 / 2 : ℝ) * Mg * ‖gη x‖) :=
              mul_le_mul hW_tri hcr_bd (norm_nonneg _) (by positivity)
          _ = ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖) +
              ((3 / 2 : ℝ) * Mg) * (‖a' x‖ * ‖gη x‖) := by ring
    have hIIa : ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖) ≤
        (11 / 192 : ℝ) * N := by
      have h1 : ∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖ ≤
          Real.sqrt (X' / s ^ 3) * ((6 / mbar) * Real.sqrt (X' / s ^ 3)) := by
        calc ∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖
            ≤ Real.sqrt (∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) ^ 2) *
                Real.sqrt (∫ x in Q, ‖gη x‖ ^ 2) := hcs1
          _ = Real.sqrt (X' / s ^ 3) * Real.sqrt (∫ x in Q, ‖gη x‖ ^ 2) := by rw [hmag_sq_val]
          _ ≤ Real.sqrt (X' / s ^ 3) * ((6 / mbar) * Real.sqrt (X' / s ^ 3)) :=
              mul_le_mul_of_nonneg_left hgη_L2 (Real.sqrt_nonneg _)
      calc ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (∫ x in Q, Real.sqrt (magGradSq a' ψ gψ x) * ‖gη x‖)
          ≤ ((3 / 2 : ℝ) * Mg * (3 / mbar)) * (Real.sqrt (X' / s ^ 3) * ((6 / mbar) * Real.sqrt (X' / s ^ 3))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (3 / 2 : ℝ) * Mg * ((3 / mbar) * Real.sqrt (X' / s ^ 3)) * ((6 / mbar) * Real.sqrt (X' / s ^ 3)) := by ring
        _ ≤ (3 / 2 : ℝ) * Mg * ((10 / 3 : ℝ) * Real.sqrt X') * ((20 / 3 : ℝ) * Real.sqrt X') := by gcongr
        _ = (100 / 3 : ℝ) * (Mg * Real.sqrt X') * Real.sqrt X' := by ring
        _ ≤ (100 / 3 : ℝ) * ((1 / 64 : ℝ) * Real.sqrt N) * ((11 / 100 : ℝ) * Real.sqrt N) := by gcongr
        _ = (11 / 192 : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
        _ = (11 / 192 : ℝ) * N := by rw [Real.mul_self_sqrt hN_nn]
    have hIIb : ((3 / 2 : ℝ) * Mg) * (∫ x in Q, ‖a' x‖ * ‖gη x‖) ≤ (5 / 32 : ℝ) * N := by
      have h1 : ∫ x in Q, ‖a' x‖ * ‖gη x‖ ≤ Real.sqrt N * ((6 / mbar) * Real.sqrt (X' / s ^ 3)) :=
        hcs2.trans (mul_le_mul_of_nonneg_left hgη_L2 (Real.sqrt_nonneg _))
      calc ((3 / 2 : ℝ) * Mg) * (∫ x in Q, ‖a' x‖ * ‖gη x‖)
          ≤ ((3 / 2 : ℝ) * Mg) * (Real.sqrt N * ((6 / mbar) * Real.sqrt (X' / s ^ 3))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((3 / 2 : ℝ) * Mg) * (Real.sqrt N * ((20 / 3 : ℝ) * Real.sqrt X')) := by gcongr
        _ = 10 * (Mg * Real.sqrt X') * Real.sqrt N := by ring
        _ ≤ 10 * ((1 / 64 : ℝ) * Real.sqrt N) * Real.sqrt N := by gcongr
        _ = (5 / 32 : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
        _ = (5 / 32 : ℝ) * N := by rw [Real.mul_self_sqrt hN_nn]
    linarith
  linarith

/-- **Paper I, Proposition 7.9 (`prop:floor`, Universal Magnetic Floor on `Q_s = openOriginCube s`)**:
For any `C¹` real vector field `a` on `Q_s` with Helmholtz decomposition `a = a' + ∇χ` (`a' ⊥ ∇H¹(Q_s)`),
`κ ≥ 1`, `0 < η ≤ 1`, and curl-concentration bound
`√(∫_{Q_s} ‖curl a‖²) ≤ κ * √(∫_{Q_s} ‖a'‖²) / s`, we have:
`(1 - η) * min (∫_{Q_s} ‖a'‖²) (neumannFloorConst * η * s / κ) ≤ s³ * E0Neumann (openOriginCube s) a`. -/
theorem paperI_proposition_7_9_floor_origin {s η κ : ℝ} (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1)
    (hκ : 1 ≤ κ) {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    {χ : Vec3 → ℝ} {gχ a' : Vec3 → Vec3}
    (ha'_mem : MemLp a' 2 (volume.restrict (openOriginCube s)))
    (hχ_wg : HasWeakGradOn (openOriginCube s) (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)))
    (ha_split : a =ᵐ[volume.restrict (openOriginCube s)] fun x => a' x + gχ x)
    (hortho : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ x in openOriginCube s, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0)
    (hkappa : Real.sqrt (∫ x in openOriginCube s, ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) ≤
      κ * Real.sqrt (∫ x in openOriginCube s, ‖a' x‖ ^ 2) / s) :
    (1 - η) * min (∫ x in openOriginCube s, ‖a' x‖ ^ 2) (neumannFloorConst * η * s / κ) ≤
      s ^ 3 * E0Neumann (openOriginCube s) a := by
  let Q := openOriginCube s
  let cQ : Vec3 := WithLp.toLp 2 fun _ => s / 2
  have hQ_eq : openCube cQ s = Q := by
    ext x; simp only [Q, cQ, openCube, openCubeD, openOriginCube, openOriginCubeD, openBox,
      mem_ofPred_eq, mem_Ioo]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  have hcl : IsCompact (closure Q) := by
    have hsub : Q ⊆ closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s) :=
      fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
    exact (isCompact_closedBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => s)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isClosed_closedBox _ _))
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  set N : ℝ := ∫ x in Q, ‖a' x‖ ^ 2
  have hN_nn : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  -- Case 0: `N = 0`.
  by_cases hN0 : N = 0
  · have hmin_le : min N (neumannFloorConst * η * s / κ) ≤ 0 := by rw [hN0]; exact min_le_left _ _
    have hL_le : (1 - η) * min N (neumannFloorConst * η * s / κ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hmin_le
    have hR_nn : 0 ≤ s ^ 3 * E0Neumann Q a := mul_nonneg (pow_nonneg hs.le 3) (E0Neumann_nonneg Q a)
    linarith
  have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
  -- Unpack `L⁶`/`L³` bounds (Lemma 7.4) and exact gauge invariance `E0Neumann Q a = E0Neumann Q a'`.
  obtain ⟨ha'_mem6, hL6, hL3⟩ := paperI_lemma_7_4_L6_origin hs ha_cd ha'_mem hχ_wg ha_split hortho
  have ha_mem3 : MemLp a 3 (volume.restrict Q) := by
    obtain ⟨Ma, hMa⟩ := hcl.exists_bound_of_continuousOn ha_cd.continuous.continuousOn
    exact MemLp.of_bound ha_cd.continuous.aestronglyMeasurable Ma
      (ae_restrict_of_forall_mem (measurableSet_openBox _ _) fun x hx => hMa x (subset_closure hx))
  have ha'_mem3 : MemLp a' 3 (volume.restrict Q) := ha'_mem6.mono_exponent (by norm_num)
  have hgχ_mem3 : MemLp gχ 3 (volume.restrict Q) := by
    have hae : gχ =ᵐ[volume.restrict Q] fun x => a x - a' x := by
      filter_upwards [ha_split] with x hx; rw [hx]; abel
    exact (ha_mem3.sub ha'_mem3).ae_eq hae.symm
  have hgauge : E0Neumann Q a = E0Neumann Q a' := by
    change HasWeakGradOn Q (fun x => (χ x : ℂ)) (fun x => vecToComplex 3 (gχ x)) at hχ_wg
    change a =ᵐ[volume.restrict Q] fun x => a' x + gχ x at ha_split
    rw [← hQ_eq] at ha_mem3 ha'_mem3 hgχ_mem3 hχ_wg ha_split ⊢
    exact E0Neumann_gauge_invariant hs ha_mem3 ha'_mem3 hgχ_mem3 hχ_wg ha_split
  -- Split at threshold `N_1 := η * s / (16 * S_*³ * κ)`.
  set Sstar : ℝ := cubeSobolevPoincareConst
  have hS_pos : 0 < Sstar := cubeSobolevPoincareConst_pos
  set N1 : ℝ := η * s / (16 * Sstar ^ 3 * κ)
  by_cases hweak : N ≤ N1
  · -- **Case 1 (Weak fields `N ≤ N_1`)**: apply Lemma 7.5 (`paperI_lemma_7_5_weakfloor`)!
    have hL6_bound : (∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤ 2 * Sstar * (κ * Real.sqrt N / s) :=
      hL6.trans (mul_le_mul_of_nonneg_left hkappa (by positivity))
    have hL3_bound : (∫ x in Q, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤ 2 * Sstar * κ * N / s := by
      calc (∫ x in Q, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3)
          ≤ Real.sqrt N * (∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) := hL3
        _ ≤ Real.sqrt N * (2 * Sstar * (κ * Real.sqrt N / s)) :=
            mul_le_mul_of_nonneg_left hL6_bound (Real.sqrt_nonneg _)
        _ = 2 * Sstar * κ * (Real.sqrt N * Real.sqrt N) / s := by ring
        _ = 2 * Sstar * κ * N / s := by rw [Real.mul_self_sqrt hN_pos.le]
    have hsmall : Sstar ^ 2 * (∫ x in Q, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3) ≤ η / 8 := by
      calc Sstar ^ 2 * (∫ x in Q, ‖a' x‖ ^ 3) ^ ((2 : ℝ) / 3)
          ≤ Sstar ^ 2 * (2 * Sstar * κ * N / s) := mul_le_mul_of_nonneg_left hL3_bound (sq_nonneg _)
        _ = (2 * Sstar ^ 3 * κ / s) * N := by ring
        _ ≤ (2 * Sstar ^ 3 * κ / s) * N1 := mul_le_mul_of_nonneg_left hweak (by positivity)
        _ = η / 8 := by dsimp only [N1]; field_simp [hs.ne', hS_pos.ne', hκ_pos.ne']; ring
    have hwf : (1 - η) * (N / s ^ 3) ≤ E0Neumann Q a' := by
      have horthoQ : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
          HasWeakGradOn Q u gu → ∫ x in Q, ∑ i : Fin 3, (a' x i : ℂ) * gu x i = 0 := hortho
      rw [← hQ_eq] at ha'_mem3 horthoQ hsmall
      have hwf' := paperI_lemma_7_5_weakfloor cQ hs hη hη1 ha'_mem3 horthoQ hsmall
      rwa [hQ_eq] at hwf'
    rw [← hgauge] at hwf
    have hmul := mul_le_mul_of_nonneg_left hwf (pow_nonneg hs.le 3)
    have hcancel : s ^ 3 * ((1 - η) * (N / s ^ 3)) = (1 - η) * N := by field_simp [hs.ne']
    rw [hcancel] at hmul
    exact (mul_le_mul_of_nonneg_left (min_le_left N _) (by linarith)).trans hmul
  · -- **Case 2 (Large fields `N > N_1`)**: prove `neumannFloorConst * η * s / κ ≤ s³ * E0Neumann Q a` by contradiction!
    push Not at hweak
    suffices hfloor : neumannFloorConst * η * s / κ ≤ s ^ 3 * E0Neumann Q a by
      calc (1 - η) * min N (neumannFloorConst * η * s / κ)
          ≤ 1 * min N (neumannFloorConst * η * s / κ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_min hN_nn (by have := neumannFloorConst_pos; positivity))
        _ = min N (neumannFloorConst * η * s / κ) := one_mul _
        _ ≤ neumannFloorConst * η * s / κ := min_le_right _ _
        _ ≤ s ^ 3 * E0Neumann Q a := hfloor
    by_contra hlt
    push Not at hlt
    -- Extract a normalized trial function `(ψ, gψ)` in `H¹(Q)` with `X' := s³ ∫_Q |(∇ + i a') ψ|² < c_* η s / κ`!
    rw [hgauge] at hlt
    have hE_lt : E0Neumann Q a' < (neumannFloorConst * η * s / κ) / s ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hs 3)]; linarith
    have hne_set : { E : ℝ | ∃ (v : Vec3 → ℂ) (gv : Vec3 → Vec3C),
        HasWeakGradOn Q v gv ∧ (∫ x in Q, ‖v x‖ ^ 2 = 1) ∧
        Integrable (magGradSq a' v gv) (volume.restrict Q) ∧
        E = ∫ x in Q, magGradSq a' v gv x }.Nonempty := by
      set k0 : ℝ := (Real.sqrt (s ^ 3))⁻¹
      have hk0_pos : 0 < k0 := inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hs 3))
      have hk0_sq : k0 ^ 2 = (s ^ 3)⁻¹ := by simp only [k0, inv_pow, Real.sq_sqrt (pow_pos hs 3).le]
      let v0 : Vec3 → ℂ := fun _ => (k0 : ℂ)
      have hv0 : HasWeakGradOn Q v0 0 := by
        have h0 := (HasWeakGradOn.zero Q).sub_const_of_volume_lt_top (isOpen_openOriginCube s)
          (volume_openBox_lt_top _ _) (-(k0 : ℂ))
        simpa only [Pi.zero_apply, zero_sub, neg_neg] using h0
      have hnorm0 : ∫ x in Q, ‖v0 x‖ ^ 2 = 1 := by
        have hpt : (fun x : Vec3 => ‖v0 x‖ ^ 2) = fun _ => k0 ^ 2 := by
          ext x; simp only [v0, Complex.norm_real, Real.norm_of_nonneg hk0_pos.le]
        rw [hpt, setIntegral_const, smul_eq_mul, Measure.real, volume_openOriginCube hs.le,
          ENNReal.toReal_ofReal (pow_nonneg hs.le 3), hk0_sq, mul_inv_cancel₀ (pow_pos hs 3).ne']
      have hint0 : Integrable (magGradSq a' v0 0) (volume.restrict Q) := by
        rw [← hQ_eq] at ha'_mem3 hv0 ⊢
        exact integrable_magGradSq_of_memLp_three hs ha'_mem3 hv0
      exact ⟨∫ x in Q, magGradSq a' v0 0 x, v0, 0, hv0, hnorm0, hint0, rfl⟩
    rw [E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openOriginCube s) a', csInf_lt_iff
      (by refine ⟨0, ?_⟩; rintro E ⟨v, gv, -, -, -, rfl⟩; exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hne_set] at hE_lt
    obtain ⟨E, ⟨ψ, gψ, hψ, hψ_norm, hmag_int, rfl⟩, hE_bd⟩ := hE_lt
    set X' : ℝ := s ^ 3 * ∫ x in Q, magGradSq a' ψ gψ x
    have hX'_nn : 0 ≤ X' := mul_nonneg (pow_nonneg hs.le 3)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hX'_lt : X' < neumannFloorConst * η * s / κ := by
      rw [lt_div_iff₀ (pow_pos hs 3)] at hE_bd; dsimp only [X']; linarith
    have hX'_S : X' < (9 / (12800 * Sstar ^ 3)) * (η * s / κ) := by
      have hc1 : neumannFloorConst ≤ 9 / (12800 * Sstar ^ 3) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ η * s / κ)
      linarith [show neumannFloorConst * η * s / κ = neumannFloorConst * (η * s / κ) by ring]
    have hX'_CA : X' < (1 / (36864 * agmonCA)) * (η * s / κ) := by
      have hc2 : neumannFloorConst ≤ 1 / (36864 * agmonCA) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ η * s / κ)
      linarith [show neumannFloorConst * η * s / κ = neumannFloorConst * (η * s / κ) by ring]
    have hX'_div_N : X' ≤ (9 / 800 : ℝ) * N := by
      have h1 : (9 / (12800 * Sstar ^ 3)) * (η * s / κ) = (9 / 800 : ℝ) * N1 := by
        dsimp only [N1]; field_simp [hS_pos.ne', hκ_pos.ne']; ring
      linarith
    have hrtX'_le : Real.sqrt X' ≤ (11 / 100 : ℝ) * Real.sqrt N := by
      have hsq : X' ≤ ((11 / 100 : ℝ) * Real.sqrt N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hN_nn]
        have : (9 / 800 : ℝ) ≤ (11 / 100 : ℝ) ^ 2 := by norm_num
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    -- **Step 1**: Modulus `ρ := ‖ψ‖ ∈ H¹(Q)` with diamagnetic bound `∫_Q ‖gρ‖² ≤ X' / s³`,
    -- and mean `m̄ := s⁻³ ∫_Q ρ` satisfying `s³ m̄² ≥ 15 / 16 ≥ (9 / 10)²`!
    let ρ : Vec3 → ℝ := fun x => ‖ψ x‖
    have hρ_wg := HasWeakGradOn.norm_abs (isOpen_openOriginCube s) hψ
    let gρ : Vec3 → Vec3C := fun x =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
        if ψ x = 0 then 0 else ((⟪ψ x, gψ x i⟫_ℝ / ‖ψ x‖ : ℝ) : ℂ)
    have hdiam : ∫ x in Q, ‖gρ x‖ ^ 2 ≤ X' / s ^ 3 := by
      have h1 := diamagnetic_integral_le (isOpen_openOriginCube s) hψ a' hmag_int
      have hae := hρ_wg.weakGradOn_ae_eq (isOpen_openOriginCube s)
      have heq : ∫ x in Q, ‖gρ x‖ ^ 2 = ∫ x in Q, ‖weakGradOn Q (fun y => (ρ y : ℂ)) x‖ ^ 2 :=
        integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]
      change ∫ x in Q, ‖weakGradOn Q (fun y => (ρ y : ℂ)) x‖ ^ 2 ≤ ∫ x in Q, magGradSq a' ψ gψ x at h1
      refine h1.trans_eq ?_
      dsimp only [X']; field_simp [hs.ne']
    set mbar : ℝ := (s ^ 3)⁻¹ * ∫ x in Q, ρ x
    have hmbar_nn : 0 ≤ mbar := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    have hρ_int1 : IntegrableOn ρ Q volume := memLp_one_iff_integrable.mp (hψ.1.norm.mono_exponent one_le_two)
    have hmeanC : ((s ^ 3)⁻¹ : ℝ) • ∫ x in Q, (ρ x : ℂ) = (mbar : ℂ) := by
      have hio : ∫ x in Q, (ρ x : ℂ) = ((∫ x in Q, ρ x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hρ_int1
      rw [hio, Complex.real_smul, ← Complex.ofReal_mul]
    have hpoinc_ρ : ∫ x in Q, (ρ x - mbar) ^ 2 ≤ X' / (Real.pi ^ 2 * s) := by
      have hp := poincare_openOriginCubeD hs hρ_wg
      change ∫ x in Q, ‖(ρ x : ℂ) - ((s ^ 3)⁻¹ : ℝ) • ∫ y in Q, (ρ y : ℂ)‖ ^ 2 ≤
          (s / Real.pi) ^ 2 * ∫ x in Q, ‖gρ x‖ ^ 2 at hp
      rw [hmeanC] at hp
      have hpt : (fun x => ‖(ρ x : ℂ) - (mbar : ℂ)‖ ^ 2) = fun x => (ρ x - mbar) ^ 2 := by
        ext x; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hpt] at hp
      calc ∫ x in Q, (ρ x - mbar) ^ 2
          ≤ (s / Real.pi) ^ 2 * ∫ x in Q, ‖gρ x‖ ^ 2 := hp
        _ ≤ (s / Real.pi) ^ 2 * (X' / s ^ 3) := mul_le_mul_of_nonneg_left hdiam (sq_nonneg _)
        _ = X' / (Real.pi ^ 2 * s) := by field_simp [hs.ne', Real.pi_pos.ne']
    have hvar_small : ∫ x in Q, (ρ x - mbar) ^ 2 ≤ 1 / 16 := by
      have hpi_le : (1 / Real.pi) ^ 3 ≤ Sstar ^ 3 :=
        pow_le_pow_left₀ (by positivity) inv_pi_le_cubeSobolevPoincareConst 3
      have hS3 : (Sstar ^ 3)⁻¹ ≤ Real.pi ^ 3 := by
        rw [inv_le_comm₀ (pow_pos hS_pos 3) (pow_pos Real.pi_pos 3), ← one_div, ← one_div_pow]
        exact hpi_le
      have hηκ : η / κ ≤ 1 := by rw [div_le_one hκ_pos]; linarith
      have hX_s : X' / (Real.pi ^ 2 * s) ≤ 9 * Real.pi / 12800 := by
        have h1 : X' / (Real.pi ^ 2 * s) ≤ (9 / (12800 * Sstar ^ 3)) * (η * s / κ) / (Real.pi ^ 2 * s) :=
          div_le_div_of_nonneg_right hX'_S.le (by positivity)
        have h2 : (9 / (12800 * Sstar ^ 3)) * (η * s / κ) / (Real.pi ^ 2 * s) =
            (9 / 12800) * (Sstar ^ 3)⁻¹ * (Real.pi ^ 2)⁻¹ * (η / κ) := by
          field_simp [hs.ne', hS_pos.ne', hκ_pos.ne', Real.pi_pos.ne']
        rw [h2] at h1
        have h3 : (9 / 12800 : ℝ) * (Sstar ^ 3)⁻¹ * (Real.pi ^ 2)⁻¹ * (η / κ) ≤
            (9 / 12800 : ℝ) * Real.pi ^ 3 * (Real.pi ^ 2)⁻¹ * 1 := by
          gcongr
        have h4 : (9 / 12800 : ℝ) * Real.pi ^ 3 * (Real.pi ^ 2)⁻¹ * 1 = 9 * Real.pi / 12800 := by
          field_simp [Real.pi_pos.ne']
        linarith
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      linarith
    -- Pythagoras for `ρ`: `s³ m̄² + ∫_Q (ρ - m̄)² = ∫_Q ρ² = 1`, hence `s³ m̄² ≥ 15/16 ≥ 81/100`!
    have hmbar_lb : (81 / 100 : ℝ) ≤ s ^ 3 * mbar ^ 2 := by
      have hpyth : s ^ 3 * mbar ^ 2 + ∫ x in Q, (ρ x - mbar) ^ 2 = 1 := by
        have hpt : (fun x => ρ x ^ 2) = fun x => mbar ^ 2 + 2 * mbar * (ρ x - mbar) + (ρ x - mbar) ^ 2 := by
          ext x; ring
        have hvar_int : IntegrableOn (fun x => (ρ x - mbar) ^ 2) Q volume := by
          have h := (hρ_wg.1.sub (memLp_const (mbar : ℂ))).norm.integrable_sq
          exact h.congr (Eventually.of_forall fun x => by
            dsimp only [Pi.sub_apply, ρ]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs])
        have hmean_zero : ∫ x in Q, (ρ x - mbar) = 0 := by
          rw [integral_sub hρ_int1 (integrable_const mbar), setIntegral_const, smul_eq_mul, Measure.real,
            volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3)]
          dsimp only [mbar]; field_simp [hs.ne']; ring
        have hlin_int : IntegrableOn (fun x => 2 * mbar * (ρ x - mbar)) Q volume :=
          (hρ_int1.sub (integrable_const mbar)).const_mul _
        have h12 : IntegrableOn (fun x => mbar ^ 2 + 2 * mbar * (ρ x - mbar)) Q volume :=
          (integrable_const (mbar ^ 2)).add hlin_int
        have h1 : ∫ x in Q, ρ x ^ 2 = 1 := hψ_norm
        rw [hpt, integral_add h12 hvar_int,
          integral_add (integrable_const (mbar ^ 2)) hlin_int, integral_const_mul, hmean_zero,
          mul_zero, add_zero, setIntegral_const, smul_eq_mul, Measure.real,
          volume_openOriginCube hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3)] at h1
        exact h1
      linarith
    have hmbar_pos : 0 < mbar := by
      by_contra h0; push Not at h0
      have hm0 : mbar = 0 := le_antisymm h0 hmbar_nn
      rw [hm0] at hmbar_lb; norm_num at hmbar_lb
    have hrt_s3_mbar : (9 / 10 : ℝ) ≤ Real.sqrt (s ^ 3) * mbar := by
      have hsq : (9 / 10 : ℝ) ^ 2 ≤ (Real.sqrt (s ^ 3) * mbar) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hs.le 3)]; linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (s ^ 3)) hmbar_pos.le]
    have hinv_mbar : mbar⁻¹ ≤ (10 / 9 : ℝ) * Real.sqrt (s ^ 3) := by
      rw [inv_le_iff_one_le_mul₀ hmbar_pos]
      have : (10 / 9 : ℝ) * (Real.sqrt (s ^ 3) * mbar) ≥ 1 := by linarith
      linarith
    -- **Step 2 & Step 3**: Define piecewise-linear amplitude cutoff `η_cut = 1 - ζ ∈ H¹(Q)`!
    let u1 : Vec3 → ℝ := fun x => 3 - (6 / mbar) * ρ x
    let u2 : Vec3 → ℝ := fun x => max (u1 x) 0
    let u3 : Vec3 → ℝ := fun x => 1 - u2 x
    let η_cut : Vec3 → ℝ := fun x => max (u3 x) 0
    let ζ : Vec3 → ℝ := fun x => 1 - η_cut x
    have hη_01 : ∀ x, 0 ≤ η_cut x ∧ η_cut x ≤ 1 := fun x =>
      ⟨le_max_right _ _, max_le (by dsimp only [u3, u2]; linarith [le_max_right (u1 x) 0]) zero_le_one⟩
    have hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x => ⟨by linarith [(hη_01 x).2], by linarith [(hη_01 x).1]⟩
    have hη_zero_lt : ∀ x, ρ x < mbar / 3 → η_cut x = 0 := fun x hx => by
      have hu1 : 1 < u1 x := by
        dsimp only [u1]
        have h1 : (6 / mbar) * ρ x < (6 / mbar) * (mbar / 3) :=
          mul_lt_mul_of_pos_left hx (by positivity)
        have h2 : (6 / mbar) * (mbar / 3) = 2 := by field_simp [hmbar_pos.ne']; ring
        linarith
      have hu2 : 1 < u2 x := lt_of_lt_of_le hu1 (le_max_left _ _)
      exact max_eq_right (by dsimp only [u3]; linarith)
    have hζ_zero_ge : ∀ x, mbar / 2 ≤ ρ x → ζ x = 0 := fun x hx => by
      have hu1 : u1 x ≤ 0 := by
        dsimp only [u1]
        have h1 : (6 / mbar) * (mbar / 2) ≤ (6 / mbar) * ρ x :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        have h2 : (6 / mbar) * (mbar / 2) = 3 := by field_simp [hmbar_pos.ne']; ring
        linarith
      have hu2 : u2 x = 0 := max_eq_right hu1
      have hη1' : η_cut x = 1 := by simp [η_cut, u3, hu2]
      simp [ζ, hη1']
    -- Weak gradient of `η_cut` via TWO applications of `HasWeakGradOn.posPart`!
    have hu1_wg : HasWeakGradOn Q (fun x => (u1 x : ℂ)) (fun x => ((-(6 / mbar) : ℝ) : ℂ) • gρ x) := by
      have hsc := hρ_wg.smul ((-(6 / mbar) : ℝ) : ℂ)
      have hadd := hsc.sub_const_of_volume_lt_top (isOpen_openOriginCube s) (volume_openBox_lt_top _ _) (-3 : ℂ)
      refine hadd.congr_ae (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
      simp only [u1, ρ, Pi.smul_apply, smul_eq_mul, sub_neg_eq_add]; push_cast; ring
    have hu2_wg : HasWeakGradOn Q (fun x => (u2 x : ℂ))
        (fun x => if 0 < u1 x then ((-(6 / mbar) : ℝ) : ℂ) • gρ x else 0) :=
      HasWeakGradOn.posPart (isOpen_openOriginCube s) hu1_wg
    have hu3_wg : HasWeakGradOn Q (fun x => (u3 x : ℂ))
        (fun x => -(if 0 < u1 x then ((-(6 / mbar) : ℝ) : ℂ) • gρ x else 0)) := by
      have h1 := hu2_wg.neg.sub_const_of_volume_lt_top (isOpen_openOriginCube s) (volume_openBox_lt_top _ _) (-1 : ℂ)
      refine h1.congr_ae (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
      simp only [u3, Pi.neg_apply, sub_neg_eq_add]; push_cast; ring
    let gη : Vec3 → Vec3C := fun x =>
      if 0 < u3 x then -(if 0 < u1 x then ((-(6 / mbar) : ℝ) : ℂ) • gρ x else 0) else 0
    have hη_wg : HasWeakGradOn Q (fun x => (η_cut x : ℂ)) gη :=
      HasWeakGradOn.posPart (isOpen_openOriginCube s) hu3_wg
    have hgη_norm : ∀ x, ‖gη x‖ ≤ (6 / mbar) * ‖gρ x‖ := fun x => by
      dsimp only [gη]
      split_ifs
      · rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 6 / mbar)]
      · simp; positivity
      · simp; positivity
    have hgη_supp : ∀ x, gη x ≠ 0 → mbar / 3 ≤ ρ x := fun x hx => by
      by_contra hlt_ρ; push Not at hlt_ρ
      apply hx; dsimp only [gη]
      have hu1 : 1 < u1 x := by
        dsimp only [u1]
        have h1 : (6 / mbar) * ρ x < (6 / mbar) * (mbar / 3) := mul_lt_mul_of_pos_left hlt_ρ (by positivity)
        have h2 : (6 / mbar) * (mbar / 3) = 2 := by field_simp [hmbar_pos.ne']; ring
        linarith
      have hu3 : ¬(0 < u3 x) := by dsimp only [u3, u2]; linarith [le_max_left (u1 x) 0]
      simp [hu3]
    -- Sobolev–Poincaré + Hölder: `∫_Q ζ * ‖a'‖² ≤ (1/4) * N`, so `∫_Q η_cut * ‖a'‖² ≥ (3/4) * N`!
    have hρ_cube : HasWeakGradOn (openCube cQ s) (fun x => (ρ x : ℂ)) gρ := by
      change HasWeakGradOn Q (fun x => (ρ x : ℂ)) gρ at hρ_wg
      rwa [hQ_eq]
    obtain ⟨hρ6, hsp_ρ⟩ := sobolev_poincare_openCube hs hρ_cube
    rw [hQ_eq] at hρ6 hsp_ρ
    rw [hmeanC] at hsp_ρ
    have hζ_le_N : ∫ x in Q, ζ x * ‖a' x‖ ^ 2 ≤ (1 / 4 : ℝ) * N := by
      have hζ_meas : AEStronglyMeasurable ζ (volume.restrict Q) :=
        aestronglyMeasurable_const.sub (Complex.reCLM.continuous.comp_aestronglyMeasurable hη_wg.1.aestronglyMeasurable)
      have hL6' : (∫ x in Q, ‖a' x‖ ^ 6) ^ ((1 : ℝ) / 6) ≤ 2 * Sstar * (κ * Real.sqrt N / s) :=
        hL6.trans (mul_le_mul_of_nonneg_left hkappa (by positivity))
      exact floor_step3_zeta_bound hs hη1 hκ_pos hmbar_pos hX'_nn hX'_S hinv_mbar
        ha'_mem ha'_mem6 hρ6 hζ_meas hζ_01 hζ_zero_ge hdiam hsp_ρ hL6'
    have hη_a'_ge : (3 / 4 : ℝ) * N ≤ ∫ x in Q, η_cut x * ‖a' x‖ ^ 2 := by
      have hη_meas : AEStronglyMeasurable η_cut (volume.restrict Q) :=
        Complex.reCLM.continuous.comp_aestronglyMeasurable hη_wg.1.aestronglyMeasurable
      have hζ_meas : AEStronglyMeasurable ζ (volume.restrict Q) := aestronglyMeasurable_const.sub hη_meas
      have hηa_int : IntegrableOn (fun x => η_cut x * ‖a' x‖ ^ 2) Q volume := by
        refine ha'_mem.norm.integrable_sq.mono' (hη_meas.mul (ha'_mem.aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hη_01 x).1 (sq_nonneg _))]
        calc η_cut x * ‖a' x‖ ^ 2 ≤ 1 * ‖a' x‖ ^ 2 := mul_le_mul_of_nonneg_right (hη_01 x).2 (sq_nonneg _)
          _ = ‖a' x‖ ^ 2 := one_mul _
      have hζa_int : IntegrableOn (fun x => ζ x * ‖a' x‖ ^ 2) Q volume := by
        refine ha'_mem.norm.integrable_sq.mono' (hζ_meas.mul (ha'_mem.aestronglyMeasurable.norm.pow 2))
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hζ_01 x).1 (sq_nonneg _))]
        calc ζ x * ‖a' x‖ ^ 2 ≤ 1 * ‖a' x‖ ^ 2 := mul_le_mul_of_nonneg_right (hζ_01 x).2 (sq_nonneg _)
          _ = ‖a' x‖ ^ 2 := one_mul _
      have hsum : (∫ x in Q, η_cut x * ‖a' x‖ ^ 2) + (∫ x in Q, ζ x * ‖a' x‖ ^ 2) = N := by
        rw [← integral_add hηa_int hζa_int]
        refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only [ζ]; ring)
      linarith
    -- **Step 4 & Step 5**: Apply Lemma 7.8 (`paperI_lemma_7_8_current_dual`) + `floor_step5_upper_bound`!
    have hc0_pos : 0 < mbar / 3 := by positivity
    have hcur0 := paperI_lemma_7_8_current_dual hs hc0_pos hψ hη_wg hη_01
      (Eventually.of_forall fun x hx => hη_zero_lt x hx) ha_cd ha'_mem hχ_wg ha_split hortho
    obtain ⟨hcont_g₀, _, _, hAgmon_g₀, _, _, _, _⟩ :=
      paperI_dualField_bridge_origin hs ha_cd ha'_mem hχ_wg ha_split hortho
    have hη_a'_le : ∫ x in Q, η_cut x * ‖a' x‖ ^ 2 ≤ (11 / 30 + (11 / 192 + 5 / 32) : ℝ) * N :=
      floor_step5_upper_bound hs hη1 hκ_pos hmbar_pos hX'_nn hX'_CA hrt_s3_mbar
        ha'_mem hψ hρ_wg hη_wg hη_01 hη_zero_lt hgη_norm hgη_supp
        hmag_int rfl hdiam hrtX'_le hkappa hcont_g₀ hAgmon_g₀ hcur0
    -- Strict contradiction: `(3/4) N ≤ (557/960) N` with `N > 0`!
    linarith

/-- Translation invariance of `E0Neumann`: `E0Neumann (openCube c s) a = E0Neumann (openOriginCube s) (fun y => a (y + shiftOrigin c s))`. -/
lemma E0Neumann_openCube_eq_openOriginCube (c : Vec3) (s : ℝ) (a : Vec3 → Vec3) :
    E0Neumann (openCube c s) a =
      E0Neumann (openOriginCube s) (fun y => a (y + shiftOrigin c s)) := by
  let x0 := shiftOrigin c s
  rw [E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openCube c s) a,
    E0Neumann_eq_sInf_hasWeakGradOn (isOpen_openOriginCube s) (fun y => a (y + x0))]
  have hmp : MeasurePreserving (fun y : Vec3 => y + x0)
      (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
    rw [← preimage_add_shiftOrigin_openCube c s]
    exact (measurePreserving_add_right volume x0).restrict_preimage_emb
      (MeasurableEquiv.addRight x0).measurableEmbedding (openCube c s)
  have hmp_inv : MeasurePreserving (fun x : Vec3 => x - x0)
      (volume.restrict (openCube c s)) (volume.restrict (openOriginCube s)) := by
    have h1 : MeasurePreserving (fun x : Vec3 => x + (-x0)) volume volume :=
      measurePreserving_add_right volume (-x0)
    have h2 : (fun x : Vec3 => x - x0) = fun x => x + (-x0) := by ext x; simp [sub_eq_add_neg]
    rw [h2, ← preimage_sub_shiftOrigin_openOriginCube c s]
    have hpre2 : (fun x : Vec3 => x + (-x0)) ⁻¹' openOriginCube s =
        (fun x : Vec3 => x - x0) ⁻¹' openOriginCube s := by rw [h2]
    rw [← hpre2]
    exact h1.restrict_preimage_emb (MeasurableEquiv.addRight (-x0)).measurableEmbedding (openOriginCube s)
  congr 1; ext E; constructor
  · rintro ⟨v, gv, hv, hnorm, hint, rfl⟩
    refine ⟨fun y => v (y + x0), fun y => gv (y + x0),
      (hasWeakGradOn_openCube_iff_shift c s).1 hv,
      by dsimp only [x0]; rwa [← setIntegral_openCube_eq_openOriginCube c s (fun x => ‖v x‖ ^ 2)],
      (hmp.integrable_comp_emb (MeasurableEquiv.addRight x0).measurableEmbedding).mpr hint,
      setIntegral_openCube_eq_openOriginCube c s _⟩
  · rintro ⟨u, gu, hu, hnorm, hint, rfl⟩
    have hv : HasWeakGradOn (openCube c s) (fun x => u (x - x0)) (fun x => gu (x - x0)) := by
      rw [hasWeakGradOn_openCube_iff_shift c s]
      simpa only [x0, add_sub_cancel_right] using hu
    have hnorm' : ∫ x in openCube c s, ‖u (x - x0)‖ ^ 2 = 1 := by
      rw [setIntegral_openCube_eq_openOriginCube c s]; simpa only [x0, add_sub_cancel_right] using hnorm
    have hint' : Integrable (magGradSq a (fun x => u (x - x0)) (fun x => gu (x - x0)))
        (volume.restrict (openCube c s)) := by
      have hc := (hmp_inv.integrable_comp_emb (MeasurableEquiv.subRight x0).measurableEmbedding).mpr hint
      exact hc.congr (Eventually.of_forall fun x => by dsimp only [Function.comp_apply, magGradSq]; simp)
    refine ⟨fun x => u (x - x0), fun x => gu (x - x0), hv, hnorm', hint', ?_⟩
    rw [setIntegral_openCube_eq_openOriginCube c s]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y _ => by simp [magGradSq, x0]

/-- **Paper I, Proposition 7.9 (`prop:floor`, Universal Magnetic Floor on ANY Open Cube `Q = openCubeD c s`)**:
Directly stated in terms of `u'_Q = ‖divFreeProjCube c hs (haC_mem.toLp _)‖²`, with zero manual
Helmholtz decomposition required by downstream callers! -/
theorem paperI_proposition_7_9_floor (c : Vec3) {s η κ : ℝ} (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1)
    (hκ : 1 ≤ κ) {a : Vec3 → Vec3} (ha_cd : ContDiff ℝ 1 a)
    (haC_mem : MemLp (fun x => vecToComplex 3 (a x)) 2 (volume.restrict (openCubeD c s)))
    (hkappa : Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) ≤
      κ * ‖divFreeProjCube c hs (haC_mem.toLp _)‖ / s) :
    (1 - η) * min (‖divFreeProjCube c hs (haC_mem.toLp _)‖ ^ 2) (neumannFloorConst * η * s / κ) ≤
      s ^ 3 * E0Neumann (openCubeD c s) a := by
  let x0 := shiftOrigin c s
  obtain ⟨χ, gχ, a', ha'_mem, _, hχ_wg, ha_split, hortho, ha'_u', _, _, _, _⟩ :=
    paperI_reflection_and_L6_cube c hs ha_cd
  have ha'_eq : ∫ x in openCube c s, ‖a' x‖ ^ 2 = ‖divFreeProjCube c hs (haC_mem.toLp _)‖ ^ 2 :=
    ha'_u' haC_mem
  let a0 : Vec3 → Vec3 := fun y => a (y + x0)
  let χ0 : Vec3 → ℝ := fun y => χ (y + x0)
  let gχ0 : Vec3 → Vec3 := fun y => gχ (y + x0)
  let a'0 : Vec3 → Vec3 := fun y => a' (y + x0)
  have ha0_cd : ContDiff ℝ 1 a0 := ha_cd.comp (contDiff_id.add contDiff_const)
  have ha'0_mem : MemLp a'0 2 (volume.restrict (openOriginCube s)) :=
    (memLp_openCube_iff_shift c s).1 ha'_mem
  have hχ0_wg : HasWeakGradOn (openOriginCube s) (fun y => (χ0 y : ℂ)) (fun y => vecToComplex 3 (gχ0 y)) :=
    (hasWeakGradOn_openCube_iff_shift c s).1 hχ_wg
  have ha0_split : a0 =ᵐ[volume.restrict (openOriginCube s)] fun y => a'0 y + gχ0 y := by
    have hmp : MeasurePreserving (fun y : Vec3 => y + x0)
        (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
      rw [← preimage_add_shiftOrigin_openCube c s]
      exact (measurePreserving_add_right volume x0).restrict_preimage_emb
        (MeasurableEquiv.addRight x0).measurableEmbedding (openCube c s)
    exact hmp.quasiMeasurePreserving.ae_eq_comp ha_split
  have hortho0 : ∀ {u : Vec3 → ℂ} {gu : Vec3 → Vec3C},
      HasWeakGradOn (openOriginCube s) u gu →
      ∫ y in openOriginCube s, ∑ i : Fin 3, (a'0 y i : ℂ) * gu y i = 0 := by
    intro u gu hu
    have hu' : HasWeakGradOn (openCube c s) (fun x => u (x - x0)) (fun x => gu (x - x0)) := by
      rw [hasWeakGradOn_openCube_iff_shift c s]; simpa only [x0, add_sub_cancel_right] using hu
    have h0 := hortho hu'
    rw [setIntegral_openCube_eq_openOriginCube c s] at h0
    simpa only [a'0, x0, add_sub_cancel_right] using h0
  have hcurl_tr : ∀ y : Vec3, curlSmooth (fun z => vecToComplex 3 (a0 z)) y =
      curlSmooth (fun z => vecToComplex 3 (a z)) (y + x0) := fun y => by
    ext i
    have hcdC : ContDiff ℝ 1 (fun z => vecToComplex 3 (a z)) := (vecToComplex 3).contDiff.comp ha_cd
    have hfd : ∀ (k j : Fin 3), gradCComplex (fun z => vecToComplex 3 (a0 z) k) y j =
        gradCComplex (fun z => vecToComplex 3 (a z) k) (y + x0) j := fun k j => by
      have hkc : ContDiff ℝ 1 (fun z => vecToComplex 3 (a z) k) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).contDiff.comp hcdC
      have hd := (hkc.differentiable (by norm_num) (y + x0)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const x0)
      change HasFDerivAt ((fun z => vecToComplex 3 (a z) k) ∘ fun z => z + x0) _ y at hd
      have hfn : ((fun z => vecToComplex 3 (a z) k) ∘ fun z => z + x0) =
          fun z => vecToComplex 3 (a0 z) k := rfl
      rw [gradCComplex_apply, gradCComplex_apply, ← hfn, hd.fderiv]; rfl
    rcases fin3_cases' i with rfl | rfl | rfl <;>
      simp only [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, hfd]
  have hN0_eq : ∫ y in openOriginCube s, ‖a'0 y‖ ^ 2 = ‖divFreeProjCube c hs (haC_mem.toLp _)‖ ^ 2 := by
    rw [← ha'_eq, setIntegral_openCube_eq_openOriginCube c s]
  have hkappa0 : Real.sqrt (∫ y in openOriginCube s, ‖curlSmooth (fun z => vecToComplex 3 (a0 z)) y‖ ^ 2) ≤
      κ * Real.sqrt (∫ y in openOriginCube s, ‖a'0 y‖ ^ 2) / s := by
    simp_rw [hcurl_tr]
    dsimp only [x0]
    rw [← setIntegral_openCube_eq_openOriginCube c s (fun x => ‖curlSmooth (fun z => vecToComplex 3 (a z)) x‖ ^ 2),
      hN0_eq, Real.sqrt_sq (norm_nonneg _)]
    exact hkappa
  have hfl := paperI_proposition_7_9_floor_origin hs hη hη1 hκ ha0_cd ha'0_mem hχ0_wg ha0_split hortho0 hkappa0
  rw [hN0_eq] at hfl
  change _ ≤ s ^ 3 * E0Neumann (openCube c s) a
  rwa [E0Neumann_openCube_eq_openOriginCube c s a]

end MagneticFloor

/-! ### Section 4: Paper I, Theorem 7.1 (`thm:neumann`) — Complete Magnetic Neumann Lower Bound -/

section MainTheorem

/-- Universal constant `C₁ ≥ 2` for Paper I Theorem 7.1 (`thm:neumann`) and Theorem 7.3 (`thm:sup`). -/
def neumannC1 : ℝ := Classical.choose paperI_theorem_7_3_nonConcentration

lemma two_le_neumannC1 : 2 ≤ neumannC1 :=
  (Classical.choose_spec paperI_theorem_7_3_nonConcentration).1

/-- Universal positive constant `c' := neumannFloorConst / 2 > 0` for Paper I Theorem 7.1 (`thm:neumann`). -/
def neumannCPrime : ℝ := neumannFloorConst / 2

lemma neumannCPrime_pos : 0 < neumannCPrime := half_pos neumannFloorConst_pos

/-- **Paper I, Theorem 7.1 (`thm:neumann`) — General Band-Limited Torus Magnetic Field Form**:
For any `1 ≤ s ≤ L`, `Υ ≥ 0`, `0 < η ≤ 1`, `e > 0`, `ν ≥ 1`, cube `Q = openCubeD c s`, and
`hB : BandLimitedTorusField L B` satisfying the weighted gradient concentration bound
`∫_{(0,L)³} torusWeight L x (c - s/2) s * ∑_{α,i} (∂_α B_i(x))² ≤ Υ * u'_Q`
with `u'_Q := ‖divFreeProjCube c hs (hB_mem.toLp _)‖²`, setting
`D := ⌈neumannC1 * (1 + s + Real.log (1 + Υ))⌉₊`, `K_V := 17 * D⁶`, `N_b := neumannCPrime * η * s / K_V`,
and `u_b := N_b / (ν² e²)`, BOTH forms of Theorem 7.1 hold:
1. **Scaling form**: `(1 - η) * min (ν² e² u'_Q) N_b ≤ s³ * E0Neumann Q ((ν e) • B)`;
2. **Divided form**: `ν² (1 - η) e² * min u'_Q u_b / s³ ≤ E0Neumann Q ((ν e) • B)`. -/
theorem paperI_theorem_7_1_neumann {L s Υ η e : ℝ} {ν : ℕ}
    (hs : 1 ≤ s) (hsL : s ≤ L) (hΥ : 0 ≤ Υ) (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 < e) (hν : 1 ≤ ν) (c : Vec3)
    {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (hB_mem : MemLp (fun x => vecToComplex 3 (B x)) 2 (volume.restrict (openCubeD c s)))
    (hgrad : ∫ x in openOriginCube L,
        torusWeight L (fun j => x j) (fun j => c j - s / 2) s *
          ∑ α : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y => B y i) x (stdBasis α)) ^ 2 ≤
      Υ * ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2) :
    let u'_Q : ℝ := ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2
    let D : ℕ := Nat.ceil (neumannC1 * (1 + s + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * s / K_V
    let u_b : ℝ := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
    ((1 - η) * min ((ν : ℝ) ^ 2 * e ^ 2 * u'_Q) N_b ≤
        s ^ 3 * E0Neumann (openCubeD c s) (fun x => ((ν : ℝ) * e) • B x)) ∧
    ((ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min u'_Q u_b / s ^ 3 ≤
        E0Neumann (openCubeD c s) (fun x => ((ν : ℝ) * e) • B x)) := by
  intro u'_Q D K_V N_b u_b
  have hs_pos : 0 < s := by linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by positivity
  set lam : ℝ := (ν : ℝ) * e
  have hlam_pos : 0 < lam := mul_pos hν_pos he
  let a : Vec3 → Vec3 := fun x => lam • B x
  have ha_cd : ContDiff ℝ 1 a := (hB.contDiff_real.of_le (by simp)).const_smul lam
  have haC_eq : (fun x => vecToComplex 3 (a x)) = fun x => (lam : ℂ) • vecToComplex 3 (B x) := by
    ext x i; simp [a, vecToComplex_apply]
  have haC_mem : MemLp (fun x => vecToComplex 3 (a x)) 2 (volume.restrict (openCubeD c s)) := by
    rw [haC_eq]; exact hB_mem.const_smul (lam : ℂ)
  -- Linearity of `divFreeProjCube`: `‖divFreeProjCube (aC)‖ = lam * √u'_Q`!
  have haL2_eq : haC_mem.toLp (fun x => vecToComplex 3 (a x)) = (lam : ℂ) • hB_mem.toLp _ := by
    apply Lp.ext
    filter_upwards [haC_mem.coeFn_toLp, Lp.coeFn_smul (lam : ℂ) (hB_mem.toLp _), hB_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; exact congrFun haC_eq x
  have hproj_norm : ‖divFreeProjCube c hs_pos (haC_mem.toLp _)‖ = lam * Real.sqrt u'_Q := by
    rw [haL2_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    dsimp only [u'_Q]; rw [Real.sqrt_sq (norm_nonneg _)]
  have hproj_sq : ‖divFreeProjCube c hs_pos (haC_mem.toLp _)‖ ^ 2 = (ν : ℝ) ^ 2 * e ^ 2 * u'_Q := by
    rw [hproj_norm, mul_pow, Real.sq_sqrt (sq_nonneg _)]; dsimp only [lam]; ring
  -- Linearity of `curlSmooth`: `√(∫_Q ‖curl a‖²) = lam * √(∫_Q ‖curl B‖²)`!
  have hcurl_scale : Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) =
      lam * Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2) := by
    have hpt : ∀ x, curlSmooth (fun y => vecToComplex 3 (a y)) x =
        (lam : ℂ) • curlSmooth (fun y => vecToComplex 3 (B y)) x := fun x => by
      have hgrad_sc : ∀ i j : Fin 3, gradCComplex (fun y => vecToComplex 3 (a y) i) x j =
          (lam : ℂ) * gradCComplex (fun y => vecToComplex 3 (B y) i) x j := fun i j => by
        have hfn : (fun y => vecToComplex 3 (a y) i) = fun y => (lam : ℂ) * vecToComplex 3 (B y) i := by
          ext y; simp [a, vecToComplex_apply]
        have hcdB : ContDiff ℝ 1 (fun y => vecToComplex 3 (B y) i) :=
          ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp
            (hB.contDiff_vec.of_le (by simp))
        have hd := ((hcdB.differentiable (by norm_num) x).hasFDerivAt).const_mul (lam : ℂ)
        rw [gradCComplex_apply, gradCComplex_apply, hfn, hd.fderiv]; rfl
      ext i
      rcases fin3_cases' i with rfl | rfl | rfl <;>
        simp only [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, PiLp.smul_apply,
          smul_eq_mul, hgrad_sc] <;> ring
    have hnorm_pt : (fun x => ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) =
        fun x => lam ^ 2 * ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2 := by
      ext x; rw [hpt x, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_pow]
    rw [hnorm_pt, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
  -- Apply Theorem 7.3 (`paperI_theorem_7_3_nonConcentration`) at degree `D`!
  have hD_ge : neumannC1 * (1 + s + Real.log (1 + Υ)) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_ge1 : 1 ≤ D := by
    have h2 : (2 : ℝ) ≤ neumannC1 := two_le_neumannC1
    have hlog : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (by linarith)
    have hreal : (1 : ℝ) ≤ (D : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hsup : Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2) ≤
      (34 * (D : ℝ) ^ 6 / s) * Real.sqrt u'_Q :=
    (Classical.choose_spec paperI_theorem_7_3_nonConcentration).2 hs hsL hΥ c hB hB_mem hgrad D hD_ge
  -- Use `thm_neumann_algebraic` for the divided form, then deduce the scaling form directly!
  have hdivided : (ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min u'_Q u_b / s ^ 3 ≤
      E0Neumann (openCubeD c s) a := by
    refine thm_neumann_algebraic hs_pos he hη hη1 hD_ge1 hν neumannFloorConst_pos
      (sq_nonneg _) (E0Neumann_nonneg _ _) (fun _ => hsup) ?_
    intro κ hκ hcurl_κ
    have hkappa_a : Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (a y)) x‖ ^ 2) ≤
        κ * ‖divFreeProjCube c hs_pos (haC_mem.toLp _)‖ / s := by
      rw [hcurl_scale, hproj_norm]
      have hrt : Real.sqrt ((ν : ℝ) ^ 2 * e ^ 2 * u'_Q) = lam * Real.sqrt u'_Q := by
        rw [show (ν : ℝ) ^ 2 * e ^ 2 * u'_Q = lam ^ 2 * u'_Q by dsimp only [lam]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
      rw [hrt] at hcurl_κ
      exact hcurl_κ
    have hfl := paperI_proposition_7_9_floor c hs_pos hη hη1 hκ ha_cd haC_mem hkappa_a
    rwa [hproj_sq] at hfl
  refine ⟨?_, hdivided⟩
  have hmul := mul_le_mul_of_nonneg_left hdivided (pow_nonneg hs_pos.le 3)
  have hcancel : s ^ 3 * ((ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min u'_Q u_b / s ^ 3) =
      (1 - η) * ((ν : ℝ) ^ 2 * e ^ 2 * min u'_Q u_b) := by field_simp [hs_pos.ne']
  rw [hcancel] at hmul
  have hmin_eq : min ((ν : ℝ) ^ 2 * e ^ 2 * u'_Q) N_b = (ν : ℝ) ^ 2 * e ^ 2 * min u'_Q u_b := by
    have hNb : N_b = (ν : ℝ) ^ 2 * e ^ 2 * u_b := by dsimp only [u_b]; field_simp [hν_pos.ne', he.ne']
    conv_lhs => rw [hNb]
    exact (mul_min_of_nonneg _ _ (by positivity)).symm
  rwa [hmin_eq]

/-- **Paper I, Theorem 7.1 (`thm:neumann`) — Direct Physical Torus Field Form (`torusPhysFieldReal`)**:
Applies directly to `B_q = torusPhysFieldReal L τ q` with the weighted gradient hypothesis written
in terms of `FiniteModeModel.torusPhysFieldGrad L τ q x α i`! -/
theorem paperI_theorem_7_1_neumann_torusPhysField {L ν : ℕ} {s Υ η e : ℝ}
    (hL : 0 < L) (hs : 1 ≤ s) (hsL : s ≤ (L : ℝ)) (hΥ : 0 ≤ Υ) (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 < e) (hν : 1 ≤ ν) (τ c : Vec3) (q : SincIdx L → ℝ)
    (hB_mem : MemLp (fun x => vecToComplex 3 (torusPhysFieldReal L τ q x)) 2
      (volume.restrict (openCubeD c s)))
    (hgrad : ∫ x in openOriginCube (L : ℝ),
        torusWeight (L : ℝ) (fun j => x j) (fun j => c j - s / 2) s *
          ∑ α : Fin 3, ∑ i : Fin 3, ‖torusPhysFieldGrad L τ q x α i‖ ^ 2 ≤
      Υ * ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2) :
    let u'_Q : ℝ := ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2
    let D : ℕ := Nat.ceil (neumannC1 * (1 + s + Real.log (1 + Υ)))
    let K_V : ℝ := 17 * (D : ℝ) ^ 6
    let N_b : ℝ := neumannCPrime * η * s / K_V
    let u_b : ℝ := N_b / ((ν : ℝ) ^ 2 * e ^ 2)
    ((1 - η) * min ((ν : ℝ) ^ 2 * e ^ 2 * u'_Q) N_b ≤
        s ^ 3 * E0Neumann (openCubeD c s) (fun x => ((ν : ℝ) * e) • torusPhysFieldReal L τ q x)) ∧
    ((ν : ℝ) ^ 2 * (1 - η) * e ^ 2 * min u'_Q u_b / s ^ 3 ≤
        E0Neumann (openCubeD c s) (fun x => ((ν : ℝ) * e) • torusPhysFieldReal L τ q x)) := by
  have hgrad' : ∫ x in openOriginCube (L : ℝ),
      torusWeight (L : ℝ) (fun j => x j) (fun j => c j - s / 2) s *
        ∑ α : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y => torusPhysFieldReal L τ q y i) x (stdBasis α)) ^ 2 ≤
      Υ * ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2 := by
    refine (le_of_eq ?_).trans hgrad
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun x _ => ?_
    congr 1; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
    exact torusPhysFieldReal_fderiv_sq_eq hL τ q x α i
  exact paperI_theorem_7_1_neumann hs hsL hΥ hη hη1 he hν c
    (bandLimitedTorusField_of_torusPhysField hL τ q) hB_mem hgrad'

end MainTheorem

end PauliFierzUV.PaperI.NeumannLower
