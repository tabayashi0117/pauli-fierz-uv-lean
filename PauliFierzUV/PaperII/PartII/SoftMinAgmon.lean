import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.Foundations.Analysis.Basic

/-!
# Paper II, Part II: Softmax Selection, Integral Soft-Minimum, and Abstract Agmon Estimates

This file formalizes four core analytic/probabilistic tools shared across Part II of
Paper II (`arXiv:2610.34125`):

1. **Lemma 7.7 (`lem:softmax`, Section 7.4)**: Finite softmax/soft-min partition
   `p_k = exp(-β g_k) / ∑_j exp(-β g_j)`, `ζ_k = √p_k`, the bad-candidate tail bound
   `∑_{g_k > min g + δ} p_k ≤ n exp(-β δ)`, the exact pointwise IMS variance identity
   `∑_k ‖∇ ζ_k‖² = (β²/4) ∑_k p_k ‖∇ g_k - v̄‖² ≤ (β²/4) ∑_k p_k ‖∇ g_k‖²`, and the
   weighted margin lower bound `∑_k p_k V_k ≥ μ_w - η_p (μ_w + B_-)`.
2. **Lemma 7.3 (`lem:agmon`) and Corollary 7.5 (`cor:agmonquad`)**: Abstract measure-theoretic
   Agmon estimate with deficit, Gaussian-MGF Chernoff tail bound (Lemma 7.4 second half),
   layer-cake excess tail integral `∫ (W - b²)₊ ≤ 4 N exp(-(b² - 2 T) / (4 N))`, and
   the quadratic-deficit corollary.
3. **Trapezoidal radial profile `Υ`** (Proposition 9.1 Step 0 and Appendix F Lemma F.4 Step 2):
   exact plateau, slope, Lipschitz, and support properties.
4. **Integral soft minimum `softMin β B h`** (Proposition 9.1 Step 0(a)–(d) and Lemma F.4 Step 2):
   lower bound by `inf_B h`, Lipschitz upper bound with exact ball volume ratio `(β R₀)³`,
   Gibbs-average Jensen contraction (independent of `β`), boundary-flux exponential bound,
   and minimizer shell localization.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis

/-! ### 1. Softmax partition in the field (Paper II, Lemma 7.7 `lem:softmax`) -/

/-- Softmax denominator `Z = ∑_{j ∈ s} exp(-β g_j)`. -/
noncomputable def softmaxDenom {ι : Type*} (s : Finset ι) (β : ℝ) (g : ι → ℝ) : ℝ :=
  ∑ j ∈ s, Real.exp (-β * g j)

/-- Softmax weight `p_k = exp(-β g_k) / ∑_{j ∈ s} exp(-β g_j)`. -/
noncomputable def softmaxWeight {ι : Type*} (s : Finset ι) (β : ℝ) (g : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (-β * g k) / softmaxDenom s β g

/-- Softmax amplitude `ζ_k = √p_k`. -/
noncomputable def softmaxAmp {ι : Type*} (s : Finset ι) (β : ℝ) (g : ι → ℝ) (k : ι) : ℝ :=
  Real.sqrt (softmaxWeight s β g k)

lemma softmaxDenom_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) :
    0 < softmaxDenom s β g :=
  Finset.sum_pos (fun _j _ => Real.exp_pos _) hs

lemma softmaxWeight_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) (k : ι) :
    0 < softmaxWeight s β g k :=
  div_pos (Real.exp_pos _) (softmaxDenom_pos hs β g)

lemma softmaxWeight_nonneg {ι : Type*} (s : Finset ι) (β : ℝ) (g : ι → ℝ) (k : ι) :
    0 ≤ softmaxWeight s β g k :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma softmaxWeight_sum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) :
    ∑ k ∈ s, softmaxWeight s β g k = 1 := by
  unfold softmaxWeight softmaxDenom
  rw [← Finset.sum_div]
  exact div_self (softmaxDenom_pos hs β g).ne'

lemma softmaxAmp_sq {ι : Type*} (s : Finset ι) (β : ℝ) (g : ι → ℝ) (k : ι) :
    softmaxAmp s β g k ^ 2 = softmaxWeight s β g k :=
  Real.sq_sqrt (softmaxWeight_nonneg s β g k)

lemma softmaxAmp_sq_sum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) :
    ∑ k ∈ s, softmaxAmp s β g k ^ 2 = 1 := by
  simp_rw [softmaxAmp_sq]
  exact softmaxWeight_sum_eq_one hs β g

/-- Individual weight bound relative to any reference element `j ∈ s`:
`p_k ≤ exp(-β (g k - g j))`. -/
lemma softmaxWeight_le_exp_sub {ι : Type*} {s : Finset ι} {j : ι} (hj : j ∈ s)
    (β : ℝ) (g : ι → ℝ) (k : ι) :
    softmaxWeight s β g k ≤ Real.exp (-β * (g k - g j)) := by
  have hden : Real.exp (-β * g j) ≤ softmaxDenom s β g := by
    unfold softmaxDenom
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos (-β * g i)).le) hj
  have hexp_pos : 0 < Real.exp (-β * g j) := Real.exp_pos _
  calc
    softmaxWeight s β g k = Real.exp (-β * g k) / softmaxDenom s β g := rfl
    _ ≤ Real.exp (-β * g k) / Real.exp (-β * g j) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hexp_pos hden
    _ = Real.exp (-β * g k - (-β * g j)) := (Real.exp_sub _ _).symm
    _ = Real.exp (-β * (g k - g j)) := by ring_nf

/-- **Paper II, Lemma 7.7 (`lem:softmax`), tail weight bound**:
for any nonempty finite candidate set `s`, `β ≥ 0`, `δ ∈ ℝ`, and any element `j₀ ∈ s`
(in particular a minimizer of `g` on `s`),
`∑_{k ∈ s, g k > g j₀ + δ} p_k ≤ |s| exp(-β δ)`. -/
theorem softmax_bad_weight_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι} (hj₀ : j₀ ∈ s)
    {β δ : ℝ} (hβ : 0 ≤ β) (g : ι → ℝ) :
    ∑ k ∈ s.filter (fun k => g j₀ + δ < g k), softmaxWeight s β g k ≤
      (s.card : ℝ) * Real.exp (-β * δ) := by
  have hterm : ∀ k ∈ s.filter (fun k => g j₀ + δ < g k),
      softmaxWeight s β g k ≤ Real.exp (-β * δ) := by
    intro k hk
    have hgt : g j₀ + δ < g k := (Finset.mem_filter.1 hk).2
    have h1 := softmaxWeight_le_exp_sub hj₀ β g k
    have h2 : -β * (g k - g j₀) ≤ -β * δ := by nlinarith
    exact h1.trans (Real.exp_le_exp.2 h2)
  calc
    ∑ k ∈ s.filter (fun k => g j₀ + δ < g k), softmaxWeight s β g k
        ≤ ∑ _k ∈ s.filter (fun k => g j₀ + δ < g k), Real.exp (-β * δ) :=
          Finset.sum_le_sum hterm
    _ = ((s.filter (fun k => g j₀ + δ < g k)).card : ℝ) * Real.exp (-β * δ) := by
          simp
    _ ≤ (s.card : ℝ) * Real.exp (-β * δ) := by
          have hcard : (s.filter (fun k => g j₀ + δ < g k)).card ≤ s.card :=
            Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (Real.exp_pos _).le

/-- Choice of `β ≥ log(|s| / η_p) / δ` makes the bad softmax weight at most `η_p`. -/
theorem softmax_bad_weight_le_eta {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι} (hj₀ : j₀ ∈ s)
    {β δ η_p : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hη : 0 < η_p)
    (hβ_ge : Real.log ((s.card : ℝ) / η_p) / δ ≤ β) (g : ι → ℝ) :
    ∑ k ∈ s.filter (fun k => g j₀ + δ < g k), softmaxWeight s β g k ≤ η_p := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨j₀, hj₀⟩)
  have h1 := softmax_bad_weight_le hj₀ hβ (δ := δ) g
  have hlog : Real.log ((s.card : ℝ) / η_p) ≤ β * δ := (div_le_iff₀ hδ).1 hβ_ge
  have hexp : Real.exp (-β * δ) ≤ η_p / (s.card : ℝ) := by
    have h2 : (s.card : ℝ) / η_p ≤ Real.exp (β * δ) := by
      rw [← Real.exp_log (div_pos hs_pos hη)]
      exact Real.exp_le_exp.2 hlog
    rw [show -β * δ = -(β * δ) by ring, Real.exp_neg]
    calc
      (Real.exp (β * δ))⁻¹ ≤ ((s.card : ℝ) / η_p)⁻¹ :=
        inv_anti₀ (div_pos hs_pos hη) h2
      _ = η_p / (s.card : ℝ) := inv_div _ _
  calc
    ∑ k ∈ s.filter (fun k => g j₀ + δ < g k), softmaxWeight s β g k
        ≤ (s.card : ℝ) * Real.exp (-β * δ) := h1
    _ ≤ (s.card : ℝ) * (η_p / (s.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp hs_pos.le
    _ = η_p := mul_div_cancel₀ η_p hs_pos.ne'

/-- **Paper II, Lemma 7.7 (`lem:softmax`), exact IMS gradient variance identity**:
in any real inner product space `E`, for `p_k = softmaxWeight s β g k`, `ζ_k = √p_k`,
and gradient vectors `v : ι → E` (`∇ g_k`), with `v̄ = ∑ k ∈ s, p_k • v k`:
`∑ k ∈ s, ‖(-(β/2) * ζ_k) • (v k - v̄)‖² = (β²/4) * (∑ k ∈ s, p_k ‖v k‖² - ‖v̄‖²)`. -/
theorem softmax_grad_sq_identity {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) (v : ι → E) :
    let p := softmaxWeight s β g
    let ζ := softmaxAmp s β g
    let vbar : E := ∑ k ∈ s, p k • v k
    ∑ k ∈ s, ‖(-(β / 2) * ζ k) • (v k - vbar)‖ ^ 2 =
      β ^ 2 / 4 * ((∑ k ∈ s, p k * ‖v k‖ ^ 2) - ‖vbar‖ ^ 2) := by
  intro p ζ vbar
  have hsum_p : ∑ k ∈ s, p k = 1 := softmaxWeight_sum_eq_one hs β g
  have hstep1 : ∑ k ∈ s, ‖(-(β / 2) * ζ k) • (v k - vbar)‖ ^ 2 =
      β ^ 2 / 4 * ∑ k ∈ s, p k * ‖v k - vbar‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, softmaxAmp_sq]
    ring
  rw [hstep1]
  congr 1
  have hexp : ∀ k ∈ s, p k * ‖v k - vbar‖ ^ 2 =
      p k * ‖v k‖ ^ 2 - 2 * ⟪p k • v k, vbar⟫_ℝ + p k * ‖vbar‖ ^ 2 := fun k _ => by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum_p, one_mul, ← sum_inner]
  change (∑ k ∈ s, p k * ‖v k‖ ^ 2) - 2 * ⟪vbar, vbar⟫_ℝ + ‖vbar‖ ^ 2 = _
  rw [real_inner_self_eq_norm_sq]
  ring

/-- **Paper II, Lemma 7.7 (`lem:softmax`), gradient upper bound**:
`∑ k ∈ s, ‖∇ ζ_k‖² ≤ (β² / 4) ∑ k ∈ s, p_k ‖∇ g_k‖²`. -/
theorem softmax_grad_sq_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (g : ι → ℝ) (v : ι → E) :
    let p := softmaxWeight s β g
    let ζ := softmaxAmp s β g
    let vbar : E := ∑ k ∈ s, p k • v k
    ∑ k ∈ s, ‖(-(β / 2) * ζ k) • (v k - vbar)‖ ^ 2 ≤
      β ^ 2 / 4 * ∑ k ∈ s, p k * ‖v k‖ ^ 2 := by
  intro p ζ vbar
  rw [softmax_grad_sq_identity hs β g v]
  have hnn : 0 ≤ β ^ 2 / 4 := by positivity
  have hsub : (∑ k ∈ s, p k * ‖v k‖ ^ 2) - ‖vbar‖ ^ 2 ≤ ∑ k ∈ s, p k * ‖v k‖ ^ 2 := by
    linarith [sq_nonneg ‖vbar‖]
  exact mul_le_mul_of_nonneg_left hsub hnn

/-- Weighted margin lower bound from softmax selection (Paper II, Proposition 9.1 Step 5):
if `V_k ≥ -B_-` for all `k ∈ s`, `V_k ≥ μ_w` whenever `g_k ≤ g_thr`, and the bad weight
`∑_{g_k > g_thr} p_k ≤ η_p`, then `∑_k p_k V_k ≥ μ_w - η_p (μ_w + B_-)`. -/
theorem softmax_margin_lower {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    (β g_thr μ_w B_minus η_p : ℝ) (hsum_nn : 0 ≤ μ_w + B_minus)
    (g V : ι → ℝ)
    (hV_lo : ∀ k ∈ s, -B_minus ≤ V k)
    (hV_good : ∀ k ∈ s, g k ≤ g_thr → μ_w ≤ V k)
    (hbad : ∑ k ∈ s.filter (fun k => g_thr < g k), softmaxWeight s β g k ≤ η_p) :
    μ_w - η_p * (μ_w + B_minus) ≤ ∑ k ∈ s, softmaxWeight s β g k * V k := by
  set p := softmaxWeight s β g
  set s_bad := s.filter (fun k => g_thr < g k)
  set s_good := s.filter (fun k => ¬ g_thr < g k)
  have hsplit : ∑ k ∈ s, p k * V k =
      (∑ k ∈ s_bad, p k * V k) + (∑ k ∈ s_good, p k * V k) :=
    (Finset.sum_filter_add_sum_filter_not s (fun k => g_thr < g k) (fun k => p k * V k)).symm
  have hsplit_p : (∑ k ∈ s_bad, p k) + (∑ k ∈ s_good, p k) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, softmaxWeight_sum_eq_one hs β g]
  have hgood_ge : (∑ k ∈ s_good, p k) * μ_w ≤ ∑ k ∈ s_good, p k * V k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_filter.1 hk
    exact mul_le_mul_of_nonneg_left (hV_good k hk'.1 (not_lt.1 hk'.2)) (softmaxWeight_nonneg s β g k)
  have hbad_ge : (∑ k ∈ s_bad, p k) * (-B_minus) ≤ ∑ k ∈ s_bad, p k * V k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hV_lo k (Finset.mem_filter.1 hk).1) (softmaxWeight_nonneg s β g k)
  have hcomb : μ_w - (∑ k ∈ s_bad, p k) * (μ_w + B_minus) ≤ ∑ k ∈ s, p k * V k := by
    rw [hsplit]
    have hpg : ∑ k ∈ s_good, p k = 1 - ∑ k ∈ s_bad, p k := by linarith
    rw [hpg] at hgood_ge
    linarith
  have hmon : η_p * (μ_w + B_minus) ≥ (∑ k ∈ s_bad, p k) * (μ_w + B_minus) :=
    mul_le_mul_of_nonneg_right hbad hsum_nn
  linarith

/-! ### 2. Abstract Agmon estimate with deficit and Gaussian tails (Lemmas 7.3–7.5) -/

/-- **Paper II, Lemma 7.3 (`lem:agmon`, abstract probability-space version)**:
if `0 ≤ f ≤ F_max`, `Z = {ω | 0 < f ω ∨ 0 < G_f ω}`, `∫ e^{2f} (V - c₀ - E - G_f/2) dμ ≤ 0`,
and `m_Ag - L_exc ≤ V - c₀ - E - G_f/2` on `Z`, then for every `F > 0`,
`m_Ag * exp(2 F) * μ.real {f ≥ F} ≤ ∫_{Zᶜ} (E + c₀ - V)₊ dμ + exp(2 F_max) ∫_Z L_exc dμ`. -/
theorem agmon_deficit_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f G_f V L_exc : Ω → ℝ} {c₀ E m_Ag F F_max : ℝ}
    (hm : 0 < m_Ag) (hF : 0 < F)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ F_max)
    (hG_nn : ∀ ω, 0 ≤ G_f ω) (hL_nn : ∀ ω, 0 ≤ L_exc ω)
    (hf_m : Measurable f) (hG_m : Measurable G_f)
    (hform : ∫ ω, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ ≤ 0)
    (hint_lhs : Integrable (fun ω => Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2)) μ)
    (hint_neg : Integrable (fun ω => max (E + c₀ - V ω) 0) μ)
    (hint_exc : Integrable L_exc μ)
    (hmargin : ∀ ω, 0 < f ω ∨ 0 < G_f ω →
      m_Ag - L_exc ω ≤ V ω - c₀ - E - G_f ω / 2) :
    m_Ag * Real.exp (2 * F) * μ.real {ω | F ≤ f ω} ≤
      (∫ ω in {ω | 0 < f ω ∨ 0 < G_f ω}ᶜ, max (E + c₀ - V ω) 0 ∂μ) +
        Real.exp (2 * F_max) * ∫ ω in {ω | 0 < f ω ∨ 0 < G_f ω}, L_exc ω ∂μ := by
  let Z : Set Ω := {ω | 0 < f ω ∨ 0 < G_f ω}
  have hZ_m : MeasurableSet Z :=
    (measurableSet_lt measurable_const hf_m).union (measurableSet_lt measurable_const hG_m)
  have hF_m : MeasurableSet {ω | F ≤ f ω} := measurableSet_le measurable_const hf_m
  have hF_sub : {ω | F ≤ f ω} ⊆ Z := fun ω hω => Or.inl (lt_of_lt_of_le hF hω)
  -- Split `∫ = ∫_Z + ∫_{Zᶜ}`
  have hsplit : ∫ ω, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ =
      (∫ ω in Z, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ) +
      (∫ ω in Zᶜ, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ) :=
    (integral_add_compl hZ_m hint_lhs).symm
  -- On `Zᶜ`, `f = 0` and `G_f = 0`, so integrand `= V - c₀ - E ≥ -max (E + c₀ - V) 0`.
  have hZc_ge : -(∫ ω in Zᶜ, max (E + c₀ - V ω) 0 ∂μ) ≤
      ∫ ω in Zᶜ, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ := by
    rw [← integral_neg]
    refine setIntegral_mono_on hint_neg.neg.integrableOn hint_lhs.integrableOn hZ_m.compl ?_
    intro ω hω
    have hnot : ¬ (0 < f ω ∨ 0 < G_f ω) := hω
    push Not at hnot
    have hf0 : f ω = 0 := le_antisymm hnot.1 (hf_nn ω)
    have hG0 : G_f ω = 0 := le_antisymm hnot.2 (hG_nn ω)
    rw [hf0, hG0]
    simp only [mul_zero, Real.exp_zero, one_mul, zero_div, sub_zero]
    have := le_max_left (E + c₀ - V ω) 0
    linarith
  -- On `Z`, integrand `≥ e^{2f} (m_Ag - L_exc) ≥ e^{2F} m_Ag 1_{f ≥ F} - e^{2 F_max} L_exc`.
  have hint_ind : IntegrableOn (({ω | F ≤ f ω}).indicator (fun _ => m_Ag * Real.exp (2 * F))) Z μ :=
    ((integrable_const _).indicator hF_m).integrableOn
  have hint_Z_rhs : IntegrableOn
      (fun ω => ({ω | F ≤ f ω}).indicator (fun _ => m_Ag * Real.exp (2 * F)) ω -
        Real.exp (2 * F_max) * L_exc ω) Z μ :=
    hint_ind.sub (hint_exc.const_mul _).integrableOn
  have hZ_ge :
      ∫ ω in Z, (({ω | F ≤ f ω}).indicator (fun _ => m_Ag * Real.exp (2 * F)) ω -
        Real.exp (2 * F_max) * L_exc ω) ∂μ ≤
      ∫ ω in Z, Real.exp (2 * f ω) * (V ω - c₀ - E - G_f ω / 2) ∂μ := by
    refine setIntegral_mono_on hint_Z_rhs hint_lhs.integrableOn hZ_m fun ω hω => ?_
    have hm1 := mul_le_mul_of_nonneg_left (hmargin ω hω) (Real.exp_pos (2 * f ω)).le
    have hexp_le : Real.exp (2 * f ω) * L_exc ω ≤ Real.exp (2 * F_max) * L_exc ω :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hf_le ω])) (hL_nn ω)
    have hind_le : ({ω | F ≤ f ω}).indicator (fun _ => m_Ag * Real.exp (2 * F)) ω ≤
        Real.exp (2 * f ω) * m_Ag := by
      by_cases hmem : ω ∈ {ω | F ≤ f ω}
      · rw [Set.indicator_of_mem hmem]
        have he : Real.exp (2 * F) ≤ Real.exp (2 * f ω) :=
          Real.exp_le_exp.2 (by linarith [show F ≤ f ω from hmem])
        nlinarith
      · rw [Set.indicator_of_notMem hmem]
        positivity
    linarith
  have hZ_eval :
      ∫ ω in Z, (({ω | F ≤ f ω}).indicator (fun _ => m_Ag * Real.exp (2 * F)) ω -
        Real.exp (2 * F_max) * L_exc ω) ∂μ =
      m_Ag * Real.exp (2 * F) * μ.real {ω | F ≤ f ω} -
        Real.exp (2 * F_max) * ∫ ω in Z, L_exc ω ∂μ := by
    rw [integral_sub hint_ind (hint_exc.const_mul _).integrableOn,
      setIntegral_indicator hF_m, Set.inter_eq_right.2 hF_sub, setIntegral_const,
      smul_eq_mul, mul_comm (μ.real _), integral_const_mul]
  rw [hZ_eval] at hZ_ge
  linarith

/-- Elementary logarithmic bound: `- (1/2) log (1 - u) ≤ u` for `0 ≤ u ≤ 1/2`, equivalently
`(1 - u)^(-1/2) ≤ exp u`. -/
lemma inv_sqrt_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (Real.sqrt (1 - u))⁻¹ ≤ Real.exp u := by
  have h1u : 0 < 1 - u := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.2 h1u
  rw [inv_le_iff_one_le_mul₀' hsq_pos]
  -- Equivalently `1 ≤ (1 - u) * exp(2 u)`!
  have h1 : 1 ≤ (1 - u) * Real.exp (2 * u) := by
    have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
      have := Real.add_one_le_exp (2 * u); linarith
    have hprod : (1 - u) * (1 + 2 * u) = 1 + u * (1 - 2 * u) := by ring
    have hnn : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu0 (by linarith)
    nlinarith
  have hsqrt : Real.sqrt (1 - u) * Real.exp u = Real.sqrt ((1 - u) * Real.exp (2 * u)) := by
    rw [Real.sqrt_mul h1u.le, show 2 * u = u + u by ring, Real.exp_add,
      ← sq, Real.sqrt_sq (Real.exp_pos u).le]
  rw [hsqrt]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 - u) * Real.exp (2 * u)) := Real.sqrt_le_sqrt h1

/-- **Paper II, Lemma 7.4 (`lem:tail`, Chernoff tail step)**:
if a nonnegative random variable `W` satisfies `∫ exp(s W) dμ ≤ exp(2 s T)` at `s = 1 / (4 N)`
(which follows from `det(1 - 2 s Γ)^(-1/2) = ∏ (1 - 2 s λ_i)^(-1/2) ≤ ∏ exp(2 s λ_i) = exp(2 s T)`
via `inv_sqrt_one_sub_le_exp`), then for every `b2 : ℝ`,
`μ.real {ω | b2 < W ω} ≤ exp(-(b2 - 2 T) / (4 N))`. -/
theorem gaussian_quad_tail_of_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {T N b2 : ℝ} (hN : 0 < N)
    (hW_m : Measurable W)
    (hint : Integrable (fun ω => Real.exp ((1 / (4 * N)) * W ω)) μ)
    (hmgf : ∫ ω, Real.exp ((1 / (4 * N)) * W ω) ∂μ ≤ Real.exp (T / (2 * N))) :
    μ.real {ω | b2 < W ω} ≤ Real.exp (-(b2 - 2 * T) / (4 * N)) := by
  set s : ℝ := 1 / (4 * N)
  have hs : 0 < s := by positivity
  have hmeas : MeasurableSet {ω | b2 < W ω} := measurableSet_lt measurable_const hW_m
  have hmarkov : Real.exp (s * b2) * μ.real {ω | b2 < W ω} ≤
      ∫ ω, Real.exp (s * W ω) ∂μ := by
    have h1 : Real.exp (s * b2) * μ.real {ω | b2 < W ω} =
        ∫ _ω in {ω | b2 < W ω}, Real.exp (s * b2) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    have hfin : μ {ω | b2 < W ω} < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hsub : ∫⁻ ω in {ω | b2 < W ω}, ENNReal.ofReal (Real.exp (s * b2)) ∂μ ≤
          ∫⁻ ω, ‖Real.exp (s * W ω)‖ₑ ∂μ := by
        calc
          ∫⁻ ω in {ω | b2 < W ω}, ENNReal.ofReal (Real.exp (s * b2)) ∂μ
              ≤ ∫⁻ ω in {ω | b2 < W ω}, ‖Real.exp (s * W ω)‖ₑ ∂μ := by
                refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun ω hω => ?_)
                rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [show b2 < W ω from hω]))
          _ ≤ ∫⁻ ω, ‖Real.exp (s * W ω)‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hsub
      exact (lt_irrefl ⊤) (lt_of_le_of_lt hsub hint.2)
    have hconst_int : IntegrableOn (fun _ : Ω => Real.exp (s * b2)) {ω | b2 < W ω} μ :=
      integrableOn_const hfin.ne
    calc
      ∫ _ω in {ω | b2 < W ω}, Real.exp (s * b2) ∂μ
          ≤ ∫ ω in {ω | b2 < W ω}, Real.exp (s * W ω) ∂μ := by
            refine setIntegral_mono_on hconst_int hint.integrableOn hmeas fun ω hω => ?_
            exact Real.exp_le_exp.2 (by nlinarith [show b2 < W ω from hω])
      _ ≤ ∫ ω, Real.exp (s * W ω) ∂μ :=
            setIntegral_le_integral hint (ae_of_all _ fun ω => (Real.exp_pos _).le)
  have hle : Real.exp (s * b2) * μ.real {ω | b2 < W ω} ≤ Real.exp (T / (2 * N)) :=
    hmarkov.trans hmgf
  have hexp_eq : Real.exp (T / (2 * N)) / Real.exp (s * b2) =
      Real.exp (-(b2 - 2 * T) / (4 * N)) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [s]
    field_simp [hN.ne']
    ring
  calc
    μ.real {ω | b2 < W ω} ≤ Real.exp (T / (2 * N)) / Real.exp (s * b2) :=
      (le_div_iff₀' (Real.exp_pos _)).2 hle
    _ = Real.exp (-(b2 - 2 * T) / (4 * N)) := hexp_eq

/-- **Paper II, Corollary 7.5 (`cor:agmonquad`), excess tail integral**:
if `W ≥ 0` satisfies the Gaussian tail `μ.real {t < W} ≤ exp(-(t - 2 T) / (4 N))` for all `t ≥ b2`,
then `∫ (W - b2)₊ dμ ≤ 4 N exp(-(b2 - 2 T) / (4 N))`. -/
theorem excess_tail_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → ℝ} {T N b2 : ℝ} (hN : 0 < N)
    (hW_m : Measurable W)
    (htail : ∀ t : ℝ, b2 ≤ t → μ.real {ω | t < W ω} ≤ Real.exp (-(t - 2 * T) / (4 * N))) :
    Integrable (fun ω => max (W ω - b2) 0) μ ∧
      ∫ ω, max (W ω - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N)) := by
  let Y : Ω → ℝ := fun ω => max (W ω - b2) 0
  have hY_m : Measurable Y := (hW_m.sub measurable_const).max measurable_const
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω => le_max_right _ _
  -- Layer-cake formula: `∫⁻ ω, ENNReal.ofReal (Y ω) = ∫⁻ u in Ioi 0, μ {u < Y}`
  have hlc : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ = ∫⁻ u in Ioi (0 : ℝ), μ {ω | u < Y ω} :=
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hY_nn) hY_m.aemeasurable
  have hset_eq : ∀ u : ℝ, 0 < u → {ω | u < Y ω} = {ω | b2 + u < W ω} := fun u hu => by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, lt_max_iff]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h; left; linarith
  -- Evaluate the 1D exponential integral `∫ u in Ioi 0, exp(-(b2 + u - 2 T) / (4 N))`
  have h1d : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(b2 + u - 2 * T) / (4 * N))) =
      ENNReal.ofReal (4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) := by
    have hsplit : ∀ u : ℝ,
        Real.exp (-(b2 + u - 2 * T) / (4 * N)) =
          Real.exp (-(b2 - 2 * T) / (4 * N)) * Real.exp (-(1 / (4 * N)) * u) := fun u => by
      rw [← Real.exp_add]
      congr 1
      field_simp [hN.ne']
      ring
    simp_rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmeas_exp : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-(1 / (4 * N)) * u))) := by
      fun_prop
    rw [lintegral_const_mul _ hmeas_exp]
    have hneg_a : -(1 / (4 * N)) < 0 := by
      have : 0 < 1 / (4 * N) := by positivity
      linarith
    have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-(1 / (4 * N)) * u)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi hneg_a 0
    have hval_exp : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / (4 * N)) * u) = 4 * N := by
      have h := integral_exp_mul_Ioi hneg_a 0
      simpa [neg_mul, mul_zero, Real.exp_zero, inv_div] using h
    have hl_exp : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 / (4 * N)) * u)) =
        ENNReal.ofReal (4 * N) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun u => (Real.exp_pos _).le),
        hval_exp]
    rw [hl_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hbound_l : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤
      ENNReal.ofReal (4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) := by
    rw [hlc, ← h1d]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu => ?_)
    rw [hset_eq u hu]
    have hfin : μ {ω | b2 + u < W ω} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (htail (b2 + u) (by linarith [show 0 < u from hu]))
  have hintY : Integrable Y μ := by
    refine ⟨hY_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ω, ‖Y ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (hY_nn ω)
    rw [hcongr]
    exact lt_of_le_of_lt hbound_l ENNReal.ofReal_lt_top
  refine ⟨hintY, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hY_nn) hY_m.aestronglyMeasurable]
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_l
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoR

/-! ### 3. Trapezoidal radial profile `Υ` (Proposition 9.1 Step 0 & Lemma F.4 Step 2) -/

/-- Piecewise-linear trapezoidal radial profile `Υ`:
vanishes on `[r₁, r₂]`, rises linearly with slope `h_plat / L_in` on `[r₁ - L_in, r₁]` and
slope `h_plat / L_out` on `[r₂, r₂ + L_out]`, continuing linearly up to ceiling `h_cap`. -/
noncomputable def trapProfile (r₁ r₂ L_in L_out h_plat h_cap : ℝ) (r : ℝ) : ℝ :=
  min h_cap (max 0 (max ((r₁ - r) * (h_plat / L_in)) ((r - r₂) * (h_plat / L_out))))

lemma trapProfile_nonneg {r₁ r₂ L_in L_out h_plat h_cap : ℝ}
    (hcap : 0 ≤ h_cap) (r : ℝ) :
    0 ≤ trapProfile r₁ r₂ L_in L_out h_plat h_cap r := by
  unfold trapProfile
  exact le_min hcap (le_max_left _ _)

lemma trapProfile_le_cap (r₁ r₂ L_in L_out h_plat h_cap r : ℝ) :
    trapProfile r₁ r₂ L_in L_out h_plat h_cap r ≤ h_cap :=
  min_le_left _ _

lemma trapProfile_eq_zero_on_shell {r₁ r₂ L_in L_out h_plat h_cap r : ℝ}
    (hLin : 0 < L_in) (hLout : 0 < L_out) (hplat : 0 ≤ h_plat) (hcap : 0 ≤ h_cap)
    (hr1 : r₁ ≤ r) (hr2 : r ≤ r₂) :
    trapProfile r₁ r₂ L_in L_out h_plat h_cap r = 0 := by
  unfold trapProfile
  have h1 : (r₁ - r) * (h_plat / L_in) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hplat hLin.le)
  have h2 : (r - r₂) * (h_plat / L_out) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hplat hLout.le)
  rw [max_eq_left (max_le h1 h2), min_eq_right hcap]

lemma trapProfile_eq_cap_of_ge {r₁ r₂ L_in L_out h_plat h_cap r : ℝ}
    (hLout : 0 < L_out) (hplat : 0 < h_plat)
    (hr : r₂ + (h_cap / h_plat) * L_out ≤ r) :
    trapProfile r₁ r₂ L_in L_out h_plat h_cap r = h_cap := by
  unfold trapProfile
  have h2 : h_cap ≤ (r - r₂) * (h_plat / L_out) := by
    have hsub : (h_cap / h_plat) * L_out ≤ r - r₂ := by linarith
    calc
      h_cap = (h_cap / h_plat) * L_out * (h_plat / L_out) := by
        field_simp [hplat.ne', hLout.ne']
      _ ≤ (r - r₂) * (h_plat / L_out) :=
        mul_le_mul_of_nonneg_right hsub (div_nonneg hplat.le hLout.le)
  exact min_eq_left (le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- If `trapProfile r < h_plat` (with `h_plat ≤ h_cap`), then `r` lies strictly inside
`(r₁ - L_in, r₂ + L_out)`. -/
lemma trapProfile_lt_plat_imp {r₁ r₂ L_in L_out h_plat h_cap r : ℝ}
    (hLin : 0 < L_in) (hLout : 0 < L_out) (hplat : 0 < h_plat) (hcap : h_plat ≤ h_cap)
    (hlt : trapProfile r₁ r₂ L_in L_out h_plat h_cap r < h_plat) :
    r₁ - L_in < r ∧ r < r₂ + L_out := by
  unfold trapProfile at hlt
  have hmax_lt : max 0 (max ((r₁ - r) * (h_plat / L_in)) ((r - r₂) * (h_plat / L_out))) < h_plat := by
    rcases min_lt_iff.1 hlt with hc | hm
    · linarith
    · exact hm
  have h1 : (r₁ - r) * (h_plat / L_in) < h_plat :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax_lt
  have h2 : (r - r₂) * (h_plat / L_out) < h_plat :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax_lt
  have h1' : r₁ - r < L_in := by
    have : (r₁ - r) * h_plat < L_in * h_plat := by
      have := (mul_lt_mul_of_pos_right h1 hLin)
      have hl : (r₁ - r) * (h_plat / L_in) * L_in = (r₁ - r) * h_plat := by
        field_simp [hLin.ne']
      linarith
    nlinarith
  have h2' : r - r₂ < L_out := by
    have : (r - r₂) * h_plat < L_out * h_plat := by
      have := (mul_lt_mul_of_pos_right h2 hLout)
      have hl : (r - r₂) * (h_plat / L_out) * L_out = (r - r₂) * h_plat := by
        field_simp [hLout.ne']
      linarith
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Lipschitz bound for `trapProfile`:
`|Υ(r) - Υ(r')| ≤ max (h_plat / L_in) (h_plat / L_out) * |r - r'|`. -/
lemma trapProfile_lipschitz {r₁ r₂ L_in L_out h_plat h_cap : ℝ}
    (hLin : 0 < L_in) (hLout : 0 < L_out) (hplat : 0 ≤ h_plat) (r r' : ℝ) :
    |trapProfile r₁ r₂ L_in L_out h_plat h_cap r -
      trapProfile r₁ r₂ L_in L_out h_plat h_cap r'| ≤
      max (h_plat / L_in) (h_plat / L_out) * |r - r'| := by
  set M := max (h_plat / L_in) (h_plat / L_out)
  have hM1 : h_plat / L_in ≤ M := le_max_left _ _
  have hM2 : h_plat / L_out ≤ M := le_max_right _ _
  have h1 : |(r₁ - r) * (h_plat / L_in) - (r₁ - r') * (h_plat / L_in)| ≤ M * |r - r'| := by
    have heq : (r₁ - r) * (h_plat / L_in) - (r₁ - r') * (h_plat / L_in) =
        -(r - r') * (h_plat / L_in) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hplat hLin.le), mul_comm]
    exact mul_le_mul_of_nonneg_right hM1 (abs_nonneg _)
  have h2 : |(r - r₂) * (h_plat / L_out) - (r' - r₂) * (h_plat / L_out)| ≤ M * |r - r'| := by
    have heq : (r - r₂) * (h_plat / L_out) - (r' - r₂) * (h_plat / L_out) =
        (r - r') * (h_plat / L_out) := by ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hplat hLout.le), mul_comm]
    exact mul_le_mul_of_nonneg_right hM2 (abs_nonneg _)
  have hstep1 : |max ((r₁ - r) * (h_plat / L_in)) ((r - r₂) * (h_plat / L_out)) -
      max ((r₁ - r') * (h_plat / L_in)) ((r' - r₂) * (h_plat / L_out))| ≤ M * |r - r'| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)
  have hstep2 : |max 0 (max ((r₁ - r) * (h_plat / L_in)) ((r - r₂) * (h_plat / L_out))) -
      max 0 (max ((r₁ - r') * (h_plat / L_in)) ((r' - r₂) * (h_plat / L_out)))| ≤ M * |r - r'| := by
    have hmax0 : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := fun a b => by
      have h := abs_max_sub_max_le_max (0 : ℝ) a (0 : ℝ) b
      simpa using h
    exact (hmax0 _ _).trans hstep1
  have hmin_lip : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b => by
    rw [abs_le]
    have hab := abs_le.1 (le_refl |a - b|)
    rcases le_total c a with hca | hac
    · rcases le_total c b with hcb | hbc
      · simp only [min_eq_left hca, min_eq_left hcb, sub_self]; constructor <;> linarith
      · simp only [min_eq_left hca, min_eq_right hbc]; constructor <;> linarith
    · rcases le_total c b with hcb | hbc
      · simp only [min_eq_right hac, min_eq_left hcb]; constructor <;> linarith
      · simp only [min_eq_right hac, min_eq_right hbc]; constructor <;> linarith
  unfold trapProfile
  exact (hmin_lip h_cap _ _).trans hstep2

/-! ### 4. Integral soft minimum `softMin` (Proposition 9.1 Step 0(a)–(d) & Lemma F.4 Step 2) -/

/-- Integral soft minimum of `h : Vec3 → ℝ` over a domain `B ⊆ Vec3` at inverse temperature `β`:
`softMin β B h = -(1/β) log (|B|⁻¹ ∫_B exp(-β h(Y)) dY)`. -/
noncomputable def softMin (β : ℝ) (B : Set Vec3) (h : Vec3 → ℝ) : ℝ :=
  -(1 / β) * Real.log ((volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y))

/-- **Step 0(a), lower bound**: if `m ≤ h Y` on `B` (with `0 < volume.real B < ∞`),
then `m ≤ softMin β B h`. -/
theorem le_softMin {β m : ℝ} {B : Set Vec3} {h : Vec3 → ℝ}
    (hβ : 0 < β) (hB_m : MeasurableSet B) (hB_pos : 0 < volume.real B) (hB_fin : volume B ≠ ⊤)
    (hint : IntegrableOn (fun Y => Real.exp (-β * h Y)) B volume)
    (hm : ∀ Y ∈ B, m ≤ h Y) :
    m ≤ softMin β B h := by
  have hint_pos : 0 < ∫ Y in B, Real.exp (-β * h Y) := by
    have hpos_ae : ∀ᵐ Y ∂(volume.restrict B), 0 < Real.exp (-β * h Y) :=
      ae_of_all _ fun _ => Real.exp_pos _
    have hvol_ne : volume.restrict B ≠ 0 := by
      intro h0
      have : volume.real B = 0 := by
        unfold Measure.real
        have : volume B = 0 := by
          have := congrArg (fun ν : Measure Vec3 => ν univ) h0
          simpa [Measure.restrict_apply_univ] using this
        simp [this]
      linarith
    exact setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ => (Real.exp_pos _).le) hint |>.2 (by
        have hsupp : Function.support (fun Y => Real.exp (-β * h Y)) = univ := by
          ext Y; simp [(Real.exp_pos _).ne']
        rw [hsupp, Set.univ_inter]
        exact ENNReal.toReal_pos_iff.1 hB_pos |>.1)
  have hupper : ∫ Y in B, Real.exp (-β * h Y) ≤ volume.real B * Real.exp (-β * m) := by
    calc
      ∫ Y in B, Real.exp (-β * h Y)
          ≤ ∫ _Y in B, Real.exp (-β * m) := by
            refine setIntegral_mono_on hint (integrableOn_const hB_fin) hB_m fun Y hY => ?_
            exact Real.exp_le_exp.2 (by nlinarith [hm Y hY])
      _ = volume.real B * Real.exp (-β * m) := by rw [setIntegral_const, smul_eq_mul]
  have havg_le : (volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y) ≤ Real.exp (-β * m) := by
    calc
      (volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y)
          ≤ (volume.real B)⁻¹ * (volume.real B * Real.exp (-β * m)) :=
            mul_le_mul_of_nonneg_left hupper (inv_nonneg.2 hB_pos.le)
      _ = Real.exp (-β * m) := by field_simp [hB_pos.ne']
  have hlog_le : Real.log ((volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y)) ≤ -β * m := by
    rw [← Real.log_exp (-β * m)]
    exact Real.log_le_log (mul_pos (inv_pos.2 hB_pos) hint_pos) havg_le
  unfold softMin
  have h1 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 / β by positivity)
  have h2 : 1 / β * (-β * m) = -m := by field_simp [hβ.ne']
  linarith

/-- **Step 0(a), Lipschitz upper bound** (`sec6_shell.tex:23`):
for `B = Metric.ball 0 R₀`, if `h` is `L`-Lipschitz on `B`, `Metric.ball Y₀ (1/β) ⊆ B`,
and `h Y₀ ≤ g`, then `softMin β B h ≤ g + (L + 3 * log (β * R₀)) / β`. -/
theorem softMin_le_of_lipschitz {β R₀ L g : ℝ} {Y₀ : Vec3} {h : Vec3 → ℝ}
    (hβ : 0 < β) (hR₀ : 0 < R₀) (hL : 0 ≤ L)
    (hsub : Metric.ball Y₀ (1 / β) ⊆ Metric.ball (0 : Vec3) R₀)
    (hint : IntegrableOn (fun Y => Real.exp (-β * h Y)) (Metric.ball (0 : Vec3) R₀) volume)
    (hlip : ∀ Y ∈ Metric.ball Y₀ (1 / β), h Y ≤ h Y₀ + L * ‖Y - Y₀‖)
    (hY₀ : h Y₀ ≤ g) :
    softMin β (Metric.ball (0 : Vec3) R₀) h ≤ g + (L + 3 * Real.log (β * R₀)) / β := by
  set B := Metric.ball (0 : Vec3) R₀
  set b := Metric.ball Y₀ (1 / β)
  have hvol_ratio : volume.real b / volume.real B = (β * R₀) ^ (-3 : ℤ) := by
    have hvB : volume B = ENNReal.ofReal R₀ ^ 3 * volume (Metric.ball (0 : Vec3) 1) := by
      rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) hR₀.le,
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR₀.le]
    have hvb : volume b = ENNReal.ofReal (1 / β) ^ 3 * volume (Metric.ball (0 : Vec3) 1) := by
      rw [Measure.addHaar_ball (volume : Measure Vec3) Y₀ (show 0 ≤ 1 / β by positivity),
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow (show 0 ≤ 1 / β by positivity)]
    have hu_pos : 0 < volume.real (Metric.ball (0 : Vec3) 1) := by
      have hne0 : volume (Metric.ball (0 : Vec3) 1) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one).ne'
      have hnetop : volume (Metric.ball (0 : Vec3) 1) ≠ ⊤ :=
        (measure_ball_lt_top (x := (0 : Vec3)) (r := 1)).ne
      exact ENNReal.toReal_pos hne0 hnetop
    have hrB : volume.real B = R₀ ^ 3 * volume.real (Metric.ball (0 : Vec3) 1) := by
      simp only [Measure.real, hvB, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR₀.le]
    have hrb : volume.real b = (1 / β) ^ 3 * volume.real (Metric.ball (0 : Vec3) 1) := by
      simp only [Measure.real, hvb, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (show 0 ≤ 1 / β by positivity)]
    rw [hrb, hrB, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [hβ.ne', hR₀.ne', hu_pos.ne']
  have hB_pos : 0 < volume.real B := by
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) hR₀).ne'
      (measure_ball_lt_top (x := (0 : Vec3)) (r := R₀)).ne
  have hb_fin : volume b ≠ ⊤ := (measure_ball_lt_top (x := Y₀) (r := 1 / β)).ne
  -- Lower bound the integral on `B` by the integral on `b`
  have hlow : volume.real b * Real.exp (-β * (g + L / β)) ≤ ∫ Y in B, Real.exp (-β * h Y) := by
    calc
      volume.real b * Real.exp (-β * (g + L / β))
          = ∫ _Y in b, Real.exp (-β * (g + L / β)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ Y in b, Real.exp (-β * h Y) := by
            refine setIntegral_mono_on (integrableOn_const hb_fin)
              (hint.mono_set hsub) Metric.isOpen_ball.measurableSet fun Y hY => ?_
            have hdist : ‖Y - Y₀‖ < 1 / β := by simpa [b, Metric.mem_ball, dist_eq_norm] using hY
            have hh : h Y ≤ g + L / β := by
              have h1 := hlip Y hY
              have h2 : L * ‖Y - Y₀‖ ≤ L * (1 / β) :=
                mul_le_mul_of_nonneg_left hdist.le hL
              have h3 : L * (1 / β) = L / β := by ring
              linarith
            exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ ∫ Y in B, Real.exp (-β * h Y) :=
            setIntegral_mono_set hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
              (Filter.Eventually.of_forall hsub)
  have havg_ge : (β * R₀) ^ (-3 : ℤ) * Real.exp (-β * (g + L / β)) ≤
      (volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y) := by
    rw [← hvol_ratio, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hB_pos.le)
  have hpos_lhs : 0 < (β * R₀) ^ (-3 : ℤ) * Real.exp (-β * (g + L / β)) := by positivity
  have hlog_ge : Real.log ((β * R₀) ^ (-3 : ℤ) * Real.exp (-β * (g + L / β))) ≤
      Real.log ((volume.real B)⁻¹ * ∫ Y in B, Real.exp (-β * h Y)) :=
    Real.log_le_log hpos_lhs havg_ge
  have hlog_lhs : Real.log ((β * R₀) ^ (-3 : ℤ) * Real.exp (-β * (g + L / β))) =
      -3 * Real.log (β * R₀) - β * (g + L / β) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_zpow, Real.log_exp]
    push_cast
    ring
  rw [hlog_lhs] at hlog_ge
  unfold softMin
  have hmul := mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ 1 / β by positivity)
  have hrhs : -(1 / β) * (-3 * Real.log (β * R₀) - β * (g + L / β)) =
      g + (L + 3 * Real.log (β * R₀)) / β := by
    field_simp [hβ.ne']
    ring
  linarith

/-- **Step 0(b), Gibbs-average Jensen contraction** (`sec6_shell.tex:24`):
for any nonnegative weight `w` on a measurable domain `B` with `0 < Z = ∫_B w` and any vector
field `v : Vec3 → E` bounded in norm by `M`, the Gibbs average satisfies `‖Z⁻¹ ∫_B w v‖² ≤ M²`
(independent of the inverse temperature `β`). -/
theorem gibbs_average_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set Vec3} {w : Vec3 → ℝ} {v : Vec3 → E} {M : ℝ}
    (hB_m : MeasurableSet B) (hM : 0 ≤ M) (hw_nn : ∀ Y ∈ B, 0 ≤ w Y)
    (hZ_pos : 0 < ∫ Y in B, w Y)
    (hw_int : IntegrableOn w B volume)
    (hv_int : IntegrableOn (fun Y => w Y • v Y) B volume)
    (hv_le : ∀ Y ∈ B, ‖v Y‖ ≤ M) :
    ‖(∫ Y in B, w Y)⁻¹ • ∫ Y in B, w Y • v Y‖ ^ 2 ≤ M ^ 2 := by
  have hnorm_le : ‖(∫ Y in B, w Y)⁻¹ • ∫ Y in B, w Y • v Y‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ_pos)]
    have h1 : ‖∫ Y in B, w Y • v Y‖ ≤ ∫ Y in B, ‖w Y • v Y‖ := norm_integral_le_integral_norm _
    have h2 : ∫ Y in B, ‖w Y • v Y‖ ≤ ∫ Y in B, M * w Y := by
      refine setIntegral_mono_on hv_int.norm (hw_int.const_mul M) hB_m fun Y hY => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn Y hY), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hv_le Y hY) (hw_nn Y hY)
    have h3 : ∫ Y in B, M * w Y = M * ∫ Y in B, w Y := integral_const_mul M w
    have h4 : ‖∫ Y in B, w Y • v Y‖ ≤ M * ∫ Y in B, w Y := by linarith
    calc
      (∫ Y in B, w Y)⁻¹ * ‖∫ Y in B, w Y • v Y‖
          ≤ (∫ Y in B, w Y)⁻¹ * (M * ∫ Y in B, w Y) :=
            mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hZ_pos.le)
      _ = M := by field_simp [hZ_pos.ne']
  nlinarith [norm_nonneg ((∫ Y in B, w Y)⁻¹ • ∫ Y in B, w Y • v Y)]

/-- **Step 0(c), Boundary flux exponential bound** (`sec6_shell.tex:31`, `appC_core.tex:130`):
if `softMin β B h < a_thr` (so `∫_B exp(-β h) = |B| exp(-β softMin)` is bounded below by
`|B| exp(-β a_thr)`), and on the boundary the flux numerator is at most `area * exp(-β h_bdry)`,
then the boundary flux `(1/β) * num / ∫_B exp(-β h)` is at most
`(area / (β * |B|)) * exp(-β * (h_bdry - a_thr))`.
For a ball of radius `R₀` in `ℝ³`, `area / |B| = 3 / R₀`. -/
theorem softMin_flux_bound {β a_thr h_bdry volB areaB num : ℝ} {B : Set Vec3} {h : Vec3 → ℝ}
    (hβ : 0 < β) (hvol : 0 < volB) (harea : 0 ≤ areaB) (hvol_eq : volB = volume.real B)
    (hZ_pos : 0 < ∫ Y in B, Real.exp (-β * h Y))
    (hsoft : softMin β B h < a_thr)
    (hnum : num ≤ areaB * Real.exp (-β * h_bdry)) :
    (1 / β) * (num / ∫ Y in B, Real.exp (-β * h Y)) ≤
      (areaB / (β * volB)) * Real.exp (-β * (h_bdry - a_thr)) := by
  have hZ_eq : ∫ Y in B, Real.exp (-β * h Y) = volB * Real.exp (-β * softMin β B h) := by
    unfold softMin
    rw [← hvol_eq]
    have hmul : -β * (-(1 / β) * Real.log (volB⁻¹ * ∫ Y in B, Real.exp (-β * h Y))) =
        Real.log (volB⁻¹ * ∫ Y in B, Real.exp (-β * h Y)) := by
      field_simp [hβ.ne']
    rw [hmul, Real.exp_log (mul_pos (inv_pos.2 hvol) hZ_pos)]
    field_simp [hvol.ne']
  have hZ_ge : volB * Real.exp (-β * a_thr) ≤ ∫ Y in B, Real.exp (-β * h Y) := by
    rw [hZ_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hvol.le
  have hdiv : num / ∫ Y in B, Real.exp (-β * h Y) ≤
      (areaB * Real.exp (-β * h_bdry)) / (volB * Real.exp (-β * a_thr)) := by
    rcases le_or_gt num 0 with hnum0 | hnum0
    · have harea_nn : 0 ≤ areaB * Real.exp (-β * h_bdry) :=
        mul_nonneg harea (Real.exp_pos _).le
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum0 hZ_pos.le)
        (div_nonneg harea_nn (by positivity))
    · calc
        num / ∫ Y in B, Real.exp (-β * h Y)
            ≤ (areaB * Real.exp (-β * h_bdry)) / ∫ Y in B, Real.exp (-β * h Y) :=
              div_le_div_of_nonneg_right hnum hZ_pos.le
        _ ≤ (areaB * Real.exp (-β * h_bdry)) / (volB * Real.exp (-β * a_thr)) :=
              div_le_div_of_nonneg_left (le_trans hnum0.le hnum) (by positivity) hZ_ge
  have hrew : (1 / β) * ((areaB * Real.exp (-β * h_bdry)) / (volB * Real.exp (-β * a_thr))) =
      (areaB / (β * volB)) * Real.exp (-β * (h_bdry - a_thr)) := by
    have hexp : Real.exp (-β * h_bdry) / Real.exp (-β * a_thr) =
        Real.exp (-β * (h_bdry - a_thr)) := by
      rw [← Real.exp_sub]
      congr 1; ring
    calc
      (1 / β) * ((areaB * Real.exp (-β * h_bdry)) / (volB * Real.exp (-β * a_thr)))
          = (areaB / (β * volB)) * (Real.exp (-β * h_bdry) / Real.exp (-β * a_thr)) := by ring
      _ = (areaB / (β * volB)) * Real.exp (-β * (h_bdry - a_thr)) := by rw [hexp]
  calc
    (1 / β) * (num / ∫ Y in B, Real.exp (-β * h Y))
        ≤ (1 / β) * ((areaB * Real.exp (-β * h_bdry)) / (volB * Real.exp (-β * a_thr))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (areaB / (β * volB)) * Real.exp (-β * (h_bdry - a_thr)) := hrew

/-- **Step 0(d), Minimizer localization** (`sec6_shell.tex:33`, `appC_core.tex:132`):
if `g_b ≥ 0`, `Υ ≥ 0`, and `Y₀` minimizes `g_b + Υ` on `B` with `softMin β B (g_b + Υ) < a_thr`,
then `g_b Y₀ < a_thr` AND `Υ Y₀ < a_thr`. -/
theorem softMin_minimizer_loc {β a_thr : ℝ} {B : Set Vec3} {g_b Υ : Vec3 → ℝ} {Y₀ : Vec3}
    (hβ : 0 < β) (hB_m : MeasurableSet B) (hB_pos : 0 < volume.real B) (hB_fin : volume B ≠ ⊤)
    (hint : IntegrableOn (fun Y => Real.exp (-β * (g_b Y + Υ Y))) B volume)
    (hg_nn : 0 ≤ g_b Y₀) (hΥ_nn : 0 ≤ Υ Y₀)
    (hmin : ∀ Y ∈ B, g_b Y₀ + Υ Y₀ ≤ g_b Y + Υ Y)
    (hsoft : softMin β B (fun Y => g_b Y + Υ Y) < a_thr) :
    g_b Y₀ < a_thr ∧ Υ Y₀ < a_thr := by
  have hle : g_b Y₀ + Υ Y₀ ≤ softMin β B (fun Y => g_b Y + Υ Y) :=
    le_softMin hβ hB_m hB_pos hB_fin hint hmin
  exact ⟨by linarith, by linarith⟩

end PauliFierzUV.PaperII
