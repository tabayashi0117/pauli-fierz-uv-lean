import PauliFierzUV.Foundations.Analysis.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Smooth Cutoffs, IMS Windows, and Partitions of Unity

We construct smooth cutoffs and partitions of unity directly from Mathlib's `expNegInvGlue`
and `Real.smoothTransition`:
1. Derivatives and explicit uniform gradient bounds for `Real.smoothTransition`.
2. Smooth partition-of-unity pair `eta0`, `eta1` (`eta0² + eta1² = 1`).
3. Smooth quadratic depression cutoff `smoothStepSq` satisfying `(χ̃')² ≤ C χ̃ / (b - a)²`.
4. Explicit 1D and `d`-dimensional `C_c^∞` IMS localization windows `imsWindow`, `imsWindowD`
   supported in `(-1/2, 1/2)` (resp. `(-1/2, 1/2)^d`) with `∫ j² = 1` and `∫ (j')² ≤ 2π²`.
5. Locally finite smooth lattice cube partition of unity `latticePartitionD` with
   `∑_m χ_m(x)² = 1` and uniform gradient-squared sum bound.
6. Smooth radial shell partition (`radialShell0² + radialShell1² = 1`) and lifted norm
   `liftedNorm a x = √(‖x‖² + a²)`.
-/

noncomputable section

open MeasureTheory Set Finset
open scoped Topology ContDiff InnerProductSpace

namespace PauliFierzUV.Foundations.Analysis

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : E => (1 : ℝ))
  | insert a s ha ih =>
    have ha_cd : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cd : ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact ha_cd.mul hs_cd

/-! ### 1. Derivatives and Uniform Bounds for `expNegInvGlue` and `Real.smoothTransition` -/

/-- Exact derivative of `expNegInvGlue` everywhere on `ℝ`. -/
lemma hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.derivative_one] using h

lemma deriv_expNegInvGlue (x : ℝ) :
    deriv expNegInvGlue x = x⁻¹ ^ 2 * expNegInvGlue x :=
  (hasDerivAt_expNegInvGlue x).deriv

/-- Elementary exponential bound: `t² exp(-t) ≤ 2` for all `t ≥ 0`. -/
lemma sq_mul_exp_neg_le_two {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have hsum : t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  linarith

/-- Elementary bound `x⁻¹ ^ 2 * expNegInvGlue x ≤ 2` for every `x : ℝ`. -/
lemma inv_sq_mul_expNegInvGlue_le_two (x : ℝ) :
    x⁻¹ ^ 2 * expNegInvGlue x ≤ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]; norm_num
  · simp only [expNegInvGlue, not_le.mpr hx, ↓reduceIte]
    exact sq_mul_exp_neg_le_two (inv_nonneg.mpr hx.le)

/-- Symmetry identity: `smoothTransition x + smoothTransition (1 - x) = 1`. -/
lemma smoothTransition_add_symm (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self hpos.ne']

/-- Exact derivative of `Real.smoothTransition` everywhere on `ℝ`. -/
lemma hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition
      ((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (expNegInvGlue x * expNegInvGlue (1 - x)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have hf : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x :=
    hasDerivAt_expNegInvGlue x
  have hg1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    have hc : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
        ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
      (hasDerivAt_expNegInvGlue (1 - x)).comp x hg1
    convert hc using 1
    ring
  have hden_ne : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have hdiv : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      ((x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (x⁻¹ ^ 2 * expNegInvGlue x + -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hf.div (hf.add hg) hden_ne
  change HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y))) _ x
  convert hdiv using 1
  field_simp [hden_ne]
  ring

lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  rw [(hasDerivAt_smoothTransition x).deriv]
  exact div_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))) (sq_nonneg _)

/-- Uniform explicit upper bound `deriv Real.smoothTransition x ≤ 32` for all `x : ℝ`. -/
lemma deriv_smoothTransition_le (x : ℝ) : deriv Real.smoothTransition x ≤ 32 := by
  rw [(hasDerivAt_smoothTransition x).deriv]
  set e1 : ℝ := expNegInvGlue x
  set e2 : ℝ := expNegInvGlue (1 - x)
  have he1 : 0 ≤ e1 := expNegInvGlue.nonneg x
  have he2 : 0 ≤ e2 := expNegInvGlue.nonneg (1 - x)
  have hden : 0 < e1 + e2 := Real.smoothTransition.pos_denom x
  have hden_lb : Real.exp (-2) ≤ e1 + e2 := by
    rcases le_total x (1 / 2) with hx | hx
    · have hpos : (0 : ℝ) < 1 - x := by linarith
      have hle : Real.exp (-2) ≤ e2 := by
        simp only [e2, expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
        refine Real.exp_le_exp.mpr ?_
        have hinv : (1 - x)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      linarith
    · have hpos : (0 : ℝ) < x := by linarith
      have hle : Real.exp (-2) ≤ e1 := by
        simp only [e1, expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
        refine Real.exp_le_exp.mpr ?_
        have hinv : x⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      linarith
  have h1 : x⁻¹ ^ 2 * e1 ≤ 2 := inv_sq_mul_expNegInvGlue_le_two x
  have h2 : (1 - x)⁻¹ ^ 2 * e2 ≤ 2 := inv_sq_mul_expNegInvGlue_le_two (1 - x)
  have hexp2 : Real.exp 2 ≤ 8 := by
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have hinv_den : (e1 + e2)⁻¹ ≤ 8 := by
    calc (e1 + e2)⁻¹ ≤ (Real.exp (-2))⁻¹ := inv_anti₀ (Real.exp_pos _) hden_lb
      _ = Real.exp 2 := by rw [Real.exp_neg, inv_inv]
      _ ≤ 8 := hexp2
  have hnum : (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (e1 * e2) ≤ 4 * (e1 + e2) := by
    have ha : x⁻¹ ^ 2 * e1 * e2 ≤ 2 * e2 := mul_le_mul_of_nonneg_right h1 he2
    have hb : (1 - x)⁻¹ ^ 2 * e2 * e1 ≤ 2 * e1 := mul_le_mul_of_nonneg_right h2 he1
    nlinarith
  calc (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * (e1 * e2) / (e1 + e2) ^ 2
      ≤ 4 * (e1 + e2) / (e1 + e2) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 4 * (e1 + e2)⁻¹ := by field_simp [hden.ne']
    _ ≤ 4 * 8 := by linarith
    _ = 32 := by norm_num

lemma abs_deriv_smoothTransition_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ 32 := by
  rw [abs_of_nonneg (deriv_smoothTransition_nonneg x)]
  exact deriv_smoothTransition_le x

lemma deriv_smoothTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  rw [(hasDerivAt_smoothTransition x).deriv, expNegInvGlue.zero_of_nonpos hx, zero_mul, mul_zero,
    zero_div]

lemma deriv_smoothTransition_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rw [(hasDerivAt_smoothTransition x).deriv, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx),
    mul_zero, mul_zero, zero_div]

/-! ### 2. Smooth Partition-of-Unity Pair `eta0`, `eta1` (`eta0² + eta1² = 1`) -/

/-- Smooth decreasing transition function `η₀(x) = cos((π/2) smoothTransition x)` with
`η₀ = 1` on `(-∞, 0]` and `η₀ = 0` on `[1, ∞)`. -/
def eta0 (x : ℝ) : ℝ := Real.cos ((Real.pi / 2) * Real.smoothTransition x)

/-- Smooth increasing transition function `η₁(x) = sin((π/2) smoothTransition x)` with
`η₁ = 0` on `(-∞, 0]` and `η₁ = 1` on `[1, ∞)`. -/
def eta1 (x : ℝ) : ℝ := Real.sin ((Real.pi / 2) * Real.smoothTransition x)

lemma contDiff_eta0 : ContDiff ℝ ∞ eta0 :=
  Real.contDiff_cos.comp (contDiff_const.mul Real.smoothTransition.contDiff)

lemma contDiff_eta1 : ContDiff ℝ ∞ eta1 :=
  Real.contDiff_sin.comp (contDiff_const.mul Real.smoothTransition.contDiff)

lemma eta0_sq_add_eta1_sq (x : ℝ) : eta0 x ^ 2 + eta1 x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

lemma eta0_nonneg (x : ℝ) : 0 ≤ eta0 x := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have := Real.smoothTransition.nonneg x
    nlinarith [Real.pi_pos]
  · have := Real.smoothTransition.le_one x
    nlinarith [Real.pi_pos]

lemma eta0_le_one (x : ℝ) : eta0 x ≤ 1 := Real.cos_le_one _

lemma eta1_nonneg (x : ℝ) : 0 ≤ eta1 x := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg x)
  · have := Real.smoothTransition.le_one x
    nlinarith [Real.pi_pos]

lemma eta1_le_one (x : ℝ) : eta1 x ≤ 1 := Real.sin_le_one _

lemma eta0_of_nonpos {x : ℝ} (hx : x ≤ 0) : eta0 x = 1 := by
  simp [eta0, Real.smoothTransition.zero_of_nonpos hx]

lemma eta0_of_one_le {x : ℝ} (hx : 1 ≤ x) : eta0 x = 0 := by
  simp [eta0, Real.smoothTransition.one_of_one_le hx, Real.cos_pi_div_two]

lemma eta1_of_nonpos {x : ℝ} (hx : x ≤ 0) : eta1 x = 0 := by
  simp [eta1, Real.smoothTransition.zero_of_nonpos hx]

lemma eta1_of_one_le {x : ℝ} (hx : 1 ≤ x) : eta1 x = 1 := by
  simp [eta1, Real.smoothTransition.one_of_one_le hx, Real.sin_pi_div_two]

lemma hasDerivAt_eta0 (x : ℝ) :
    HasDerivAt eta0
      (-(Real.pi / 2) * deriv Real.smoothTransition x * eta1 x) x := by
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hasDerivAt_smoothTransition x).deriv ▸ hasDerivAt_smoothTransition x
  have h1 := (Real.hasDerivAt_cos ((Real.pi / 2) * Real.smoothTransition x)).comp x
    (hs.const_mul (Real.pi / 2))
  have heq : eta0 = Real.cos ∘ fun y : ℝ => (Real.pi / 2) * Real.smoothTransition y := rfl
  rw [heq]
  convert h1 using 1
  simp only [eta1]; ring

lemma hasDerivAt_eta1 (x : ℝ) :
    HasDerivAt eta1
      ((Real.pi / 2) * deriv Real.smoothTransition x * eta0 x) x := by
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hasDerivAt_smoothTransition x).deriv ▸ hasDerivAt_smoothTransition x
  have h1 := (Real.hasDerivAt_sin ((Real.pi / 2) * Real.smoothTransition x)).comp x
    (hs.const_mul (Real.pi / 2))
  have heq : eta1 = Real.sin ∘ fun y : ℝ => (Real.pi / 2) * Real.smoothTransition y := rfl
  rw [heq]
  convert h1 using 1
  simp only [eta0]; ring

lemma deriv_eta0_sq_add_deriv_eta1_sq (x : ℝ) :
    deriv eta0 x ^ 2 + deriv eta1 x ^ 2 =
      ((Real.pi / 2) * deriv Real.smoothTransition x) ^ 2 := by
  rw [(hasDerivAt_eta0 x).deriv, (hasDerivAt_eta1 x).deriv]
  have hpy := eta0_sq_add_eta1_sq x
  calc (-(Real.pi / 2) * deriv Real.smoothTransition x * eta1 x) ^ 2 +
        ((Real.pi / 2) * deriv Real.smoothTransition x * eta0 x) ^ 2
      = ((Real.pi / 2) * deriv Real.smoothTransition x) ^ 2 * (eta0 x ^ 2 + eta1 x ^ 2) := by ring
    _ = ((Real.pi / 2) * deriv Real.smoothTransition x) ^ 2 := by rw [hpy, mul_one]

lemma deriv_eta0_sq_add_deriv_eta1_sq_le (x : ℝ) :
    deriv eta0 x ^ 2 + deriv eta1 x ^ 2 ≤ (16 * Real.pi) ^ 2 := by
  rw [deriv_eta0_sq_add_deriv_eta1_sq]
  have h1 : 0 ≤ (Real.pi / 2) * deriv Real.smoothTransition x :=
    mul_nonneg (by positivity) (deriv_smoothTransition_nonneg x)
  have h2 : (Real.pi / 2) * deriv Real.smoothTransition x ≤ 16 * Real.pi := by
    have := deriv_smoothTransition_le x
    nlinarith [Real.pi_pos]
  nlinarith

/-! ### 3. Smooth Quadratic Depression Cutoff `smoothStepSq` -/

/-- Smooth quadratic step function `χ̃(x) = smoothTransition((x - a)/(b - a))²`: vanishes on
`(-∞, a]`, equals `1` on `[b, ∞)`, and satisfies `(χ̃')² ≤ (64 / (b - a))² χ̃`. -/
def smoothStepSq (a b : ℝ) (x : ℝ) : ℝ :=
  (Real.smoothTransition ((x - a) / (b - a))) ^ 2

lemma contDiff_smoothStepSq (a b : ℝ) : ContDiff ℝ ∞ (smoothStepSq a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))).pow 2

lemma smoothStepSq_nonneg (a b x : ℝ) : 0 ≤ smoothStepSq a b x := sq_nonneg _

lemma smoothStepSq_le_one (a b x : ℝ) : smoothStepSq a b x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((x - a) / (b - a))
  have h1 := Real.smoothTransition.le_one ((x - a) / (b - a))
  unfold smoothStepSq
  nlinarith

lemma smoothStepSq_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : smoothStepSq a b x = 0 := by
  have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  simp [smoothStepSq, Real.smoothTransition.zero_of_nonpos hle]

lemma smoothStepSq_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : smoothStepSq a b x = 1 := by
  have hge : 1 ≤ (x - a) / (b - a) := by
    rw [one_le_div (sub_pos.mpr hab)]
    linarith
  simp [smoothStepSq, Real.smoothTransition.one_of_one_le hge]

lemma deriv_smoothStepSq_sq_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    deriv (smoothStepSq a b) x ^ 2 ≤ (64 / (b - a)) ^ 2 * smoothStepSq a b x := by
  set y : ℝ := (x - a) / (b - a)
  have hlin : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id' x).sub_const a).div_const (b - a)
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
    (hasDerivAt_smoothTransition y).deriv ▸ hasDerivAt_smoothTransition y
  have hcomp : HasDerivAt (smoothStepSq a b)
      (2 * Real.smoothTransition y * (deriv Real.smoothTransition y * (1 / (b - a)))) x := by
    have h1 := hs.comp x hlin
    have h2 := h1.pow 2
    have heq : smoothStepSq a b = (Real.smoothTransition ∘ fun t : ℝ => (t - a) / (b - a)) ^ 2 := rfl
    rw [heq]
    convert h2 using 1
    simp [y]
  rw [hcomp.deriv, smoothStepSq]
  have hle : deriv Real.smoothTransition y ≤ 32 := deriv_smoothTransition_le y
  have hnn : 0 ≤ deriv Real.smoothTransition y := deriv_smoothTransition_nonneg y
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbound : (2 * deriv Real.smoothTransition y * (1 / (b - a))) ^ 2 ≤ (64 / (b - a)) ^ 2 := by
    have h1 : 0 ≤ 2 * deriv Real.smoothTransition y * (1 / (b - a)) := by positivity
    have h2 : 2 * deriv Real.smoothTransition y * (1 / (b - a)) ≤ 64 / (b - a) := by
      have : 2 * deriv Real.smoothTransition y * (1 / (b - a)) =
          (2 * deriv Real.smoothTransition y) / (b - a) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hba.le
    nlinarith
  calc (2 * Real.smoothTransition y * (deriv Real.smoothTransition y * (1 / (b - a)))) ^ 2
      = (2 * deriv Real.smoothTransition y * (1 / (b - a))) ^ 2 * (Real.smoothTransition y) ^ 2 := by ring
    _ ≤ (64 / (b - a)) ^ 2 * (Real.smoothTransition y) ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

/-! ### 4. Explicit `C_c^∞((-1/2, 1/2))` IMS Window with `∫ j² = 1` and `∫ (j')² ≤ 2π²` -/

/-- Unnormalized smooth bump on `(-9/20, 9/20)`:
`f(t) = ((9/20)² - t²) * expNegInvGlue (100 * ((9/20)² - t²))`. -/
def imsWindowRaw (t : ℝ) : ℝ :=
  ((9 / 20 : ℝ) ^ 2 - t ^ 2) * expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))

lemma contDiff_imsWindowRaw : ContDiff ℝ ∞ imsWindowRaw :=
  (contDiff_const.sub (contDiff_id.pow 2)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))))

lemma imsWindowRaw_nonneg (t : ℝ) : 0 ≤ imsWindowRaw t := by
  unfold imsWindowRaw
  rcases le_or_gt ((9 / 20 : ℝ) ^ 2 - t ^ 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
  · exact mul_nonneg h.le (expNegInvGlue.nonneg _)

lemma imsWindowRaw_even (t : ℝ) : imsWindowRaw (-t) = imsWindowRaw t := by
  simp [imsWindowRaw]

lemma imsWindowRaw_eq_zero_of_ge {t : ℝ} (ht : (9 / 20 : ℝ) ≤ |t|) : imsWindowRaw t = 0 := by
  have hsq : (9 / 20 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (by norm_num) ht 2
  have hle : 100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2) ≤ 0 := by linarith
  simp [imsWindowRaw, expNegInvGlue.zero_of_nonpos hle]

lemma tsupport_imsWindowRaw_subset : tsupport imsWindowRaw ⊆ Set.Icc (-9 / 20 : ℝ) (9 / 20) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  by_contra hnot
  apply ht
  refine imsWindowRaw_eq_zero_of_ge ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma hasCompactSupport_imsWindowRaw : HasCompactSupport imsWindowRaw :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport imsWindowRaw) tsupport_imsWindowRaw_subset

/-- Exact derivative of `imsWindowRaw` everywhere on `ℝ`. -/
lemma hasDerivAt_imsWindowRaw (t : ℝ) :
    HasDerivAt imsWindowRaw
      ((-2 * t) * expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2)) +
        ((9 / 20 : ℝ) ^ 2 - t ^ 2) *
          ((100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))⁻¹ ^ 2 *
            expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))) * (100 * (-2 * t))) t := by
  have hu : HasDerivAt (fun x : ℝ => (9 / 20 : ℝ) ^ 2 - x ^ 2) (-2 * t) t := by
    have h1 := (hasDerivAt_pow 2 t).const_sub ((9 / 20 : ℝ) ^ 2)
    convert h1 using 1
    ring
  have he : HasDerivAt (fun x : ℝ => expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - x ^ 2)))
      (((100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))⁻¹ ^ 2 *
        expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))) * (100 * (-2 * t))) t :=
    (hasDerivAt_expNegInvGlue _).comp t (hu.const_mul 100)
  have hmul : HasDerivAt (fun x : ℝ => ((9 / 20 : ℝ) ^ 2 - x ^ 2) *
        expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - x ^ 2)))
      ((-2 * t) * expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2)) +
        ((9 / 20 : ℝ) ^ 2 - t ^ 2) *
          (((100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))⁻¹ ^ 2 *
            expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2))) * (100 * (-2 * t)))) t :=
    hu.mul he
  change HasDerivAt (fun x : ℝ => ((9 / 20 : ℝ) ^ 2 - x ^ 2) *
        expNegInvGlue (100 * ((9 / 20 : ℝ) ^ 2 - x ^ 2))) _ t
  convert hmul using 1
  ring

lemma deriv_imsWindowRaw_eq_zero_of_ge {t : ℝ} (ht : (9 / 20 : ℝ) ≤ |t|) :
    deriv imsWindowRaw t = 0 := by
  rw [(hasDerivAt_imsWindowRaw t).deriv]
  have hsq : (9 / 20 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (by norm_num) ht 2
  have hle : 100 * ((9 / 20 : ℝ) ^ 2 - t ^ 2) ≤ 0 := by linarith
  simp [expNegInvGlue.zero_of_nonpos hle]

lemma deriv_imsWindowRaw_sq_le (t : ℝ) : deriv imsWindowRaw t ^ 2 ≤ 4 * t ^ 2 := by
  rw [(hasDerivAt_imsWindowRaw t).deriv]
  set u : ℝ := (9 / 20 : ℝ) ^ 2 - t ^ 2
  rcases le_or_gt u 0 with hu | hu
  · have h0 : expNegInvGlue (100 * u) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    rw [h0]; simp; positivity
  · set y : ℝ := 100 * u
    have hy : 0 < y := by positivity
    have hval : (-2 * t) * expNegInvGlue y + u * (y⁻¹ ^ 2 * expNegInvGlue y) * (100 * (-2 * t)) =
        (-2 * t) * ((1 + y⁻¹) * Real.exp (-y⁻¹)) := by
      have heq : expNegInvGlue y = Real.exp (-y⁻¹) := by
        simp [expNegInvGlue, not_le.mpr hy]
      rw [heq]
      have huy : u * y⁻¹ ^ 2 * 100 = y⁻¹ := by
        simp only [y]
        field_simp [hu.ne']
      calc (-2 * t) * Real.exp (-y⁻¹) + u * (y⁻¹ ^ 2 * Real.exp (-y⁻¹)) * (100 * (-2 * t))
          = (-2 * t) * Real.exp (-y⁻¹) + (u * y⁻¹ ^ 2 * 100) * (-2 * t) * Real.exp (-y⁻¹) := by ring
        _ = (-2 * t) * Real.exp (-y⁻¹) + y⁻¹ * (-2 * t) * Real.exp (-y⁻¹) := by rw [huy]
        _ = (-2 * t) * ((1 + y⁻¹) * Real.exp (-y⁻¹)) := by ring
    rw [hval, mul_pow]
    have hfactor_nn : 0 ≤ (1 + y⁻¹) * Real.exp (-y⁻¹) := by positivity
    have hfactor_le : (1 + y⁻¹) * Real.exp (-y⁻¹) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp y⁻¹]
    have hsq_le : ((1 + y⁻¹) * Real.exp (-y⁻¹)) ^ 2 ≤ 1 := by nlinarith
    calc (-2 * t) ^ 2 * ((1 + y⁻¹) * Real.exp (-y⁻¹)) ^ 2
        ≤ (-2 * t) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = 4 * t ^ 2 := by ring

/-- Pointwise lower bound on `imsWindowRaw t ^ 2` inside `[-9/20, 9/20]`. -/
lemma imsWindowRaw_sq_ge {t : ℝ} (ht : t ∈ Set.Icc (-(9 / 20 : ℝ)) (9 / 20)) :
    ((9 / 20 : ℝ) ^ 2 - t ^ 2) ^ 2 - (1 / 50 : ℝ) * ((9 / 20 : ℝ) ^ 2 - t ^ 2) ≤
      (imsWindowRaw t) ^ 2 := by
  set u : ℝ := (9 / 20 : ℝ) ^ 2 - t ^ 2
  have hu_nn : 0 ≤ u := by
    have habs : |t| ≤ 9 / 20 := abs_le.mpr ht
    have hsq : t ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    dsimp only [u]
    linarith
  rcases hu_nn.eq_or_lt with hu0 | hu_pos
  · have h0 : u = 0 := hu0.symm
    rw [h0]
    norm_num
    exact sq_nonneg _
  · have hy : 0 < 100 * u := by positivity
    have heq : imsWindowRaw t ^ 2 = u ^ 2 * Real.exp (-(1 / (50 * u))) := by
      change (u * expNegInvGlue (100 * u)) ^ 2 = u ^ 2 * Real.exp (-(1 / (50 * u)))
      simp only [expNegInvGlue, not_le.mpr hy, ↓reduceIte, mul_pow]
      congr 1
      rw [sq, ← Real.exp_add]
      congr 1
      field_simp [hu_pos.ne']
      ring
    rw [heq]
    have hexp : 1 - 1 / (50 * u) ≤ Real.exp (-(1 / (50 * u))) := by
      linarith [Real.add_one_le_exp (-(1 / (50 * u)))]
    calc u ^ 2 - (1 / 50 : ℝ) * u
        = u ^ 2 * (1 - 1 / (50 * u)) := by field_simp [hu_pos.ne']
      _ ≤ u ^ 2 * Real.exp (-(1 / (50 * u))) := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

/-- `L²` norm squared of `imsWindowRaw`. -/
def imsWindowNormSq : ℝ := ∫ t : ℝ, (imsWindowRaw t) ^ 2

private lemma integral_even_pow_symm (r : ℝ) (k : ℕ) :
    ∫ t in (-r)..r, t ^ (2 * k) = 2 * r ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ x ∈ Set.uIcc (-r) r,
      HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (x ^ (2 * k)) x := by
    intro x _
    have h1 := (hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1 : ℕ) : ℝ)
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert h1 using 1
    rw [Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.pow (2 * k)).intervalIntegrable (-r) r)]
  have hodd : (-r) ^ (2 * k + 1) = -(r ^ (2 * k + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [hodd]
  ring

lemma imsWindowNormSq_ge : (142 / 750 : ℝ) * (9 / 20 : ℝ) ^ 3 ≤ imsWindowNormSq := by
  set r : ℝ := 9 / 20
  have hr : 0 < r := by positivity
  have hsupp_eq : imsWindowNormSq = ∫ t in (-r)..r, (imsWindowRaw t) ^ 2 := by
    rw [imsWindowNormSq, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnot : t ∉ tsupport imsWindowRaw := fun h => by
      have hmem := tsupport_imsWindowRaw_subset h
      apply ht
      refine ⟨?_, hmem.2⟩
      have h1 : (-9 / 20 : ℝ) = -r := by norm_num [r]
      rw [← h1]
      exact hmem.1
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hsupp_eq]
  have hpoly_int : ∫ t in (-r)..r, ((r ^ 2 - t ^ 2) ^ 2 - (1 / 50 : ℝ) * (r ^ 2 - t ^ 2)) =
      (142 / 750 : ℝ) * r ^ 3 := by
    have hexpand : ∀ t : ℝ, (r ^ 2 - t ^ 2) ^ 2 - (1 / 50 : ℝ) * (r ^ 2 - t ^ 2) =
        (r ^ 4 - (1 / 50 : ℝ) * r ^ 2) * t ^ (2 * 0) +
        (-(2 * r ^ 2) + 1 / 50) * t ^ (2 * 1) +
        t ^ (2 * 2) := fun t => by ring
    simp_rw [hexpand]
    have hi0 : IntervalIntegrable (fun t : ℝ => (r ^ 4 - (1 / 50 : ℝ) * r ^ 2) * t ^ (2 * 0))
        volume (-r) r := (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t : ℝ => (-(2 * r ^ 2) + 1 / 50) * t ^ (2 * 1))
        volume (-r) r := (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (2 * 2)) volume (-r) r :=
      (continuous_id.pow _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_even_pow_symm r 0, integral_even_pow_symm r 1, integral_even_pow_symm r 2]
    norm_num [r]
  rw [← hpoly_int]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht => imsWindowRaw_sq_ge ht
  · exact (((continuous_const.sub (continuous_id.pow 2)).pow 2).sub
      (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))).intervalIntegrable _ _
  · exact (contDiff_imsWindowRaw.continuous.pow 2).intervalIntegrable _ _

lemma imsWindowNormSq_pos : 0 < imsWindowNormSq :=
  lt_of_lt_of_le (by positivity) imsWindowNormSq_ge

lemma integral_deriv_imsWindowRaw_sq_le :
    ∫ t : ℝ, deriv imsWindowRaw t ^ 2 ≤ (8 / 3 : ℝ) * (9 / 20 : ℝ) ^ 3 := by
  set r : ℝ := 9 / 20
  have hr : 0 < r := by positivity
  have hsupp_eq : ∫ t : ℝ, deriv imsWindowRaw t ^ 2 = ∫ t in (-r)..r, deriv imsWindowRaw t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r), ← integral_Icc_eq_integral_Ioc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have habs : r ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [deriv_imsWindowRaw_eq_zero_of_ge habs]
  rw [hsupp_eq]
  have hbound : ∫ t in (-r)..r, 4 * t ^ 2 = (8 / 3 : ℝ) * r ^ 3 := by
    rw [intervalIntegral.integral_const_mul]
    have h := integral_even_pow_symm r 1
    norm_num at h
    rw [h]
    ring
  rw [← hbound]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t _ => deriv_imsWindowRaw_sq_le t
  · exact ((contDiff_imsWindowRaw.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _

/-- Normalized 1D `C_c^∞((-1/2, 1/2))` IMS window function `j` with `∫ j² = 1` and `∫ (j')² ≤ 2π²`. -/
def imsWindow (t : ℝ) : ℝ := (Real.sqrt imsWindowNormSq)⁻¹ * imsWindowRaw t

lemma contDiff_imsWindow : ContDiff ℝ ∞ imsWindow :=
  contDiff_const.mul contDiff_imsWindowRaw

lemma imsWindow_nonneg (t : ℝ) : 0 ≤ imsWindow t :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (imsWindowRaw_nonneg t)

lemma imsWindow_even (t : ℝ) : imsWindow (-t) = imsWindow t := by
  simp [imsWindow, imsWindowRaw_even]

lemma tsupport_imsWindow_subset_Icc : tsupport imsWindow ⊆ Set.Icc (-9 / 20 : ℝ) (9 / 20) := by
  have hsub : tsupport imsWindow ⊆ tsupport imsWindowRaw :=
    closure_mono fun t ht => by
      intro h0
      exact ht (by simp [imsWindow, h0])
  exact hsub.trans tsupport_imsWindowRaw_subset

lemma tsupport_imsWindow_subset : tsupport imsWindow ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  refine tsupport_imsWindow_subset_Icc.trans fun t ht => ?_
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma hasCompactSupport_imsWindow : HasCompactSupport imsWindow :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport imsWindow) tsupport_imsWindow_subset_Icc

theorem integral_imsWindow_sq : ∫ t : ℝ, (imsWindow t) ^ 2 = 1 := by
  have hsq : ∀ t : ℝ, (imsWindow t) ^ 2 = imsWindowNormSq⁻¹ * (imsWindowRaw t) ^ 2 := fun t => by
    simp only [imsWindow, mul_pow, inv_pow, Real.sq_sqrt imsWindowNormSq_pos.le]
  simp_rw [hsq]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ imsWindowNormSq_pos.ne'

theorem integral_deriv_imsWindow_sq_le : ∫ t : ℝ, (deriv imsWindow t) ^ 2 ≤ 2 * Real.pi ^ 2 := by
  have hderiv : ∀ t : ℝ, deriv imsWindow t = (Real.sqrt imsWindowNormSq)⁻¹ * deriv imsWindowRaw t := by
    intro t
    exact (HasDerivAt.const_mul _ ((contDiff_imsWindowRaw.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
  have hsq : ∀ t : ℝ, (deriv imsWindow t) ^ 2 = imsWindowNormSq⁻¹ * (deriv imsWindowRaw t) ^ 2 := fun t => by
    rw [hderiv t, mul_pow, inv_pow, Real.sq_sqrt imsWindowNormSq_pos.le]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden := imsWindowNormSq_ge
  have hnum := integral_deriv_imsWindowRaw_sq_le
  have hr3 : (0 : ℝ) < (9 / 20 : ℝ) ^ 3 := by positivity
  calc imsWindowNormSq⁻¹ * ∫ t : ℝ, deriv imsWindowRaw t ^ 2
      ≤ imsWindowNormSq⁻¹ * ((8 / 3 : ℝ) * (9 / 20 : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr imsWindowNormSq_pos.le)
    _ ≤ ((142 / 750 : ℝ) * (9 / 20 : ℝ) ^ 3)⁻¹ * ((8 / 3 : ℝ) * (9 / 20 : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden) (by positivity)
    _ = 1000 / 71 := by field_simp [hr3.ne']; norm_num
    _ ≤ 18 := by norm_num
    _ ≤ 2 * Real.pi ^ 2 := by nlinarith

/-- `d`-dimensional tensor-product IMS window `J(x) = ∏ i, imsWindow (x i)`. -/
def imsWindowD (d : ℕ) (x : Vec d) : ℝ := ∏ i : Fin d, imsWindow (x i)

lemma contDiff_imsWindowD (d : ℕ) : ContDiff ℝ ∞ (imsWindowD d) :=
  contDiff_finset_prod Finset.univ (fun i (x : Vec d) => imsWindow (x i)) fun i _ => by
    have heq : (fun x : Vec d => imsWindow (x i)) = imsWindow ∘ (EuclideanSpace.proj (𝕜 := ℝ) i) := rfl
    rw [heq]
    exact contDiff_imsWindow.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma imsWindowD_nonneg (d : ℕ) (x : Vec d) : 0 ≤ imsWindowD d x :=
  Finset.prod_nonneg fun i _ => imsWindow_nonneg (x i)

lemma tsupport_imsWindowD_subset (d : ℕ) :
    tsupport (imsWindowD d) ⊆ openCubeD (0 : Vec d) 1 := by
  have hsub : tsupport (imsWindowD d) ⊆ closedBox (fun _ : Fin d => (-9 / 20 : ℝ)) (fun _ => 9 / 20) := by
    refine closure_minimal ?_ (isClosed_closedBox _ _)
    intro x hx i
    by_contra hnot
    apply hx
    have h0 : imsWindow (x i) = 0 := by
      have : x i ∉ tsupport imsWindowRaw := fun h => hnot (tsupport_imsWindowRaw_subset h)
      simp [imsWindow, image_eq_zero_of_notMem_tsupport this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  refine hsub.trans fun x hx i => ?_
  have hi := hx i
  change x i ∈ Set.Ioo ((0 : Vec d) i - 1 / 2) ((0 : Vec d) i + 1 / 2)
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

lemma hasCompactSupport_imsWindowD (d : ℕ) : HasCompactSupport (imsWindowD d) := by
  refine (isCompact_closedBox (fun _ : Fin d => (-1 / 2 : ℝ)) (fun _ => 1 / 2)).of_isClosed_subset
    (isClosed_tsupport (imsWindowD d)) ?_
  refine (tsupport_imsWindowD_subset d).trans fun x hx i => ?_
  have hi : x i ∈ Set.Ioo ((0 : Vec d) i - 1 / 2) ((0 : Vec d) i + 1 / 2) := hx i
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-! ### 5. Smooth Lattice Cube Partition of Unity -/

/-- 1D smooth plateau-and-overlap window `ψ_{s, δ}(t) = η₁(t/δ + 1) η₀((t - s)/δ)`.
Equals `1` on `[0, s]`, vanishes outside `(-δ, s + δ)`, and its translates by `k * (s + δ)`
form a locally finite square-partition of unity `∑_k ψ(t - k(s+δ))² = 1`. -/
def latticeWindow1D (s δ : ℝ) (t : ℝ) : ℝ :=
  eta1 (t / δ + 1) * eta0 ((t - s) / δ)

lemma contDiff_latticeWindow1D (s δ : ℝ) : ContDiff ℝ ∞ (latticeWindow1D s δ) :=
  (contDiff_eta1.comp ((contDiff_id.div_const δ).add contDiff_const)).mul
    (contDiff_eta0.comp ((contDiff_id.sub contDiff_const).div_const δ))

lemma latticeWindow1D_nonneg (s δ t : ℝ) : 0 ≤ latticeWindow1D s δ t :=
  mul_nonneg (eta1_nonneg _) (eta0_nonneg _)

lemma latticeWindow1D_le_one (s δ t : ℝ) : latticeWindow1D s δ t ≤ 1 := by
  calc eta1 (t / δ + 1) * eta0 ((t - s) / δ)
      ≤ 1 * 1 := mul_le_mul (eta1_le_one _) (eta0_le_one _) (eta0_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma latticeWindow1D_eq_zero_of_le {s δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    latticeWindow1D s δ t = 0 := by
  have hle : t / δ + 1 ≤ 0 := by
    have : t / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  simp [latticeWindow1D, eta1_of_nonpos hle]

lemma latticeWindow1D_eq_zero_of_ge {s δ t : ℝ} (hδ : 0 < δ) (ht : s + δ ≤ t) :
    latticeWindow1D s δ t = 0 := by
  have hge : 1 ≤ (t - s) / δ := by rw [one_le_div hδ]; linarith
  simp [latticeWindow1D, eta0_of_one_le hge]

/-- On any cell `[k(s+δ), (k+1)(s+δ)]` (`k = ⌊t / (s+δ)⌋`), only `k` and `k + 1` contribute,
and their squares sum identically to `1`. -/
theorem latticeWindow1D_sq_sum_two {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (t : ℝ) :
    let h := s + δ
    let k : ℤ := ⌊t / h⌋
    latticeWindow1D s δ (t - k * h) ^ 2 + latticeWindow1D s δ (t - (k + 1 : ℤ) * h) ^ 2 = 1 := by
  intro h k
  have hh : 0 < h := by positivity
  set u : ℝ := t - (k : ℝ) * h
  have hu0 : 0 ≤ u := by
    have hfl : (k : ℝ) ≤ t / h := Int.floor_le (t / h)
    have := (le_div_iff₀ hh).mp hfl
    linarith
  have hu1 : u < h := by
    have hfl : t / h < (k : ℝ) + 1 := Int.lt_floor_add_one (t / h)
    have := (div_lt_iff₀ hh).mp hfl
    linarith
  have hnext : t - ((k + 1 : ℤ) : ℝ) * h = u - h := by push_cast; ring
  rw [hnext]
  have heta1_u : eta1 (u / δ + 1) = 1 := eta1_of_one_le (by
    have : 0 ≤ u / δ := div_nonneg hu0 hδ.le
    linarith)
  have heta0_next : eta0 ((u - h - s) / δ) = 1 := eta0_of_nonpos (by
    have : u - h - s ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg this hδ.le)
  have hshift : (u - h) / δ + 1 = (u - s) / δ := by
    simp only [h]
    field_simp [hδ.ne']
    ring
  simp only [latticeWindow1D, heta1_u, one_mul, heta0_next, mul_one, hshift]
  exact eta0_sq_add_eta1_sq _

/-- Every lattice index `m ∉ {⌊t/(s+δ)⌋, ⌊t/(s+δ)⌋ + 1}` vanishes at `t`. -/
lemma latticeWindow1D_translate_eq_zero_of_ne {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (t : ℝ) {m : ℤ} (hm0 : m ≠ ⌊t / (s + δ)⌋) (hm1 : m ≠ ⌊t / (s + δ)⌋ + 1) :
    latticeWindow1D s δ (t - (m : ℝ) * (s + δ)) = 0 := by
  set h : ℝ := s + δ
  have hh : 0 < h := by positivity
  set k : ℤ := ⌊t / h⌋
  have hfl0 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
  have hfl1 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
  rcases lt_or_gt_of_ne hm0 with hlt | hgt
  · have hle : m ≤ k - 1 := Int.le_sub_one_of_lt hlt
    have hleR : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
    refine latticeWindow1D_eq_zero_of_ge hδ ?_
    nlinarith
  · have hge : k + 2 ≤ m := by omega
    have hgeR : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hge
    refine latticeWindow1D_eq_zero_of_le hδ ?_
    nlinarith

/-- Uniform gradient-squared sum bound for the 1D lattice partition of unity:
`∑_{j ∈ {k, k+1}} (ψ'(t - j(s+δ)))² ≤ (16π / δ)²`. -/
theorem deriv_latticeWindow1D_sq_sum_le {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (t : ℝ) :
    let h := s + δ
    let k : ℤ := ⌊t / h⌋
    deriv (fun x => latticeWindow1D s δ (x - k * h)) t ^ 2 +
      deriv (fun x => latticeWindow1D s δ (x - (k + 1 : ℤ) * h)) t ^ 2 ≤
      (16 * Real.pi / δ) ^ 2 := by
  intro h k
  have hh : 0 < h := by positivity
  set u : ℝ := t - (k : ℝ) * h
  have hu0 : 0 ≤ u := by
    have := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
    linarith
  have hu1 : u < h := by
    have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
    linarith
  have hd_fun : ∀ x : ℝ, HasDerivAt (latticeWindow1D s δ)
      ((deriv eta1 (x / δ + 1) * δ⁻¹) * eta0 ((x - s) / δ) +
        eta1 (x / δ + 1) * (deriv eta0 ((x - s) / δ) * δ⁻¹)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => eta1 (y / δ + 1)) (deriv eta1 (x / δ + 1) * δ⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ => y / δ + 1) (1 / δ) x := by
        simpa using ((hasDerivAt_id' x).div_const δ).add_const 1
      have he := ((hasDerivAt_eta1 (x / δ + 1)).deriv ▸ hasDerivAt_eta1 (x / δ + 1)).comp x ha
      change HasDerivAt (eta1 ∘ fun y : ℝ => y / δ + 1) _ x
      convert he using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => eta0 ((y - s) / δ)) (deriv eta0 ((x - s) / δ) * δ⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ => (y - s) / δ) (1 / δ) x := by
        simpa using ((hasDerivAt_id' x).sub_const s).div_const δ
      have he := ((hasDerivAt_eta0 ((x - s) / δ)).deriv ▸ hasDerivAt_eta0 ((x - s) / δ)).comp x ha
      change HasDerivAt (eta0 ∘ fun y : ℝ => (y - s) / δ) _ x
      convert he using 1; ring
    exact h1.mul h2
  have hd_shift : ∀ (m : ℤ),
      deriv (fun x => latticeWindow1D s δ (x - (m : ℝ) * h)) t =
        deriv (latticeWindow1D s δ) (t - (m : ℝ) * h) := fun m => by
    have hsub : HasDerivAt (fun x : ℝ => x - (m : ℝ) * h) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const ((m : ℝ) * h)
    have hc := ((hd_fun (t - (m : ℝ) * h)).deriv ▸ hd_fun (t - (m : ℝ) * h)).comp t hsub
    change deriv (latticeWindow1D s δ ∘ fun x : ℝ => x - (m : ℝ) * h) t = _
    simpa [mul_one] using hc.deriv
  rw [hd_shift k, hd_shift (k + 1)]
  have hnext : t - ((k + 1 : ℤ) : ℝ) * h = u - h := by push_cast; ring
  rw [hnext, (hd_fun u).deriv, (hd_fun (u - h)).deriv]
  have h1_u : eta1 (u / δ + 1) = 1 := eta1_of_one_le (by
    have : 0 ≤ u / δ := div_nonneg hu0 hδ.le; linarith)
  have hd1_u : deriv eta1 (u / δ + 1) = 0 := by
    rw [(hasDerivAt_eta1 _).deriv, deriv_smoothTransition_eq_zero_of_one_le]
    · simp
    · have : 0 ≤ u / δ := div_nonneg hu0 hδ.le; linarith
  have h0_next : eta0 ((u - h - s) / δ) = 1 := eta0_of_nonpos (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hd0_next : deriv eta0 ((u - h - s) / δ) = 0 := by
    rw [(hasDerivAt_eta0 _).deriv, deriv_smoothTransition_eq_zero_of_nonpos]
    · simp
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hshift : (u - h) / δ + 1 = (u - s) / δ := by
    simp only [h]; field_simp [hδ.ne']; ring
  rw [h1_u, hd1_u, h0_next, hd0_next, hshift]
  simp only [zero_mul, zero_add, one_mul, mul_one, mul_zero, add_zero]
  have hfactor : (deriv eta0 ((u - s) / δ) * δ⁻¹) ^ 2 + (deriv eta1 ((u - s) / δ) * δ⁻¹) ^ 2 =
      (deriv eta0 ((u - s) / δ) ^ 2 + deriv eta1 ((u - s) / δ) ^ 2) * (δ⁻¹) ^ 2 := by ring
  rw [hfactor]
  calc (deriv eta0 ((u - s) / δ) ^ 2 + deriv eta1 ((u - s) / δ) ^ 2) * (δ⁻¹) ^ 2
      ≤ (16 * Real.pi) ^ 2 * (δ⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (deriv_eta0_sq_add_deriv_eta1_sq_le _) (sq_nonneg _)
    _ = (16 * Real.pi / δ) ^ 2 := by ring

/-- `d`-dimensional lattice cube partition of unity `χ_m(x) = ∏ i, latticeWindow1D s δ (x i - m i (s + δ))`. -/
def latticePartitionD (d : ℕ) (s δ : ℝ) (m : Fin d → ℤ) (x : Vec d) : ℝ :=
  ∏ i : Fin d, latticeWindow1D s δ (x i - (m i : ℝ) * (s + δ))

lemma contDiff_latticePartitionD (d : ℕ) (s δ : ℝ) (m : Fin d → ℤ) :
    ContDiff ℝ ∞ (latticePartitionD d s δ m) :=
  contDiff_finset_prod Finset.univ (fun i (x : Vec d) => latticeWindow1D s δ (x i - (m i : ℝ) * (s + δ)))
    fun i _ => by
      have heq : (fun x : Vec d => latticeWindow1D s δ (x i - (m i : ℝ) * (s + δ))) =
          latticeWindow1D s δ ∘ fun x : Vec d => (EuclideanSpace.proj (𝕜 := ℝ) i x) - (m i : ℝ) * (s + δ) := rfl
      rw [heq]
      exact (contDiff_latticeWindow1D s δ).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)

/-- Active index finset around `x : Vec d` (size `2^d`) for `latticePartitionD`. -/
def activeLatticeIndices (d : ℕ) (s δ : ℝ) (x : Vec d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d =>
    ({⌊x i / (s + δ)⌋, ⌊x i / (s + δ)⌋ + 1} : Finset ℤ)

theorem latticePartitionD_sq_sum {d : ℕ} {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (x : Vec d) :
    ∑ m ∈ activeLatticeIndices d s δ x, latticePartitionD d s δ m x ^ 2 = 1 := by
  unfold activeLatticeIndices latticePartitionD
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_univ_sum
    (t := fun i : Fin d => ({⌊x i / (s + δ)⌋, ⌊x i / (s + δ)⌋ + 1} : Finset ℤ))
    (f := fun i k => latticeWindow1D s δ (x i - (k : ℝ) * (s + δ)) ^ 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  have hne : ⌊x i / (s + δ)⌋ ≠ ⌊x i / (s + δ)⌋ + 1 := by omega
  rw [Finset.sum_pair hne]
  exact latticeWindow1D_sq_sum_two hs hδ (x i)

/-! ### 6. Smooth Radial Shell Partition and Lifted Norm -/

/-- Smooth radial interior cutoff `η₀((‖x‖ - r₁)/(r₂ - r₁))` on `Vec d` (`0 < r₁ < r₂`). -/
def radialShell0 {d : ℕ} (r₁ r₂ : ℝ) (x : Vec d) : ℝ :=
  eta0 ((‖x‖ - r₁) / (r₂ - r₁))

/-- Smooth radial exterior cutoff `η₁((‖x‖ - r₁)/(r₂ - r₁))` on `Vec d` (`0 < r₁ < r₂`). -/
def radialShell1 {d : ℕ} (r₁ r₂ : ℝ) (x : Vec d) : ℝ :=
  eta1 ((‖x‖ - r₁) / (r₂ - r₁))

lemma radialShell_sq_sum {d : ℕ} (r₁ r₂ : ℝ) (x : Vec d) :
    radialShell0 r₁ r₂ x ^ 2 + radialShell1 r₁ r₂ x ^ 2 = 1 :=
  eta0_sq_add_eta1_sq _

lemma radialShell0_of_norm_le {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {x : Vec d} (hx : ‖x‖ ≤ r₁) :
    radialShell0 r₁ r₂ x = 1 :=
  eta0_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hr).le)

lemma radialShell0_of_norm_ge {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {x : Vec d} (hx : r₂ ≤ ‖x‖) :
    radialShell0 r₁ r₂ x = 0 :=
  eta0_of_one_le (by rw [one_le_div (sub_pos.mpr hr)]; linarith)

lemma radialShell1_of_norm_le {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {x : Vec d} (hx : ‖x‖ ≤ r₁) :
    radialShell1 r₁ r₂ x = 0 :=
  eta1_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hr).le)

lemma radialShell1_of_norm_ge {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂) {x : Vec d} (hx : r₂ ≤ ‖x‖) :
    radialShell1 r₁ r₂ x = 1 :=
  eta1_of_one_le (by rw [one_le_div (sub_pos.mpr hr)]; linarith)

lemma contDiff_radialShell0 {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialShell0 (d := d) r₁ r₂) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : radialShell0 (d := d) r₁ r₂ =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hr₁] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact radialShell0_of_norm_le hr hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiff_eta0.contDiffAt.comp x
      (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const (r₂ - r₁))

lemma contDiff_radialShell1 {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialShell1 (d := d) r₁ r₂) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : radialShell1 (d := d) r₁ r₂ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hr₁] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact radialShell1_of_norm_le hr hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiff_eta1.contDiffAt.comp x
      (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const (r₂ - r₁))

private lemma hasFDerivAt_norm_sq_vec {d : ℕ} (x : Vec d) :
    HasFDerivAt (fun y : Vec d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Vec d => ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    have hclm : fderivInnerCLM ℝ (x, x) ∘L
        (ContinuousLinearMap.id ℝ (Vec d)).prod (ContinuousLinearMap.id ℝ (Vec d)) =
        (2 : ℝ) • innerSL ℝ x := by
      ext v
      simp [fderivInnerCLM_apply, innerSL_apply_apply, real_inner_comm]
      ring
    simpa only [hclm, id_eq] using hi
  have heq : (fun y : Vec d => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact h1

private lemma hasFDerivAt_norm_vec {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec d => ‖y‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_sq_vec x)
  have heq : (Real.sqrt ∘ fun y : Vec d => ‖y‖ ^ 2) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq (norm_nonneg x)] at hsqrt
  have hclm : (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) = (‖x‖⁻¹ : ℝ) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [(norm_pos_iff.mpr hx).ne']
  rw [hclm] at hsqrt
  exact hsqrt

lemma fderiv_radialShell_sq_sum_le {d : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (x : Vec d) :
    ‖fderiv ℝ (radialShell0 r₁ r₂) x‖ ^ 2 + ‖fderiv ℝ (radialShell1 r₁ r₂) x‖ ^ 2 ≤
      (16 * Real.pi / (r₂ - r₁)) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    have h0 : fderiv ℝ (radialShell0 (d := d) r₁ r₂) 0 = 0 := by
      have hev : radialShell0 (d := d) r₁ r₂ =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hr₁] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact radialShell0_of_norm_le hr hy.le
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (1 : ℝ)
    have h1 : fderiv ℝ (radialShell1 (d := d) r₁ r₂) 0 = 0 := by
      have hev : radialShell1 (d := d) r₁ r₂ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hr₁] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact radialShell1_of_norm_le hr hy.le
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    rw [h0, h1]; simp; positivity
  · set t : ℝ := (‖x‖ - r₁) / (r₂ - r₁)
    have hlin_deriv : HasFDerivAt (fun y : Vec d => (‖y‖ - r₁) / (r₂ - r₁))
        (((r₂ - r₁)⁻¹ * ‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
      have hmul := ((hasFDerivAt_norm_vec hx).sub_const r₁).const_mul (r₂ - r₁)⁻¹
      have heq : (fun y : Vec d => (r₂ - r₁)⁻¹ * (‖y‖ - r₁)) = fun y => (‖y‖ - r₁) / (r₂ - r₁) := by
        ext y; ring
      rw [heq] at hmul
      convert hmul using 1
      ext v
      simp [mul_assoc]
    have h0 : HasFDerivAt (radialShell0 r₁ r₂)
        ((deriv eta0 t * (r₂ - r₁)⁻¹ * ‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
      have hc := ((hasDerivAt_eta0 t).deriv ▸ hasDerivAt_eta0 t).comp_hasFDerivAt x hlin_deriv
      change HasFDerivAt (eta0 ∘ fun y : Vec d => (‖y‖ - r₁) / (r₂ - r₁)) _ x
      convert hc using 1
      ext v
      simp [mul_assoc]
    have h1 : HasFDerivAt (radialShell1 r₁ r₂)
        ((deriv eta1 t * (r₂ - r₁)⁻¹ * ‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
      have hc := ((hasDerivAt_eta1 t).deriv ▸ hasDerivAt_eta1 t).comp_hasFDerivAt x hlin_deriv
      change HasFDerivAt (eta1 ∘ fun y : Vec d => (‖y‖ - r₁) / (r₂ - r₁)) _ x
      convert hc using 1
      ext v
      simp [mul_assoc]
    rw [h0.fderiv, h1.fderiv, norm_smul, norm_smul, innerSL_apply_norm]
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hunit : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ hxn
    have hsimplify : ∀ c : ℝ, (‖c * (r₂ - r₁)⁻¹ * ‖x‖⁻¹‖ * ‖x‖) ^ 2 = c ^ 2 / (r₂ - r₁) ^ 2 := by
      intro c
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hr),
        abs_inv, abs_of_nonneg (norm_nonneg x), mul_assoc, mul_assoc, hunit, mul_one,
        mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
    rw [hsimplify (deriv eta0 t), hsimplify (deriv eta1 t), ← add_div]
    calc (deriv eta0 t ^ 2 + deriv eta1 t ^ 2) / (r₂ - r₁) ^ 2
        ≤ (16 * Real.pi) ^ 2 / (r₂ - r₁) ^ 2 :=
          div_le_div_of_nonneg_right (deriv_eta0_sq_add_deriv_eta1_sq_le t) (sq_nonneg _)
      _ = (16 * Real.pi / (r₂ - r₁)) ^ 2 := by rw [div_pow]

/-- Smooth lifted norm `r_a(x) = √(‖x‖² + a²)` for `a > 0`. -/
def liftedNorm {d : ℕ} (a : ℝ) (x : Vec d) : ℝ := Real.sqrt (‖x‖ ^ 2 + a ^ 2)

lemma liftedNorm_pos {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Vec d) : 0 < liftedNorm a x :=
  Real.sqrt_pos.mpr (by positivity)

lemma le_liftedNorm {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : Vec d) : a ≤ liftedNorm a x := by
  unfold liftedNorm
  conv_lhs => rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])

lemma norm_le_liftedNorm {d : ℕ} (a : ℝ) (x : Vec d) : ‖x‖ ≤ liftedNorm a x := by
  unfold liftedNorm
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

lemma contDiff_liftedNorm {d : ℕ} {a : ℝ} (ha : a ≠ 0) :
    ContDiff ℝ ∞ (liftedNorm (d := d) a) := by
  have hsq : ContDiff ℝ ∞ (fun x : Vec d => ‖x‖ ^ 2 + a ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact hsq.sqrt fun x => by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg ‖x‖]

lemma hasFDerivAt_liftedNorm {d : ℕ} {a : ℝ} (ha : a ≠ 0) (x : Vec d) :
    HasFDerivAt (liftedNorm a) ((liftedNorm a x)⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + a ^ 2 := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg ‖x‖]
  have hsq : HasFDerivAt (fun y : Vec d => ‖y‖ ^ 2 + a ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_norm_sq_vec x).add_const (a ^ 2)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq
  have hclm : (1 / (2 * Real.sqrt (‖x‖ ^ 2 + a ^ 2))) • ((2 : ℝ) • innerSL ℝ x) =
      (liftedNorm a x)⁻¹ • innerSL ℝ x := by
    ext v
    simp only [liftedNorm, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [hclm] at hsqrt
  exact hsqrt

lemma norm_fderiv_liftedNorm_le {d : ℕ} {a : ℝ} (ha : a ≠ 0) (x : Vec d) :
    ‖fderiv ℝ (liftedNorm a) x‖ ≤ 1 := by
  rw [(hasFDerivAt_liftedNorm ha x).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_inv]
  have hpos : 0 < liftedNorm a x := Real.sqrt_pos.mpr (by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg ‖x‖])
  rw [abs_of_pos hpos, ← div_eq_inv_mul, div_le_one hpos]
  exact norm_le_liftedNorm a x

end PauliFierzUV.Foundations.Analysis
