import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Paper II, Sections 7 and 11: Lifted denominator and smooth estimator profiles

Paper II is arXiv:2610.34125. This module constructs concrete `C^∞` realizations of every
one-dimensional smooth cutoff, switch, and lifted denominator used in Part II:

* **Lifted denominator** `liftedDenom a t = a r(t / a)` (Section 7.1):
  `r(u) = 1 + ∫_0^u ϑ(s) ds` with `ϑ(s) = Real.smoothTransition (s - 1/2)`, satisfying
  `r ∈ C^∞`, `r(u) = u` for `u ≥ 2`, `r(u) ≥ max(1, u)` for `u ≥ 0`, `0 ≤ r' ≤ 1`,
  `|r''| ≤ M_st`, and `t / r_a(t)² ≤ 1 / a`.
* **Depression indicator profile** `chiProfile g t = (Real.smoothTransition (4 (1 - t / g)))²`
  (Section 7.1, Appendix F): equal to `1` on `(-∞, 3g/4]`, equal to `0` on `[g, ∞)`,
  strictly positive iff `t < g`, strictly less than `1` iff `t > 3g/4`, and satisfying
  `(chiProfile g)'(t)² ≤ (C_chi / g²) · chiProfile g t` with a universal constant `C_chi`
  independent of `g`.
* **Core mass switch** `zetaSwitch M₀` and **weight** `phiWeight M₀ M = e^M ζ(M)`
  (Definition 7.1, Appendix F), with the exact derivative bound
  `(ϕ'(M))² ≤ 2 ϕ(M)² + 2 e^{4 M₀} (M_st / M₀)² · 1_{[M₀, 2 M₀]}(M)`.
* **Radial window profile** `windowProfile ρ` (Definition 7.10) and **mass switch**
  `massSwitch` (Proposition 11.7).
-/

open Set MeasureTheory intervalIntegral

namespace PauliFierzUV.PaperII

/-! ### Auxiliary properties of `Real.smoothTransition` -/

/-- Exact reflection symmetry: `smoothTransition (1 - x) = 1 - smoothTransition x`. -/
lemma smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  unfold Real.smoothTransition
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  have h1 : 1 - (1 - x) = x := by ring
  rw [h1, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp [hpos.ne']
  ring

lemma deriv_smoothTransition_zero_of_lt_zero {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (mem_Iio.1 hy).le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_smoothTransition_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (mem_Ioi.1 hy).le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) x).hasDerivAt
  exact Real.smoothTransition.monotone.deriv_nonneg

lemma continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by decide)

/-- Existence of a finite positive uniform bound on `|deriv Real.smoothTransition|`. -/
lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases h0 : x < 0
  · rw [deriv_smoothTransition_zero_of_lt_zero h0, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < x
    · rw [deriv_smoothTransition_zero_of_one_lt h1, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 h0, not_lt.1 h1⟩
      have hbd : |deriv Real.smoothTransition x| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ x hmem
      exact hbd.trans (le_max_left _ _)

/-- Universal positive uniform bound `M_st` on `|deriv Real.smoothTransition|`. -/
noncomputable def smoothTransitionDerivBound : ℝ :=
  Classical.choose exists_deriv_smoothTransition_bound

lemma smoothTransitionDerivBound_pos : 0 < smoothTransitionDerivBound :=
  (Classical.choose_spec exists_deriv_smoothTransition_bound).1

lemma abs_deriv_smoothTransition_le (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ smoothTransitionDerivBound :=
  (Classical.choose_spec exists_deriv_smoothTransition_bound).2 x

lemma deriv_smoothTransition_le (x : ℝ) :
    deriv Real.smoothTransition x ≤ smoothTransitionDerivBound :=
  (le_abs_self _).trans (abs_deriv_smoothTransition_le x)

/-! ### Lifted denominator `r(u)` and `r_a(t) = a r(t / a)` (Paper II, Section 7.1) -/

/-- The slope `ϑ(s) = Real.smoothTransition (s - 1/2)`:
zero on `(-∞, 1/2]`, one on `[3/2, ∞)`, and symmetric `ϑ(1 + t) + ϑ(1 - t) = 1`. -/
noncomputable def liftedSlope (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 1 / 2)

lemma liftedSlope_symm (s : ℝ) : liftedSlope (2 - s) = 1 - liftedSlope s := by
  unfold liftedSlope
  have h : 2 - s - 1 / 2 = 1 - (s - 1 / 2) := by ring
  rw [h, smoothTransition_one_sub]

lemma liftedSlope_zero_of_le {s : ℝ} (hs : s ≤ 1 / 2) : liftedSlope s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma liftedSlope_one_of_ge {s : ℝ} (hs : 3 / 2 ≤ s) : liftedSlope s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma liftedSlope_mem_Icc (s : ℝ) : 0 ≤ liftedSlope s ∧ liftedSlope s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma liftedSlope_contDiff {n : ℕ∞} : ContDiff ℝ n liftedSlope :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma liftedSlope_continuous : Continuous liftedSlope :=
  (liftedSlope_contDiff (n := 0)).continuous

lemma liftedSlope_monotone : Monotone liftedSlope := by
  intro a b hab
  exact Real.smoothTransition.monotone (by linarith)

lemma integral_liftedSlope_zero_two : ∫ s in (0 : ℝ)..2, liftedSlope s = 1 := by
  have hint : IntervalIntegrable liftedSlope volume 0 2 :=
    liftedSlope_continuous.intervalIntegrable 0 2
  have hsym : ∫ s in (0 : ℝ)..2, liftedSlope (2 - s) = ∫ s in (0 : ℝ)..2, liftedSlope s := by
    simp
  have hint2 : IntervalIntegrable (fun s => liftedSlope (2 - s)) volume 0 2 :=
    (liftedSlope_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 2
  have hsum : (∫ s in (0 : ℝ)..2, liftedSlope s) + (∫ s in (0 : ℝ)..2, liftedSlope (2 - s)) = 2 := by
    rw [← intervalIntegral.integral_add hint hint2]
    have h1 : ∀ s : ℝ, liftedSlope s + liftedSlope (2 - s) = 1 := fun s => by
      rw [liftedSlope_symm]; ring
    simp only [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  linarith

/-- Unit lifted denominator `r(u) = 1 + ∫_0^u ϑ(s) ds` (Paper II, Section 7.1). -/
noncomputable def liftedDenomUnit (u : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..u, liftedSlope s

lemma hasDerivAt_liftedDenomUnit (u : ℝ) :
    HasDerivAt liftedDenomUnit (liftedSlope u) u := by
  unfold liftedDenomUnit
  have h := intervalIntegral.integral_hasDerivAt_right
    (liftedSlope_continuous.intervalIntegrable 0 u)
    (liftedSlope_continuous.stronglyMeasurableAtFilter volume (nhds u))
    liftedSlope_continuous.continuousAt
  simpa using h.const_add (1 : ℝ)

lemma deriv_liftedDenomUnit (u : ℝ) : deriv liftedDenomUnit u = liftedSlope u :=
  (hasDerivAt_liftedDenomUnit u).deriv

lemma liftedDenomUnit_contDiff {n : ℕ∞} : ContDiff ℝ n liftedDenomUnit := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  cases m with
  | zero =>
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_liftedDenomUnit x).continuousAt)
  | succ k =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = k + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_liftedDenomUnit x).differentiableAt,
      by simp, ?_⟩
    have heq : deriv liftedDenomUnit = liftedSlope := funext deriv_liftedDenomUnit
    rw [heq]
    exact liftedSlope_contDiff

lemma liftedDenomUnit_eq_self {u : ℝ} (hu : 2 ≤ u) : liftedDenomUnit u = u := by
  unfold liftedDenomUnit
  have hsplit : (∫ s in (0 : ℝ)..2, liftedSlope s) + (∫ s in (2 : ℝ)..u, liftedSlope s) =
      ∫ s in (0 : ℝ)..u, liftedSlope s :=
    intervalIntegral.integral_add_adjacent_intervals
      (liftedSlope_continuous.intervalIntegrable 0 2)
      (liftedSlope_continuous.intervalIntegrable 2 u)
  have htail : ∫ s in (2 : ℝ)..u, liftedSlope s = u - 2 := by
    have hcongr : ∫ s in (2 : ℝ)..u, liftedSlope s = ∫ _ in (2 : ℝ)..u, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu] at hs
      exact liftedSlope_one_of_ge (by linarith [hs.1])
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [← hsplit, integral_liftedSlope_zero_two, htail]
  ring

lemma one_le_liftedDenomUnit {u : ℝ} (hu : 0 ≤ u) : 1 ≤ liftedDenomUnit u := by
  unfold liftedDenomUnit
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, liftedSlope s :=
    intervalIntegral.integral_nonneg hu fun s _ => (liftedSlope_mem_Icc s).1
  linarith

lemma self_le_liftedDenomUnit (u : ℝ) : u ≤ liftedDenomUnit u := by
  by_cases hu : 2 ≤ u
  · rw [liftedDenomUnit_eq_self hu]
  · have hle2 : u ≤ 2 := le_of_not_ge hu
    have hsplit : (∫ s in (0 : ℝ)..u, liftedSlope s) + (∫ s in u..2, liftedSlope s) =
        ∫ s in (0 : ℝ)..2, liftedSlope s :=
      intervalIntegral.integral_add_adjacent_intervals
        (liftedSlope_continuous.intervalIntegrable 0 u)
        (liftedSlope_continuous.intervalIntegrable u 2)
    have hbd : ∫ s in u..2, liftedSlope s ≤ 2 - u := by
      have h1 : ∫ s in u..2, liftedSlope s ≤ ∫ _ in u..2, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle2
          (liftedSlope_continuous.intervalIntegrable u 2)
          intervalIntegrable_const
          fun s _ => (liftedSlope_mem_Icc s).2
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
    rw [integral_liftedSlope_zero_two] at hsplit
    unfold liftedDenomUnit
    linarith

lemma max_one_le_liftedDenomUnit {u : ℝ} (hu : 0 ≤ u) : max 1 u ≤ liftedDenomUnit u :=
  max_le (one_le_liftedDenomUnit hu) (self_le_liftedDenomUnit u)

lemma deriv_liftedDenomUnit_mem_Icc (u : ℝ) :
    0 ≤ deriv liftedDenomUnit u ∧ deriv liftedDenomUnit u ≤ 1 := by
  rw [deriv_liftedDenomUnit]
  exact liftedSlope_mem_Icc u

lemma abs_deriv2_liftedDenomUnit_le (u : ℝ) :
    |deriv (deriv liftedDenomUnit) u| ≤ smoothTransitionDerivBound := by
  have heq : deriv liftedDenomUnit = liftedSlope := funext deriv_liftedDenomUnit
  rw [heq]
  have hd : HasDerivAt liftedSlope (deriv Real.smoothTransition (u - 1 / 2)) u := by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const (1 / 2)
    have h := h1.comp u h2
    rw [mul_one] at h
    exact h
  rw [hd.deriv]
  exact abs_deriv_smoothTransition_le _

/-- Scaled lifted denominator `r_a(t) = a r(t / a)` (Paper II, Section 7.1). -/
noncomputable def liftedDenom (a t : ℝ) : ℝ :=
  a * liftedDenomUnit (t / a)

lemma liftedDenom_eq_self {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) : liftedDenom a t = t := by
  unfold liftedDenom
  have h2 : 2 ≤ t / a := (le_div_iff₀ ha).2 ht
  rw [liftedDenomUnit_eq_self h2]
  exact mul_div_cancel₀ t ha.ne'

lemma a_le_liftedDenom {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : a ≤ liftedDenom a t := by
  unfold liftedDenom
  have h := one_le_liftedDenomUnit (div_nonneg ht ha.le)
  nlinarith

lemma self_le_liftedDenom {a t : ℝ} (ha : 0 < a) : t ≤ liftedDenom a t := by
  unfold liftedDenom
  have h := self_le_liftedDenomUnit (t / a)
  have hmul := mul_le_mul_of_nonneg_left h ha.le
  rwa [mul_div_cancel₀ t ha.ne'] at hmul

lemma max_le_liftedDenom {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : max a t ≤ liftedDenom a t :=
  max_le (a_le_liftedDenom ha ht) (self_le_liftedDenom ha)

lemma liftedDenom_pos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : 0 < liftedDenom a t :=
  lt_of_lt_of_le ha (a_le_liftedDenom ha ht)

/-- Fundamental bound `t / r_a(t)² ≤ 1 / r_a(t) ≤ 1 / a` (Paper II, Appendix F). -/
lemma div_liftedDenom_sq_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t / (liftedDenom a t) ^ 2 ≤ 1 / a := by
  have hr_pos : 0 < liftedDenom a t := liftedDenom_pos ha ht
  have hr_ge_t : t ≤ liftedDenom a t := self_le_liftedDenom ha
  have hr_ge_a : a ≤ liftedDenom a t := a_le_liftedDenom ha ht
  calc
    t / (liftedDenom a t) ^ 2 ≤ liftedDenom a t / (liftedDenom a t) ^ 2 :=
      div_le_div_of_nonneg_right hr_ge_t (sq_nonneg _)
    _ = 1 / liftedDenom a t := by field_simp [hr_pos.ne']
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hr_ge_a

lemma hasDerivAt_liftedDenom {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (liftedDenom a) (liftedSlope (t / a)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) t := (hasDerivAt_id t).div_const a
  have h2 := ((hasDerivAt_liftedDenomUnit (t / a)).comp t h1).const_mul a
  have hval : a * (liftedSlope (t / a) * (1 / a)) = liftedSlope (t / a) := by
    field_simp [ha.ne']
  rw [hval] at h2
  exact h2

lemma deriv_liftedDenom_eq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv (liftedDenom a) t = liftedSlope (t / a) :=
  (hasDerivAt_liftedDenom ha t).deriv

lemma deriv_liftedDenom_eq_one {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) :
    deriv (liftedDenom a) t = 1 := by
  rw [deriv_liftedDenom_eq ha t]
  have h2 : 2 ≤ t / a := (le_div_iff₀ ha).2 ht
  exact liftedSlope_one_of_ge (by linarith)

lemma deriv_liftedDenom_mem_Icc {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 ≤ deriv (liftedDenom a) t ∧ deriv (liftedDenom a) t ≤ 1 := by
  rw [deriv_liftedDenom_eq ha t]
  exact liftedSlope_mem_Icc _

lemma abs_deriv2_liftedDenom_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |deriv (deriv (liftedDenom a)) t| ≤ smoothTransitionDerivBound / a := by
  have heq : deriv (liftedDenom a) = fun x => liftedSlope (x / a) :=
    funext (deriv_liftedDenom_eq ha)
  rw [heq]
  have hd : HasDerivAt (fun x => liftedSlope (x / a))
      (deriv Real.smoothTransition (t / a - 1 / 2) * (1 / a)) t := by
    have h1 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (t / a - 1 / 2)) (t / a - 1 / 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => x / a - 1 / 2) (1 / a) t :=
      ((hasDerivAt_id t).div_const a).sub_const (1 / 2)
    exact h1.comp t h2
  rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.2 ha)]
  have hle := abs_deriv_smoothTransition_le (t / a - 1 / 2)
  calc
    |deriv Real.smoothTransition (t / a - 1 / 2)| * (1 / a)
        ≤ smoothTransitionDerivBound * (1 / a) :=
          mul_le_mul_of_nonneg_right hle (one_div_pos.2 ha).le
    _ = smoothTransitionDerivBound / a := by ring

/-! ### Depression indicator profile `χ̃_g` (Paper II, Section 7.1 & Appendix F) -/

/-- Unit depression indicator profile `χ̃_1(u) = (smoothTransition (4 (1 - u)))²`:
equal to `1` on `(-∞, 3/4]`, equal to `0` on `[1, ∞)`, vanishing quadratically at `u = 1`. -/
noncomputable def chiUnit (u : ℝ) : ℝ :=
  (Real.smoothTransition (4 * (1 - u))) ^ 2

/-- Rescaled depression indicator profile `χ̃_g(t) = χ̃_1(t / g)` (Paper II, Section 7.1). -/
noncomputable def chiProfile (g t : ℝ) : ℝ :=
  chiUnit (t / g)

lemma chiProfile_contDiff {n : ℕ∞} (g : ℝ) : ContDiff ℝ n (chiProfile g) := by
  unfold chiProfile chiUnit
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const g)))).pow 2

lemma chiProfile_mem_Icc (g t : ℝ) : 0 ≤ chiProfile g t ∧ chiProfile g t ≤ 1 := by
  unfold chiProfile chiUnit
  refine ⟨sq_nonneg _, ?_⟩
  have h0 := Real.smoothTransition.nonneg (4 * (1 - t / g))
  have h1 := Real.smoothTransition.le_one (4 * (1 - t / g))
  nlinarith

lemma chiProfile_eq_one {g t : ℝ} (hg : 0 < g) (ht : t ≤ 3 / 4 * g) : chiProfile g t = 1 := by
  unfold chiProfile chiUnit
  have h1 : 1 ≤ 4 * (1 - t / g) := by
    have : t / g ≤ 3 / 4 := (div_le_iff₀ hg).2 ht
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, one_pow]

lemma chiProfile_eq_zero {g t : ℝ} (hg : 0 < g) (ht : g ≤ t) : chiProfile g t = 0 := by
  unfold chiProfile chiUnit
  have h0 : 4 * (1 - t / g) ≤ 0 := by
    have : 1 ≤ t / g := (one_le_div hg).2 ht
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h0, zero_pow (by norm_num)]

lemma chiProfile_pos_iff {g t : ℝ} (hg : 0 < g) : 0 < chiProfile g t ↔ t < g := by
  unfold chiProfile chiUnit
  constructor
  · intro h
    by_contra hge
    have h0 : chiProfile g t = 0 := chiProfile_eq_zero hg (not_lt.1 hge)
    unfold chiProfile chiUnit at h0
    linarith
  · intro hlt
    have hpos : 0 < 4 * (1 - t / g) := by
      have : t / g < 1 := (div_lt_one hg).2 hlt
      linarith
    exact sq_pos_of_pos (Real.smoothTransition.pos_of_pos hpos)

lemma chiProfile_lt_one_iff {g t : ℝ} (hg : 0 < g) : chiProfile g t < 1 ↔ 3 / 4 * g < t := by
  unfold chiProfile chiUnit
  constructor
  · intro h
    by_contra hle
    have h1 : chiProfile g t = 1 := chiProfile_eq_one hg (not_lt.1 hle)
    unfold chiProfile chiUnit at h1
    linarith
  · intro hgt
    have hlt1 : 4 * (1 - t / g) < 1 := by
      have : 3 / 4 < t / g := (lt_div_iff₀ hg).2 hgt
      linarith
    have hs_lt : Real.smoothTransition (4 * (1 - t / g)) < 1 :=
      Real.smoothTransition.lt_one_of_lt_one hlt1
    have hs_nn : 0 ≤ Real.smoothTransition (4 * (1 - t / g)) :=
      Real.smoothTransition.nonneg _
    nlinarith

/-- Universal constant `C_chi = 64 M_st²` in `|χ̃'_g|² ≤ (C_chi / g²) χ̃_g` (independent of `g`). -/
noncomputable def chiDerivConst : ℝ :=
  64 * smoothTransitionDerivBound ^ 2

lemma chiDerivConst_pos : 0 < chiDerivConst := by
  unfold chiDerivConst
  have := smoothTransitionDerivBound_pos
  positivity

/-- **Quadratic vanishing bound** (Paper II, Section 7.1 and Lemma 10.1):
`(deriv (chiProfile g) t)² ≤ (chiDerivConst / g²) * chiProfile g t` for all `g > 0` and `t ∈ ℝ`,
with `chiDerivConst` completely independent of `g`. -/
theorem chiProfile_deriv_sq_le {g : ℝ} (_hg : 0 < g) (t : ℝ) :
    (deriv (chiProfile g) t) ^ 2 ≤ (chiDerivConst / g ^ 2) * chiProfile g t := by
  set u : ℝ := 4 * (1 - t / g)
  have hd : HasDerivAt (chiProfile g)
      (2 * Real.smoothTransition u * (deriv Real.smoothTransition u * (-4 / g))) t := by
    have hlin : HasDerivAt (fun x : ℝ => 4 * (1 - x / g)) (-4 / g) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x / g) (-(1 / g)) t :=
        ((hasDerivAt_id t).div_const g).const_sub (1 : ℝ)
      have h2 := h1.const_mul 4
      rw [show (4 : ℝ) * -(1 / g) = -4 / g by ring] at h2
      exact h2
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) u).hasDerivAt
    have hcomp := hst.comp t hlin
    have hpow : HasDerivAt (chiProfile g)
        (((2 : ℕ) : ℝ) * Real.smoothTransition (4 * (1 - t / g)) ^ (2 - 1) *
          (deriv Real.smoothTransition u * (-4 / g))) t :=
      (hcomp.pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [chiProfile, chiUnit])
    rw [show ((2 : ℕ) : ℝ) * Real.smoothTransition (4 * (1 - t / g)) ^ (2 - 1) *
        (deriv Real.smoothTransition u * (-4 / g)) =
        2 * Real.smoothTransition u * (deriv Real.smoothTransition u * (-4 / g)) by
          dsimp only [u]; norm_num] at hpow
    exact hpow
  rw [hd.deriv]
  have hbd : (deriv Real.smoothTransition u) ^ 2 ≤ smoothTransitionDerivBound ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le u) 2
  have hexp : (2 * Real.smoothTransition u * (deriv Real.smoothTransition u * (-4 / g))) ^ 2 =
      (64 * (deriv Real.smoothTransition u) ^ 2 / g ^ 2) * chiProfile g t := by
    unfold chiProfile chiUnit
    dsimp only [u]
    ring
  rw [hexp]
  unfold chiDerivConst
  have hchi_nn : 0 ≤ chiProfile g t := (chiProfile_mem_Icc g t).1
  refine mul_le_mul_of_nonneg_right ?_ hchi_nn
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg g)
  linarith

/-! ### Core mass switch `ζ`, weight `ϕ(M) = e^M ζ(M)`, window `χ_ρ`, and switch `σ` -/

/-- Core mass switch `ζ(M) = smoothTransition ((M - M₀) / M₀)` (Paper II, Definition 7.1). -/
noncomputable def zetaSwitch (M₀ M : ℝ) : ℝ :=
  Real.smoothTransition ((M - M₀) / M₀)

/-- Core locator weight `ϕ(M) = exp M * ζ(M)` (Paper II, Definition 7.1). -/
noncomputable def phiWeight (M₀ M : ℝ) : ℝ :=
  Real.exp M * zetaSwitch M₀ M

lemma zetaSwitch_eq_zero {M₀ M : ℝ} (hM₀ : 0 < M₀) (hM : M ≤ M₀) : zetaSwitch M₀ M = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hM₀.le)

lemma zetaSwitch_eq_one {M₀ M : ℝ} (hM₀ : 0 < M₀) (hM : 2 * M₀ ≤ M) : zetaSwitch M₀ M = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hM₀).2 (by linarith))

lemma phiWeight_eq_zero {M₀ M : ℝ} (hM₀ : 0 < M₀) (hM : M ≤ M₀) : phiWeight M₀ M = 0 := by
  simp [phiWeight, zetaSwitch_eq_zero hM₀ hM]

lemma phiWeight_eq_exp {M₀ M : ℝ} (hM₀ : 0 < M₀) (hM : 2 * M₀ ≤ M) :
    phiWeight M₀ M = Real.exp M := by
  simp [phiWeight, zetaSwitch_eq_one hM₀ hM]

/-- Exact derivative bound of Paper II, Appendix F (`appC_core.tex:80`):
`(ϕ'(M))² ≤ 2 ϕ(M)² + 2 e^{4 M₀} (M_st / M₀)² · 1_{[M₀, 2 M₀]}(M)`. -/
theorem phiWeight_deriv_sq_le {M₀ : ℝ} (hM₀ : 0 < M₀) (M : ℝ) :
    (deriv (phiWeight M₀) M) ^ 2 ≤
      2 * (phiWeight M₀ M) ^ 2 +
        2 * Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 *
          (if M ∈ Icc M₀ (2 * M₀) then (1 : ℝ) else 0) := by
  have hd_zeta : HasDerivAt (zetaSwitch M₀)
      (deriv Real.smoothTransition ((M - M₀) / M₀) / M₀) M := by
    have h1 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((M - M₀) / M₀)) ((M - M₀) / M₀) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (x - M₀) / M₀) (1 / M₀) M :=
      ((hasDerivAt_id M).sub_const M₀).div_const M₀
    have h : HasDerivAt (zetaSwitch M₀)
        (deriv Real.smoothTransition ((M - M₀) / M₀) * (1 / M₀)) M := h1.comp M h2
    rw [show deriv Real.smoothTransition ((M - M₀) / M₀) * (1 / M₀) =
        deriv Real.smoothTransition ((M - M₀) / M₀) / M₀ by ring] at h
    exact h
  have hd_phi : HasDerivAt (phiWeight M₀)
      (phiWeight M₀ M + Real.exp M * (deriv Real.smoothTransition ((M - M₀) / M₀) / M₀)) M := by
    have h : HasDerivAt (phiWeight M₀)
        (Real.exp M * zetaSwitch M₀ M +
          Real.exp M * (deriv Real.smoothTransition ((M - M₀) / M₀) / M₀)) M :=
      (Real.hasDerivAt_exp M).mul hd_zeta
    exact h
  rw [hd_phi.deriv]
  have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  refine (hsq_add _ _).trans (add_le_add_right ?_ _)
  by_cases hmem : M ∈ Icc M₀ (2 * M₀)
  · simp only [hmem, ↓reduceIte, mul_one]
    have h2M : 2 * M ≤ 4 * M₀ := by linarith [hmem.2]
    have hexp_sq : (Real.exp M) ^ 2 ≤ Real.exp (4 * M₀) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by simpa using h2M)
    have hd_sq : (deriv Real.smoothTransition ((M - M₀) / M₀) / M₀) ^ 2 ≤
        (smoothTransitionDerivBound / M₀) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg M₀)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le _) 2
    rw [mul_pow]
    have hprod : (Real.exp M) ^ 2 * (deriv Real.smoothTransition ((M - M₀) / M₀) / M₀) ^ 2 ≤
        Real.exp (4 * M₀) * (smoothTransitionDerivBound / M₀) ^ 2 :=
      mul_le_mul hexp_sq hd_sq (sq_nonneg _) (Real.exp_pos _).le
    linarith
  · simp only [hmem, ↓reduceIte, mul_zero]
    have hzero : deriv Real.smoothTransition ((M - M₀) / M₀) = 0 := by
      rcases not_and_or.1 hmem with hlt | hgt
      · exact deriv_smoothTransition_zero_of_lt_zero
          (div_neg_of_neg_of_pos (by linarith [not_le.1 hlt]) hM₀)
      · exact deriv_smoothTransition_zero_of_one_lt
          ((one_lt_div hM₀).2 (by linarith [not_le.1 hgt]))
    simp [hzero]

/-- Radial window profile `χ_ρ(r)` equal to `1` on `[0, ρ/2]` and `0` on `[ρ, ∞)`
(Paper II, Definition 7.10). -/
noncomputable def windowProfile (ρ r : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - r / ρ))

lemma windowProfile_eq_one {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ≤ ρ / 2) : windowProfile ρ r = 1 := by
  unfold windowProfile
  have : r / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma windowProfile_eq_zero {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) : windowProfile ρ r = 0 := by
  unfold windowProfile
  have : 1 ≤ r / ρ := (one_le_div hρ).2 hr
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma windowProfile_mem_Icc (ρ r : ℝ) : 0 ≤ windowProfile ρ r ∧ windowProfile ρ r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma abs_deriv_windowProfile_le {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) :
    |deriv (windowProfile ρ) r| ≤ 2 * smoothTransitionDerivBound / ρ := by
  unfold windowProfile
  have hd : HasDerivAt (fun x : ℝ => Real.smoothTransition (2 * (1 - x / ρ)))
      (deriv Real.smoothTransition (2 * (1 - r / ρ)) * (-2 / ρ)) r := by
    have h1 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 * (1 - r / ρ))) (2 * (1 - r / ρ)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x / ρ)) (-2 / ρ) r := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x / ρ) (-(1 / ρ)) r :=
        ((hasDerivAt_id r).div_const ρ).const_sub (1 : ℝ)
      have hb := ha.const_mul 2
      rw [show (2 : ℝ) * -(1 / ρ) = -2 / ρ by ring] at hb
      exact hb
    exact h1.comp r h2
  rw [hd.deriv, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ]
  have hle := abs_deriv_smoothTransition_le (2 * (1 - r / ρ))
  calc
    |deriv Real.smoothTransition (2 * (1 - r / ρ))| * (2 / ρ)
        ≤ smoothTransitionDerivBound * (2 / ρ) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * smoothTransitionDerivBound / ρ := by ring

/-- Smooth mass switch `σ(u)` equal to `0` on `(-∞, 1]` and `1` on `[2, ∞)`
(Paper II, Proposition 11.7). -/
noncomputable def massSwitch (u : ℝ) : ℝ :=
  Real.smoothTransition (u - 1)

lemma massSwitch_eq_zero {u : ℝ} (hu : u ≤ 1) : massSwitch u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma massSwitch_eq_one {u : ℝ} (hu : 2 ≤ u) : massSwitch u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma massSwitch_mem_Icc (u : ℝ) : 0 ≤ massSwitch u ∧ massSwitch u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma massSwitch_contDiff {n : ℕ∞} : ContDiff ℝ n massSwitch :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

end PauliFierzUV.PaperII
