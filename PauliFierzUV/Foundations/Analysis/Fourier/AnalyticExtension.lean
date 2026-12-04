import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex-Analytic Extensions, Polydisc Cauchy Estimates, and Band-Limited Polynomial Approximation

This module provides analytic extension and explicit multivariate polynomial approximation
machinery for band-limited and polydisc-holomorphic functions on `ℝ³` and `ℂ³`:

1. **Real-part projection for complex multivariate polynomials (`mvPolyRe`)**:
   maps `P : MvPolynomial (Fin d) ℂ` to a real polynomial `mvPolyRe P : MvPolynomial (Fin d) ℝ`
   without increasing any coordinate degree (`degreeOf i`), such that
   `eval x (mvPolyRe P) = (eval (↑x) P).re`.
2. **Unconditional sharp imaginary exponential Taylor remainder**:
   `‖exp(I * θ) - ∑_{m < n} (I * θ)^m / m!‖ ≤ |θ|^n / n!` for all `θ : ℝ` and `n : ℕ`.
3. **1D and 3D polydisc Cauchy integral estimates & explicit multivariate Taylor polynomials**:
   via the finite geometric kernel decomposition `(z - w)⁻¹ = S_D(z, w) + R_D(z, w)` and the
   3-fold iterated Cauchy operator `cauchy3Fold`, we construct an explicit multivariate polynomial
   `polydiscTaylorPoly F c R D : MvPolynomial (Fin 3) ℂ` of coordinate degree `< D` with uniform
   error bound `3 M (r / R)^D / (1 - r / R)^3` on `∏_j closedBall (c j) r` (`0 ≤ r < R`),
   specializing on an open cube `openCube c s` (`R = s`, `r = s / 2`) to `24 * 2^{-D} * M`
   (and `≤ 6 (D + 2)² 2^{-D} M`) both in `L^∞` and `L²(openCube c s)`.
4. **Paley–Wiener entire extension of band-limited functions (`bandLimitedExt`)**:
   for `fhat ∈ L²(B(0, R))`, `bandLimitedExt R fhat : Vec3C → ℂ` is continuous on `ℂ³`,
   separately entire in every complex coordinate, agrees on real `x : Vec3` with the inverse
   Fourier integral, satisfies the exponential-type growth bound
   `‖bandLimitedExt R fhat w‖ ≤ C_R(fhat) exp(R ‖Im w‖)`, and admits explicit multivariate
   polynomial approximations on every cube `openCube c s` (both geometric `24 · 2^{-D}` decay
   via the polydisc Cauchy estimate and factorial `(R √3 s / 2)^D / D!` decay via the
   exponential Taylor series).
-/

open MeasureTheory Set Filter Topology Complex
open scoped Real InnerProductSpace Interval

namespace PauliFierzUV.Foundations.Analysis.Fourier

/-! ### Section 1: Real-part projection of complex multivariate polynomials -/

/-- Real part of a complex multivariate polynomial, defined coefficientwise. -/
noncomputable def mvPolyRe {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re

/-- Evaluation of `mvPolyRe P` at a real point equals the real part of evaluating `P`. -/
theorem mvPolyRe_eval {σ : Type*} (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (mvPolyRe P) =
      (MvPolynomial.eval (fun j => (x j : ℂ)) P).re := by
  classical
  unfold mvPolyRe
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : m.prod (fun j e => (x j : ℂ) ^ e) = ((m.prod (fun j e => x j ^ e) : ℝ) : ℂ) := by
    unfold Finsupp.prod
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Taking the real part of coefficients does not increase any coordinate degree. -/
theorem mvPolyRe_degreeOf_le {σ : Type*} (P : MvPolynomial σ ℂ) (i : σ) :
    (mvPolyRe P).degreeOf i ≤ P.degreeOf i := by
  classical
  unfold mvPolyRe
  refine (MvPolynomial.degreeOf_sum_le i P.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  by_cases h0 : (P.coeff m).re = 0
  · simp [h0]
  · rw [MvPolynomial.degreeOf_monomial_eq m i h0]
    exact MvPolynomial.le_degreeOf_of_mem_support i hm

/-- Pointwise real-part approximation error from complex polynomial approximation. -/
theorem abs_re_sub_mvPolyRe_eval_le {σ : Type*} (u : ℂ) (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    |u.re - MvPolynomial.eval x (mvPolyRe P)| ≤
      ‖u - MvPolynomial.eval (fun j => (x j : ℂ)) P‖ := by
  rw [mvPolyRe_eval, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-! ### Section 2: Sharp imaginary exponential Taylor remainder -/

/-- Degree-`< n` Taylor partial sum of `exp(i θ)` for `θ : ℝ`. -/
noncomputable def expImagTaylor (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range n, (Complex.I * (θ : ℂ)) ^ m / (m.factorial : ℂ)

@[simp]
lemma expImagTaylor_zero (θ : ℝ) : expImagTaylor 0 θ = 0 := by
  simp [expImagTaylor]

lemma expImagTaylor_at_zero {n : ℕ} (hn : 1 ≤ n) : expImagTaylor n 0 = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold expImagTaylor
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range m, (Complex.I * ((0 : ℝ) : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hrest, zero_add]
    simp

private lemma expImagTaylor_neg (n : ℕ) (θ : ℝ) :
    expImagTaylor n (-θ) = starRingEnd ℂ (expImagTaylor n θ) := by
  unfold expImagTaylor
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
    Complex.ofReal_neg]
  ring

private lemma hasDerivAt_expImagTaylor_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (expImagTaylor (n + 1)) (Complex.I * expImagTaylor n t) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ m ∈ Finset.range (n + 1), (Complex.I * (s : ℂ)) ^ m / (m.factorial : ℂ))
      (∑ m ∈ Finset.range (n + 1),
        (if m = 0 then (0 : ℂ) else Complex.I * (Complex.I * (t : ℂ)) ^ (m - 1) / ((m - 1).factorial : ℂ)))
      t := by
    have hfun : (fun s : ℝ => ∑ m ∈ Finset.range (n + 1), (Complex.I * (s : ℂ)) ^ m / (m.factorial : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), fun s : ℝ => (Complex.I * (s : ℂ)) ^ m / (m.factorial : ℂ) := by
      ext s; simp
    rw [hfun]
    refine HasDerivAt.sum fun m _ => ?_
    cases m with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const t (1 : ℂ)
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpow_eq : (fun s : ℝ => (Complex.I * (s : ℂ)) ^ (k + 1)) =
          fun s : ℝ => Complex.I ^ (k + 1) * ((s ^ (k + 1) : ℝ) : ℂ) := by
        ext s; rw [mul_pow, Complex.ofReal_pow]
      have hreal_pow : HasDerivAt (fun s : ℝ => ((s ^ (k + 1) : ℝ) : ℂ))
          ((((k + 1 : ℕ) * t ^ k : ℝ) : ℂ)) t := by
        have hpow_r : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
          simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
        have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s ^ (k + 1)) t
          (Complex.ofRealCLM.hasFDerivAt (x := t ^ (k + 1))) hpow_r
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h1
      have hpow : HasDerivAt (fun s : ℝ => (Complex.I * (s : ℂ)) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ)) ^ k * Complex.I) t := by
        rw [hpow_eq]
        have h1 := hreal_pow.const_mul (Complex.I ^ (k + 1))
        convert h1 using 1
        rw [mul_pow, pow_succ]
        push_cast; ring
      have hdiv := hpow.div_const ((k + 1).factorial : ℂ)
      convert hdiv using 1
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkfac]
  have hrhs : (∑ m ∈ Finset.range (n + 1),
        (if m = 0 then (0 : ℂ) else Complex.I * (Complex.I * (t : ℂ)) ^ (m - 1) / ((m - 1).factorial : ℂ))) =
      Complex.I * expImagTaylor n t := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    unfold expImagTaylor
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hrhs] at hsum
  exact hsum

private lemma continuous_expImagTaylor (n : ℕ) : Continuous (expImagTaylor n) := by
  unfold expImagTaylor
  refine continuous_finsetSum _ fun m _ => ?_
  exact ((continuous_const.mul Complex.continuous_ofReal).pow m).div_const _

/-- **Unconditional sharp imaginary exponential Taylor remainder**:
for every `n : ℕ` and every `θ : ℝ`,
`‖exp(i θ) - ∑_{m < n} (i θ)^m / m!‖ ≤ |θ|^n / n!`. -/
theorem norm_cexp_I_sub_taylor_le (n : ℕ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - expImagTaylor n θ‖ ≤ |θ| ^ n / (n.factorial : ℝ) := by
  -- Reduce to `0 ≤ θ` by complex conjugation symmetry `R_n(-θ) = conj(R_n(θ))`.
  suffices hnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ t →
      ‖Complex.exp (Complex.I * (t : ℂ)) - expImagTaylor m t‖ ≤ t ^ m / (m.factorial : ℝ) by
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]; exact hnonneg n θ hθ
    · have hconj : Complex.exp (Complex.I * (θ : ℂ)) - expImagTaylor n θ =
          starRingEnd ℂ (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - expImagTaylor n (-θ)) := by
        rw [map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_neg, ← expImagTaylor_neg, neg_neg]
        congr 2; ring
      rw [hconj, Complex.norm_conj, abs_of_nonpos hθ]
      exact hnonneg n (-θ) (neg_nonneg.mpr hθ)
  intro m
  induction m with
  | zero =>
    intro t _
    simp [Complex.norm_exp_I_mul_ofReal]
  | succ k ih =>
    intro t ht
    let R : ℕ → ℝ → ℂ := fun j s => Complex.exp (Complex.I * (s : ℂ)) - expImagTaylor j s
    have hR0 : R (k + 1) 0 = 0 := by
      dsimp only [R]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, expImagTaylor_at_zero (Nat.succ_pos k), sub_self]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (R (k + 1)) (Complex.I * R k s) s := fun s _ => by
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h1
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
        simpa only [mul_comm (Complex.exp _)] using hlin.cexp
      have hsub := hexp.sub (hasDerivAt_expImagTaylor_succ k s)
      convert hsub using 1
      dsimp only [R]; ring
    have hcont : Continuous (fun s : ℝ => Complex.I * R k s) :=
      continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (continuous_expImagTaylor k))
    have hftc : R (k + 1) t = ∫ s in (0 : ℝ)..t, Complex.I * R k s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
      rw [hR0, sub_zero] at h
      exact h.symm
    change ‖R (k + 1) t‖ ≤ t ^ (k + 1) / ((k + 1).factorial : ℝ)
    rw [hftc]
    have hle1 : ‖∫ s in (0 : ℝ)..t, Complex.I * R k s‖ ≤ ∫ s in (0 : ℝ)..t, ‖Complex.I * R k s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    have hle2 : ∫ s in (0 : ℝ)..t, ‖Complex.I * R k s‖ ≤ ∫ s in (0 : ℝ)..t, s ^ k / (k.factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on ht (hcont.norm.intervalIntegrable 0 t)
        (((continuous_id.pow k).div_const _).intervalIntegrable 0 t) fun s hs => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih s hs.1
    have hint_pow : ∫ s in (0 : ℝ)..t, s ^ k / (k.factorial : ℝ) = t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, div_div,
        Nat.factorial_succ]
      push_cast; ring
    exact hle1.trans (hle2.trans_eq hint_pow)

/-! ### Section 3: 1D & 3D Polydisc Cauchy Integral Estimates and Explicit Polynomial Approximation -/

/-- Degree-`< D` finite geometric expansion of the 1D Cauchy kernel `(z - w)⁻¹` around `c`. -/
noncomputable def cauchyPartialKernel (D : ℕ) (c z w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range D, (w - c) ^ m / (z - c) ^ (m + 1)

/-- Remainder kernel `(z - w)⁻¹ - cauchyPartialKernel D c z w`. -/
noncomputable def cauchyRemKernel (D : ℕ) (c z w : ℂ) : ℂ :=
  ((w - c) / (z - c)) ^ D / (z - w)

/-- Exact finite algebraic splitting of the 1D Cauchy kernel `(z - w)⁻¹`. -/
lemma inv_sub_eq_cauchyPartial_add_rem (D : ℕ) {c z w : ℂ} (hzc : z ≠ c) (hzw : z ≠ w) :
    (z - w)⁻¹ = cauchyPartialKernel D c z w + cauchyRemKernel D c z w := by
  have hzc0 : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have hzw0 : z - w ≠ 0 := sub_ne_zero.mpr hzw
  induction D with
  | zero =>
    simp [cauchyPartialKernel, cauchyRemKernel]
  | succ k ih =>
    rw [ih]
    unfold cauchyPartialKernel cauchyRemKernel
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    have hdiff : ((w - c) / (z - c)) ^ k / (z - w) - ((w - c) / (z - c)) ^ (k + 1) / (z - w) =
        (w - c) ^ k / (z - c) ^ (k + 1) := by
      rw [pow_succ, div_pow, pow_succ]
      field_simp [hzc0, hzw0]
      ring
    linear_combination hdiff

/-- Pointwise bound on the partial 1D Cauchy kernel on the circle `‖z - c‖ = R`. -/
lemma norm_cauchyPartialKernel_le (D : ℕ) {c z w : ℂ} {R r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hz : z ∈ Metric.sphere c R) (hw : ‖w - c‖ ≤ r) :
    ‖cauchyPartialKernel D c z w‖ ≤ (R - r)⁻¹ := by
  have hzR : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
  have hRm : 0 < R - r := sub_pos.mpr hrR
  have hrho0 : 0 ≤ r / R := div_nonneg hr0 hR.le
  have hrho1 : r / R < 1 := (div_lt_one hR).mpr hrR
  unfold cauchyPartialKernel
  calc ‖∑ m ∈ Finset.range D, (w - c) ^ m / (z - c) ^ (m + 1)‖
      ≤ ∑ m ∈ Finset.range D, ‖(w - c) ^ m / (z - c) ^ (m + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range D, R⁻¹ * (r / R) ^ m := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_div, norm_pow, norm_pow, hzR, pow_succ', div_pow]
        have hpow : ‖w - c‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg _) hw m
        have hrew : R⁻¹ * (r ^ m / R ^ m) = r ^ m / (R * R ^ m) := by field_simp [hR.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right hpow (by positivity)
    _ = R⁻¹ * ∑ m ∈ Finset.range D, (r / R) ^ m := by rw [← Finset.mul_sum]
    _ = R⁻¹ * ((1 - (r / R) ^ D) / (1 - r / R)) := by
        rw [geom_sum_eq hrho1.ne]
        congr 1
        have h1 : (r / R) ^ D - 1 = -(1 - (r / R) ^ D) := by ring
        have h2 : r / R - 1 = -(1 - r / R) := by ring
        rw [h1, h2, neg_div_neg_eq]
    _ ≤ R⁻¹ * (1 / (1 - r / R)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hrho1.le)
        linarith [pow_nonneg hrho0 D]
    _ = (R - r)⁻¹ := by
        field_simp [hR.ne', hRm.ne']

/-- Pointwise bound on the remainder 1D Cauchy kernel on the circle `‖z - c‖ = R`. -/
lemma norm_cauchyRemKernel_le (D : ℕ) {c z w : ℂ} {R r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hz : z ∈ Metric.sphere c R) (hw : ‖w - c‖ ≤ r) :
    ‖cauchyRemKernel D c z w‖ ≤ (r / R) ^ D * (R - r)⁻¹ := by
  have hzR : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
  have hRm : 0 < R - r := sub_pos.mpr hrR
  have hzw : R - r ≤ ‖z - w‖ := by
    have htri : ‖z - c‖ ≤ ‖z - w‖ + ‖w - c‖ := by
      have heq : z - c = (z - w) + (w - c) := by ring
      rw [heq]; exact norm_add_le _ _
    linarith
  unfold cauchyRemKernel
  rw [norm_div, norm_pow, norm_div, hzR, div_eq_mul_inv]
  refine mul_le_mul ?_ (inv_anti₀ hRm hzw) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hR.le) D

/-- Pointwise bound on the full 1D Cauchy kernel `(z - w)⁻¹` on the circle `‖z - c‖ = R`. -/
lemma norm_inv_sub_le_on_sphere {c z w : ℂ} {R r : ℝ}
    (hrR : r < R) (hz : z ∈ Metric.sphere c R) (hw : ‖w - c‖ ≤ r) :
    ‖(z - w)⁻¹‖ ≤ (R - r)⁻¹ := by
  have hzR : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
  have hRm : 0 < R - r := sub_pos.mpr hrR
  have hzw : R - r ≤ ‖z - w‖ := by
    have htri : ‖z - c‖ ≤ ‖z - w‖ + ‖w - c‖ := by
      have heq : z - c = (z - w) + (w - c) := by ring
      rw [heq]; exact norm_add_le _ _
    linarith
  rw [norm_inv]
  exact inv_anti₀ hRm hzw

/-- 1D degree-`< D` Cauchy Taylor polynomial of `f` centered at `c` with radius `R`. -/
noncomputable def cauchyTaylorPoly1D (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (D : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range D,
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(c, R), (z - c)⁻¹ ^ (m + 1) * f z) * (w - c) ^ m

/-- **1D Complex Cauchy Taylor Approximation**:
if `f : ℂ → ℂ` is continuous on `closedBall c R`, complex-differentiable on `ball c R`,
and bounded by `M` on `sphere c R`, then for all `‖w - c‖ ≤ r < R`,
`‖f w - cauchyTaylorPoly1D f c R D w‖ ≤ M * (r / R)^D / (1 - r / R)`. -/
theorem cauchy_1D_taylor_approx {f : ℂ → ℂ} {c w : ℂ} {R r M : ℝ} (D : ℕ)
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (_hM0 : 0 ≤ M)
    (hc : ContinuousOn f (Metric.closedBall c R))
    (hd : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M)
    (hw : ‖w - c‖ ≤ r) :
    ‖f w - cauchyTaylorPoly1D f c R D w‖ ≤ M * (r / R) ^ D / (1 - r / R) := by
  have hw_ball : w ∈ Metric.ball c R := by
    rw [Metric.mem_ball, Complex.dist_eq]; exact hw.trans_lt hrR
  have hf_cauchy : f w = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(c, R), (z - w)⁻¹ * f z := by
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hw_ball hc (fun x hx => hd.differentiableAt (Metric.isOpen_ball.mem_nhds hx.1))
    simpa only [smul_eq_mul] using h.symm
  have hpoly_eq : cauchyTaylorPoly1D f c R D w =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(c, R), cauchyPartialKernel D c z w * f z := by
    unfold cauchyTaylorPoly1D cauchyPartialKernel
    simp_rw [Finset.sum_mul]
    rw [circleIntegral.integral_fun_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hterm : (fun z : ℂ => (w - c) ^ m / (z - c) ^ (m + 1) * f z) =
          fun z => (w - c) ^ m * ((z - c)⁻¹ ^ (m + 1) * f z) := by
        ext z; rw [div_eq_mul_inv, inv_pow]; ring
      rw [hterm, circleIntegral.integral_const_mul]; ring
    · intro m _
      have hcont : ContinuousOn (fun z : ℂ => (w - c) ^ m / (z - c) ^ (m + 1) * f z) (Metric.sphere c R) := by
        refine (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _) fun z hz => ?_).mul
          (hc.mono Metric.sphere_subset_closedBall)
        have hzc : z - c ≠ 0 := by
          intro h0; have : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
          rw [h0, norm_zero] at this; linarith
        exact pow_ne_zero _ hzc
      exact hcont.circleIntegrable hR.le
  have hdiff_eq : f w - cauchyTaylorPoly1D f c R D w =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(c, R), cauchyRemKernel D c z w * f z := by
    rw [hf_cauchy, hpoly_eq, ← mul_sub]
    congr 1
    have hci1 : CircleIntegrable (fun z => (z - w)⁻¹ * f z) c R := by
      refine ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => ?_)).mul
        (hc.mono Metric.sphere_subset_closedBall) |>.circleIntegrable hR.le
      have hzc : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
      intro h0
      have hzw : z = w := sub_eq_zero.mp h0
      rw [hzw] at hzc; linarith
    have hci2 : CircleIntegrable (fun z => cauchyPartialKernel D c z w * f z) c R := by
      unfold cauchyPartialKernel
      have hcont : ContinuousOn (fun z => (∑ m ∈ Finset.range D, (w - c) ^ m / (z - c) ^ (m + 1)) * f z)
          (Metric.sphere c R) := by
        refine (continuousOn_finsetSum _ fun m _ =>
          continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _) fun z hz => ?_).mul
          (hc.mono Metric.sphere_subset_closedBall)
        have hzc : z - c ≠ 0 := by
          intro h0; have : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
          rw [h0, norm_zero] at this; linarith
        exact pow_ne_zero _ hzc
      exact hcont.circleIntegrable hR.le
    rw [← circleIntegral.integral_sub hci1 hci2]
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hzR : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hzc : z ≠ c := by intro h0; rw [h0, sub_self, norm_zero] at hzR; linarith
    have hzw : z ≠ w := by intro h0; rw [h0] at hzR; linarith
    rw [inv_sub_eq_cauchyPartial_add_rem D hzc hzw]; ring
  rw [hdiff_eq]
  have hbound : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), cauchyRemKernel D c z w * f z‖ ≤
      R * ((r / R) ^ D * (R - r)⁻¹ * M) := by
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le fun z hz => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_cauchyRemKernel_le D hR hr0 hrR hz hw) (hM z hz) (norm_nonneg _) (by positivity)
  simpa only [smul_eq_mul] using hbound.trans_eq (by
    have hRm : 0 < R - r := sub_pos.mpr hrR
    field_simp [hR.ne', hRm.ne'])

/-! #### 3D Polydisc Iterated Cauchy Integral and Multivariate Polynomial Approximation -/

/-- Construct a `Vec3C` from three complex coordinates. -/
noncomputable def mkVec3C (z0 z1 z2 : ℂ) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![z0, z1, z2]

@[simp] lemma mkVec3C_zero (z0 z1 z2 : ℂ) : mkVec3C z0 z1 z2 0 = z0 := rfl
@[simp] lemma mkVec3C_one (z0 z1 z2 : ℂ) : mkVec3C z0 z1 z2 1 = z1 := rfl
@[simp] lemma mkVec3C_two (z0 z1 z2 : ℂ) : mkVec3C z0 z1 z2 2 = z2 := rfl

lemma mkVec3C_eta (w : Vec3C) : mkVec3C (w 0) (w 1) (w 2) = w := by
  ext j
  fin_cases j <;> rfl

lemma continuous_mkVec3C : Continuous (fun p : (ℂ × ℂ) × ℂ => mkVec3C p.1.1 p.1.2 p.2) := by
  have hpi : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2, p.2] : Fin 3 → ℂ)) := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hpi

private lemma continuous_mkVec3C_0 (z1 z2 : ℂ) : Continuous (fun z0 : ℂ => mkVec3C z0 z1 z2) :=
  continuous_mkVec3C.comp ((continuous_id.prodMk (continuous_const (y := z1))).prodMk (continuous_const (y := z2)))

private lemma continuous_mkVec3C_1 (z0 z2 : ℂ) : Continuous (fun z1 : ℂ => mkVec3C z0 z1 z2) :=
  continuous_mkVec3C.comp (((continuous_const (y := z0)).prodMk continuous_id).prodMk (continuous_const (y := z2)))

private lemma continuous_mkVec3C_2 (z0 z1 : ℂ) : Continuous (fun z2 : ℂ => mkVec3C z0 z1 z2) :=
  continuous_mkVec3C.comp ((continuous_const (y := (z0, z1))).prodMk continuous_id)

private lemma circleIntegrable_mul_of_continuousOn {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.sphere c R)) (hg : ContinuousOn g (Metric.sphere c R)) :
    CircleIntegrable (fun z => f z * g z) c R :=
  (show ContinuousOn (fun z => f z * g z) (Metric.sphere c R) from hf.mul hg).circleIntegrable hR

/-- Closed 3D polydisc `∏_{j=0}^2 closedBall (c j) R` in `Vec3C`. -/
def closedPolydisc3 (c : Vec3C) (R : ℝ) : Set Vec3C :=
  {w | ∀ j : Fin 3, w j ∈ Metric.closedBall (c j) R}

/-- 3-fold iterated Cauchy integral operator acting on `F : Vec3C → ℂ` with separated
one-variable kernels `K0, K1, K2`. -/
noncomputable def cauchy3Fold (F : Vec3C → ℂ) (c : Vec3C) (R : ℝ)
    (K0 K1 K2 : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z0 in C(c 0, R), K0 z0 *
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z1 in C(c 1, R), K1 z1 *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)))

/-- Unconditional norm estimate for `cauchy3Fold` requiring only pointwise bounds on the
distinguished 3-torus `∏_j sphere (c j) R`. -/
theorem cauchy3Fold_norm_le {F : Vec3C → ℂ} {c : Vec3C} {R B0 B1 B2 M : ℝ}
    {K0 K1 K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (_hM : 0 ≤ M)
    (hK0 : ∀ z0 ∈ Metric.sphere (c 0) R, ‖K0 z0‖ ≤ B0)
    (hK1 : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1 z1‖ ≤ B1)
    (hK2 : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2)
    (hF : ∀ z0 ∈ Metric.sphere (c 0) R, ∀ z1 ∈ Metric.sphere (c 1) R, ∀ z2 ∈ Metric.sphere (c 2) R,
      ‖F (mkVec3C z0 z1 z2)‖ ≤ M) :
    ‖cauchy3Fold F c R K0 K1 K2‖ ≤ R ^ 3 * B0 * B1 * B2 * M := by
  unfold cauchy3Fold
  have h2 : ∀ z0 ∈ Metric.sphere (c 0) R, ∀ z1 ∈ Metric.sphere (c 1) R,
      ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)‖ ≤ R * (B2 * M) := fun z0 hz0 z1 hz1 => by
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (E := ℂ)
      (f := fun z2 => K2 z2 * F (mkVec3C z0 z1 z2)) (C := B2 * M) hR
      fun z2 hz2 => by
        rw [norm_mul]
        exact mul_le_mul (hK2 z2 hz2) (hF z0 hz0 z1 hz1 z2 hz2) (norm_nonneg _) hB2
    simpa only [smul_eq_mul] using h
  have h1 : ∀ z0 ∈ Metric.sphere (c 0) R,
      ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z1 in C(c 1, R), K1 z1 *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))‖ ≤ R * (B1 * (R * (B2 * M))) := fun z0 hz0 => by
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (E := ℂ)
      (f := fun z1 => K1 z1 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)))
      (C := B1 * (R * (B2 * M))) hR fun z1 hz1 => by
        rw [norm_mul]
        exact mul_le_mul (hK1 z1 hz1) (h2 z0 hz0 z1 hz1) (norm_nonneg _) hB1
    simpa only [smul_eq_mul] using h
  have h0 := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (E := ℂ)
    (f := fun z0 => K0 z0 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z1 in C(c 1, R), K1 z1 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))))
    (C := B0 * (R * (B1 * (R * (B2 * M))))) hR fun z0 hz0 => by
      rw [norm_mul]
      exact mul_le_mul (hK0 z0 hz0) (h1 z0 hz0) (norm_nonneg _) hB0
  have h0' : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z0 in C(c 0, R), K0 z0 *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)))‖ ≤
      R * (B0 * (R * (B1 * (R * (B2 * M))))) := by
    simpa only [smul_eq_mul] using h0
  exact h0'.trans_eq (by ring)

/-- Continuity of a parametric circle integral with continuous uniformly bounded integrand. -/
private lemma continuousOn_circleIntegral_param
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {c : ℂ} {R B : ℝ} (hR : 0 ≤ R)
    {g : X → ℂ → ℂ}
    (hg : ContinuousOn (fun p : X × ℂ => g p.1 p.2) (S ×ˢ Metric.sphere c R))
    (hB : ∀ x ∈ S, ∀ z ∈ Metric.sphere c R, ‖g x z‖ ≤ B) :
    ContinuousOn (fun x => ∮ z in C(c, R), g x z) S := by
  intro x₀ hx₀
  change ContinuousWithinAt (fun x => ∫ θ in (0 : ℝ)..2 * Real.pi,
    deriv (circleMap c R) θ • g x (circleMap c R θ)) S x₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => R * B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hcont : Continuous (fun θ : ℝ => deriv (circleMap c R) θ • g x (circleMap c R θ)) := by
      have h1 : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 R).mul continuous_const
      have h2 : Continuous (fun θ : ℝ => g x (circleMap c R θ)) := by
        have hmap : Continuous (fun θ : ℝ => (x, circleMap c R θ)) :=
          continuous_const.prodMk (continuous_circleMap c R)
        exact hg.comp_continuous hmap fun θ => ⟨hx, circleMap_mem_sphere c hR θ⟩
      exact h1.smul h2
    exact hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine Eventually.of_forall fun θ _ => ?_
    rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
      abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hB x hx _ (circleMap_mem_sphere c hR θ)) hR
  · refine Eventually.of_forall fun θ _ => ?_
    have hcont_on : ContinuousOn (fun x : X => g x (circleMap c R θ)) S :=
      hg.comp (continuousOn_id.prodMk (continuousOn_const (c := circleMap c R θ)))
        fun x hx => ⟨hx, circleMap_mem_sphere c hR θ⟩
    exact ((continuousOn_const (c := deriv (circleMap c R) θ)).smul hcont_on) x₀ hx₀

private lemma continuousOn_cauchyInner2 {F : Vec3C → ℂ} {c : Vec3C} {R M B2 : ℝ} {K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB2 : 0 ≤ B2)
    (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R))
    (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2) :
    ContinuousOn (fun p : ℂ × ℂ =>
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C p.1 p.2 z2))
      (Metric.sphere (c 0) R ×ˢ Metric.sphere (c 1) R) := by
  refine continuousOn_const.mul ?_
  refine continuousOn_circleIntegral_param (B := B2 * M) hR ?_ ?_
  · have hK2_pair : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => K2 q.2)
        ((Metric.sphere (c 0) R ×ˢ Metric.sphere (c 1) R) ×ˢ Metric.sphere (c 2) R) :=
      hK2c.comp continuousOn_snd fun q hq => hq.2
    have hF_pair : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => F (mkVec3C q.1.1 q.1.2 q.2))
        ((Metric.sphere (c 0) R ×ˢ Metric.sphere (c 1) R) ×ˢ Metric.sphere (c 2) R) := by
      refine hFc.comp continuous_mkVec3C.continuousOn fun q hq j => ?_
      fin_cases j
      · exact Metric.sphere_subset_closedBall hq.1.1
      · exact Metric.sphere_subset_closedBall hq.1.2
      · exact Metric.sphere_subset_closedBall hq.2
    exact hK2_pair.mul hF_pair
  · intro p hp z2 hz2
    rw [norm_mul]
    have hmem : mkVec3C p.1 p.2 z2 ∈ closedPolydisc3 c R := fun j => by
      fin_cases j
      · exact Metric.sphere_subset_closedBall hp.1
      · exact Metric.sphere_subset_closedBall hp.2
      · exact Metric.sphere_subset_closedBall hz2
    exact mul_le_mul (hK2B z2 hz2) (hFM _ hmem) (norm_nonneg _) hB2

private lemma continuousOn_cauchyInner2_slice {F : Vec3C → ℂ} {c : Vec3C} {R M B2 : ℝ} {K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB2 : 0 ≤ B2)
    (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R))
    (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2)
    {z0 : ℂ} (hz0 : z0 ∈ Metric.sphere (c 0) R) :
    ContinuousOn (fun z1 : ℂ =>
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))
      (Metric.sphere (c 1) R) := by
  refine continuousOn_const.mul (continuousOn_circleIntegral_param (B := B2 * M) hR ?_ ?_)
  · have hK2_pair : ContinuousOn (fun p : ℂ × ℂ => K2 p.2)
        (Metric.sphere (c 1) R ×ˢ Metric.sphere (c 2) R) :=
      hK2c.comp continuousOn_snd fun p hp => hp.2
    have hF_pair : ContinuousOn (fun p : ℂ × ℂ => F (mkVec3C z0 p.1 p.2))
        (Metric.sphere (c 1) R ×ˢ Metric.sphere (c 2) R) := by
      have hmap : Continuous (fun p : ℂ × ℂ => mkVec3C z0 p.1 p.2) :=
        continuous_mkVec3C.comp (((continuous_const (y := z0)).prodMk continuous_fst).prodMk continuous_snd)
      refine hFc.comp hmap.continuousOn fun p hp j => ?_
      fin_cases j
      · exact Metric.sphere_subset_closedBall hz0
      · exact Metric.sphere_subset_closedBall hp.1
      · exact Metric.sphere_subset_closedBall hp.2
    exact hK2_pair.mul hF_pair
  · intro z1 hz1 z2 hz2
    rw [norm_mul]
    have hmem : mkVec3C z0 z1 z2 ∈ closedPolydisc3 c R := fun j => by
      fin_cases j
      · exact Metric.sphere_subset_closedBall hz0
      · exact Metric.sphere_subset_closedBall hz1
      · exact Metric.sphere_subset_closedBall hz2
    exact mul_le_mul (hK2B z2 hz2) (hFM _ hmem) (norm_nonneg _) hB2

private lemma continuousOn_cauchyInner1 {F : Vec3C → ℂ} {c : Vec3C} {R M B1 B2 : ℝ} {K1 K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK1c : ContinuousOn K1 (Metric.sphere (c 1) R))
    (hK1B : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1 z1‖ ≤ B1)
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R))
    (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2) :
    ContinuousOn (fun z0 : ℂ =>
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)))
      (Metric.sphere (c 0) R) := by
  refine continuousOn_const.mul ?_
  have hI2 := continuousOn_cauchyInner2 hR hB2 hFc hFM hK2c hK2B
  refine continuousOn_circleIntegral_param (B := B1 * (R * (B2 * M))) hR ?_ ?_
  · have hK1_pair : ContinuousOn (fun p : ℂ × ℂ => K1 p.2)
        (Metric.sphere (c 0) R ×ˢ Metric.sphere (c 1) R) :=
      hK1c.comp continuousOn_snd fun p hp => hp.2
    exact hK1_pair.mul hI2
  · intro z0 hz0 z1 hz1
    rw [norm_mul]
    have hI2_bnd : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)‖ ≤ R * (B2 * M) := by
      have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (E := ℂ)
        (c := c 2) (f := fun z2 => K2 z2 * F (mkVec3C z0 z1 z2)) (C := B2 * M) hR
        fun z2 hz2 => by
          rw [norm_mul]
          have hmem : mkVec3C z0 z1 z2 ∈ closedPolydisc3 c R := fun j => by
            fin_cases j
            · exact Metric.sphere_subset_closedBall hz0
            · exact Metric.sphere_subset_closedBall hz1
            · exact Metric.sphere_subset_closedBall hz2
          exact mul_le_mul (hK2B z2 hz2) (hFM _ hmem) (norm_nonneg _) hB2
      simpa only [smul_eq_mul] using h
    exact mul_le_mul (hK1B z1 hz1) hI2_bnd (norm_nonneg _) hB1

private lemma cauchy3Fold_add_left {F : Vec3C → ℂ} {c : Vec3C} {R M B1 B2 : ℝ}
    {K0 K0' K1 K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hFc : ContinuousOn F (closedPolydisc3 c R)) (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK0c : ContinuousOn K0 (Metric.sphere (c 0) R))
    (hK0'c : ContinuousOn K0' (Metric.sphere (c 0) R))
    (hK1c : ContinuousOn K1 (Metric.sphere (c 1) R)) (hK1B : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1 z1‖ ≤ B1)
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R)) (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2) :
    cauchy3Fold F c R (fun z => K0 z + K0' z) K1 K2 =
      cauchy3Fold F c R K0 K1 K2 + cauchy3Fold F c R K0' K1 K2 := by
  have hI1 := continuousOn_cauchyInner1 hR hB1 hB2 hFc hFM hK1c hK1B hK2c hK2B
  unfold cauchy3Fold
  rw [← mul_add]
  congr 1
  simp_rw [add_mul]
  exact circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK0c hI1)
    (circleIntegrable_mul_of_continuousOn hR hK0'c hI1)

private lemma cauchy3Fold_add_mid {F : Vec3C → ℂ} {c : Vec3C} {R M B1 B1' B2 : ℝ}
    {K0 K1 K1' K2 : ℂ → ℂ}
    (hR : 0 ≤ R) (hB1 : 0 ≤ B1) (hB1' : 0 ≤ B1') (hB2 : 0 ≤ B2)
    (hFc : ContinuousOn F (closedPolydisc3 c R)) (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK0c : ContinuousOn K0 (Metric.sphere (c 0) R))
    (hK1c : ContinuousOn K1 (Metric.sphere (c 1) R)) (hK1B : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1 z1‖ ≤ B1)
    (hK1'c : ContinuousOn K1' (Metric.sphere (c 1) R)) (hK1'B : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1' z1‖ ≤ B1')
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R)) (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2) :
    cauchy3Fold F c R K0 (fun z => K1 z + K1' z) K2 =
      cauchy3Fold F c R K0 K1 K2 + cauchy3Fold F c R K0 K1' K2 := by
  have hI1 := continuousOn_cauchyInner1 hR hB1 hB2 hFc hFM hK1c hK1B hK2c hK2B
  have hI1' := continuousOn_cauchyInner1 hR hB1' hB2 hFc hFM hK1'c hK1'B hK2c hK2B
  unfold cauchy3Fold
  rw [← mul_add]
  congr 1
  have hcongr : ∮ z0 in C(c 0, R), K0 z0 *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), (K1 z1 + K1' z1) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))) =
      ∮ z0 in C(c 0, R),
        (K0 z0 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))) +
        K0 z0 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1' z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)))) := by
    refine circleIntegral.integral_congr hR fun z0 hz0 => ?_
    have hI2_z0 := continuousOn_cauchyInner2_slice hR hB2 hFc hFM hK2c hK2B hz0
    simp_rw [add_mul]
    rw [circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK1c hI2_z0)
      (circleIntegrable_mul_of_continuousOn hR hK1'c hI2_z0), mul_add, mul_add]
  rw [hcongr]
  exact circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK0c hI1)
    (circleIntegrable_mul_of_continuousOn hR hK0c hI1')

private lemma cauchy3Fold_add_right {F : Vec3C → ℂ} {c : Vec3C} {R M B1 B2 B2' : ℝ}
    {K0 K1 K2 K2' : ℂ → ℂ}
    (hR : 0 ≤ R) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB2' : 0 ≤ B2')
    (hFc : ContinuousOn F (closedPolydisc3 c R)) (hFM : ∀ w ∈ closedPolydisc3 c R, ‖F w‖ ≤ M)
    (hK0c : ContinuousOn K0 (Metric.sphere (c 0) R))
    (hK1c : ContinuousOn K1 (Metric.sphere (c 1) R)) (hK1B : ∀ z1 ∈ Metric.sphere (c 1) R, ‖K1 z1‖ ≤ B1)
    (hK2c : ContinuousOn K2 (Metric.sphere (c 2) R)) (hK2B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2 z2‖ ≤ B2)
    (hK2'c : ContinuousOn K2' (Metric.sphere (c 2) R)) (hK2'B : ∀ z2 ∈ Metric.sphere (c 2) R, ‖K2' z2‖ ≤ B2') :
    cauchy3Fold F c R K0 K1 (fun z => K2 z + K2' z) =
      cauchy3Fold F c R K0 K1 K2 + cauchy3Fold F c R K0 K1 K2' := by
  have hI1 := continuousOn_cauchyInner1 hR hB1 hB2 hFc hFM hK1c hK1B hK2c hK2B
  have hI1' := continuousOn_cauchyInner1 hR hB1 hB2' hFc hFM hK1c hK1B hK2'c hK2'B
  unfold cauchy3Fold
  rw [← mul_add]
  congr 1
  have hcongr : ∮ z0 in C(c 0, R), K0 z0 *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), (K2 z2 + K2' z2) * F (mkVec3C z0 z1 z2))) =
      ∮ z0 in C(c 0, R),
        (K0 z0 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2))) +
        K0 z0 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), K1 z1 *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), K2' z2 * F (mkVec3C z0 z1 z2)))) := by
    refine circleIntegral.integral_congr hR fun z0 hz0 => ?_
    have hcongr1 : ∮ z1 in C(c 1, R), K1 z1 *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), (K2 z2 + K2' z2) * F (mkVec3C z0 z1 z2)) =
        ∮ z1 in C(c 1, R),
          (K1 z1 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), K2 z2 * F (mkVec3C z0 z1 z2)) +
          K1 z1 * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), K2' z2 * F (mkVec3C z0 z1 z2))) := by
      refine circleIntegral.integral_congr hR fun z1 hz1 => ?_
      have hFz : ContinuousOn (fun z2 : ℂ => F (mkVec3C z0 z1 z2)) (Metric.sphere (c 2) R) := by
        refine hFc.comp (continuous_mkVec3C_2 z0 z1).continuousOn fun z2 hz2 j => ?_
        fin_cases j
        · exact Metric.sphere_subset_closedBall hz0
        · exact Metric.sphere_subset_closedBall hz1
        · exact Metric.sphere_subset_closedBall hz2
      simp_rw [add_mul]
      rw [circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK2c hFz)
        (circleIntegrable_mul_of_continuousOn hR hK2'c hFz), mul_add, mul_add]
    have hI2_z0 := continuousOn_cauchyInner2_slice hR hB2 hFc hFM hK2c hK2B hz0
    have hI2'_z0 := continuousOn_cauchyInner2_slice hR hB2' hFc hFM hK2'c hK2'B hz0
    rw [hcongr1, circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK1c hI2_z0)
      (circleIntegrable_mul_of_continuousOn hR hK1c hI2'_z0), mul_add, mul_add]
  rw [hcongr]
  exact circleIntegral.integral_add (circleIntegrable_mul_of_continuousOn hR hK0c hI1)
    (circleIntegrable_mul_of_continuousOn hR hK0c hI1')

/-- Multi-index Cauchy coefficient `a_{m0,m1,m2}` of `F` on the 3D polydisc `closedPolydisc3 c R`. -/
noncomputable def polydiscCauchyCoeff (F : Vec3C → ℂ) (c : Vec3C) (R : ℝ)
    (m0 m1 m2 : ℕ) : ℂ :=
  cauchy3Fold F c R
    (fun z0 => (z0 - c 0)⁻¹ ^ (m0 + 1))
    (fun z1 => (z1 - c 1)⁻¹ ^ (m1 + 1))
    (fun z2 => (z2 - c 2)⁻¹ ^ (m2 + 1))

/-- Explicit degree-`< D` (in each coordinate) complex multivariate Taylor polynomial of `F`
on the 3D polydisc centered at `c` with radius `R`. -/
noncomputable def polydiscTaylorPoly (F : Vec3C → ℂ) (c : Vec3C) (R : ℝ) (D : ℕ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ m0 ∈ Finset.range D, ∑ m1 ∈ Finset.range D, ∑ m2 ∈ Finset.range D,
    MvPolynomial.C (polydiscCauchyCoeff F c R m0 m1 m2) *
      (MvPolynomial.X 0 - MvPolynomial.C (c 0)) ^ m0 *
      (MvPolynomial.X 1 - MvPolynomial.C (c 1)) ^ m1 *
      (MvPolynomial.X 2 - MvPolynomial.C (c 2)) ^ m2

private lemma degreeOf_X_sub_C_pow {i j : Fin 3} (a : ℂ) (m : ℕ) :
    ((MvPolynomial.X j - MvPolynomial.C a : MvPolynomial (Fin 3) ℂ) ^ m).degreeOf i ≤
      if i = j then m else 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have h1 : (MvPolynomial.X j - MvPolynomial.C a : MvPolynomial (Fin 3) ℂ).degreeOf i ≤
        if i = j then 1 else 0 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
      have hneg : (-MvPolynomial.C a : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (-a) := by simp
      rw [hneg, MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
      exact max_le le_rfl (Nat.zero_le _)
    have hadd := add_le_add ih h1
    split_ifs at hadd ⊢ <;> omega

/-- Each coordinate degree of `polydiscTaylorPoly F c R D` is at most `D - 1` (for `D ≥ 1`, and `0` for `D = 0`). -/
theorem polydiscTaylorPoly_degreeOf_le (F : Vec3C → ℂ) (c : Vec3C) (R : ℝ) (D : ℕ) (i : Fin 3) :
    (polydiscTaylorPoly F c R D).degreeOf i ≤ D - 1 := by
  unfold polydiscTaylorPoly
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]; intro m0 hm0
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]; intro m1 hm1
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]; intro m2 hm2
  have hlt0 : m0 < D := Finset.mem_range.mp hm0
  have hlt1 : m1 < D := Finset.mem_range.mp hm1
  have hlt2 : m2 < D := Finset.mem_range.mp hm2
  have hm_le : (MvPolynomial.C (polydiscCauchyCoeff F c R m0 m1 m2) *
      (MvPolynomial.X 0 - MvPolynomial.C (c 0)) ^ m0 *
      (MvPolynomial.X 1 - MvPolynomial.C (c 1)) ^ m1 *
      (MvPolynomial.X 2 - MvPolynomial.C (c 2)) ^ m2 : MvPolynomial (Fin 3) ℂ).degreeOf i ≤
      ((MvPolynomial.X 0 - MvPolynomial.C (c 0) : MvPolynomial (Fin 3) ℂ) ^ m0).degreeOf i +
      ((MvPolynomial.X 1 - MvPolynomial.C (c 1) : MvPolynomial (Fin 3) ℂ) ^ m1).degreeOf i +
      ((MvPolynomial.X 2 - MvPolynomial.C (c 2) : MvPolynomial (Fin 3) ℂ) ^ m2).degreeOf i := by
    have h1 := MvPolynomial.degreeOf_mul_le i
      (MvPolynomial.C (polydiscCauchyCoeff F c R m0 m1 m2) *
        (MvPolynomial.X 0 - MvPolynomial.C (c 0)) ^ m0 *
        (MvPolynomial.X 1 - MvPolynomial.C (c 1)) ^ m1)
      ((MvPolynomial.X 2 - MvPolynomial.C (c 2)) ^ m2)
    have h2 := MvPolynomial.degreeOf_mul_le i
      (MvPolynomial.C (polydiscCauchyCoeff F c R m0 m1 m2) *
        (MvPolynomial.X 0 - MvPolynomial.C (c 0)) ^ m0)
      ((MvPolynomial.X 1 - MvPolynomial.C (c 1)) ^ m1)
    have h3 := MvPolynomial.degreeOf_mul_le i
      (MvPolynomial.C (polydiscCauchyCoeff F c R m0 m1 m2) : MvPolynomial (Fin 3) ℂ)
      ((MvPolynomial.X 0 - MvPolynomial.C (c 0)) ^ m0)
    rw [MvPolynomial.degreeOf_C, zero_add] at h3
    omega
  have h0 := degreeOf_X_sub_C_pow (i := i) (j := 0) (c 0) m0
  have h1 := degreeOf_X_sub_C_pow (i := i) (j := 1) (c 1) m1
  have h2 := degreeOf_X_sub_C_pow (i := i) (j := 2) (c 2) m2
  have hsum : (if i = 0 then m0 else 0) + (if i = 1 then m1 else 0) + (if i = 2 then m2 else 0) ≤ D - 1 := by
    fin_cases i <;> simp <;> omega
  omega

/-- 3-fold iterated Cauchy integral representation for a separately holomorphic function
continuous on `closedPolydisc3 c R`. -/
theorem polydisc_cauchy_integral_eq {F : Vec3C → ℂ} {c w : Vec3C} {R : ℝ} (hR : 0 < R)
    (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hd0 : ∀ z1 ∈ Metric.closedBall (c 1) R, ∀ z2 ∈ Metric.closedBall (c 2) R,
      DifferentiableOn ℂ (fun z0 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 0) R))
    (hd1 : ∀ z0 ∈ Metric.closedBall (c 0) R, ∀ z2 ∈ Metric.closedBall (c 2) R,
      DifferentiableOn ℂ (fun z1 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 1) R))
    (hd2 : ∀ z0 ∈ Metric.closedBall (c 0) R, ∀ z1 ∈ Metric.closedBall (c 1) R,
      DifferentiableOn ℂ (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 2) R))
    (hw : ∀ j : Fin 3, w j ∈ Metric.ball (c j) R) :
    F w = cauchy3Fold F c R
      (fun z0 => (z0 - w 0)⁻¹) (fun z1 => (z1 - w 1)⁻¹) (fun z2 => (z2 - w 2)⁻¹) := by
  have hw0c : w 0 ∈ Metric.closedBall (c 0) R := Metric.ball_subset_closedBall (hw 0)
  have hw1c : w 1 ∈ Metric.closedBall (c 1) R := Metric.ball_subset_closedBall (hw 1)
  have hw2c : w 2 ∈ Metric.closedBall (c 2) R := Metric.ball_subset_closedBall (hw 2)
  have hstep0 : F (mkVec3C (w 0) (w 1) (w 2)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z0 in C(c 0, R), (z0 - w 0)⁻¹ * F (mkVec3C z0 (w 1) (w 2)) := by
    have hc0 : ContinuousOn (fun z0 => F (mkVec3C z0 (w 1) (w 2))) (Metric.closedBall (c 0) R) := by
      refine hFc.comp (continuous_mkVec3C_0 (w 1) (w 2)).continuousOn fun z0 hz0 j => ?_
      fin_cases j <;> assumption
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (hw 0) hc0
      (fun z0 hz0 => (hd0 (w 1) hw1c (w 2) hw2c).differentiableAt (Metric.isOpen_ball.mem_nhds hz0.1))
    simpa only [smul_eq_mul] using h.symm
  conv_lhs => rw [← mkVec3C_eta w]
  rw [hstep0]
  unfold cauchy3Fold
  congr 1
  refine circleIntegral.integral_congr hR.le fun z0 hz0 => ?_
  have hz0c : z0 ∈ Metric.closedBall (c 0) R := Metric.sphere_subset_closedBall hz0
  have hstep1 : F (mkVec3C z0 (w 1) (w 2)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z1 in C(c 1, R), (z1 - w 1)⁻¹ * F (mkVec3C z0 z1 (w 2)) := by
    have hc1 : ContinuousOn (fun z1 => F (mkVec3C z0 z1 (w 2))) (Metric.closedBall (c 1) R) := by
      refine hFc.comp (continuous_mkVec3C_1 z0 (w 2)).continuousOn fun z1 hz1 j => ?_
      fin_cases j <;> assumption
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (hw 1) hc1
      (fun z1 hz1 => (hd1 z0 hz0c (w 2) hw2c).differentiableAt (Metric.isOpen_ball.mem_nhds hz1.1))
    simpa only [smul_eq_mul] using h.symm
  rw [hstep1]
  congr 2
  refine circleIntegral.integral_congr hR.le fun z1 hz1 => ?_
  have hz1c : z1 ∈ Metric.closedBall (c 1) R := Metric.sphere_subset_closedBall hz1
  have hstep2 : F (mkVec3C z0 z1 (w 2)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), (z2 - w 2)⁻¹ * F (mkVec3C z0 z1 z2) := by
    have hc2 : ContinuousOn (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.closedBall (c 2) R) := by
      refine hFc.comp (continuous_mkVec3C_2 z0 z1).continuousOn fun z2 hz2 j => ?_
      fin_cases j <;> assumption
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (hw 2) hc2
      (fun z2 hz2 => (hd2 z0 hz0c z1 hz1c).differentiableAt (Metric.isOpen_ball.mem_nhds hz2.1))
    simpa only [smul_eq_mul] using h.symm
  rw [hstep2]

private lemma cauchy3Fold_partial_eq_eval {F : Vec3C → ℂ} {c w : Vec3C} {R M : ℝ} (D : ℕ)
    (hR : 0 < R) (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hFM : ∀ z ∈ closedPolydisc3 c R, ‖F z‖ ≤ M) :
    cauchy3Fold F c R
        (fun z0 => cauchyPartialKernel D (c 0) z0 (w 0))
        (fun z1 => cauchyPartialKernel D (c 1) z1 (w 1))
        (fun z2 => cauchyPartialKernel D (c 2) z2 (w 2)) =
      MvPolynomial.eval (fun j => w j) (polydiscTaylorPoly F c R D) := by
  have hpow_cont : ∀ (j : Fin 3) (m : ℕ),
      ContinuousOn (fun z : ℂ => (z - c j)⁻¹ ^ (m + 1)) (Metric.sphere (c j) R) := fun j m => by
    refine ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_).pow _
    have hnorm : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    intro h0; dsimp only [Pi.sub_apply, id_eq] at h0; rw [h0, norm_zero] at hnorm; linarith
  have hpow_bnd : ∀ (j : Fin 3) (m : ℕ), ∀ z ∈ Metric.sphere (c j) R,
      ‖(z - c j)⁻¹ ^ (m + 1)‖ ≤ R⁻¹ ^ (m + 1) := fun j m z hz => by
    have hnorm : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    rw [norm_pow, norm_inv, hnorm]
  have hinner2_sum : ∀ z0 ∈ Metric.sphere (c 0) R, ∀ z1 ∈ Metric.sphere (c 1) R,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z2 in C(c 2, R), cauchyPartialKernel D (c 2) z2 (w 2) * F (mkVec3C z0 z1 z2) =
      ∑ m2 ∈ Finset.range D, (w 2 - c 2) ^ m2 *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z2 in C(c 2, R), (z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2)) := fun z0 hz0 z1 hz1 => by
    unfold cauchyPartialKernel
    simp_rw [Finset.sum_mul]
    have hFz : ContinuousOn (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.sphere (c 2) R) := by
      refine hFc.comp (continuous_mkVec3C_2 z0 z1).continuousOn fun z2 hz2 j => ?_
      fin_cases j
      · exact Metric.sphere_subset_closedBall hz0
      · exact Metric.sphere_subset_closedBall hz1
      · exact Metric.sphere_subset_closedBall hz2
    rw [circleIntegral.integral_fun_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      have hterm : (fun z2 => (w 2 - c 2) ^ m2 / (z2 - c 2) ^ (m2 + 1) * F (mkVec3C z0 z1 z2)) =
          fun z2 => (w 2 - c 2) ^ m2 * ((z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2)) := by
        ext z2; rw [div_eq_mul_inv, inv_pow]; ring
      rw [hterm, circleIntegral.integral_const_mul]; ring
    · intro m2 _
      have heq : (fun z2 => (w 2 - c 2) ^ m2 / (z2 - c 2) ^ (m2 + 1) * F (mkVec3C z0 z1 z2)) =
          fun z2 => (w 2 - c 2) ^ m2 * ((z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2)) := by
        ext z2; rw [div_eq_mul_inv, inv_pow]; ring
      rw [heq]
      exact (continuousOn_const.mul ((hpow_cont 2 m2).mul hFz)).circleIntegrable hR.le
  have hinner1_sum : ∀ z0 ∈ Metric.sphere (c 0) R,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z1 in C(c 1, R), cauchyPartialKernel D (c 1) z1 (w 1) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), cauchyPartialKernel D (c 2) z2 (w 2) * F (mkVec3C z0 z1 z2)) =
      ∑ m1 ∈ Finset.range D, ∑ m2 ∈ Finset.range D, (w 1 - c 1) ^ m1 * (w 2 - c 2) ^ m2 *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), (z1 - c 1)⁻¹ ^ (m1 + 1) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), (z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2))) := fun z0 hz0 => by
    have hcongr : ∮ z1 in C(c 1, R), cauchyPartialKernel D (c 1) z1 (w 1) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), cauchyPartialKernel D (c 2) z2 (w 2) * F (mkVec3C z0 z1 z2)) =
        ∮ z1 in C(c 1, R), ∑ m1 ∈ Finset.range D, ∑ m2 ∈ Finset.range D,
          (w 1 - c 1) ^ m1 * (w 2 - c 2) ^ m2 * ((z1 - c 1)⁻¹ ^ (m1 + 1) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), (z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2))) := by
      refine circleIntegral.integral_congr hR.le fun z1 hz1 => ?_
      rw [hinner2_sum z0 hz0 z1 hz1]
      unfold cauchyPartialKernel
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [div_eq_mul_inv, inv_pow]; ring
    rw [hcongr, circleIntegral.integral_fun_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [circleIntegral.integral_fun_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        rw [circleIntegral.integral_const_mul]; ring
      · intro m2 _
        have hI2_z0 := continuousOn_cauchyInner2_slice hR.le (by positivity) hFc hFM (hpow_cont 2 m2) (hpow_bnd 2 m2) hz0
        exact (continuousOn_const.mul ((hpow_cont 1 m1).mul hI2_z0)).circleIntegrable hR.le
    · intro m1 _
      refine (continuousOn_finsetSum _ fun m2 _ => ?_).circleIntegrable hR.le
      have hI2_z0 := continuousOn_cauchyInner2_slice hR.le (by positivity) hFc hFM (hpow_cont 2 m2) (hpow_bnd 2 m2) hz0
      exact continuousOn_const.mul ((hpow_cont 1 m1).mul hI2_z0)
  unfold cauchy3Fold
  have hcongr0 : ∮ z0 in C(c 0, R), cauchyPartialKernel D (c 0) z0 (w 0) *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z1 in C(c 1, R), cauchyPartialKernel D (c 1) z1 (w 1) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z2 in C(c 2, R), cauchyPartialKernel D (c 2) z2 (w 2) * F (mkVec3C z0 z1 z2))) =
      ∮ z0 in C(c 0, R), ∑ m0 ∈ Finset.range D, ∑ m1 ∈ Finset.range D, ∑ m2 ∈ Finset.range D,
        (w 0 - c 0) ^ m0 * (w 1 - c 1) ^ m1 * (w 2 - c 2) ^ m2 *
          ((z0 - c 0)⁻¹ ^ (m0 + 1) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ z1 in C(c 1, R), (z1 - c 1)⁻¹ ^ (m1 + 1) *
                ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
                  ∮ z2 in C(c 2, R), (z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2)))) := by
    refine circleIntegral.integral_congr hR.le fun z0 hz0 => ?_
    rw [hinner1_sum z0 hz0]
    unfold cauchyPartialKernel
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [div_eq_mul_inv, inv_pow]; ring
  have hI1_cont : ∀ m1 m2 : ℕ, ContinuousOn (fun z0 =>
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z1 in C(c 1, R), (z1 - c 1)⁻¹ ^ (m1 + 1) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z2 in C(c 2, R), (z2 - c 2)⁻¹ ^ (m2 + 1) * F (mkVec3C z0 z1 z2)))
      (Metric.sphere (c 0) R) := fun m1 m2 =>
    continuousOn_cauchyInner1 hR.le (by positivity) (by positivity) hFc hFM
      (hpow_cont 1 m1) (hpow_bnd 1 m1) (hpow_cont 2 m2) (hpow_bnd 2 m2)
  rw [hcongr0, circleIntegral.integral_fun_sum]
  · rw [Finset.mul_sum]
    unfold polydiscTaylorPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [circleIntegral.integral_fun_sum]
    · rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [circleIntegral.integral_fun_sum]
      · rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        rw [circleIntegral.integral_const_mul]
        simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
          polydiscCauchyCoeff, cauchy3Fold]
        ring
      · intro m2 _
        exact (continuousOn_const.mul ((hpow_cont 0 m0).mul (hI1_cont m1 m2))).circleIntegrable hR.le
    · intro m1 _
      exact (continuousOn_finsetSum _ fun m2 _ =>
        continuousOn_const.mul ((hpow_cont 0 m0).mul (hI1_cont m1 m2))).circleIntegrable hR.le
  · intro m0 _
    exact (continuousOn_finsetSum _ fun m1 _ => continuousOn_finsetSum _ fun m2 _ =>
      continuousOn_const.mul ((hpow_cont 0 m0).mul (hI1_cont m1 m2))).circleIntegrable hR.le

/-- **3D Polydisc Cauchy Multivariate Polynomial Approximation**:
if `F : Vec3C → ℂ` is continuous on `closedPolydisc3 c R`, separately holomorphic in each
coordinate on `ball (c j) R`, and bounded by `M` on `closedPolydisc3 c R`, then for every
`w : Vec3C` with `∀ j, ‖w j - c j‖ ≤ r` (`0 ≤ r < R`) and every `D : ℕ`,
`‖F w - eval w (polydiscTaylorPoly F c R D)‖ ≤ 3 * M * (r / R)^D / (1 - r / R)^3`. -/
theorem polydisc_taylor_approx {F : Vec3C → ℂ} {c w : Vec3C} {R r M : ℝ} (D : ℕ)
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hM0 : 0 ≤ M)
    (hFc : ContinuousOn F (closedPolydisc3 c R))
    (hFM : ∀ z ∈ closedPolydisc3 c R, ‖F z‖ ≤ M)
    (hd0 : ∀ z1 ∈ Metric.closedBall (c 1) R, ∀ z2 ∈ Metric.closedBall (c 2) R,
      DifferentiableOn ℂ (fun z0 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 0) R))
    (hd1 : ∀ z0 ∈ Metric.closedBall (c 0) R, ∀ z2 ∈ Metric.closedBall (c 2) R,
      DifferentiableOn ℂ (fun z1 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 1) R))
    (hd2 : ∀ z0 ∈ Metric.closedBall (c 0) R, ∀ z1 ∈ Metric.closedBall (c 1) R,
      DifferentiableOn ℂ (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.ball (c 2) R))
    (hw : ∀ j : Fin 3, ‖w j - c j‖ ≤ r) :
    ‖F w - MvPolynomial.eval (fun j => w j) (polydiscTaylorPoly F c R D)‖ ≤
      3 * M * (r / R) ^ D / (1 - r / R) ^ 3 := by
  have hw_ball : ∀ j : Fin 3, w j ∈ Metric.ball (c j) R := fun j => by
    rw [Metric.mem_ball, Complex.dist_eq]; exact (hw j).trans_lt hrR
  have hRm : 0 < R - r := sub_pos.mpr hrR
  let a : Fin 3 → ℂ → ℂ := fun j z => (z - w j)⁻¹
  let b : Fin 3 → ℂ → ℂ := fun j z => cauchyPartialKernel D (c j) z (w j)
  let rem : Fin 3 → ℂ → ℂ := fun j z => cauchyRemKernel D (c j) z (w j)
  have ha_eq : ∀ (j : Fin 3) (z : ℂ), z ∈ Metric.sphere (c j) R → a j z = b j z + rem j z := fun j z hz => by
    have hzR : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hzc : z ≠ c j := by intro h0; rw [h0, sub_self, norm_zero] at hzR; linarith
    have hzw : z ≠ w j := by intro h0; rw [h0] at hzR; linarith [hw j]
    exact inv_sub_eq_cauchyPartial_add_rem D hzc hzw
  have ha_cont : ∀ j : Fin 3, ContinuousOn (a j) (Metric.sphere (c j) R) := fun j => by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
    have hzR : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    intro h0; have hzw : z = w j := sub_eq_zero.mp h0; rw [hzw] at hzR; linarith [hw j]
  have hb_cont : ∀ j : Fin 3, ContinuousOn (b j) (Metric.sphere (c j) R) := fun j => by
    refine continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _) fun z hz => ?_
    have hzR : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hzc : z - c j ≠ 0 := by intro h0; rw [h0, norm_zero] at hzR; linarith
    exact pow_ne_zero _ hzc
  have hrem_cont : ∀ j : Fin 3, ContinuousOn (rem j) (Metric.sphere (c j) R) := fun j => by
    refine (((continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow D).div
      (continuousOn_id.sub continuousOn_const) fun z hz => ?_)
    · have hzR : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
      intro h0; dsimp only [Pi.sub_apply, id_eq] at h0; rw [h0, norm_zero] at hzR; linarith
    · have hzR : ‖z - c j‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
      intro h0; dsimp only [Pi.sub_apply, id_eq] at h0
      have hzw : z = w j := sub_eq_zero.mp h0; rw [hzw] at hzR; linarith [hw j]
  have ha_bnd : ∀ j : Fin 3, ∀ z ∈ Metric.sphere (c j) R, ‖a j z‖ ≤ (R - r)⁻¹ := fun j z hz =>
    norm_inv_sub_le_on_sphere hrR hz (hw j)
  have hb_bnd : ∀ j : Fin 3, ∀ z ∈ Metric.sphere (c j) R, ‖b j z‖ ≤ (R - r)⁻¹ := fun j z hz =>
    norm_cauchyPartialKernel_le D hR hr0 hrR hz (hw j)
  have hrem_bnd : ∀ j : Fin 3, ∀ z ∈ Metric.sphere (c j) R, ‖rem j z‖ ≤ (r / R) ^ D * (R - r)⁻¹ := fun j z hz =>
    norm_cauchyRemKernel_le D hR hr0 hrR hz (hw j)
  have hF_torus : ∀ z0 ∈ Metric.sphere (c 0) R, ∀ z1 ∈ Metric.sphere (c 1) R, ∀ z2 ∈ Metric.sphere (c 2) R,
      ‖F (mkVec3C z0 z1 z2)‖ ≤ M := fun z0 hz0 z1 hz1 z2 hz2 =>
    hFM _ fun j => by
      fin_cases j
      · exact Metric.sphere_subset_closedBall hz0
      · exact Metric.sphere_subset_closedBall hz1
      · exact Metric.sphere_subset_closedBall hz2
  -- Rewrite `cauchy3Fold F c R (a 0) (a 1) (a 2)` by telescoping `a_j = b_j + rem_j` on each sphere
  have hcongr0 : cauchy3Fold F c R (a 0) (a 1) (a 2) =
      cauchy3Fold F c R (fun z => b 0 z + rem 0 z) (a 1) (a 2) := by
    unfold cauchy3Fold; congr 1
    exact circleIntegral.integral_congr hR.le fun z0 hz0 => by rw [ha_eq 0 z0 hz0]
  have hcongr1 : cauchy3Fold F c R (b 0) (a 1) (a 2) =
      cauchy3Fold F c R (b 0) (fun z => b 1 z + rem 1 z) (a 2) := by
    unfold cauchy3Fold; congr 1
    refine circleIntegral.integral_congr hR.le fun z0 _ => ?_
    congr 2
    exact circleIntegral.integral_congr hR.le fun z1 hz1 => by rw [ha_eq 1 z1 hz1]
  have hcongr2 : cauchy3Fold F c R (b 0) (b 1) (a 2) =
      cauchy3Fold F c R (b 0) (b 1) (fun z => b 2 z + rem 2 z) := by
    unfold cauchy3Fold; congr 1
    refine circleIntegral.integral_congr hR.le fun z0 _ => ?_
    congr 2
    refine circleIntegral.integral_congr hR.le fun z1 _ => ?_
    congr 2
    exact circleIntegral.integral_congr hR.le fun z2 hz2 => by rw [ha_eq 2 z2 hz2]
  have htele : cauchy3Fold F c R (a 0) (a 1) (a 2) - cauchy3Fold F c R (b 0) (b 1) (b 2) =
      cauchy3Fold F c R (rem 0) (a 1) (a 2) +
      cauchy3Fold F c R (b 0) (rem 1) (a 2) +
      cauchy3Fold F c R (b 0) (b 1) (rem 2) := by
    have h0 := cauchy3Fold_add_left hR.le (inv_nonneg.mpr hRm.le) (inv_nonneg.mpr hRm.le)
      hFc hFM (hb_cont 0) (hrem_cont 0) (ha_cont 1) (ha_bnd 1) (ha_cont 2) (ha_bnd 2)
    have h1 := cauchy3Fold_add_mid hR.le (inv_nonneg.mpr hRm.le) (by positivity) (inv_nonneg.mpr hRm.le)
      hFc hFM (hb_cont 0) (hb_cont 1) (hb_bnd 1) (hrem_cont 1) (hrem_bnd 1) (ha_cont 2) (ha_bnd 2)
    have h2 := cauchy3Fold_add_right hR.le (inv_nonneg.mpr hRm.le) (inv_nonneg.mpr hRm.le) (by positivity)
      hFc hFM (hb_cont 0) (hb_cont 1) (hb_bnd 1) (hb_cont 2) (hb_bnd 2) (hrem_cont 2) (hrem_bnd 2)
    rw [hcongr0, h0, hcongr1, h1, hcongr2, h2]
    ring
  rw [polydisc_cauchy_integral_eq hR hFc hd0 hd1 hd2 hw_ball,
    ← cauchy3Fold_partial_eq_eval D hR hFc hFM]
  change ‖cauchy3Fold F c R (a 0) (a 1) (a 2) - cauchy3Fold F c R (b 0) (b 1) (b 2)‖ ≤ _
  rw [htele]
  have hterm0 : ‖cauchy3Fold F c R (rem 0) (a 1) (a 2)‖ ≤
      R ^ 3 * ((r / R) ^ D * (R - r)⁻¹) * (R - r)⁻¹ * (R - r)⁻¹ * M :=
    cauchy3Fold_norm_le hR.le (by positivity) (inv_nonneg.mpr hRm.le) (inv_nonneg.mpr hRm.le) hM0
      (hrem_bnd 0) (ha_bnd 1) (ha_bnd 2) hF_torus
  have hterm1 : ‖cauchy3Fold F c R (b 0) (rem 1) (a 2)‖ ≤
      R ^ 3 * (R - r)⁻¹ * ((r / R) ^ D * (R - r)⁻¹) * (R - r)⁻¹ * M :=
    cauchy3Fold_norm_le hR.le (inv_nonneg.mpr hRm.le) (by positivity) (inv_nonneg.mpr hRm.le) hM0
      (hb_bnd 0) (hrem_bnd 1) (ha_bnd 2) hF_torus
  have hterm2 : ‖cauchy3Fold F c R (b 0) (b 1) (rem 2)‖ ≤
      R ^ 3 * (R - r)⁻¹ * (R - r)⁻¹ * ((r / R) ^ D * (R - r)⁻¹) * M :=
    cauchy3Fold_norm_le hR.le (inv_nonneg.mpr hRm.le) (inv_nonneg.mpr hRm.le) (by positivity) hM0
      (hb_bnd 0) (hb_bnd 1) (hrem_bnd 2) hF_torus
  have hsum_le : ‖cauchy3Fold F c R (rem 0) (a 1) (a 2) +
      cauchy3Fold F c R (b 0) (rem 1) (a 2) +
      cauchy3Fold F c R (b 0) (b 1) (rem 2)‖ ≤
      3 * (R ^ 3 * (r / R) ^ D * (R - r)⁻¹ ^ 3 * M) := by
    calc ‖cauchy3Fold F c R (rem 0) (a 1) (a 2) +
            cauchy3Fold F c R (b 0) (rem 1) (a 2) +
            cauchy3Fold F c R (b 0) (b 1) (rem 2)‖
        ≤ ‖cauchy3Fold F c R (rem 0) (a 1) (a 2) + cauchy3Fold F c R (b 0) (rem 1) (a 2)‖ +
            ‖cauchy3Fold F c R (b 0) (b 1) (rem 2)‖ := norm_add_le _ _
      _ ≤ (‖cauchy3Fold F c R (rem 0) (a 1) (a 2)‖ + ‖cauchy3Fold F c R (b 0) (rem 1) (a 2)‖) +
            ‖cauchy3Fold F c R (b 0) (b 1) (rem 2)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith [hterm0, hterm1, hterm2]
  exact hsum_le.trans_eq (by field_simp [hR.ne', hRm.ne'])

/-- **Cube Specialization (`R = s`, `r = s / 2`) of 3D Polydisc Cauchy Approximation**:
for `F : Vec3C → ℂ` holomorphic on `closedPolydisc3 (vecToComplex 3 c) s` with `‖F‖ ≤ M`,
the explicit degree-`< D` polynomial `P = polydiscTaylorPoly F (vecToComplex 3 c) s D` satisfies
`‖F (vecToComplex 3 x) - eval x P‖ ≤ 24 * (2 ^ D)⁻¹ * M ≤ 6 * (D + 2)² * (2 ^ D)⁻¹ * M`
for every `x ∈ openCube c s`. -/
theorem polydisc_taylor_approx_openCube {F : Vec3C → ℂ} {c : Vec3} {s M : ℝ} (D : ℕ)
    (hs : 0 < s) (hM0 : 0 ≤ M)
    (hFc : ContinuousOn F (closedPolydisc3 (vecToComplex 3 c) s))
    (hFM : ∀ z ∈ closedPolydisc3 (vecToComplex 3 c) s, ‖F z‖ ≤ M)
    (hd0 : ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z0 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 0 : ℂ)) s))
    (hd1 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z1 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 1 : ℂ)) s))
    (hd2 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s,
      DifferentiableOn ℂ (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 2 : ℂ)) s))
    {x : Vec3} (hx : x ∈ openCube c s) :
    ‖F (vecToComplex 3 x) -
        MvPolynomial.eval (fun j => (x j : ℂ))
          (polydiscTaylorPoly F (vecToComplex 3 c) s D)‖ ≤
      24 * ((2 : ℝ) ^ D)⁻¹ * M := by
  have hwx : ∀ j : Fin 3, ‖vecToComplex 3 x j - vecToComplex 3 c j‖ ≤ s / 2 := fun j => by
    rw [vecToComplex_apply, vecToComplex_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    have hj := hx j
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have h := polydisc_taylor_approx (r := s / 2) D hs (by positivity) (by linarith) hM0
    hFc hFM hd0 hd1 hd2 hwx
  refine h.trans_eq ?_
  have hhalf : (s / 2) / s = (2 : ℝ)⁻¹ := by field_simp [hs.ne']
  rw [hhalf, inv_pow]
  ring

/-- Real-valued cube specialization with `P_re = mvPolyRe (polydiscTaylorPoly ...) : MvPolynomial (Fin 3) ℝ`
and the Paper I `6 * (D + 2)² * 2^{-D}` bound. -/
theorem polydisc_taylor_approx_openCube_re {F : Vec3C → ℂ} {c : Vec3} {s M : ℝ} (D : ℕ)
    (hs : 0 < s) (hM0 : 0 ≤ M)
    (hFc : ContinuousOn F (closedPolydisc3 (vecToComplex 3 c) s))
    (hFM : ∀ z ∈ closedPolydisc3 (vecToComplex 3 c) s, ‖F z‖ ≤ M)
    (hd0 : ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z0 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 0 : ℂ)) s))
    (hd1 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z1 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 1 : ℂ)) s))
    (hd2 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s,
      DifferentiableOn ℂ (fun z2 => F (mkVec3C z0 z1 z2)) (Metric.ball ((c 2 : ℂ)) s))
    {x : Vec3} (hx : x ∈ openCube c s) :
    |(F (vecToComplex 3 x)).re -
        MvPolynomial.eval (fun j => x j)
          (mvPolyRe (polydiscTaylorPoly F (vecToComplex 3 c) s D))| ≤
      6 * ((D : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ D)⁻¹ * M := by
  have h1 := abs_re_sub_mvPolyRe_eval_le (F (vecToComplex 3 x))
    (polydiscTaylorPoly F (vecToComplex 3 c) s D) (fun j => x j)
  have h2 := polydisc_taylor_approx_openCube D hs hM0 hFc hFM hd0 hd1 hd2 hx
  have h24 : (24 : ℝ) ≤ 6 * ((D : ℝ) + 2) ^ 2 := by
    have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith
  exact h1.trans (h2.trans (by
    have hpow : (0 : ℝ) ≤ ((2 : ℝ) ^ D)⁻¹ * M := by positivity
    nlinarith))

/-! ### Section 4: Paley–Wiener Entire Extension of Band-Limited Functions -/

/-- Imaginary part of a complex vector `w : Vec3C` as a real vector in `Vec3`. -/
noncomputable def imVec3 (w : Vec3C) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => (w j).im)

@[simp] lemma imVec3_apply (w : Vec3C) (j : Fin 3) : imVec3 w j = (w j).im := rfl

lemma norm_imVec3_le (w : Vec3C) : ‖imVec3 w‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec, norm_sq_vecC]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [imVec3_apply]
  have h := Complex.abs_im_le_norm (w j)
  nlinarith [sq_abs (w j).im, abs_nonneg (w j).im, norm_nonneg (w j)]

/-- Complex-analytic extension of a band-limited inverse Fourier integral with frequency
support in `Metric.ball (0 : Vec3) R`:
`bandLimitedExt R fhat w = (2π)⁻³ ∫_{B(0, R)} fhat(k) exp(i ∑_j k_j w_j) dk`. -/
noncomputable def bandLimitedExt (R : ℝ) (fhat : Vec3 → ℂ) (w : Vec3C) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) R,
      fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)

/-- On real vectors `vecToComplex 3 x`, `bandLimitedExt` coincides with the real band-limited
inverse Fourier integral. -/
theorem bandLimitedExt_real (R : ℝ) (fhat : Vec3 → ℂ) (x : Vec3) :
    bandLimitedExt R fhat (vecToComplex 3 x) =
      ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) R,
          fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  unfold bandLimitedExt
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
  congr 3
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, vecToComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma norm_cexp_I_sum_eq (k : Vec3) (w : Vec3C) :
    ‖Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)‖ =
      Real.exp (-⟪k, imVec3 w⟫_ℝ) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.im_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, imVec3_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma norm_cexp_I_sum_le_exp {R : ℝ} {k : Vec3} (hk : k ∈ Metric.ball (0 : Vec3) R)
    (w : Vec3C) :
    ‖Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)‖ ≤
      Real.exp (R * ‖imVec3 w‖) := by
  rw [norm_cexp_I_sum_eq]
  refine Real.exp_le_exp.mpr ?_
  have hcs : -⟪k, imVec3 w⟫_ℝ ≤ ‖k‖ * ‖imVec3 w‖ := by
    have h := abs_real_inner_le_norm k (imVec3 w)
    linarith [neg_abs_le ⟪k, imVec3 w⟫_ℝ]
  have hkR : ‖k‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < R).le
  exact hcs.trans (mul_le_mul_of_nonneg_right hkR (norm_nonneg _))

/-- **Paley–Wiener Exponential-Type Growth Bound**:
for `fhat ∈ L²(B(0, R))` (`R > 0`) and any `w : Vec3C`,
`‖bandLimitedExt R fhat w‖ ≤ √((4/3) π R³ / (2π)³) * √((2π)⁻³ ∫_{B(0, R)} ‖fhat‖²) * exp(R ‖Im w‖)`. -/
theorem bandLimitedExt_norm_le {R : ℝ} (hR : 0 < R) {fhat : Vec3 → ℂ}
    (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R))) (w : Vec3C) :
    ‖bandLimitedExt R fhat w‖ ≤
      Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
        Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) *
        Real.exp (R * ‖imVec3 w‖) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IntegrableOn (fun k : Vec3 => ‖fhat k‖) (Metric.ball (0 : Vec3) R) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)).norm
  have h2 : IntegrableOn (fun k : Vec3 => ‖fhat k‖ ^ 2) (Metric.ball (0 : Vec3) R) volume :=
    hf.norm.integrable_sq
  have hcs : (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖) ^ 2 ≤
      volume.real (Metric.ball (0 : Vec3) R) * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2 := by
    let V := volume.real (Metric.ball (0 : Vec3) R)
    let I1 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖
    let I2 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2
    have hVpos : 0 < V := by dsimp only [V]; rw [volume_real_ball_vec3 hR]; positivity
    have hq : 0 ≤ ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 = V ^ 2 * I2 - V * I1 ^ 2 := by
      have heq : (fun k : Vec3 => (V * ‖fhat k‖ - I1) ^ 2) =
          fun k => (V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖) + I1 ^ 2 := by
        ext k; ring
      have hsub_int : IntegrableOn (fun k : Vec3 => V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖)
          (Metric.ball (0 : Vec3) R) volume :=
        (h2.const_mul (V ^ 2)).sub (h1.const_mul (2 * V * I1))
      rw [heq, integral_add hsub_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
        integral_sub (h2.const_mul (V ^ 2)) (h1.const_mul (2 * V * I1)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      dsimp only [V, I1, I2]; ring
    rw [hexpand] at hq
    nlinarith
  have hnorm_le : ‖∫ k in Metric.ball (0 : Vec3) R,
        fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)‖ ≤
      Real.exp (R * ‖imVec3 w‖) * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hm_exp : Continuous (fun k : Vec3 => Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)) :=
      Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul continuous_const))
    have hint_lhs : IntegrableOn (fun k : Vec3 =>
        ‖fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)‖)
        (Metric.ball (0 : Vec3) R) volume := by
      refine (h1.const_mul (Real.exp (R * ‖imVec3 w‖))).mono'
        ((hf.aestronglyMeasurable.mul hm_exp.aestronglyMeasurable).norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_cexp_I_sum_le_exp hk w) (norm_nonneg _)
    refine setIntegral_mono_on hint_lhs (h1.const_mul _) measurableSet_ball fun k hk => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_cexp_I_sum_le_exp hk w) (norm_nonneg _)
  have hfac_norm : ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹‖ = ((2 * Real.pi) ^ 3)⁻¹ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold bandLimitedExt
  rw [norm_mul, hfac_norm]
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ => norm_nonneg _),
    Real.sqrt_mul (by rw [volume_real_ball_vec3 hR]; positivity), volume_real_ball_vec3 hR] at hrt
  calc ((2 * Real.pi) ^ 3)⁻¹ *
        ‖∫ k in Metric.ball (0 : Vec3) R,
          fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)‖
      ≤ ((2 * Real.pi) ^ 3)⁻¹ *
          (Real.exp (R * ‖imVec3 w‖) *
            (Real.sqrt ((4 / 3 : ℝ) * Real.pi * R ^ 3) *
              Real.sqrt (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hnorm_le.trans (mul_le_mul_of_nonneg_left hrt (Real.exp_pos _).le)
    _ = Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
          Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) *
          Real.exp (R * ‖imVec3 w‖) := by
        rw [Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ 3)⁻¹), Real.sqrt_inv]
        have hpos : 0 < Real.sqrt ((2 * Real.pi) ^ 3) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne', (show (2 * Real.pi) ^ 3 ≠ 0 by positivity)]
        rw [Real.sq_sqrt (by positivity)]; ring

/-- Joint continuity of `bandLimitedExt R fhat` on `Vec3C`. -/
theorem bandLimitedExt_continuous {R : ℝ} (hR : 0 < R) {fhat : Vec3 → ℂ}
    (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    Continuous (bandLimitedExt R fhat) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IntegrableOn (fun k : Vec3 => ‖fhat k‖) (Metric.ball (0 : Vec3) R) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)).norm
  rw [continuous_iff_continuousAt]
  intro w₀
  unfold bandLimitedExt
  refine continuousAt_const.mul ?_
  change Tendsto (fun w : Vec3C => ∫ k in Metric.ball (0 : Vec3) R,
      fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j))
    (𝓝 w₀) (𝓝 (∫ k in Metric.ball (0 : Vec3) R,
      fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w₀ j)))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => Real.exp (R * (‖w₀‖ + 1)) * ‖fhat k‖) ?_ ?_ (h1.const_mul _) ?_
  · refine Eventually.of_forall fun w => ?_
    have hm_exp : Continuous (fun k : Vec3 => Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)) :=
      Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul continuous_const))
    exact hf.aestronglyMeasurable.mul hm_exp.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    have hw_norm : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have hdist : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      linarith
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (norm_cexp_I_sum_le_exp hk w).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((norm_imVec3_le w).trans hw_norm) hR.le))
  · refine Eventually.of_forall fun k => ?_
    have hc : Continuous (fun w : Vec3C =>
        fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j)) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) j).continuous)))
    exact hc.continuousAt

/-- Separate complex-analyticity (entireness) of `bandLimitedExt R fhat` along every complex line
`z ↦ w + z • stdBasisC j`. -/
theorem bandLimitedExt_differentiable_line {R : ℝ} (hR : 0 < R) {fhat : Vec3 → ℂ}
    (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (w : Vec3C) (i : Fin 3) :
    Differentiable ℂ (fun z : ℂ => bandLimitedExt R fhat (w + z • stdBasisC i)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IntegrableOn (fun k : Vec3 => ‖fhat k‖) (Metric.ball (0 : Vec3) R) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)).norm
  intro z₀
  unfold bandLimitedExt
  refine (DifferentiableAt.const_mul ?_ _)
  let F : ℂ → Vec3 → ℂ := fun z k =>
    fhat k * Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j)
  let F' : ℂ → Vec3 → ℂ := fun z k =>
    fhat k * (Complex.I * (k i : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j))
  have hm_exp : ∀ z : ℂ, Continuous (fun k : Vec3 =>
      Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j)) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul continuous_const))
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Metric.ball (0 : Vec3) R)) := fun z =>
    hf.aestronglyMeasurable.mul (hm_exp z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    hf.aestronglyMeasurable.mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).mul (hm_exp z₀)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Metric.ball (0 : Vec3) R)) := by
    refine (h1.const_mul (Real.exp (R * ‖imVec3 (w + z₀ • stdBasisC i)‖))).mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    dsimp only [F]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_cexp_I_sum_le_exp hk _) (norm_nonneg _)
  let B : ℝ := R * Real.exp (R * (‖w‖ + ‖z₀‖ + 1))
  have h_bound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) R)),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z k‖ ≤ B * ‖fhat k‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk z hz
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hki : |k i| ≤ R := by
      have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      have h2 : ‖k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hk
      exact h1.trans h2.le
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      linarith
    have hwz : ‖imVec3 (w + z • stdBasisC i)‖ ≤ ‖w‖ + ‖z₀‖ + 1 := by
      calc ‖imVec3 (w + z • stdBasisC i)‖
          ≤ ‖w + z • stdBasisC i‖ := norm_imVec3_le _
        _ ≤ ‖w‖ + ‖z • stdBasisC i‖ := norm_add_le _ _
        _ = ‖w‖ + ‖z‖ := by rw [norm_smul, show ‖stdBasisC i‖ = 1 by simp [stdBasisC], mul_one]
        _ ≤ ‖w‖ + ‖z₀‖ + 1 := by linarith
    have hexp : ‖Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j)‖ ≤
        Real.exp (R * (‖w‖ + ‖z₀‖ + 1)) :=
      (norm_cexp_I_sum_le_exp hk _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwz hR.le))
    have hprod : |k i| * ‖Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j)‖ ≤
        R * Real.exp (R * (‖w‖ + ‖z₀‖ + 1)) :=
      mul_le_mul hki hexp (norm_nonneg _) hR.le
    calc ‖fhat k‖ * (|k i| * ‖Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + z • stdBasisC i) j)‖)
        ≤ ‖fhat k‖ * (R * Real.exp (R * (‖w‖ + ‖z₀‖ + 1))) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = R * Real.exp (R * (‖w‖ + ‖z₀‖ + 1)) * ‖fhat k‖ := by ring
  have h_diff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) R)),
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · k) (F' z k) z :=
    Eventually.of_forall fun k z _ => by
      have harg : (fun s : ℂ => Complex.I * ∑ j : Fin 3, (k j : ℂ) * (w + s • stdBasisC i) j) =
          fun s : ℂ => (Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j) + (Complex.I * (k i : ℂ)) * s := by
        ext s
        have hsum : ∑ j : Fin 3, (k j : ℂ) * (w + s • stdBasisC i) j =
            (∑ j : Fin 3, (k j : ℂ) * w j) + (k i : ℂ) * s := by
          have h1 : ∀ j : Fin 3, (k j : ℂ) * (w + s • stdBasisC i) j =
              (k j : ℂ) * w j + if j = i then (k i : ℂ) * s else 0 := fun j => by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasisC_apply]
            split_ifs with hji
            · subst hji; ring
            · ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum]; ring
      have hF_eq : (fun s : ℂ => F s k) = fun s =>
          fhat k * Complex.exp ((Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j) + (Complex.I * (k i : ℂ)) * s) := by
        ext s; dsimp only [F]; rw [congrFun harg s]
      rw [hF_eq]
      have hderiv_eq : F' z k = fhat k *
          (Complex.exp ((Complex.I * ∑ j : Fin 3, (k j : ℂ) * w j) + (Complex.I * (k i : ℂ)) * z) *
            (Complex.I * (k i : ℂ))) := by
        dsimp only [F']; rw [congrFun harg z]; ring
      rw [hderiv_eq]
      refine HasDerivAt.const_mul (fhat k) (HasDerivAt.cexp ?_)
      have hmul : HasDerivAt (fun s : ℂ => (Complex.I * (k i : ℂ)) * s) (Complex.I * (k i : ℂ)) z := by
        simpa only [mul_one] using HasDerivAt.const_mul (Complex.I * (k i : ℂ)) (hasDerivAt_id' z)
      exact hmul.const_add _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (h1.const_mul B) h_diff).2.differentiableAt

/-- **Band-Limited Polydisc Polynomial Approximation on Cubes** (geometric `24 · 2^{-D}` decay):
for any `fhat ∈ L²(B(0, R))` (`R > 0`), any cube `openCube c s` (`s > 0`), and any `D : ℕ`,
the explicit degree-`< D` polynomial `P := polydiscTaylorPoly (bandLimitedExt R fhat) (vecToComplex 3 c) s D`
satisfies `∀ j, P.degreeOf j ≤ D - 1` and for every `x ∈ openCube c s`:
`‖u(x) - eval x P‖ ≤ 24 * (2 ^ D)⁻¹ * C_R(fhat) * exp(R √3 s)`. -/
theorem bandLimited_polydisc_poly_approx {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {fhat : Vec3 → ℂ} (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (c : Vec3) (D : ℕ) {x : Vec3} (hx : x ∈ openCube c s) :
    ‖bandLimitedExt R fhat (vecToComplex 3 x) -
        MvPolynomial.eval (fun j => (x j : ℂ))
          (polydiscTaylorPoly (bandLimitedExt R fhat) (vecToComplex 3 c) s D)‖ ≤
      24 * ((2 : ℝ) ^ D)⁻¹ *
        (Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
          Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) *
          Real.exp (R * Real.sqrt 3 * s)) := by
  let M : ℝ := Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
    Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) *
    Real.exp (R * Real.sqrt 3 * s)
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hFM : ∀ w ∈ closedPolydisc3 (vecToComplex 3 c) s, ‖bandLimitedExt R fhat w‖ ≤ M := fun w hw => by
    have him : ‖imVec3 w‖ ≤ Real.sqrt 3 * s := by
      have hsq : ‖imVec3 w‖ ^ 2 ≤ 3 * s ^ 2 := by
        rw [norm_sq_vec]
        have hcoord : ∀ j : Fin 3, (imVec3 w j) ^ 2 ≤ s ^ 2 := fun j => by
          rw [imVec3_apply]
          have hj : ‖w j - (c j : ℂ)‖ ≤ s := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hw j
          have him_eq : (w j).im = (w j - (c j : ℂ)).im := by simp
          rw [him_eq]
          have habs : |(w j - (c j : ℂ)).im| ≤ s := (Complex.abs_im_le_norm _).trans hj
          nlinarith [sq_abs (w j - (c j : ℂ)).im, abs_nonneg (w j - (c j : ℂ)).im]
        calc ∑ j : Fin 3, (imVec3 w j) ^ 2 ≤ ∑ _j : Fin 3, s ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
          _ = 3 * s ^ 2 := by simp
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le] at hrt
      exact hrt
    refine (bandLimitedExt_norm_le hR hf w).trans ?_
    dsimp only [M]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    calc R * ‖imVec3 w‖ ≤ R * (Real.sqrt 3 * s) := mul_le_mul_of_nonneg_left him hR.le
      _ = R * Real.sqrt 3 * s := by ring
  have hd0 : ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z0 => bandLimitedExt R fhat (mkVec3C z0 z1 z2))
        (Metric.ball ((c 0 : ℂ)) s) := fun z1 _ z2 _ => by
    have heq : (fun z0 : ℂ => bandLimitedExt R fhat (mkVec3C z0 z1 z2)) =
        fun z0 => bandLimitedExt R fhat (mkVec3C 0 z1 z2 + z0 • stdBasisC 0) := by
      ext z0; congr 1; ext j; fin_cases j <;> simp [mkVec3C, stdBasisC]
    rw [heq]
    exact (bandLimitedExt_differentiable_line hR hf (mkVec3C 0 z1 z2) 0).differentiableOn
  have hd1 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z2 ∈ Metric.closedBall ((c 2 : ℂ)) s,
      DifferentiableOn ℂ (fun z1 => bandLimitedExt R fhat (mkVec3C z0 z1 z2))
        (Metric.ball ((c 1 : ℂ)) s) := fun z0 _ z2 _ => by
    have heq : (fun z1 : ℂ => bandLimitedExt R fhat (mkVec3C z0 z1 z2)) =
        fun z1 => bandLimitedExt R fhat (mkVec3C z0 0 z2 + z1 • stdBasisC 1) := by
      ext z1; congr 1; ext j; fin_cases j <;> simp [mkVec3C, stdBasisC]
    rw [heq]
    exact (bandLimitedExt_differentiable_line hR hf (mkVec3C z0 0 z2) 1).differentiableOn
  have hd2 : ∀ z0 ∈ Metric.closedBall ((c 0 : ℂ)) s, ∀ z1 ∈ Metric.closedBall ((c 1 : ℂ)) s,
      DifferentiableOn ℂ (fun z2 => bandLimitedExt R fhat (mkVec3C z0 z1 z2))
        (Metric.ball ((c 2 : ℂ)) s) := fun z0 _ z1 _ => by
    have heq : (fun z2 : ℂ => bandLimitedExt R fhat (mkVec3C z0 z1 z2)) =
        fun z2 => bandLimitedExt R fhat (mkVec3C z0 z1 0 + z2 • stdBasisC 2) := by
      ext z2; congr 1; ext j; fin_cases j <;> simp [mkVec3C, stdBasisC]
    rw [heq]
    exact (bandLimitedExt_differentiable_line hR hf (mkVec3C z0 z1 0) 2).differentiableOn
  exact polydisc_taylor_approx_openCube D hs hM0
    (bandLimitedExt_continuous hR hf).continuousOn hFM hd0 hd1 hd2 hx

/-- **Band-Limited Factorial-Decay Exponential Taylor Approximation on Cubes**:
for any `fhat ∈ L²(B(0, R))` (`R > 0`), any cube `openCube c s` (`s > 0`), and any `D : ℕ`,
there exists a complex multivariate polynomial `P : MvPolynomial (Fin 3) ℂ` of total degree `< D`
(hence `∀ j, P.degreeOf j ≤ D - 1`) such that for every `x ∈ openCube c s`:
`‖bandLimitedExt R fhat (vecToComplex 3 x) - eval x P‖ ≤ ((R √3 s / 2)^D / D!) * C_R(fhat)`. -/
theorem exists_bandLimited_factorial_poly_approx {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {fhat : Vec3 → ℂ} (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (c : Vec3) (D : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℂ,
      (∀ i : Fin 3, P.degreeOf i ≤ D - 1) ∧
      ∀ x ∈ openCube c s,
        ‖bandLimitedExt R fhat (vecToComplex 3 x) -
            MvPolynomial.eval (fun j => (x j : ℂ)) P‖ ≤
          ((R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ)) *
            (Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
              Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IntegrableOn (fun k : Vec3 => ‖fhat k‖) (Metric.ball (0 : Vec3) R) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)).norm
  have h2 : IntegrableOn (fun k : Vec3 => ‖fhat k‖ ^ 2) (Metric.ball (0 : Vec3) R) volume :=
    hf.norm.integrable_sq
  -- Construct `P` by integrating `(i (k · (X - c)))^m / m!` term-by-term over `B(0, R)`
  -- using the multinomial expansion `(k_0 Y_0 + k_1 Y_1 + k_2 Y_2)^m`.
  let Y : Fin 3 → MvPolynomial (Fin 3) ℂ := fun j => MvPolynomial.X j - MvPolynomial.C (c j : ℂ)
  let coeff : ℕ → ℕ → ℕ → ℂ := fun a0 a1 a2 =>
    ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) R,
        fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
          ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
          ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
          ((Complex.I * (k 2 : ℂ)) ^ a2 / (a2.factorial : ℂ))
  let P : MvPolynomial (Fin 3) ℂ :=
    ∑ m ∈ Finset.range D, ∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1 - a0),
      MvPolynomial.C (coeff a0 a1 (m - a0 - a1)) *
        Y 0 ^ a0 * Y 1 ^ a1 * Y 2 ^ (m - a0 - a1)
  refine ⟨P, ?_, ?_⟩
  · intro i
    dsimp only [P]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
    rw [Finset.sup_le_iff]; intro m hm
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
    rw [Finset.sup_le_iff]; intro a0 ha0
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
    rw [Finset.sup_le_iff]; intro a1 ha1
    have hmD : m < D := Finset.mem_range.mp hm
    have ha0m : a0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have ha1m : a1 ≤ m - a0 := by
      have h := Finset.mem_range.mp ha1; omega
    have hm_le : (MvPolynomial.C (coeff a0 a1 (m - a0 - a1)) *
        Y 0 ^ a0 * Y 1 ^ a1 * Y 2 ^ (m - a0 - a1) : MvPolynomial (Fin 3) ℂ).degreeOf i ≤
        (Y 0 ^ a0).degreeOf i + (Y 1 ^ a1).degreeOf i + (Y 2 ^ (m - a0 - a1)).degreeOf i := by
      have hd1 := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (coeff a0 a1 (m - a0 - a1)) * Y 0 ^ a0 * Y 1 ^ a1) (Y 2 ^ (m - a0 - a1))
      have hd2 := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (coeff a0 a1 (m - a0 - a1)) * Y 0 ^ a0) (Y 1 ^ a1)
      have hd3 := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (coeff a0 a1 (m - a0 - a1)) : MvPolynomial (Fin 3) ℂ) (Y 0 ^ a0)
      rw [MvPolynomial.degreeOf_C, zero_add] at hd3
      omega
    have h0 := degreeOf_X_sub_C_pow (i := i) (j := 0) (c 0 : ℂ) a0
    have h1' := degreeOf_X_sub_C_pow (i := i) (j := 1) (c 1 : ℂ) a1
    have h2' := degreeOf_X_sub_C_pow (i := i) (j := 2) (c 2 : ℂ) (m - a0 - a1)
    have hsum : (if i = 0 then a0 else 0) + (if i = 1 then a1 else 0) +
        (if i = 2 then m - a0 - a1 else 0) ≤ D - 1 := by
      fin_cases i <;> simp <;> omega
    dsimp only [Y] at hm_le
    exact hm_le.trans (by omega)
  · intro x hx
    -- Show `eval x P = (2π)⁻³ ∫_{B(0, R)} fhat(k) e^{i ⟪k, c⟫} expImagTaylor D ⟪k, x - c⟫ dk`
    have hmultinom : ∀ (m : ℕ) (z0 z1 z2 : ℂ),
        (z0 + z1 + z2) ^ m / (m.factorial : ℂ) =
          ∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1 - a0),
            (z0 ^ a0 / (a0.factorial : ℂ)) * (z1 ^ a1 / (a1.factorial : ℂ)) *
              (z2 ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ)) := by
      intro m z0 z1 z2
      have hbin1 : (z0 + (z1 + z2)) ^ m / (m.factorial : ℂ) =
          ∑ a0 ∈ Finset.range (m + 1),
            (z0 ^ a0 / (a0.factorial : ℂ)) * ((z1 + z2) ^ (m - a0) / ((m - a0).factorial : ℂ)) := by
        rw [add_pow, Finset.sum_div]
        refine Finset.sum_congr rfl fun a0 ha0 => ?_
        have ha0m : a0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have hch : (m.choose a0 : ℂ) * (a0.factorial : ℂ) * ((m - a0).factorial : ℂ) = (m.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha0m
        have hf1 : (a0.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((m - a0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : (m.choose a0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ha0m).ne'
        rw [← hch]
        field_simp [hf1, hf2, hch_ne]
      rw [add_assoc, hbin1]
      refine Finset.sum_congr rfl fun a0 ha0 => ?_
      have hbin2 : (z1 + z2) ^ (m - a0) / ((m - a0).factorial : ℂ) =
          ∑ a1 ∈ Finset.range (m - a0 + 1),
            (z1 ^ a1 / (a1.factorial : ℂ)) * (z2 ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ)) := by
        rw [add_pow, Finset.sum_div]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1m : a1 ≤ m - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have hch : ((m - a0).choose a1 : ℂ) * (a1.factorial : ℂ) * ((m - a0 - a1).factorial : ℂ) =
            ((m - a0).factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha1m
        have hf1 : (a1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((m - a0 - a1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : ((m - a0).choose a1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ha1m).ne'
        rw [← hch]
        field_simp [hf1, hf2, hch_ne]
      have ha0m : a0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      have hidx : m + 1 - a0 = m - a0 + 1 := by omega
      rw [hidx, hbin2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => by ring
    have hint_term : ∀ (a0 a1 a2 : ℕ),
        IntegrableOn (fun k : Vec3 =>
          fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
            ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
            ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
            ((Complex.I * (k 2 : ℂ)) ^ a2 / (a2.factorial : ℂ)) *
            ((x 0 - c 0 : ℂ) ^ a0 * (x 1 - c 1 : ℂ) ^ a1 * (x 2 - c 2 : ℂ) ^ a2))
          (Metric.ball (0 : Vec3) R) volume := fun a0 a1 a2 => by
      let C : ℝ := (R ^ a0 / (a0.factorial : ℝ)) * (R ^ a1 / (a1.factorial : ℝ)) *
        (R ^ a2 / (a2.factorial : ℝ)) *
        (‖(x 0 - c 0 : ℂ)‖ ^ a0 * ‖(x 1 - c 1 : ℂ)‖ ^ a1 * ‖(x 2 - c 2 : ℂ)‖ ^ a2)
      have hcont : Continuous (fun k : Vec3 =>
          Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
            ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
            ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
            ((Complex.I * (k 2 : ℂ)) ^ a2 / (a2.factorial : ℂ)) *
            ((x 0 - c 0 : ℂ) ^ a0 * (x 1 - c 1 : ℂ) ^ a1 * (x 2 - c 2 : ℂ) ^ a2)) :=
        (((((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).pow a0).div_const _)).mul
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).pow a1).div_const _)).mul
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)).pow a2).div_const _)).mul
          continuous_const)
      refine (h1.const_mul C).mono' (by
        have hrew : (fun k : Vec3 =>
            fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
              ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
              ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
              ((Complex.I * (k 2 : ℂ)) ^ a2 / (a2.factorial : ℂ)) *
              ((x 0 - c 0 : ℂ) ^ a0 * (x 1 - c 1 : ℂ) ^ a1 * (x 2 - c 2 : ℂ) ^ a2)) =
            fun k => fhat k * (Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
              ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
              ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
              ((Complex.I * (k 2 : ℂ)) ^ a2 / (a2.factorial : ℂ)) *
              ((x 0 - c 0 : ℂ) ^ a0 * (x 1 - c 1 : ℂ) ^ a1 * (x 2 - c 2 : ℂ) ^ a2)) := by
          ext k; ring
        rw [hrew]
        exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      have hkR : ∀ j : Fin 3, |k j| ≤ R := fun j =>
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j : |k j| ≤ ‖k‖).trans
          (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < R).le
      have hf_bnd : ∀ (j : Fin 3) (a : ℕ), ‖(Complex.I * (k j : ℂ)) ^ a / (a.factorial : ℂ)‖ ≤
          R ^ a / (a.factorial : ℝ) := fun j a => by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hkR j) a) (by positivity)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
        norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      dsimp only [C]
      have hprod := mul_le_mul (mul_le_mul (hf_bnd 0 a0) (hf_bnd 1 a1) (norm_nonneg _) (by positivity))
        (hf_bnd 2 a2) (norm_nonneg _) (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_right hprod
        (by positivity : 0 ≤ ‖(x 0 - c 0 : ℂ)‖ ^ a0 * ‖(x 1 - c 1 : ℂ)‖ ^ a1 * ‖(x 2 - c 2 : ℂ)‖ ^ a2)
      have hprod3 := mul_le_mul_of_nonneg_left hprod2 (norm_nonneg (fhat k))
      linarith
    have hevalP : MvPolynomial.eval (fun j => (x j : ℂ)) P =
        ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
          ∫ k in Metric.ball (0 : Vec3) R,
            fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ := by
      dsimp only [P]
      simp only [map_sum, map_mul, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Y, coeff]
      simp_rw [mul_assoc, ← integral_mul_const, ← Finset.mul_sum]
      congr 1
      have hterm_eq : ∀ (m a0 a1 : ℕ),
          IntegrableOn (fun a : Vec3 =>
            fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
              ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                  ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
              (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1))))
            (Metric.ball (0 : Vec3) R) volume := fun m a0 a1 => by
        have heq : (fun a : Vec3 =>
            fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
              ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                  ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
              (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1)))) =
            fun k => fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
              ((Complex.I * (k 0 : ℂ)) ^ a0 / (a0.factorial : ℂ)) *
              ((Complex.I * (k 1 : ℂ)) ^ a1 / (a1.factorial : ℂ)) *
              ((Complex.I * (k 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ)) *
              ((x 0 - c 0 : ℂ) ^ a0 * (x 1 - c 1 : ℂ) ^ a1 * (x 2 - c 2 : ℂ) ^ (m - a0 - a1)) := by
          ext k; ring
        rw [heq]; exact hint_term a0 a1 (m - a0 - a1)
      have hpull1 : ∀ (m a0 : ℕ),
          ∑ a1 ∈ Finset.range (m + 1 - a0),
            ∫ a in Metric.ball (0 : Vec3) R,
              fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
                ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                  ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                    ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
                (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                  (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1))) =
          ∫ a in Metric.ball (0 : Vec3) R, ∑ a1 ∈ Finset.range (m + 1 - a0),
            fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
              ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                  ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
              (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1))) := fun m a0 =>
        (integral_finsetSum _ fun a1 _ => hterm_eq m a0 a1).symm
      have hpull2 : ∀ m : ℕ,
          ∑ a0 ∈ Finset.range (m + 1),
            ∫ a in Metric.ball (0 : Vec3) R, ∑ a1 ∈ Finset.range (m + 1 - a0),
              fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
                ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                  ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                    ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
                (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                  (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1))) =
          ∫ a in Metric.ball (0 : Vec3) R, ∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1 - a0),
            fhat a * (Complex.exp (Complex.I * (⟪a, c⟫_ℝ : ℂ)) *
              ((Complex.I * (a 0 : ℂ)) ^ a0 / (a0.factorial : ℂ) *
                ((Complex.I * (a 1 : ℂ)) ^ a1 / (a1.factorial : ℂ) *
                  ((Complex.I * (a 2 : ℂ)) ^ (m - a0 - a1) / ((m - a0 - a1).factorial : ℂ))))) *
              (((x 0 : ℂ) - (c 0 : ℂ)) ^ a0 *
                (((x 1 : ℂ) - (c 1 : ℂ)) ^ a1 * ((x 2 : ℂ) - (c 2 : ℂ)) ^ (m - a0 - a1))) := fun m =>
        (integral_finsetSum _ fun a0 _ => integrable_finsetSum _ fun a1 _ => hterm_eq m a0 a1).symm
      simp_rw [hpull1, hpull2]
      rw [← integral_finsetSum _ fun m _ =>
        integrable_finsetSum _ fun a0 _ => integrable_finsetSum _ fun a1 _ => hterm_eq m a0 a1]
      refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
      unfold expImagTaylor
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hinner : Complex.I * (⟪k, x - c⟫_ℝ : ℂ) =
          Complex.I * (k 0 : ℂ) * ((x 0 : ℂ) - (c 0 : ℂ)) +
          Complex.I * (k 1 : ℂ) * ((x 1 : ℂ) - (c 1 : ℂ)) +
          Complex.I * (k 2 : ℂ) * ((x 2 : ℂ) - (c 2 : ℂ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Fin.sum_univ_three, PiLp.sub_apply]
        push_cast; ring
      rw [hinner, hmultinom m, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      simp_rw [mul_pow]; ring
    rw [bandLimitedExt_real, hevalP, ← mul_sub]
    have hxc : ‖x - c‖ ≤ Real.sqrt 3 * s / 2 := by
      have hsq : ‖x - c‖ ^ 2 ≤ 3 * (s / 2) ^ 2 := by
        rw [norm_sq_vec]
        have hcoord : ∀ j : Fin 3, ((x - c) j) ^ 2 ≤ (s / 2) ^ 2 := fun j => by
          rw [PiLp.sub_apply]
          have hj := hx j
          have habs : |x j - c j| ≤ s / 2 := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
          nlinarith [sq_abs (x j - c j), abs_nonneg (x j - c j)]
        calc ∑ j : Fin 3, ((x - c) j) ^ 2 ≤ ∑ _j : Fin 3, (s / 2) ^ 2 :=
              Finset.sum_le_sum fun j _ => hcoord j
          _ = 3 * (s / 2) ^ 2 := by simp
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)] at hrt
      linarith
    have hint1 : IntegrableOn (fun k : Vec3 => fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))
        (Metric.ball (0 : Vec3) R) volume := by
      refine h1.mono' (hf.aestronglyMeasurable.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun k => by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hint2 : IntegrableOn (fun k : Vec3 =>
          fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ)
        (Metric.ball (0 : Vec3) R) volume := by
      have hm2 : Continuous (fun k : Vec3 =>
          Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul
          ((continuous_expImagTaylor D).comp (continuous_id.inner continuous_const))
      let M_T : ℝ := 1 + (R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ)
      refine (h1.const_mul M_T).mono' (by
        have hrew : (fun k : Vec3 => fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ) =
            fun k => fhat k * (Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ) := by
          ext k; ring
        rw [hrew]; exact hf.aestronglyMeasurable.mul hm2.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      have hkR : ‖k‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < R).le
      have hth : |⟪k, x - c⟫_ℝ| ≤ R * Real.sqrt 3 * s / 2 := by
        calc |⟪k, x - c⟫_ℝ| ≤ ‖k‖ * ‖x - c‖ := abs_real_inner_le_norm _ _
          _ ≤ R * (Real.sqrt 3 * s / 2) := mul_le_mul hkR hxc (norm_nonneg _) hR.le
          _ = R * Real.sqrt 3 * s / 2 := by ring
      have hT : ‖expImagTaylor D ⟪k, x - c⟫_ℝ‖ ≤ M_T := by
        have hrem := norm_cexp_I_sub_taylor_le D ⟪k, x - c⟫_ℝ
        have htri : ‖expImagTaylor D ⟪k, x - c⟫_ℝ‖ ≤
            ‖Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ))‖ +
            ‖Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ)) - expImagTaylor D ⟪k, x - c⟫_ℝ‖ := by
          have heq : expImagTaylor D ⟪k, x - c⟫_ℝ =
              Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ)) -
                (Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ)) - expImagTaylor D ⟪k, x - c⟫_ℝ) := by ring
          conv_lhs => rw [heq]
          exact norm_sub_le _ _
        rw [Complex.norm_exp_I_mul_ofReal] at htri
        have hpow : |⟪k, x - c⟫_ℝ| ^ D / (D.factorial : ℝ) ≤ (R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hth D) (by positivity)
        dsimp only [M_T]; linarith
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    rw [← integral_sub hint1 hint2]
    have hnorm_sub : ‖∫ k in Metric.ball (0 : Vec3) R,
          (fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
            fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ)‖ ≤
        ((R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ)) *
          ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint1.sub hint2).norm (h1.const_mul _) measurableSet_ball fun k hk => ?_
      have hexp_split : Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_right, add_sub_cancel]
      have hfac : fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
          fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ =
          fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) *
            (Complex.exp (Complex.I * (⟪k, x - c⟫_ℝ : ℂ)) - expImagTaylor D ⟪k, x - c⟫_ℝ) := by
        rw [hexp_split]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hkR : ‖k‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < R).le
      have hth : |⟪k, x - c⟫_ℝ| ≤ R * Real.sqrt 3 * s / 2 := by
        calc |⟪k, x - c⟫_ℝ| ≤ ‖k‖ * ‖x - c‖ := abs_real_inner_le_norm _ _
          _ ≤ R * (Real.sqrt 3 * s / 2) := mul_le_mul hkR hxc (norm_nonneg _) hR.le
          _ = R * Real.sqrt 3 * s / 2 := by ring
      exact (norm_cexp_I_sub_taylor_le D ⟪k, x - c⟫_ℝ).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hth D) (by positivity))
    -- Finish via Cauchy–Schwarz on `∫_{B(0, R)} ‖fhat‖` (same identity as `bandLimitedExt_norm_le`)
    have hcs : ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ≤
        Real.sqrt ((4 / 3 : ℝ) * Real.pi * R ^ 3) *
          Real.sqrt (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) := by
      let V := volume.real (Metric.ball (0 : Vec3) R)
      let I1 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖
      let I2 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2
      have hVpos : 0 < V := by dsimp only [V]; rw [volume_real_ball_vec3 hR]; positivity
      have hq : 0 ≤ ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hexpand : ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 = V ^ 2 * I2 - V * I1 ^ 2 := by
        have heq : (fun k : Vec3 => (V * ‖fhat k‖ - I1) ^ 2) =
            fun k => (V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖) + I1 ^ 2 := by
          ext k; ring
        have hsub_int : IntegrableOn (fun k : Vec3 => V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖)
            (Metric.ball (0 : Vec3) R) volume :=
          (h2.const_mul (V ^ 2)).sub (h1.const_mul (2 * V * I1))
        rw [heq, integral_add hsub_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
          integral_sub (h2.const_mul (V ^ 2)) (h1.const_mul (2 * V * I1)),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
        dsimp only [V, I1, I2]; ring
      rw [hexpand] at hq
      have hsq : I1 ^ 2 ≤ V * I2 := by nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (integral_nonneg fun _ => norm_nonneg _),
        Real.sqrt_mul hVpos.le] at hrt
      simpa only [V, I1, I2, volume_real_ball_vec3 hR] using hrt
    have hfac_norm : ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹‖ = ((2 * Real.pi) ^ 3)⁻¹ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hfac_norm]
    calc ((2 * Real.pi) ^ 3)⁻¹ *
          ‖∫ k in Metric.ball (0 : Vec3) R,
            (fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
              fhat k * Complex.exp (Complex.I * (⟪k, c⟫_ℝ : ℂ)) * expImagTaylor D ⟪k, x - c⟫_ℝ)‖
        ≤ ((2 * Real.pi) ^ 3)⁻¹ *
            (((R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ)) *
              (Real.sqrt ((4 / 3 : ℝ) * Real.pi * R ^ 3) *
                Real.sqrt (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hnorm_sub.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = ((R * Real.sqrt 3 * s / 2) ^ D / (D.factorial : ℝ)) *
            (Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
              Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2)) := by
          rw [Real.sqrt_div (by positivity),
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ 3)⁻¹), Real.sqrt_inv]
          have hpos : 0 < Real.sqrt ((2 * Real.pi) ^ 3) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hpos.ne', (show (2 * Real.pi) ^ 3 ≠ 0 by positivity)]
          rw [Real.sq_sqrt (by positivity)]; ring

end PauliFierzUV.Foundations.Analysis.Fourier
