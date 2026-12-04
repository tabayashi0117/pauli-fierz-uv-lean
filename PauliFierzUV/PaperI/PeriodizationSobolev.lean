import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Fock.Weyl

/-!
# Paper I, Section 5 Helpers: 3D Periodic Sobolev Embedding and `J`-Real Hilbert Bases

Paper I is arXiv:2610.34122. This module provides the analytic infrastructure used in
Section 5 (`thm:periodization`):

1. **Centered closed cubes and smooth periodic cutoffs**:
   `closedCenteredCube n_e := {x : Vec3 | ∀ r, |x r| ≤ n_e / 2}` and the smooth product cutoff
   `cutoff3D W x := ∏ r, cutoff1D W (x r)` (`W = n_e + 2`), equal to `1` on `closedCenteredCube n_e`,
   vanishing together with all derivatives outside `(-W/2, W/2)³`, with universal derivative bounds
   independent of `W`.
2. **3D periodic Fourier analysis on `[-W/2, W/2]³`**:
   `fourier3DMode`, `fourier3DCoeff`, exact 3D Parseval identity (`hasSum_sq_fourier3DCoeff`,
   `tsum_sq_fourier3DCoeff`), 3D integration by parts for `(1 - Δ)(χ_W u)`
   (`fourier3DCoeff_oneSubLapCutoff`), and pointwise 3D Fourier inversion on `closedCenteredCube n_e`
   (`hasSum_fourier3D_cutoff_mul`).
3. **Bounded Sobolev embedding `sobolevEmbed`**:
   `sobolevEmbed n_e hn : lp (fun _ : (Fin 3 → ℤ) × Fin 3 => ℂ) 2 →L[ℂ] C(closedCenteredCube n_e, Vec3C)`
   mapping weighted Fourier modes into continuous vector fields on the closed cube with explicit
   operator norm bound `‖sobolevEmbed n_e hn‖² ≤ sobolevWeightSum (n_e + 2)`.
4. **Existence of a `J`-real Hilbert basis**:
   `exists_real_hilbertBasis J` constructs a Hilbert basis `b` of any complex Hilbert space `ℌ`
   with `∀ i, J.toEquiv (b i) = b i`.
-/

noncomputable section

universe u

open MeasureTheory Real Filter Topology Set ContinuousMap
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock

/-! ### Section 1: Centered Closed Cubes and Smooth Product Cutoffs -/

section SmoothCutoff

/-- Closed cube `[-n_e/2, n_e/2]³ ⊂ ℝ³` centered at the origin of side `n_e`. -/
def closedCenteredCube (n_e : ℝ) : Set Vec3 :=
  {x : Vec3 | ∀ r : Fin 3, |x r| ≤ n_e / 2}

lemma mem_closedCenteredCube_iff {n_e : ℝ} {x : Vec3} :
    x ∈ closedCenteredCube n_e ↔ ∀ r : Fin 3, -n_e / 2 ≤ x r ∧ x r ≤ n_e / 2 := by
  simp only [closedCenteredCube, Set.mem_ofPred_eq, abs_le]
  constructor <;> intro h r <;> have hr := h r <;> constructor <;> linarith

lemma closedCenteredCube_eq_preimage_pi (n_e : ℝ) :
    closedCenteredCube n_e =
      (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin 3 => Set.Icc (-n_e / 2) (n_e / 2)) := by
  ext x
  rw [mem_closedCenteredCube_iff]
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  rfl

lemma isCompact_closedCenteredCube (n_e : ℝ) : IsCompact (closedCenteredCube n_e) := by
  have heq : closedCenteredCube n_e =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Set.Icc (-n_e / 2) (n_e / 2)) :=
    closedCenteredCube_eq_preimage_pi n_e
  rw [heq]
  have hpi : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (-n_e / 2) (n_e / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isCompact_preimage.2 hpi

lemma measurableSet_closedCenteredCube (n_e : ℝ) : MeasurableSet (closedCenteredCube n_e) :=
  (isCompact_closedCenteredCube n_e).measurableSet

lemma norm_le_of_mem_closedCenteredCube {n_e : ℝ} (hn : 0 ≤ n_e) {x : Vec3}
    (hx : x ∈ closedCenteredCube n_e) : ‖x‖ ≤ √3 * n_e / 2 := by
  have hsq : ‖x‖ ^ 2 ≤ (√3 * n_e / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hc : ∀ r : Fin 3, ‖x r‖ ^ 2 ≤ (n_e / 2) ^ 2 := fun r => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx r) 2
    calc ∑ r : Fin 3, ‖x r‖ ^ 2
        ≤ ∑ _r : Fin 3, (n_e / 2) ^ 2 := Finset.sum_le_sum fun r _ => hc r
      _ = 3 * (n_e / 2) ^ 2 := by simp
      _ = (√3 * n_e / 2) ^ 2 := by
          rw [div_pow (√3 * n_e), mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hrhs : 0 ≤ √3 * n_e / 2 := by positivity
  nlinarith [norm_nonneg x]

lemma closedCenteredCube_mono {a b : ℝ} (hab : a ≤ b) :
    closedCenteredCube a ⊆ closedCenteredCube b := fun _ hx r =>
  (hx r).trans (by linarith)

instance compactSpace_closedCenteredCube (n_e : ℝ) : CompactSpace (closedCenteredCube n_e) :=
  isCompact_iff_compactSpace.mp (isCompact_closedCenteredCube n_e)

/-- 1D smooth plateau cutoff on `(-W/2, W/2)` equal to `1` on `[-(W/2 - 1), W/2 - 1]`
and vanishing outside `(-W/2, W/2)` when `W > 2`. -/
def cutoff1D (W : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t + W / 2) * Real.smoothTransition (W / 2 - t)

/-- 3D product smooth cutoff `χ_W(x) = ∏_{r=0}^2 cutoff1D W (x_r)`. -/
def cutoff3D (W : ℝ) (x : Vec3) : ℝ :=
  ∏ r : Fin 3, cutoff1D W (x r)

lemma contDiff_cutoff1D (W : ℝ) : ContDiff ℝ ∞ (cutoff1D W) := by
  unfold cutoff1D
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma cutoff1D_nonneg (W t : ℝ) : 0 ≤ cutoff1D W t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoff1D_le_one (W t : ℝ) : cutoff1D W t ≤ 1 := by
  unfold cutoff1D
  calc Real.smoothTransition (t + W / 2) * Real.smoothTransition (W / 2 - t)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma abs_cutoff1D_le_one (W t : ℝ) : |cutoff1D W t| ≤ 1 := by
  rw [abs_of_nonneg (cutoff1D_nonneg W t)]
  exact cutoff1D_le_one W t

lemma cutoff1D_eq_one_of_abs_le {n_e t : ℝ} (ht : |t| ≤ n_e / 2) :
    cutoff1D (n_e + 2) t = 1 := by
  unfold cutoff1D
  have h1 : 1 ≤ t + (n_e + 2) / 2 := by linarith [(abs_le.1 ht).1]
  have h2 : 1 ≤ (n_e + 2) / 2 - t := by linarith [(abs_le.1 ht).2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma cutoff1D_eq_zero_of_le_neg_half {W t : ℝ} (ht : t ≤ -W / 2) :
    cutoff1D W t = 0 := by
  unfold cutoff1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + W / 2 ≤ 0), zero_mul]

lemma cutoff1D_eq_zero_of_half_le {W t : ℝ} (ht : W / 2 ≤ t) :
    cutoff1D W t = 0 := by
  unfold cutoff1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : W / 2 - t ≤ 0), mul_zero]

lemma cutoff3D_eq_one_of_mem {n_e : ℝ} {x : Vec3} (hx : x ∈ closedCenteredCube n_e) :
    cutoff3D (n_e + 2) x = 1 := by
  unfold cutoff3D
  exact Finset.prod_eq_one fun r _ => cutoff1D_eq_one_of_abs_le (hx r)

private lemma prod_le_one_of_nonneg_of_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma contDiff_deriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ (m : WithTop ℕ∞) (deriv f) := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := funext fun t =>
    ((hf.differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (hf.fderiv_right (m := (m : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma abs_cutoff3D_le_one (W : ℝ) (x : Vec3) : |cutoff3D W x| ≤ 1 := by
  unfold cutoff3D
  rw [Finset.abs_prod]
  exact prod_le_one_of_nonneg_of_le_one _ _ (fun r _ => abs_nonneg _) (fun r _ => abs_cutoff1D_le_one W (x r))

/-- Universal uniform upper bound on the second derivative of `Real.smoothTransition`. -/
lemma exists_smoothTransition_deriv2_bound :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ M2 := by
  have hst_inf : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv Real.smoothTransition) := contDiff_deriv_of_infty hst_inf 2
  have hcont2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    hcd1.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)
  · have hzero : deriv (deriv Real.smoothTransition) x = 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hev : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact deriv_smoothTransition_eq_zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact deriv_smoothTransition_eq_zero_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact le_max_right M 0

/-- Exact first derivative of `cutoff1D W`. -/
lemma hasDerivAt_cutoff1D (W t : ℝ) :
    HasDerivAt (cutoff1D W)
      (deriv Real.smoothTransition (t + W / 2) * Real.smoothTransition (W / 2 - t) -
        Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t)) t := by
  have hst_inf : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hst : ∀ s : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    (hst_inf.differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Real.smoothTransition (y + W / 2))
      (deriv Real.smoothTransition (t + W / 2)) t := by
    have h := (hst (t + W / 2)).comp t ((hasDerivAt_id t).add_const (W / 2))
    rw [mul_one] at h; exact h
  have h2 : HasDerivAt (fun y : ℝ => Real.smoothTransition (W / 2 - y))
      (-deriv Real.smoothTransition (W / 2 - t)) t := by
    have h := (hst (W / 2 - t)).comp t ((hasDerivAt_id t).const_sub (W / 2))
    rw [mul_neg_one] at h; exact h
  have hm := h1.mul h2
  change HasDerivAt
    ((fun y : ℝ => Real.smoothTransition (y + W / 2)) * fun y : ℝ => Real.smoothTransition (W / 2 - y))
    _ t
  convert hm using 1
  ring

lemma deriv_cutoff1D_eq (W t : ℝ) :
    deriv (cutoff1D W) t =
      deriv Real.smoothTransition (t + W / 2) * Real.smoothTransition (W / 2 - t) -
        Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t) :=
  (hasDerivAt_cutoff1D W t).deriv

lemma deriv_cutoff1D_eq_zero_of_le_neg_half {W t : ℝ} (ht : t ≤ -W / 2) :
    deriv (cutoff1D W) t = 0 := by
  rw [deriv_cutoff1D_eq, Real.smoothTransition.zero_of_nonpos (by linarith : t + W / 2 ≤ 0),
    deriv_smoothTransition_eq_zero_of_nonpos (by linarith : t + W / 2 ≤ 0)]
  ring

lemma deriv_cutoff1D_eq_zero_of_half_le {W t : ℝ} (ht : W / 2 ≤ t) :
    deriv (cutoff1D W) t = 0 := by
  rw [deriv_cutoff1D_eq, Real.smoothTransition.zero_of_nonpos (by linarith : W / 2 - t ≤ 0),
    deriv_smoothTransition_eq_zero_of_nonpos (by linarith : W / 2 - t ≤ 0)]
  ring

lemma abs_deriv_cutoff1D_le (W t : ℝ) : |deriv (cutoff1D W) t| ≤ 64 := by
  rw [deriv_cutoff1D_eq]
  have h1 : |deriv Real.smoothTransition (t + W / 2) * Real.smoothTransition (W / 2 - t)| ≤ 32 := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc |deriv Real.smoothTransition (t + W / 2)| * Real.smoothTransition (W / 2 - t)
        ≤ 32 * 1 := mul_le_mul (abs_deriv_smoothTransition_le _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (by norm_num)
      _ = 32 := mul_one 32
  have h2 : |Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t)| ≤ 32 := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition (t + W / 2) * |deriv Real.smoothTransition (W / 2 - t)|
        ≤ 1 * 32 := mul_le_mul (Real.smoothTransition.le_one _) (abs_deriv_smoothTransition_le _)
          (abs_nonneg _) zero_le_one
      _ = 32 := one_mul 32
  exact (abs_sub _ _).trans (by linarith)

/-- Universal bound on the second derivative of `cutoff1D W`, independent of `W`. -/
lemma exists_cutoff1D_deriv2_bound :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ (W t : ℝ), |deriv (deriv (cutoff1D W)) t| ≤ M2 := by
  obtain ⟨S2, hS2_nn, hS2⟩ := exists_smoothTransition_deriv2_bound
  refine ⟨2 * S2 + 2048, by linarith, fun W t => ?_⟩
  have hst_inf : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv Real.smoothTransition) := contDiff_deriv_of_infty hst_inf 2
  have hst : ∀ s : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    (hst_inf.differentiable (by simp) s).hasDerivAt
  have hst2 : ∀ s : ℝ, HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) s) s := fun s =>
    (hcd1.differentiable (by norm_num) s).hasDerivAt
  have hderiv2 : HasDerivAt (deriv (cutoff1D W))
      (deriv (deriv Real.smoothTransition) (t + W / 2) * Real.smoothTransition (W / 2 - t) -
        2 * (deriv Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t)) +
        Real.smoothTransition (t + W / 2) * deriv (deriv Real.smoothTransition) (W / 2 - t)) t := by
    have heq : deriv (cutoff1D W) = fun y =>
        deriv Real.smoothTransition (y + W / 2) * Real.smoothTransition (W / 2 - y) -
          Real.smoothTransition (y + W / 2) * deriv Real.smoothTransition (W / 2 - y) :=
      funext (deriv_cutoff1D_eq W)
    rw [heq]
    have ha1 : HasDerivAt (fun y : ℝ => deriv Real.smoothTransition (y + W / 2))
        (deriv (deriv Real.smoothTransition) (t + W / 2)) t := by
      have h := (hst2 (t + W / 2)).comp t ((hasDerivAt_id t).add_const (W / 2))
      rw [mul_one] at h; exact h
    have ha2 : HasDerivAt (fun y : ℝ => Real.smoothTransition (W / 2 - y))
        (-deriv Real.smoothTransition (W / 2 - t)) t := by
      have h := (hst (W / 2 - t)).comp t ((hasDerivAt_id t).const_sub (W / 2))
      rw [mul_neg_one] at h; exact h
    have hb1 : HasDerivAt (fun y : ℝ => Real.smoothTransition (y + W / 2))
        (deriv Real.smoothTransition (t + W / 2)) t := by
      have h := (hst (t + W / 2)).comp t ((hasDerivAt_id t).add_const (W / 2))
      rw [mul_one] at h; exact h
    have hb2 : HasDerivAt (fun y : ℝ => deriv Real.smoothTransition (W / 2 - y))
        (-deriv (deriv Real.smoothTransition) (W / 2 - t)) t := by
      have h := (hst2 (W / 2 - t)).comp t ((hasDerivAt_id t).const_sub (W / 2))
      rw [mul_neg_one] at h; exact h
    convert (ha1.mul ha2).sub (hb1.mul hb2) using 1
    ring
  rw [hderiv2.deriv]
  have t1 : |deriv (deriv Real.smoothTransition) (t + W / 2) * Real.smoothTransition (W / 2 - t)| ≤ S2 := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ S2 * 1 := mul_le_mul (hS2 _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) hS2_nn
      _ = S2 := mul_one _
  have t2 : |2 * (deriv Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t))| ≤ 2048 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have ha := abs_deriv_smoothTransition_le (t + W / 2)
    have hb := abs_deriv_smoothTransition_le (W / 2 - t)
    nlinarith [abs_nonneg (deriv Real.smoothTransition (t + W / 2)),
      abs_nonneg (deriv Real.smoothTransition (W / 2 - t))]
  have t3 : |Real.smoothTransition (t + W / 2) * deriv (deriv Real.smoothTransition) (W / 2 - t)| ≤ S2 := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 * S2 := mul_le_mul (Real.smoothTransition.le_one _) (hS2 _) (abs_nonneg _) zero_le_one
      _ = S2 := one_mul _
  have htr1 := abs_add_le
    (deriv (deriv Real.smoothTransition) (t + W / 2) * Real.smoothTransition (W / 2 - t) -
      2 * (deriv Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t)))
    (Real.smoothTransition (t + W / 2) * deriv (deriv Real.smoothTransition) (W / 2 - t))
  have htr2 := abs_sub
    (deriv (deriv Real.smoothTransition) (t + W / 2) * Real.smoothTransition (W / 2 - t))
    (2 * (deriv Real.smoothTransition (t + W / 2) * deriv Real.smoothTransition (W / 2 - t)))
  linarith

end SmoothCutoff

/-! ### Section 2: 3D Periodic Fourier Analysis on `[-W/2, W/2]³` -/

section Fourier3D

/-- 1D Fourier exponential `e_n(t) = exp(2π i n t / W)` on `ℝ` (`W > 0`). -/
def fourier1DExp (W : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (n : ℂ) * (t : ℂ) / (W : ℂ))

/-- 3D Fourier exponential `e_n(x) = ∏_{r=0}^2 exp(2π i n_r x_r / W)`. -/
def fourier3DMode (W : ℝ) (n : Fin 3 → ℤ) (x : Vec3) : ℂ :=
  ∏ r : Fin 3, fourier1DExp W (n r) (x r)

lemma fourier1DExp_eq_fourier {W : ℝ} (n : ℤ) (t : ℝ) :
    fourier1DExp W n t = fourier (T := W) n (t : AddCircle W) := by
  unfold fourier1DExp
  rw [fourier_coe_apply]

lemma fourier1DExp_neg (W : ℝ) (n : ℤ) (t : ℝ) :
    fourier1DExp W (-n) t = Complex.exp (-(2 * π * Complex.I * (n : ℂ) * (t : ℂ) / (W : ℂ))) := by
  unfold fourier1DExp
  push_cast; ring_nf

lemma norm_fourier1DExp (W : ℝ) (n : ℤ) (t : ℝ) : ‖fourier1DExp W n t‖ = 1 := by
  rw [fourier1DExp_eq_fourier, fourier_apply, Circle.norm_coe]

lemma norm_fourier3DMode (W : ℝ) (n : Fin 3 → ℤ) (x : Vec3) : ‖fourier3DMode W n x‖ = 1 := by
  unfold fourier3DMode
  rw [norm_prod]
  exact Finset.prod_eq_one fun r _ => norm_fourier1DExp W (n r) (x r)

lemma continuous_fourier1DExp (W : ℝ) (n : ℤ) : Continuous (fourier1DExp W n) := by
  unfold fourier1DExp; fun_prop

lemma continuous_fourier3DMode (W : ℝ) (n : Fin 3 → ℤ) : Continuous (fourier3DMode W n) := by
  unfold fourier3DMode
  exact continuous_finsetProd _ fun r _ =>
    (continuous_fourier1DExp W (n r)).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)

/-- Normalized 3D Fourier coefficient on `[-W/2, W/2]³`:
`fourier3DCoeff W g n = W⁻³ ∫_{[-W/2, W/2]³} e_{-n}(x) g(x) dx`. -/
def fourier3DCoeff (W : ℝ) (g : Vec3 → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ((W⁻¹ ^ 3 : ℝ) : ℂ) * ∫ x in closedCenteredCube W, fourier3DMode W (-n) x * g x

/-- Sobolev weight `1 + (2π / W)² |n|²` for `n ∈ ℤ³`. -/
def sobolevWeight (W : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  1 + (2 * π / W) ^ 2 * ∑ r : Fin 3, (n r : ℝ) ^ 2

lemma sobolevWeight_ge_one (W : ℝ) (n : Fin 3 → ℤ) : 1 ≤ sobolevWeight W n := by
  unfold sobolevWeight
  have h : 0 ≤ (2 * π / W) ^ 2 * ∑ r : Fin 3, (n r : ℝ) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

lemma sobolevWeight_pos (W : ℝ) (n : Fin 3 → ℤ) : 0 < sobolevWeight W n :=
  lt_of_lt_of_le zero_lt_one (sobolevWeight_ge_one W n)

/-- Summability of `(1 + c n²)^{-2}` over `ℤ` for `c > 0`, and of `(1 + (2π/W)² |n|²)^{-2}` over `ℤ³`. -/
lemma summable_sobolevWeight_inv_sq {W : ℝ} (hW : 0 < W) :
    Summable fun n : Fin 3 → ℤ => (sobolevWeight W n)⁻¹ ^ 2 := by
  -- Use `(1 + a + b + c)^2 ≥ (1 + a)^(2/3) * (1 + b)^(2/3) * (1 + c)^(2/3)`?
  -- Even simpler: `(1 + c (n₀² + n₁² + n₂²))² ≥ (1 + c n₀²)^(2/3) * (1 + c n₁²)^(2/3) * (1 + c n₂²)^(2/3)`
  -- has exponent `4/3 > 1` in each coordinate!
  set c : ℝ := (2 * π / W) ^ 2
  have hc : 0 < c := by have := pi_pos; positivity
  have h1d : Summable fun k : ℤ => (1 + c * (k : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) := by
    have hnat : Summable fun m : ℕ => (1 + c * (m : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) := by
      have hp : Summable fun m : ℕ => ((m : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
          (Real.summable_nat_rpow_inv (p := (4 / 3 : ℝ))).2 (by norm_num)
      refine Summable.of_norm_bounded_eventually_nat (hp.mul_left (c ^ (-(2 : ℝ) / 3))) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hle : c * (m : ℝ) ^ 2 ≤ 1 + c * (m : ℝ) ^ 2 := by linarith
      calc (1 + c * (m : ℝ) ^ 2) ^ (-(2 : ℝ) / 3)
          ≤ (c * (m : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
        _ = c ^ (-(2 : ℝ) / 3) * ((m : ℝ) ^ (2 : ℝ)) ^ (-(2 : ℝ) / 3) := by
            rw [Real.mul_rpow hc.le (sq_nonneg _), Real.rpow_two]
        _ = c ^ (-(2 : ℝ) / 3) * ((m : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
            rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_neg hm_pos.le]
            congr 2; norm_num
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, hnat.congr fun m => by simp⟩
  have hprod : Summable fun n : Fin 3 → ℤ => ∏ r : Fin 3, (1 + c * (n r : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) := by
    have h2 : Summable fun p : ℤ × ℤ =>
        (1 + c * (p.1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) * (1 + c * (p.2 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) :=
      h1d.mul_of_nonneg h1d (fun _ => Real.rpow_nonneg (by positivity) _)
        (fun _ => Real.rpow_nonneg (by positivity) _)
    have h3 : Summable fun p : ℤ × (ℤ × ℤ) =>
        (1 + c * (p.1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) *
          ((1 + c * (p.2.1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) * (1 + c * (p.2.2 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3)) :=
      h1d.mul_of_nonneg h2 (fun _ => Real.rpow_nonneg (by positivity) _)
        (fun _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
    let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun n => (n 0, (n 1, n 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun n => by ext r; fin_cases r <;> rfl
        right_inv := fun p => by rfl }
    refine (e.summable_iff.2 h3).congr fun n => ?_
    change (1 + c * (n 0 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) *
        ((1 + c * (n 1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) * (1 + c * (n 2 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3)) =
      ∏ r : Fin 3, (1 + c * (n r : ℝ) ^ 2) ^ (-(2 : ℝ) / 3)
    rw [Fin.prod_univ_three, mul_assoc]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hprod
  have hge : ∀ r : Fin 3, 1 + c * (n r : ℝ) ^ 2 ≤ sobolevWeight W n := fun r => by
    unfold sobolevWeight
    have hle : (n r : ℝ) ^ 2 ≤ ∑ j : Fin 3, (n j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 3 => (n j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    have : c * (n r : ℝ) ^ 2 ≤ c * ∑ j : Fin 3, (n j : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hle hc.le
    linarith
  have h1 : ∀ r : Fin 3, (sobolevWeight W n) ^ (-(2 : ℝ) / 3) ≤ (1 + c * (n r : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) :=
    fun r => Real.rpow_le_rpow_of_nonpos (by positivity) (hge r) (by norm_num)
  have hprod_le : ((sobolevWeight W n) ^ (-(2 : ℝ) / 3)) ^ 3 ≤
      ∏ r : Fin 3, (1 + c * (n r : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) := by
    rw [Fin.prod_univ_three, pow_three]
    have hnn := Real.rpow_nonneg (sobolevWeight_pos W n).le (-(2 : ℝ) / 3)
    have h12 : (sobolevWeight W n) ^ (-(2 : ℝ) / 3) * (sobolevWeight W n) ^ (-(2 : ℝ) / 3) ≤
        (1 + c * (n 1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) * (1 + c * (n 2 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) :=
      mul_le_mul (h1 1) (h1 2) hnn (Real.rpow_nonneg (by positivity) _)
    calc (sobolevWeight W n) ^ (-(2 : ℝ) / 3) *
            ((sobolevWeight W n) ^ (-(2 : ℝ) / 3) * (sobolevWeight W n) ^ (-(2 : ℝ) / 3))
        ≤ (1 + c * (n 0 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) *
            ((1 + c * (n 1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3) * (1 + c * (n 2 : ℝ) ^ 2) ^ (-(2 : ℝ) / 3)) :=
          mul_le_mul (h1 0) h12 (mul_nonneg hnn hnn) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by ring
  have hlhs : (sobolevWeight W n)⁻¹ ^ 2 = ((sobolevWeight W n) ^ (-(2 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (sobolevWeight_pos W n).le]
    have h2 : (-(2 : ℝ) / 3) * (3 : ℕ) = -2 := by norm_num
    rw [h2, Real.rpow_neg (sobolevWeight_pos W n).le, Real.rpow_two, inv_pow]
  rw [hlhs]
  exact hprod_le

/-- Sobolev embedding constant `S(W) := ∑' n : ℤ³, (1 + (2π/W)² |n|²)^{-2}`. -/
def sobolevWeightSum (W : ℝ) : ℝ :=
  ∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ ^ 2

lemma sobolevWeightSum_pos {W : ℝ} (hW : 0 < W) : 0 < sobolevWeightSum W := by
  unfold sobolevWeightSum
  have h0 : 0 < (sobolevWeight W 0)⁻¹ ^ 2 := by
    have := sobolevWeight_pos W 0; positivity
  exact lt_of_lt_of_le h0 (Summable.le_tsum (summable_sobolevWeight_inv_sq hW) 0 fun _ _ => sq_nonneg _)

/-- Fubini conversion of an integral over `closedCenteredCube W` into an iterated 3D interval integral. -/
lemma setIntegral_closedCenteredCube_eq_iterated {W : ℝ} (hW : 0 < W) {g : Vec3 → ℂ}
    (hg : Continuous g) :
    ∫ x in closedCenteredCube W, g x =
      ∫ x0 in (-W / 2)..(W / 2), ∫ x1 in (-W / 2)..(W / 2), ∫ x2 in (-W / 2)..(W / 2),
        g (WithLp.toLp 2 ![x0, x1, x2]) := by
  have hle : -W / 2 ≤ W / 2 := by linarith
  have hvol : closedCenteredCube W =
      (vecMeasurableEquivPi 3) ⁻¹' Set.univ.pi (fun _ : Fin 3 => Set.Icc (-W / 2) (W / 2)) :=
    closedCenteredCube_eq_preimage_pi W
  have hcomp : (fun x : Vec3 => g x) =
      fun x => (g ∘ (vecMeasurableEquivPi 3).symm) (vecMeasurableEquivPi 3 x) := by
    funext x; simp
  rw [hvol, hcomp, (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
    (vecMeasurableEquivPi 3).measurableEmbedding]
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    { toFun := fun y => (y 0, (y 1, y 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by rfl
      measurable_toFun := (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
      measurable_invFun := (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd).measurable }
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := by
    refine ⟨e.measurable, ?_⟩
    have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
        volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)
        volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have h1' : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    have hcomp_mp : MeasurePreserving
        (((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)))) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
        volume (volume.prod (volume.prod volume)) :=
      ((MeasurePreserving.id volume).prod (h2.trans ((MeasurePreserving.id volume).prod h1'))).comp h3
    have he_eq : (e : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) =
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)))) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 := by
      funext y; rfl
    rw [he_eq]
    exact hcomp_mp.map_eq
  have hpre : Set.univ.pi (fun _ : Fin 3 => Set.Icc (-W / 2) (W / 2)) =
      e ⁻¹' (Set.Icc (-W / 2) (W / 2) ×ˢ (Set.Icc (-W / 2) (W / 2) ×ˢ Set.Icc (-W / 2) (W / 2))) := by
    ext y
    simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod, e]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  have heq_f : ∀ y : Fin 3 → ℝ,
      (g ∘ (vecMeasurableEquivPi 3).symm) y =
        (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])) (e y) := fun y => by
    simp only [Function.comp_apply, e]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hpre]
  simp_rw [heq_f]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2]))]
  have hint_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2]))
      (Set.Icc (-W / 2) (W / 2) ×ˢ (Set.Icc (-W / 2) (W / 2) ×ˢ Set.Icc (-W / 2) (W / 2)))
      (volume.prod (volume.prod volume)) := by
    have hc : Continuous (fun p : ℝ × (ℝ × ℝ) => g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])) := by
      refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    exact hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  unfold IntegrableOn at hint_prod
  rw [← Measure.prod_restrict, ← Measure.prod_restrict] at hint_prod ⊢
  rw [integral_prod _ hint_prod, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x0 _ => ?_
  have hint2 : Integrable (fun q : ℝ × ℝ => g (WithLp.toLp 2 ![x0, q.1, q.2]))
      ((volume.restrict (Set.Icc (-W / 2) (W / 2))).prod (volume.restrict (Set.Icc (-W / 2) (W / 2)))) := by
    have hc2 : Continuous (fun q : ℝ × ℝ => g (WithLp.toLp 2 ![x0, q.1, q.2])) := by
      refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd
    rw [Measure.prod_restrict]
    exact hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_prod _ hint2, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x1 _ => ?_
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]

private lemma continuous_memLp_Ioc {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc (a := a) (b := b).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hC x (Set.Ioc_subset_Icc_self hx)))

private lemma fourierCoeffOn_symm_eq {W : ℝ} (hW : 0 < W) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by linarith : -W / 2 < W / 2) f n =
      ((W⁻¹ : ℝ) : ℂ) * ∫ t in (-W / 2)..(W / 2), fourier1DExp W (-n) t * f t := by
  have hsub : W / 2 - (-W / 2) = W := by ring
  rw [fourierCoeffOn_eq_integral]
  simp only [hsub, Complex.real_smul, smul_eq_mul, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [fourier_coe_apply, fourier1DExp, hsub]

/-- Iterated 1D `fourierCoeffOn` formula for `fourier3DCoeff`. -/
lemma fourier3DCoeff_eq_iterated {W : ℝ} (hW : 0 < W) {g : Vec3 → ℂ} (hg : Continuous g)
    (n : Fin 3 → ℤ) :
    let hlt : -W / 2 < W / 2 := by linarith
    fourier3DCoeff W g n =
      fourierCoeffOn hlt (fun x0 =>
        fourierCoeffOn hlt (fun x1 =>
          fourierCoeffOn hlt (fun x2 => g (WithLp.toLp 2 ![x0, x1, x2])) (n 2)) (n 1)) (n 0) := by
  intro hlt
  unfold fourier3DCoeff
  have hcg : Continuous (fun x => fourier3DMode W (-n) x * g x) :=
    (continuous_fourier3DMode W (-n)).mul hg
  rw [setIntegral_closedCenteredCube_eq_iterated hW hcg]
  simp_rw [fourierCoeffOn_symm_eq hW]
  have hmul : (((W⁻¹ ^ 3 : ℝ) : ℂ)) = ((W⁻¹ : ℝ) : ℂ) * (((W⁻¹ : ℝ) : ℂ) * ((W⁻¹ : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hmul, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x0 _ => ?_
  rw [← intervalIntegral.integral_const_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x1 _ => ?_
  rw [← intervalIntegral.integral_const_mul, ← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x2 _ => ?_
  simp only [fourier3DMode, Fin.prod_univ_three, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Exact 3D Parseval identity** for continuous functions on `closedCenteredCube W`:
`∑' n : ℤ³, ‖fourier3DCoeff W g n‖² = W⁻³ ∫_{[-W/2, W/2]³} ‖g x‖² dx`. -/
theorem hasSum_sq_fourier3DCoeff {W : ℝ} (hW : 0 < W) {g : Vec3 → ℂ} (hg : Continuous g) :
    HasSum (fun n : Fin 3 → ℤ => ‖fourier3DCoeff W g n‖ ^ 2)
      ((W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖g x‖ ^ 2) := by
  have hlt : -W / 2 < W / 2 := by linarith
  have hsub : W / 2 - (-W / 2) = W := by ring
  let c2 : ℝ → ℝ → ℤ → ℂ := fun x0 x1 n2 =>
    fourierCoeffOn hlt (fun x2 => g (WithLp.toLp 2 ![x0, x1, x2])) n2
  let c1 : ℝ → ℤ → ℤ → ℂ := fun x0 n1 n2 =>
    fourierCoeffOn hlt (fun x1 => c2 x0 x1 n2) n1
  let c0 : ℤ → ℤ → ℤ → ℂ := fun n0 n1 n2 =>
    fourierCoeffOn hlt (fun x0 => c1 x0 n1 n2) n0
  have hc2_cont : ∀ n2 : ℤ, Continuous (fun p : ℝ × ℝ => c2 p.1 p.2 n2) := fun n2 => by
    have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        fourier1DExp W (-n2) q.2 * g (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])) := by
      refine ((continuous_fourier1DExp W (-n2)).comp continuous_snd).mul
        (hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)))
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    have heq : (fun p : ℝ × ℝ => c2 p.1 p.2 n2) = fun p =>
        ((W⁻¹ : ℝ) : ℂ) * ∫ x2 in (-W / 2)..(W / 2),
          fourier1DExp W (-n2) x2 * g (WithLp.toLp 2 ![p.1, p.2, x2]) :=
      funext fun p => fourierCoeffOn_symm_eq hW _ n2
    rw [heq]
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _)
  have hc1_cont : ∀ n1 n2 : ℤ, Continuous (fun x0 : ℝ => c1 x0 n1 n2) := fun n1 n2 => by
    have hcont : Continuous (fun q : ℝ × ℝ => fourier1DExp W (-n1) q.2 * c2 q.1 q.2 n2) :=
      ((continuous_fourier1DExp W (-n1)).comp continuous_snd).mul (hc2_cont n2)
    have heq : (fun x0 : ℝ => c1 x0 n1 n2) = fun x0 =>
        ((W⁻¹ : ℝ) : ℂ) * ∫ x1 in (-W / 2)..(W / 2),
          fourier1DExp W (-n1) x1 * c2 x0 x1 n2 :=
      funext fun x0 => fourierCoeffOn_symm_eq hW _ n1
    rw [heq]
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _)
  -- Step 1: Parseval in `x0` for fixed `(n1, n2)`.
  have hP0 : ∀ n1 n2 : ℤ,
      HasSum (fun n0 : ℤ => ‖c0 n0 n1 n2‖ ^ 2) (W⁻¹ * ∫ x0 in (-W / 2)..(W / 2), ‖c1 x0 n1 n2‖ ^ 2) := fun n1 n2 => by
    have hL2 : MemLp (fun x0 => c1 x0 n1 n2) 2 (volume.restrict (Set.Ioc (-W / 2) (W / 2))) :=
      continuous_memLp_Ioc (hc1_cont n1 n2)
    simpa only [hsub, smul_eq_mul] using hasSum_sq_fourierCoeffOn hlt hL2
  -- Step 2: Parseval in `x1` for fixed `(x0, n2)`.
  have hP1 : ∀ (x0 : ℝ) (n2 : ℤ),
      HasSum (fun n1 : ℤ => ‖c1 x0 n1 n2‖ ^ 2) (W⁻¹ * ∫ x1 in (-W / 2)..(W / 2), ‖c2 x0 x1 n2‖ ^ 2) := fun x0 n2 => by
    have hcont : Continuous (fun x1 => c2 x0 x1 n2) := (hc2_cont n2).comp (continuous_const.prodMk continuous_id)
    have hL2 : MemLp (fun x1 => c2 x0 x1 n2) 2 (volume.restrict (Set.Ioc (-W / 2) (W / 2))) :=
      continuous_memLp_Ioc hcont
    simpa only [hsub, smul_eq_mul] using hasSum_sq_fourierCoeffOn hlt hL2
  -- Step 3: Parseval in `x2` for fixed `(x0, x1)`.
  have hP2 : ∀ (x0 x1 : ℝ),
      HasSum (fun n2 : ℤ => ‖c2 x0 x1 n2‖ ^ 2)
        (W⁻¹ * ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) := fun x0 x1 => by
    have hcont : Continuous (fun x2 => g (WithLp.toLp 2 ![x0, x1, x2])) := by
      refine hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    have hL2 : MemLp (fun x2 => g (WithLp.toLp 2 ![x0, x1, x2])) 2 (volume.restrict (Set.Ioc (-W / 2) (W / 2))) :=
      continuous_memLp_Ioc hcont
    simpa only [hsub, smul_eq_mul] using hasSum_sq_fourierCoeffOn hlt hL2
  -- Combine via Tonelli (`lintegral_tsum`) on `ℝ≥0∞`!
  have hle : -W / 2 ≤ W / 2 := hlt.le
  have henn : ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖fourier3DCoeff W g n‖ ^ 2) =
      ENNReal.ofReal ((W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖g x‖ ^ 2) := by
    let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun n => (n 0, (n 1, n 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun n => by ext r; fin_cases r <;> rfl
        right_inv := fun p => by rfl }
    have hrew : ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖fourier3DCoeff W g n‖ ^ 2) =
        ∑' n : Fin 3 → ℤ, (fun p : ℤ × (ℤ × ℤ) => ENNReal.ofReal (‖c0 p.1 p.2.1 p.2.2‖ ^ 2)) (e n) :=
      tsum_congr fun n => by
        dsimp only [e]
        rw [fourier3DCoeff_eq_iterated hW hg n]
        rfl
    rw [hrew, e.tsum_eq (fun p : ℤ × (ℤ × ℤ) => ENNReal.ofReal (‖c0 p.1 p.2.1 p.2.2‖ ^ 2)),
      ENNReal.tsum_prod', ENNReal.tsum_comm]
    -- Inner sum over `n0`:
    have hs0 : ∀ p : ℤ × ℤ, ∑' n0 : ℤ, ENNReal.ofReal (‖c0 n0 p.1 p.2‖ ^ 2) =
        ENNReal.ofReal W⁻¹ * ∫⁻ x0 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c1 x0 p.1 p.2‖ ^ 2) := fun p => by
      have hint1 : IntegrableOn (fun x0 => ‖c1 x0 p.1 p.2‖ ^ 2) (Set.Ioc (-W / 2) (W / 2)) volume :=
        (((hc1_cont p.1 p.2).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hP0 p.1 p.2).summable,
        (hP0 p.1 p.2).tsum_eq, ENNReal.ofReal_mul (inv_nonneg.2 hW.le),
        intervalIntegral.integral_of_le hle,
        ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hs0]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.tsum_comm]
    -- Swap `∑' n1` inside `∫⁻ x0`:
    have hs1 : ∀ n2 : ℤ,
        ∑' n1 : ℤ, ∫⁻ x0 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c1 x0 n1 n2‖ ^ 2) =
        ENNReal.ofReal W⁻¹ * ∫⁻ x0 in Set.Ioc (-W / 2) (W / 2),
          ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c2 x0 x1 n2‖ ^ 2) := fun n2 => by
      have hm1 : ∀ n1 : ℤ, AEMeasurable (fun x0 : ℝ => ENNReal.ofReal (‖c1 x0 n1 n2‖ ^ 2))
          (volume.restrict (Set.Ioc (-W / 2) (W / 2))) := fun n1 =>
        (ENNReal.continuous_ofReal.comp ((hc1_cont n1 n2).norm.pow 2)).aemeasurable
      have hm2_rhs : Measurable (fun x0 : ℝ =>
          ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c2 x0 x1 n2‖ ^ 2)) := by
        have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖c2 p.1 p.2 n2‖ ^ 2)) :=
          (ENNReal.continuous_ofReal.comp ((hc2_cont n2).norm.pow 2)).measurable
        exact hm.lintegral_prod_right'
      rw [← lintegral_tsum hm1, ← lintegral_const_mul _ hm2_rhs]
      refine lintegral_congr fun x0 => ?_
      have hint2 : IntegrableOn (fun x1 => ‖c2 x0 x1 n2‖ ^ 2) (Set.Ioc (-W / 2) (W / 2)) volume :=
        ((((hc2_cont n2).comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hP1 x0 n2).summable,
        (hP1 x0 n2).tsum_eq, ENNReal.ofReal_mul (inv_nonneg.2 hW.le),
        intervalIntegral.integral_of_le hle,
        ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hs1]
    rw [ENNReal.tsum_mul_left]
    -- Swap `∑' n2` inside `∫⁻ x0 ∫⁻ x1`:
    have hm_c2 : ∀ n2 : ℤ, Measurable (fun x0 : ℝ =>
        ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c2 x0 x1 n2‖ ^ 2)) := fun n2 =>
      (ENNReal.continuous_ofReal.comp ((hc2_cont n2).norm.pow 2)).measurable.lintegral_prod_right'
    rw [← lintegral_tsum fun n2 => (hm_c2 n2).aemeasurable]
    have hinner : ∀ x0 : ℝ,
        ∑' n2 : ℤ, ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖c2 x0 x1 n2‖ ^ 2) =
        ENNReal.ofReal W⁻¹ * ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2),
          ∫⁻ x2 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) := fun x0 => by
      have hm2 : ∀ n2 : ℤ, AEMeasurable (fun x1 : ℝ => ENNReal.ofReal (‖c2 x0 x1 n2‖ ^ 2))
          (volume.restrict (Set.Ioc (-W / 2) (W / 2))) := fun n2 =>
        (ENNReal.continuous_ofReal.comp (((hc2_cont n2).comp (continuous_const.prodMk continuous_id)).norm.pow 2)).aemeasurable
      rw [← lintegral_tsum hm2]
      have hg_cont : Continuous (fun q : ℝ × ℝ => ‖g (WithLp.toLp 2 ![x0, q.1, q.2])‖ ^ 2) := by
        refine (hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))).norm.pow 2
        fin_cases i
        · exact continuous_const
        · exact continuous_fst
        · exact continuous_snd
      have hm_g : Measurable (fun x1 : ℝ =>
          ∫⁻ x2 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2)) :=
        (ENNReal.continuous_ofReal.comp hg_cont).measurable.lintegral_prod_right'
      rw [← lintegral_const_mul _ hm_g]
      refine lintegral_congr fun x1 => ?_
      have hg2_cont : Continuous (fun x2 : ℝ => ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) :=
        hg_cont.comp (continuous_const.prodMk continuous_id)
      have hint_g2 : IntegrableOn (fun x2 : ℝ => ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2)
          (Set.Ioc (-W / 2) (W / 2)) volume :=
        (hg2_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hP2 x0 x1).summable,
        (hP2 x0 x1).tsum_eq, ENNReal.ofReal_mul (inv_nonneg.2 hW.le),
        intervalIntegral.integral_of_le hle,
        ofReal_integral_eq_lintegral_ofReal hint_g2 (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [hinner]
    have hg3_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖g (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])‖ ^ 2) := by
      refine (hg.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))).norm.pow 2
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    have hg3'_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => ‖g (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])‖ ^ 2) :=
      hg3_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    rw [lintegral_const_mul _ (by
      have hm2 : Measurable (fun p : ℝ × ℝ =>
          ∫⁻ x2 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖g (WithLp.toLp 2 ![p.1, p.2, x2])‖ ^ 2)) :=
        (ENNReal.continuous_ofReal.comp hg3'_cont).measurable.lintegral_prod_right'
      exact hm2.lintegral_prod_right')]
    -- Identify the iterated `lintegral` with `ENNReal.ofReal (∫ x in closedCenteredCube W, ‖g x‖²)`.
    have hcube_int : ∫ x in closedCenteredCube W, ((‖g x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ x in closedCenteredCube W, ‖g x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    have hiter_real : ∫ x in closedCenteredCube W, ‖g x‖ ^ 2 =
        ∫ x0 in (-W / 2)..(W / 2), ∫ x1 in (-W / 2)..(W / 2), ∫ x2 in (-W / 2)..(W / 2),
          ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2 := by
      apply Complex.ofReal_injective
      have hgc : Continuous (fun x : Vec3 => ((‖g x‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hg.norm.pow 2)
      rw [← hcube_int, setIntegral_closedCenteredCube_eq_iterated hW hgc]
      simp only [intervalIntegral.integral_ofReal]
    have hlhs_int : ∫⁻ x0 in Set.Ioc (-W / 2) (W / 2), ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2),
          ∫⁻ x2 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) =
        ENNReal.ofReal (∫ x in closedCenteredCube W, ‖g x‖ ^ 2) := by
      rw [hiter_real]
      have h1 : ∀ x0 x1 : ℝ,
          ∫⁻ x2 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) =
          ENNReal.ofReal (∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) := fun x0 x1 => by
        have hint_x2 : IntegrableOn (fun x2 : ℝ => ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2)
            (Set.Ioc (-W / 2) (W / 2)) volume :=
          ((hg3_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le hle,
          ofReal_integral_eq_lintegral_ofReal hint_x2 (Eventually.of_forall fun _ => sq_nonneg _)]
      simp_rw [h1]
      have h2_cont : Continuous (fun p : ℝ × ℝ => ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![p.1, p.2, x2])‖ ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg3'_cont _ _
      have h2 : ∀ x0 : ℝ,
          ∫⁻ x1 in Set.Ioc (-W / 2) (W / 2), ENNReal.ofReal (∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) =
          ENNReal.ofReal (∫ x1 in (-W / 2)..(W / 2), ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) := fun x0 => by
        have hint_x1 : IntegrableOn
            (fun x1 : ℝ => ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2)
            (Set.Ioc (-W / 2) (W / 2)) volume :=
          ((h2_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le hle,
          ofReal_integral_eq_lintegral_ofReal hint_x1
            (Eventually.of_forall fun x1 => intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _)]
      simp_rw [h2]
      have h3_cont : Continuous (fun x0 : ℝ => ∫ x1 in (-W / 2)..(W / 2),
          ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2_cont _ _
      have hint_x0 : IntegrableOn
          (fun x0 : ℝ => ∫ x1 in (-W / 2)..(W / 2), ∫ x2 in (-W / 2)..(W / 2), ‖g (WithLp.toLp 2 ![x0, x1, x2])‖ ^ 2)
          (Set.Ioc (-W / 2) (W / 2)) volume :=
        (h3_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le hle,
        ofReal_integral_eq_lintegral_ofReal hint_x0
          (Eventually.of_forall fun x0 => intervalIntegral.integral_nonneg hle fun x1 _ =>
            intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _)]
    rw [hlhs_int, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (inv_nonneg.2 hW.le), pow_three]
    ring
  have hsumm : Summable fun n : Fin 3 → ℤ => ‖fourier3DCoeff W g n‖ ^ 2 := by
    have hne : ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖fourier3DCoeff W g n‖ ^ 2) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hne).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum : ∑' n : Fin 3 → ℤ, ‖fourier3DCoeff W g n‖ ^ 2 =
      (W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖g x‖ ^ 2 := by
    have hnn : 0 ≤ (W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖g x‖ ^ 2 :=
      mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_closedCenteredCube W) fun _ _ => sq_nonneg _)
    have h := congrArg ENNReal.toReal henn
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _), ENNReal.toReal_ofReal hnn] at h
    exact h
  rw [← htsum]
  exact hsumm.hasSum

lemma tsum_sq_fourier3DCoeff {W : ℝ} (hW : 0 < W) {g : Vec3 → ℂ} (hg : Continuous g) :
    ∑' n : Fin 3 → ℤ, ‖fourier3DCoeff W g n‖ ^ 2 =
      (W⁻¹ ^ 3) * ∫ x in closedCenteredCube W, ‖g x‖ ^ 2 :=
  (hasSum_sq_fourier3DCoeff hW hg).tsum_eq

/-! ### Section 3: Explicit `(1 - Δ)(χ_W u)`, 3D IBP, and 3D Pointwise Fourier Inversion -/

/-- Directional partial derivative `∂_r u(x)` along coordinate `r : Fin 3`. -/
def coordDeriv (r : Fin 3) (u : Vec3 → ℂ) (x : Vec3) : ℂ :=
  deriv (fun t : ℝ => u (WithLp.toLp 2 (Function.update x.ofLp r t))) (x r)

/-- Second directional partial derivative `∂_r² u(x)` along coordinate `r : Fin 3`. -/
def coordDeriv2 (r : Fin 3) (u : Vec3 → ℂ) (x : Vec3) : ℂ :=
  deriv (fun t : ℝ => coordDeriv r u (WithLp.toLp 2 (Function.update x.ofLp r t))) (x r)

/-- Partial derivative `∂_r (cutoff3D W)` along coordinate `r : Fin 3`. -/
def cutoff3DDeriv (W : ℝ) (r : Fin 3) (x : Vec3) : ℝ :=
  deriv (cutoff1D W) (x r) * ∏ j ∈ Finset.univ.erase r, cutoff1D W (x j)

/-- Second partial derivative `∂_r² (cutoff3D W)` along coordinate `r : Fin 3`. -/
def cutoff3DDeriv2 (W : ℝ) (r : Fin 3) (x : Vec3) : ℝ :=
  deriv (deriv (cutoff1D W)) (x r) * ∏ j ∈ Finset.univ.erase r, cutoff1D W (x j)

/-- Explicit Leibniz expansion of `(1 - Δ)(χ_W u)` on `ℝ³` (using ONLY pure partials `∂_r, ∂_r²`). -/
def oneSubLapCutoff (W : ℝ) (u : Vec3 → ℂ) (x : Vec3) : ℂ :=
  (cutoff3D W x : ℂ) * u x -
    ∑ r : Fin 3,
      ((cutoff3DDeriv2 W r x : ℂ) * u x +
        2 * (cutoff3DDeriv W r x : ℂ) * coordDeriv r u x +
        (cutoff3D W x : ℂ) * coordDeriv2 r u x)

lemma abs_cutoff3DDeriv_le (W : ℝ) (r : Fin 3) (x : Vec3) : |cutoff3DDeriv W r x| ≤ 64 := by
  unfold cutoff3DDeriv
  rw [abs_mul, Finset.abs_prod]
  have hprod : ∏ j ∈ Finset.univ.erase r, |cutoff1D W (x j)| ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one _ _ (fun _ _ => abs_nonneg _) (fun j _ => abs_cutoff1D_le_one W (x j))
  calc _ ≤ 64 * 1 := mul_le_mul (abs_deriv_cutoff1D_le W (x r)) hprod
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    _ = 64 := mul_one 64

lemma exists_cutoff3DDeriv2_bound :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ (W : ℝ) (r : Fin 3) (x : Vec3), |cutoff3DDeriv2 W r x| ≤ M2 := by
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_cutoff1D_deriv2_bound
  refine ⟨M2, hM2_nn, fun W r x => ?_⟩
  unfold cutoff3DDeriv2
  rw [abs_mul, Finset.abs_prod]
  have hprod : ∏ j ∈ Finset.univ.erase r, |cutoff1D W (x j)| ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one _ _ (fun _ _ => abs_nonneg _) (fun j _ => abs_cutoff1D_le_one W (x j))
  calc _ ≤ M2 * 1 := mul_le_mul (hM2 W (x r)) hprod
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM2_nn
    _ = M2 := mul_one M2

/-- Helper: coordinate line map `t ↦ update x r t` is smooth with derivative `stdBasis r`. -/
private lemma hasDerivAt_updateVec (x : Vec3) (r : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (WithLp.toLp 2 (Function.update x.ofLp r s) : Vec3)) (stdBasis r) t := by
  have heq : (fun s : ℝ => (WithLp.toLp 2 (Function.update x.ofLp r s) : Vec3)) =
      fun s => WithLp.toLp 2 (Function.update x.ofLp r 0) + s • stdBasis r := by
    funext s; ext j
    by_cases hj : j = r
    · subst hj; simp [stdBasis]
    · simp [stdBasis, hj]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (stdBasis r)).const_add
    (WithLp.toLp 2 (Function.update x.ofLp r 0))

lemma coordDeriv_eq_fderiv {u : Vec3 → ℂ} (hu : ContDiff ℝ 1 u) (r : Fin 3) (x : Vec3) :
    coordDeriv r u x = fderiv ℝ u x (stdBasis r) := by
  unfold coordDeriv
  have hx : WithLp.toLp 2 (Function.update x.ofLp r (x r)) = x := by
    ext j; by_cases hj : j = r <;> simp [hj]
  have hfd : HasFDerivAt u (fderiv ℝ u x) (WithLp.toLp 2 (Function.update x.ofLp r (x r))) := by
    rw [hx]; exact (hu.differentiable (by simp) x).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (x r) (hasDerivAt_updateVec x r (x r))
  exact hcomp.deriv

lemma continuous_coordDeriv {u : Vec3 → ℂ} (hu : ContDiff ℝ 1 u) (r : Fin 3) :
    Continuous (coordDeriv r u) := by
  have heq : coordDeriv r u = fun x => fderiv ℝ u x (stdBasis r) := funext (coordDeriv_eq_fderiv hu r)
  rw [heq]
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

lemma contDiff_coordDeriv {u : Vec3 → ℂ} (hu : ContDiff ℝ 2 u) (r : Fin 3) :
    ContDiff ℝ 1 (coordDeriv r u) := by
  have heq : coordDeriv r u = fun x => fderiv ℝ u x (stdBasis r) :=
    funext (coordDeriv_eq_fderiv (hu.of_le (by norm_num)) r)
  rw [heq]
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_coordDeriv2 {u : Vec3 → ℂ} (hu : ContDiff ℝ 2 u) (r : Fin 3) :
    Continuous (coordDeriv2 r u) :=
  continuous_coordDeriv (contDiff_coordDeriv hu r) r

lemma continuous_oneSubLapCutoff (W : ℝ) {u : Vec3 → ℂ} (hu : ContDiff ℝ 2 u) :
    Continuous (oneSubLapCutoff W u) := by
  have hc0 : Continuous (cutoff3D W) :=
    continuous_finsetProd _ fun r _ =>
      (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)
  have hc1 : ∀ r : Fin 3, Continuous (cutoff3DDeriv W r) := fun r => by
    unfold cutoff3DDeriv
    exact (((contDiff_cutoff1D W).continuous_deriv (by simp)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
      (continuous_finsetProd _ fun j _ =>
        (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))
  have hc2 : ∀ r : Fin 3, Continuous (cutoff3DDeriv2 W r) := fun r => by
    unfold cutoff3DDeriv2
    have hcd2 : Continuous (deriv (deriv (cutoff1D W))) :=
      (contDiff_deriv_of_infty (contDiff_cutoff1D W) 2).continuous_deriv (by norm_num)
    exact (hcd2.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
      (continuous_finsetProd _ fun j _ =>
        (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))
  unfold oneSubLapCutoff
  refine (Complex.continuous_ofReal.comp hc0).mul hu.continuous |>.sub ?_
  refine continuous_finsetSum _ fun r _ => ?_
  exact (((Complex.continuous_ofReal.comp (hc2 r)).mul hu.continuous).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp (hc1 r))).mul
      (continuous_coordDeriv (hu.of_le (by norm_num)) r))).add
    ((Complex.continuous_ofReal.comp hc0).mul (continuous_coordDeriv2 hu r))

/-- 1D double integration by parts on `[-W/2, W/2]` for a `C²` function vanishing with its
derivative at `±W/2`. -/
lemma fourierCoeffOn_deriv2_of_vanish {W : ℝ} (hW : 0 < W) {f f' f'' : ℝ → ℂ}
    (hf1 : ∀ t, HasDerivAt f (f' t) t) (hf2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hf'' : Continuous f'')
    (h0l : f (-W / 2) = 0) (h0r : f (W / 2) = 0)
    (h1l : f' (-W / 2) = 0) (h1r : f' (W / 2) = 0) (n : ℤ) :
    let hlt : -W / 2 < W / 2 := by linarith
    fourierCoeffOn hlt f'' n = -(((2 * π / W) ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * fourierCoeffOn hlt f n := by
  intro hlt
  have hsubC : ((W / 2 : ℝ) : ℂ) - ((-W / 2 : ℝ) : ℂ) = (W : ℂ) := by push_cast; ring
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul]
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf2 t) (hf''.intervalIntegrable _ _),
      h1r, h1l, sub_self, smul_zero]
  · have hcf' : Continuous f' := continuous_iff_continuousAt.2 fun t => (hf2 t).continuousAt
    have h1 := fourierCoeffOn_of_hasDerivAt hlt hn (fun t _ => hf1 t) (hcf'.intervalIntegrable _ _)
    have h2 := fourierCoeffOn_of_hasDerivAt hlt hn (fun t _ => hf2 t) (hf''.intervalIntegrable _ _)
    rw [h0r, h0l, sub_self, mul_zero, zero_sub, hsubC] at h1
    rw [h1r, h1l, sub_self, mul_zero, zero_sub, hsubC] at h2
    have hne1 : (-2 * (π : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hnC
    have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
    have hstep1 : fourierCoeffOn hlt f' n = (2 * (π : ℂ) * Complex.I * (n : ℂ) / (W : ℂ)) * fourierCoeffOn hlt f n := by
      rw [h1]; field_simp [hne1, hWne]
    have hstep2 : fourierCoeffOn hlt f'' n = (2 * (π : ℂ) * Complex.I * (n : ℂ) / (W : ℂ)) * fourierCoeffOn hlt f' n := by
      rw [h2]; field_simp [hne1, hWne]
    rw [hstep2, hstep1]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hWne]
    ring_nf
    rw [hI2]
    ring

/-- **3D integration by parts**:
`sobolevWeight W n * fourier3DCoeff W (χ_W u) n = fourier3DCoeff W ((1 - Δ)(χ_W u)) n`. -/
theorem fourier3DCoeff_oneSubLapCutoff {W : ℝ} (hW : 0 < W) {u : Vec3 → ℂ} (hu : ContDiff ℝ 2 u)
    (n : Fin 3 → ℤ) :
    ((sobolevWeight W n : ℝ) : ℂ) * fourier3DCoeff W (fun x => (cutoff3D W x : ℂ) * u x) n =
      fourier3DCoeff W (oneSubLapCutoff W u) n := by
  have hlt : -W / 2 < W / 2 := by linarith
  have hsub : W / 2 - (-W / 2) = W := by ring
  let v : Vec3 → ℂ := fun x => (cutoff3D W x : ℂ) * u x
  have hv_cont : Continuous v :=
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun r _ =>
      (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))).mul hu.continuous
  let d2v : Fin 3 → Vec3 → ℂ := fun r x =>
    (cutoff3DDeriv2 W r x : ℂ) * u x +
      2 * (cutoff3DDeriv W r x : ℂ) * coordDeriv r u x +
      (cutoff3D W x : ℂ) * coordDeriv2 r u x
  have hd2v_cont : ∀ r : Fin 3, Continuous (d2v r) := fun r => by
    have hc0 : Continuous (cutoff3D W) :=
      continuous_finsetProd _ fun j _ =>
        (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)
    have hc1 : Continuous (cutoff3DDeriv W r) :=
      (((contDiff_cutoff1D W).continuous_deriv (by simp)).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
        (continuous_finsetProd _ fun j _ =>
          (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))
    have hc2 : Continuous (cutoff3DDeriv2 W r) :=
      (((contDiff_deriv_of_infty (contDiff_cutoff1D W) 2).continuous_deriv (by norm_num)).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
        (continuous_finsetProd _ fun j _ =>
          (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))
    exact (((Complex.continuous_ofReal.comp hc2).mul hu.continuous).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp hc1)).mul
        (continuous_coordDeriv (hu.of_le (by norm_num)) r))).add
      ((Complex.continuous_ofReal.comp hc0).mul (continuous_coordDeriv2 hu r))
  -- Prove for each axis `r : Fin 3`: `fourier3DCoeff W (d2v r) n = -((2π/W)² (n r)²) * fourier3DCoeff W v n`.
  have haxis : ∀ r : Fin 3,
      fourier3DCoeff W (d2v r) n = -(((2 * π / W) ^ 2 * (n r : ℝ) ^ 2 : ℝ) : ℂ) * fourier3DCoeff W v n := by
    -- Helper: for any `x : Vec3` and axis `r`, the 1D slice `t ↦ v (update x r t)` has derivatives
    -- given by the product rule and vanishes with its first derivative at `±W/2`.
    have h1d_ibp : ∀ (r : Fin 3) (x : Vec3),
        fourierCoeffOn hlt (fun t => d2v r (WithLp.toLp 2 (Function.update x.ofLp r t))) (n r) =
          -(((2 * π / W) ^ 2 * (n r : ℝ) ^ 2 : ℝ) : ℂ) *
            fourierCoeffOn hlt (fun t => v (WithLp.toLp 2 (Function.update x.ofLp r t))) (n r) := fun r x => by
      let c_other : ℝ := ∏ j ∈ Finset.univ.erase r, cutoff1D W (x j)
      let f : ℝ → ℂ := fun t => v (WithLp.toLp 2 (Function.update x.ofLp r t))
      let f' : ℝ → ℂ := fun t =>
        (cutoff3DDeriv W r (WithLp.toLp 2 (Function.update x.ofLp r t)) : ℂ) *
          u (WithLp.toLp 2 (Function.update x.ofLp r t)) +
        (cutoff3D W (WithLp.toLp 2 (Function.update x.ofLp r t)) : ℂ) *
          coordDeriv r u (WithLp.toLp 2 (Function.update x.ofLp r t))
      let f'' : ℝ → ℂ := fun t => d2v r (WithLp.toLp 2 (Function.update x.ofLp r t))
      have hupd_prod : ∀ t : ℝ,
          ∏ j ∈ Finset.univ.erase r, cutoff1D W ((WithLp.toLp 2 (Function.update x.ofLp r t) : Vec3) j) = c_other := fun t => by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ r := Finset.ne_of_mem_erase hj
        simp [hne]
      have hcut0 : ∀ t : ℝ, cutoff3D W (WithLp.toLp 2 (Function.update x.ofLp r t)) =
          cutoff1D W t * c_other := fun t => by
        unfold cutoff3D
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [Function.update_self]
        rw [hupd_prod t]
      have hcut1 : ∀ t : ℝ, cutoff3DDeriv W r (WithLp.toLp 2 (Function.update x.ofLp r t)) =
          deriv (cutoff1D W) t * c_other := fun t => by
        unfold cutoff3DDeriv
        simp only [Function.update_self]
        rw [hupd_prod t]
      have hcut2 : ∀ t : ℝ, cutoff3DDeriv2 W r (WithLp.toLp 2 (Function.update x.ofLp r t)) =
          deriv (deriv (cutoff1D W)) t * c_other := fun t => by
        unfold cutoff3DDeriv2
        simp only [Function.update_self]
        rw [hupd_prod t]
      have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u := hu.of_le (by norm_num)
      have hu_d1 : ∀ t : ℝ, HasDerivAt (fun s => u (WithLp.toLp 2 (Function.update x.ofLp r s)))
          (coordDeriv r u (WithLp.toLp 2 (Function.update x.ofLp r t))) t := fun t => by
        rw [coordDeriv_eq_fderiv hu1]
        exact (hu1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_updateVec x r t)
      have hu_d2 : ∀ t : ℝ, HasDerivAt (fun s => coordDeriv r u (WithLp.toLp 2 (Function.update x.ofLp r s)))
          (coordDeriv2 r u (WithLp.toLp 2 (Function.update x.ofLp r t))) t := fun t => by
        have hcd := contDiff_coordDeriv hu r
        change HasDerivAt _ (coordDeriv r (coordDeriv r u) _) t
        rw [coordDeriv_eq_fderiv hcd]
        exact (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_updateVec x r t)
      have hc_d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((cutoff1D W s * c_other : ℝ) : ℂ))
          (((deriv (cutoff1D W) t * c_other : ℝ) : ℂ)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => cutoff1D W s * c_other) (deriv (cutoff1D W) t * c_other) t :=
          ((contDiff_cutoff1D W).differentiable (by simp) t).hasDerivAt.mul_const c_other
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      have hc_d2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((deriv (cutoff1D W) s * c_other : ℝ) : ℂ))
          (((deriv (deriv (cutoff1D W)) t * c_other : ℝ) : ℂ)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => deriv (cutoff1D W) s * c_other)
            (deriv (deriv (cutoff1D W)) t * c_other) t :=
          ((contDiff_deriv_of_infty (contDiff_cutoff1D W) 2).differentiable (by norm_num) t).hasDerivAt.mul_const c_other
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      have hf1 : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
        have hfeq : f = fun s => ((cutoff1D W s * c_other : ℝ) : ℂ) * u (WithLp.toLp 2 (Function.update x.ofLp r s)) :=
          funext fun s => by dsimp only [f, v]; rw [hcut0 s]
        rw [hfeq]
        convert (hc_d1 t).mul (hu_d1 t) using 1
        dsimp only [f']; rw [hcut0 t, hcut1 t]
      have hf2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
        have hfeq : f' = fun s =>
            ((deriv (cutoff1D W) s * c_other : ℝ) : ℂ) * u (WithLp.toLp 2 (Function.update x.ofLp r s)) +
            ((cutoff1D W s * c_other : ℝ) : ℂ) * coordDeriv r u (WithLp.toLp 2 (Function.update x.ofLp r s)) :=
          funext fun s => by dsimp only [f']; rw [hcut0 s, hcut1 s]
        rw [hfeq]
        convert ((hc_d2 t).mul (hu_d1 t)).add ((hc_d1 t).mul (hu_d2 t)) using 1
        dsimp only [f'', d2v]; rw [hcut0 t, hcut1 t, hcut2 t]; ring
      have hf''_cont : Continuous f'' :=
        (hd2v_cont r).comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun j => by
            by_cases hj : j = r
            · subst hj
              have : (fun a : ℝ => Function.update x.ofLp j a j) = id := funext fun a => Function.update_self j a x.ofLp
              rw [this]; exact continuous_id
            · have : (fun a : ℝ => Function.update x.ofLp r a j) = fun _ => x.ofLp j :=
                funext fun a => Function.update_of_ne hj a x.ofLp
              rw [this]; exact continuous_const))
      have h0l : f (-W / 2) = 0 := by
        dsimp only [f, v]; rw [hcut0, cutoff1D_eq_zero_of_le_neg_half le_rfl]; simp
      have h0r : f (W / 2) = 0 := by
        dsimp only [f, v]; rw [hcut0, cutoff1D_eq_zero_of_half_le le_rfl]; simp
      have h1l : f' (-W / 2) = 0 := by
        dsimp only [f']; rw [hcut0, hcut1, cutoff1D_eq_zero_of_le_neg_half le_rfl,
          deriv_cutoff1D_eq_zero_of_le_neg_half le_rfl]; simp
      have h1r : f' (W / 2) = 0 := by
        dsimp only [f']; rw [hcut0, hcut1, cutoff1D_eq_zero_of_half_le le_rfl,
          deriv_cutoff1D_eq_zero_of_half_le le_rfl]; simp
      exact fourierCoeffOn_deriv2_of_vanish hW hf1 hf2 hf''_cont h0l h0r h1l h1r (n r)
    have hfc_const_mul : ∀ (c : ℂ) (f : ℝ → ℂ) (k : ℤ),
        fourierCoeffOn hlt (fun t => c * f t) k = c * fourierCoeffOn hlt f k := fun c f k => by
      rw [fourierCoeffOn_symm_eq hW, fourierCoeffOn_symm_eq hW, mul_left_comm c ((W⁻¹ : ℝ) : ℂ)]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    intro r
    -- Rewrite `fourier3DCoeff W (d2v r) n` and `fourier3DCoeff W v n` via `fourier3DCoeff_eq_iterated`
    -- and apply `h1d_ibp` to axis `r = 0, 1, 2`!
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
      rcases r with ⟨_ | _ | _ | _, h⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · omega
    rcases hr with rfl | rfl | rfl
    · -- Axis 0: swap `x0` to innermost via `setIntegral_closedCenteredCube_eq_iterated`?
      -- Even simpler: integrate in `x0` inside `fourier3DCoeff_eq_iterated` after Fubini!
      have hFub : ∀ (h : Vec3 → ℂ), Continuous h →
          fourier3DCoeff W h n =
            fourierCoeffOn hlt (fun x1 =>
              fourierCoeffOn hlt (fun x2 =>
                fourierCoeffOn hlt (fun x0 => h (WithLp.toLp 2 ![x0, x1, x2])) (n 0)) (n 2)) (n 1) := by
        intro h hh
        let hrot : Vec3 → ℂ := fun x => h (WithLp.toLp 2 ![x 2, x 0, x 1])
        have hrot_cont : Continuous hrot :=
          hh.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
            fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _))
        let nrot : Fin 3 → ℤ := ![n 1, n 2, n 0]
        have hrot_eq : fourier3DCoeff W h n = fourier3DCoeff W hrot nrot := by
          unfold fourier3DCoeff
          congr 1
          let σ : Vec3 ≃ᵐ Vec3 :=
            (vecMeasurableEquivPi 3).trans
              ((MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ)
                ({ toFun := ![2, 0, 1], invFun := ![1, 2, 0],
                   left_inv := fun i => by fin_cases i <;> rfl,
                   right_inv := fun i => by fin_cases i <;> rfl } : Equiv.Perm (Fin 3))).trans
                (vecMeasurableEquivPi 3).symm)
          have hσ_mp : MeasurePreserving σ volume volume :=
            (measurePreserving_vecMeasurableEquivPi 3).symm.comp
              ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 => (volume : Measure ℝ)) _).comp
                (measurePreserving_vecMeasurableEquivPi 3))
          have hσ_coords : ∀ x : Vec3, (σ x) 0 = x 1 ∧ (σ x) 1 = x 2 ∧ (σ x) 2 = x 0 := fun _ =>
            ⟨rfl, rfl, rfl⟩
          have hσ_cube : closedCenteredCube W = σ ⁻¹' closedCenteredCube W := by
            ext x
            obtain ⟨hx0, hx1, hx2⟩ := hσ_coords x
            simp only [closedCenteredCube, Set.mem_ofPred_eq, Set.mem_preimage]
            constructor
            · intro hx i; fin_cases i
              · simpa [hx0] using hx 1
              · simpa [hx1] using hx 2
              · simpa [hx2] using hx 0
            · intro hx i; fin_cases i
              · simpa [hx2] using hx 2
              · simpa [hx0] using hx 0
              · simpa [hx1] using hx 1
          conv_lhs => rw [hσ_cube]
          have hcongr : ∀ x : Vec3, fourier3DMode W (-n) x * h x =
              (fun y => fourier3DMode W (-nrot) y * hrot y) (σ x) := fun x => by
            obtain ⟨hx0, hx1, hx2⟩ := hσ_coords x
            dsimp only
            have hrot_x : hrot (σ x) = h x := by
              dsimp only [hrot]; congr 1; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
            rw [hrot_x]
            congr 1
            simp only [fourier3DMode, Fin.prod_univ_three, Pi.neg_apply, nrot,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2]
            ring
          simp_rw [hcongr]
          exact hσ_mp.setIntegral_preimage_emb σ.measurableEmbedding
            (fun y => fourier3DMode W (-nrot) y * hrot y) (closedCenteredCube W)
        rw [hrot_eq, fourier3DCoeff_eq_iterated hW hrot_cont nrot]
        simp only [nrot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hrot]
      rw [hFub (d2v 0) (hd2v_cont 0), hFub v hv_cont]
      have h0 : ∀ x1 x2 : ℝ,
          fourierCoeffOn hlt (fun x0 => d2v 0 (WithLp.toLp 2 ![x0, x1, x2])) (n 0) =
            -(((2 * π / W) ^ 2 * (n 0 : ℝ) ^ 2 : ℝ) : ℂ) *
              fourierCoeffOn hlt (fun x0 => v (WithLp.toLp 2 ![x0, x1, x2])) (n 0) := fun x1 x2 => by
        have h := h1d_ibp 0 (WithLp.toLp 2 ![0, x1, x2])
        have heq1 : (fun t => d2v 0 (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, x1, x2] : Vec3).ofLp 0 t))) =
            fun t => d2v 0 (WithLp.toLp 2 ![t, x1, x2]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : (fun t => v (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, x1, x2] : Vec3).ofLp 0 t))) =
            fun t => v (WithLp.toLp 2 ![t, x1, x2]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        rwa [heq1, heq2] at h
      simp_rw [h0, hfc_const_mul]
    · -- Axis 1: swap `x1` to innermost via coordinate permutation `(x0, x1, x2) ↦ (x0, x2, x1)`.
      have hFub : ∀ (h : Vec3 → ℂ), Continuous h →
          fourier3DCoeff W h n =
            fourierCoeffOn hlt (fun x0 =>
              fourierCoeffOn hlt (fun x2 =>
                fourierCoeffOn hlt (fun x1 => h (WithLp.toLp 2 ![x0, x1, x2])) (n 1)) (n 2)) (n 0) := by
        intro h hh
        let hsw : Vec3 → ℂ := fun x => h (WithLp.toLp 2 ![x 0, x 2, x 1])
        have hsw_cont : Continuous hsw :=
          hh.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
            fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _))
        let nsw : Fin 3 → ℤ := ![n 0, n 2, n 1]
        have hsw_eq : fourier3DCoeff W h n = fourier3DCoeff W hsw nsw := by
          unfold fourier3DCoeff
          congr 1
          let σ : Vec3 ≃ᵐ Vec3 :=
            (vecMeasurableEquivPi 3).trans
              ((MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ)
                (Equiv.swap (1 : Fin 3) (2 : Fin 3))).trans
                (vecMeasurableEquivPi 3).symm)
          have hσ_mp : MeasurePreserving σ volume volume :=
            (measurePreserving_vecMeasurableEquivPi 3).symm.comp
              ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 => (volume : Measure ℝ)) _).comp
                (measurePreserving_vecMeasurableEquivPi 3))
          have hσ_coords : ∀ x : Vec3, (σ x) 0 = x 0 ∧ (σ x) 1 = x 2 ∧ (σ x) 2 = x 1 := fun _ =>
            ⟨rfl, rfl, rfl⟩
          have hσ_cube : closedCenteredCube W = σ ⁻¹' closedCenteredCube W := by
            ext x
            obtain ⟨hx0, hx1, hx2⟩ := hσ_coords x
            simp only [closedCenteredCube, Set.mem_ofPred_eq, Set.mem_preimage]
            constructor
            · intro hx i; fin_cases i
              · simpa [hx0] using hx 0
              · simpa [hx1] using hx 2
              · simpa [hx2] using hx 1
            · intro hx i; fin_cases i
              · simpa [hx0] using hx 0
              · simpa [hx2] using hx 2
              · simpa [hx1] using hx 1
          conv_lhs => rw [hσ_cube]
          have hcongr : ∀ x : Vec3, fourier3DMode W (-n) x * h x =
              (fun y => fourier3DMode W (-nsw) y * hsw y) (σ x) := fun x => by
            obtain ⟨hx0, hx1, hx2⟩ := hσ_coords x
            dsimp only
            have hsw_x : hsw (σ x) = h x := by
              dsimp only [hsw]; congr 1; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
            rw [hsw_x]
            congr 1
            simp only [fourier3DMode, Fin.prod_univ_three, Pi.neg_apply, nsw,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2]
            ring
          simp_rw [hcongr]
          exact hσ_mp.setIntegral_preimage_emb σ.measurableEmbedding
            (fun y => fourier3DMode W (-nsw) y * hsw y) (closedCenteredCube W)
        rw [hsw_eq, fourier3DCoeff_eq_iterated hW hsw_cont nsw]
        simp only [nsw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsw]
      rw [hFub (d2v 1) (hd2v_cont 1), hFub v hv_cont]
      have h1 : ∀ x0 x2 : ℝ,
          fourierCoeffOn hlt (fun x1 => d2v 1 (WithLp.toLp 2 ![x0, x1, x2])) (n 1) =
            -(((2 * π / W) ^ 2 * (n 1 : ℝ) ^ 2 : ℝ) : ℂ) *
              fourierCoeffOn hlt (fun x1 => v (WithLp.toLp 2 ![x0, x1, x2])) (n 1) := fun x0 x2 => by
        have h := h1d_ibp 1 (WithLp.toLp 2 ![x0, 0, x2])
        have heq1 : (fun t => d2v 1 (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, 0, x2] : Vec3).ofLp 1 t))) =
            fun t => d2v 1 (WithLp.toLp 2 ![x0, t, x2]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : (fun t => v (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, 0, x2] : Vec3).ofLp 1 t))) =
            fun t => v (WithLp.toLp 2 ![x0, t, x2]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        rwa [heq1, heq2] at h
      simp_rw [h1, hfc_const_mul]
    · -- Axis 2: already innermost in `fourier3DCoeff_eq_iterated`!
      rw [fourier3DCoeff_eq_iterated hW (hd2v_cont _) n, fourier3DCoeff_eq_iterated hW hv_cont n]
      have h2 : ∀ x0 x1 : ℝ,
          fourierCoeffOn hlt (fun x2 => d2v 2 (WithLp.toLp 2 ![x0, x1, x2])) (n 2) =
            -(((2 * π / W) ^ 2 * (n 2 : ℝ) ^ 2 : ℝ) : ℂ) *
              fourierCoeffOn hlt (fun x2 => v (WithLp.toLp 2 ![x0, x1, x2])) (n 2) := fun x0 x1 => by
        have h := h1d_ibp 2 (WithLp.toLp 2 ![x0, x1, 0])
        have heq1 : (fun t => d2v 2 (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, x1, 0] : Vec3).ofLp 2 t))) =
            fun t => d2v 2 (WithLp.toLp 2 ![x0, x1, t]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : (fun t => v (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, x1, 0] : Vec3).ofLp 2 t))) =
            fun t => v (WithLp.toLp 2 ![x0, x1, t]) := by
          funext t; congr 1; ext i; fin_cases i <;> rfl
        rwa [heq1, heq2] at h
      simp_rw [h2, hfc_const_mul]
  -- Combine `v - ∑ r, d2v r = oneSubLapCutoff W u`!
  have hlin : fourier3DCoeff W (oneSubLapCutoff W u) n =
      fourier3DCoeff W v n - ∑ r : Fin 3, fourier3DCoeff W (d2v r) n := by
    unfold fourier3DCoeff
    rw [← Finset.mul_sum, ← mul_sub]
    congr 1
    have hpt : (fun x => fourier3DMode W (-n) x * oneSubLapCutoff W u x) =
        fun x => fourier3DMode W (-n) x * v x - ∑ r : Fin 3, fourier3DMode W (-n) x * d2v r x := by
      funext x; simp only [oneSubLapCutoff, v, d2v, mul_sub, Finset.mul_sum]
    have hint_v : IntegrableOn (fun x => fourier3DMode W (-n) x * v x) (closedCenteredCube W) volume :=
      ((continuous_fourier3DMode W (-n)).mul hv_cont).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
    have hint_d : ∀ r : Fin 3, IntegrableOn (fun x => fourier3DMode W (-n) x * d2v r x) (closedCenteredCube W) volume :=
      fun r => ((continuous_fourier3DMode W (-n)).mul (hd2v_cont r)).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
    rw [hpt, integral_sub hint_v (integrable_finsetSum _ fun r _ => hint_d r),
      integral_finsetSum _ fun r _ => hint_d r]
  rw [hlin]
  simp_rw [haxis, neg_mul]
  rw [Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
  unfold sobolevWeight
  push_cast
  ring

/-- Helper: 1D pointwise Fourier inversion on `[-W/2, W/2]` for a continuous function vanishing at `±W/2`
with summable Fourier coefficients. -/
private lemma hasSum_fourier1D_of_vanish {W : ℝ} (hW : 0 < W) {f : ℝ → ℂ} (hf : Continuous f)
    (hl : f (-W / 2) = 0) (hr : f (W / 2) = 0)
    (hs : Summable (fourierCoeffOn (by linarith : -W / 2 < W / 2) f))
    {t : ℝ} (ht : t ∈ Set.Icc (-W / 2) (W / 2)) :
    HasSum (fun n : ℤ => fourierCoeffOn (by linarith : -W / 2 < W / 2) f n * fourier1DExp W n t) (f t) := by
  have hlt : -W / 2 < W / 2 := by linarith
  have hsub : W / 2 - (-W / 2) = W := by ring
  have _ : Fact (0 < W) := ⟨hW⟩
  let g : C(AddCircle W, ℂ) :=
    ⟨AddCircle.liftIoc W (-W / 2) f,
      AddCircle.liftIoc_continuous (by rw [show -W / 2 + W = W / 2 by ring, hl, hr])
        (by rw [show -W / 2 + W = W / 2 by ring]; exact hf.continuousOn)⟩
  have hfc : ∀ n : ℤ, fourierCoeff g n = fourierCoeffOn hlt f n := fun n => by
    rw [fourierCoeffOn_symm_eq hW f n, fourierCoeff_eq_intervalIntegral g n (-W / 2)]
    simp only [one_div, show -W / 2 + W = W / 2 by ring, smul_eq_mul, Complex.real_smul]
    congr 1
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [fourier1DExp_eq_fourier]
    change fourier (-n) (x : AddCircle W) * AddCircle.liftIoc W (-W / 2) f (x : AddCircle W) =
      fourier (-n) (x : AddCircle W) * f x
    rw [AddCircle.liftIoc_coe_apply (by rw [show -W / 2 + W = W / 2 by ring]; exact hx)]
  have hs' : Summable (fourierCoeff g) := hs.congr fun n => (hfc n).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hs' (t : AddCircle W)
  have hgt : g (t : AddCircle W) = f t := by
    by_cases htl : t = -W / 2
    · subst htl
      have heq : ((-W / 2 : ℝ) : AddCircle W) = ((W / 2 : ℝ) : AddCircle W) := by
        simpa [show -W / 2 + W = W / 2 by ring] using (AddCircle.coe_add_period W (-W / 2)).symm
      rw [heq]
      change AddCircle.liftIoc W (-W / 2) f ((W / 2 : ℝ) : AddCircle W) = f (-W / 2)
      rw [AddCircle.liftIoc_coe_apply (by rw [show -W / 2 + W = W / 2 by ring]; exact ⟨hlt, le_rfl⟩), hr, hl]
    · have hmem : t ∈ Set.Ioc (-W / 2) (-W / 2 + W) := by
        rw [show -W / 2 + W = W / 2 by ring]
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm htl), ht.2⟩
      exact AddCircle.liftIoc_coe_apply hmem
  rw [hgt] at hpt
  refine hpt.congr_fun fun n => ?_
  rw [hfc n, smul_eq_mul, fourier1DExp_eq_fourier]

/-- **3D pointwise Fourier inversion** for `χ_W u` (`u ∈ C²(ℝ³; ℂ)`):
for every `x ∈ closedCenteredCube W`,
`HasSum (fun n : ℤ³ => (sobolevWeight W n)⁻¹ * fourier3DCoeff W (oneSubLapCutoff W u) n * fourier3DMode W n x) ((cutoff3D W x : ℂ) * u x)`. -/
theorem hasSum_fourier3D_cutoff_mul {W : ℝ} (hW : 0 < W) {u : Vec3 → ℂ} (hu : ContDiff ℝ 2 u)
    {x : Vec3} (hx : x ∈ closedCenteredCube W) :
    HasSum (fun n : Fin 3 → ℤ =>
        (((sobolevWeight W n)⁻¹ : ℝ) : ℂ) * fourier3DCoeff W (oneSubLapCutoff W u) n * fourier3DMode W n x)
      ((cutoff3D W x : ℂ) * u x) := by
  have hlt : -W / 2 < W / 2 := by linarith
  have hsub : W / 2 - (-W / 2) = W := by ring
  let v : Vec3 → ℂ := fun y => (cutoff3D W y : ℂ) * u y
  have hv_cont : Continuous v :=
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun r _ =>
      (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))).mul hu.continuous
  -- First show `fourier3DCoeff W v` is absolutely summable over `ℤ³` via Cauchy–Schwarz + Parseval!
  have hcoeff_eq : ∀ n : Fin 3 → ℤ,
      fourier3DCoeff W v n =
        (((sobolevWeight W n)⁻¹ : ℝ) : ℂ) * fourier3DCoeff W (oneSubLapCutoff W u) n := fun n => by
    rw [← fourier3DCoeff_oneSubLapCutoff hW hu n, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sobolevWeight_pos W n).ne', Complex.ofReal_one, one_mul]
  have hsumm_norm : Summable fun n : Fin 3 → ℤ => ‖fourier3DCoeff W v n‖ := by
    have hs1 := summable_sobolevWeight_inv_sq hW
    have hs2 := (hasSum_sq_fourier3DCoeff hW (continuous_oneSubLapCutoff W hu)).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((hs1.add hs2).mul_left (1 / 2))
    rw [hcoeff_eq n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le)]
    nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖fourier3DCoeff W (oneSubLapCutoff W u) n‖)]
  -- Also prove summability of the 1D slices along axes 0, 1, 2 to apply `hasSum_fourier1D_of_vanish` 3 times!
  -- Actually, since `fourier3DCoeff W v` is absolutely summable, the 3D Fourier series
  -- `S(y) := ∑' n, fourier3DCoeff W v n * fourier3DMode W n y` is continuous on `ℝ³`, and we only need
  -- to check `S = v` on `closedCenteredCube W` by showing `S - v` has all 3D Fourier coefficients `0`
  -- (and using 3× 1D `hasSum_fourier1D_of_vanish` with zero coefficients, which is TRIVIALLY summable!).
  have hsumm_S : ∀ y : Vec3, Summable fun n : Fin 3 → ℤ => fourier3DCoeff W v n * fourier3DMode W n y := fun y =>
    Summable.of_norm (hsumm_norm.congr fun n => by rw [norm_mul, norm_fourier3DMode, mul_one])
  let S : Vec3 → ℂ := fun y => ∑' n : Fin 3 → ℤ, fourier3DCoeff W v n * fourier3DMode W n y
  have hS_cont : Continuous S :=
    continuous_tsum (fun n => continuous_const.mul (continuous_fourier3DMode W n)) hsumm_norm
      (fun n y => by rw [norm_mul, norm_fourier3DMode, mul_one])
  -- Show `S` vanishes on the boundary of `closedCenteredCube W` (or better: check `S` is `W`-periodic
  -- in each coordinate, so `S - v` is `W`-periodic when restricted to `Icc (-W/2) (W/2)` with equal endpoints!).
  have hS_per : ∀ (y : Vec3) (r : Fin 3),
      S (WithLp.toLp 2 (Function.update y.ofLp r (W / 2))) =
        S (WithLp.toLp 2 (Function.update y.ofLp r (-W / 2))) := fun y r => by
    unfold S
    refine tsum_congr fun n => ?_
    congr 1
    unfold fourier3DMode
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = r
    · subst hj
      simp only [Function.update_self, fourier1DExp_eq_fourier]
      have hper : ((W / 2 : ℝ) : AddCircle W) = ((-W / 2 : ℝ) : AddCircle W) := by
        simpa [show -W / 2 + W = W / 2 by ring] using (AddCircle.coe_add_period W (-W / 2))
      rw [hper]
    · simp [hj]
  -- Compute `fourier3DCoeff W S m = fourier3DCoeff W v m` for every `m : Fin 3 → ℤ`.
  have hS_coeff : ∀ m : Fin 3 → ℤ, fourier3DCoeff W S m = fourier3DCoeff W v m := fun m => by
    conv_lhs => unfold fourier3DCoeff
    have hswap : ∫ y in closedCenteredCube W, fourier3DMode W (-m) y * S y =
        ∑' n : Fin 3 → ℤ, ∫ y in closedCenteredCube W,
          fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y) := by
      have hterm_eq : ∀ y : Vec3, fourier3DMode W (-m) y * S y =
          ∑' n : Fin 3 → ℤ, fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y) := fun y => by
        dsimp only [S]
        rw [← tsum_mul_left]
      simp_rw [hterm_eq]
      have hvol_fin : volume (closedCenteredCube W) < ⊤ :=
        (isCompact_closedCenteredCube W).measure_lt_top
      have hdom : Summable fun n : Fin 3 → ℤ => ∫ y in closedCenteredCube W,
          ‖fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y)‖ := by
        have hconst : ∀ n : Fin 3 → ℤ, ∫ y in closedCenteredCube W,
            ‖fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y)‖ =
            (volume.real (closedCenteredCube W)) * ‖fourier3DCoeff W v n‖ := fun n => by
          have hpt : (fun y => ‖fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y)‖) =
              fun _ => ‖fourier3DCoeff W v n‖ := funext fun y => by
            rw [norm_mul, norm_mul, norm_fourier3DMode, norm_fourier3DMode, one_mul, mul_one]
          rw [hpt, setIntegral_const, smul_eq_mul]
        simp_rw [hconst]
        exact hsumm_norm.mul_left _
      exact (integral_tsum_of_summable_integral_norm
        (fun n => ((continuous_fourier3DMode W (-m)).mul
          (continuous_const.mul (continuous_fourier3DMode W n))).continuousOn.integrableOn_compact
          (isCompact_closedCenteredCube W))
        hdom).symm
    rw [hswap, ← tsum_mul_left]
    -- Evaluate each orthogonality integral `W⁻³ ∫ e_{-m}(y) e_n(y) dy = δ_{m, n}`!
    have horth : ∀ n : Fin 3 → ℤ,
        ((W⁻¹ ^ 3 : ℝ) : ℂ) * ∫ y in closedCenteredCube W,
          fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y) =
        if n = m then fourier3DCoeff W v m else 0 := fun n => by
      have _ : Fact (0 < W) := ⟨hW⟩
      have hpull : ∫ y in closedCenteredCube W,
            fourier3DMode W (-m) y * (fourier3DCoeff W v n * fourier3DMode W n y) =
          fourier3DCoeff W v n * ∫ y in closedCenteredCube W, fourier3DMode W (n - m) y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_closedCenteredCube W) fun y _ => ?_
        have hprod : fourier3DMode W (-m) y * fourier3DMode W n y = fourier3DMode W (n - m) y := by
          unfold fourier3DMode
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [fourier1DExp_eq_fourier, fourier1DExp_eq_fourier, fourier1DExp_eq_fourier,
            Pi.neg_apply, Pi.sub_apply, sub_eq_neg_add, fourier_add]
        rw [← hprod]; ring
      rw [hpull, setIntegral_closedCenteredCube_eq_iterated hW (continuous_fourier3DMode W (n - m))]
      have h1d_orth : ∀ k : ℤ, ∫ t in (-W / 2)..(W / 2), fourier1DExp W k t =
          if k = 0 then (W : ℂ) else 0 := fun k => by
        have hfc := congrFun (fourierCoeff_fourier (T := W) k) 0
        rw [fourierCoeff_eq_intervalIntegral _ 0 (-W / 2)] at hfc
        simp only [neg_zero, fourier_zero, one_smul,
          show -W / 2 + W = W / 2 by ring, Pi.single_apply, one_div, Complex.real_smul,
          Complex.ofReal_inv] at hfc
        have hrew : (fun t : ℝ => fourier1DExp W k t) =
            fun t : ℝ => fourier (T := W) k (t : AddCircle W) :=
          funext (fourier1DExp_eq_fourier k)
        rw [hrew]
        have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
        have hmul := congrArg (fun z : ℂ => (W : ℂ) * z) hfc
        simp only [← mul_assoc, mul_inv_cancel₀ hWne, one_mul] at hmul
        rw [hmul]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      have hiter : ∫ x0 in (-W / 2)..(W / 2), ∫ x1 in (-W / 2)..(W / 2), ∫ x2 in (-W / 2)..(W / 2),
            fourier3DMode W (n - m) (WithLp.toLp 2 ![x0, x1, x2]) =
          ∏ r : Fin 3, (if n r - m r = 0 then (W : ℂ) else 0) := by
        simp only [fourier3DMode, Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        simp_rw [intervalIntegral.integral_const_mul, h1d_orth, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul, h1d_orth, intervalIntegral.integral_mul_const]
        rw [h1d_orth]
      rw [hiter]
      by_cases hnm : n = m
      · subst hnm
        have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
        simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; field_simp [hWne]
      · have hex : ∃ r : Fin 3, n r - m r ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnm (funext fun r => sub_eq_zero.1 (hall r))
        rcases hex with ⟨r, hr⟩
        have hprod0 : (∏ j : Fin 3, if n j - m j = 0 then (W : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        simp [hnm, hprod0]
    simp_rw [horth]
    rw [tsum_ite_eq]
  -- Deduce `S x = v x` for ALL `x ∈ closedCenteredCube W` by 3× 1D uniqueness of zero Fourier series!
  let D : Vec3 → ℂ := fun y => S y - v y
  have hD_cont : Continuous D := hS_cont.sub hv_cont
  have hD_per : ∀ (y : Vec3) (r : Fin 3),
      D (WithLp.toLp 2 (Function.update y.ofLp r (W / 2))) =
        D (WithLp.toLp 2 (Function.update y.ofLp r (-W / 2))) := fun y r => by
    dsimp only [D]
    have hv1 : v (WithLp.toLp 2 (Function.update y.ofLp r (W / 2))) = 0 := by
      dsimp only [v, cutoff3D]
      have h0 : ∏ j : Fin 3, cutoff1D W ((WithLp.toLp 2 (Function.update y.ofLp r (W / 2)) : Vec3) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [cutoff1D_eq_zero_of_half_le le_rfl])
      rw [h0]; simp
    have hv2 : v (WithLp.toLp 2 (Function.update y.ofLp r (-W / 2))) = 0 := by
      dsimp only [v, cutoff3D]
      have h0 : ∏ j : Fin 3, cutoff1D W ((WithLp.toLp 2 (Function.update y.ofLp r (-W / 2)) : Vec3) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [cutoff1D_eq_zero_of_le_neg_half le_rfl])
      rw [h0]; simp
    rw [hS_per y r, hv1, hv2]
  have hD_fc0 : ∀ m : Fin 3 → ℤ, fourier3DCoeff W D m = 0 := fun m => by
    have hsub_fc : fourier3DCoeff W D m = fourier3DCoeff W S m - fourier3DCoeff W v m := by
      unfold fourier3DCoeff
      rw [← mul_sub]
      congr 1
      have hpt : (fun y => fourier3DMode W (-m) y * D y) =
          fun y => fourier3DMode W (-m) y * S y - fourier3DMode W (-m) y * v y :=
        funext fun y => by dsimp only [D]; ring
      have hintS : IntegrableOn (fun y => fourier3DMode W (-m) y * S y) (closedCenteredCube W) volume :=
        ((continuous_fourier3DMode W (-m)).mul hS_cont).continuousOn.integrableOn_compact
          (isCompact_closedCenteredCube W)
      have hintv : IntegrableOn (fun y => fourier3DMode W (-m) y * v y) (closedCenteredCube W) volume :=
        ((continuous_fourier3DMode W (-m)).mul hv_cont).continuousOn.integrableOn_compact
          (isCompact_closedCenteredCube W)
      rw [hpt, integral_sub hintS hintv]
    rw [hsub_fc, hS_coeff m, sub_self]
  -- 1D uniqueness helper: continuous `h` on `[-W/2, W/2]` with `h(W/2) = h(-W/2)` and all `fourierCoeffOn = 0`
  -- vanishes on `[-W/2, W/2]`.
  have h1d_zero : ∀ (h : ℝ → ℂ), Continuous h → h (W / 2) = h (-W / 2) →
      (∀ k : ℤ, fourierCoeffOn hlt h k = 0) →
      ∀ t ∈ Set.Icc (-W / 2) (W / 2), h t = 0 := fun h hh hper hfc0 t ht => by
    have _ : Fact (0 < W) := ⟨hW⟩
    let g : C(AddCircle W, ℂ) :=
      ⟨AddCircle.liftIoc W (-W / 2) h,
        AddCircle.liftIoc_continuous (by rw [show -W / 2 + W = W / 2 by ring, hper])
          (by rw [show -W / 2 + W = W / 2 by ring]; exact hh.continuousOn)⟩
    have hg_fc : ∀ k : ℤ, fourierCoeff g k = 0 := fun k => by
      rw [fourierCoeff_eq_intervalIntegral g k (-W / 2)]
      have h1 := hfc0 k
      rw [fourierCoeffOn_symm_eq hW h k] at h1
      simp only [one_div, show -W / 2 + W = W / 2 by ring, smul_eq_mul, Complex.real_smul] at h1 ⊢
      rw [← h1]
      congr 1
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      rw [fourier1DExp_eq_fourier]
      change fourier (-k) (y : AddCircle W) * AddCircle.liftIoc W (-W / 2) h (y : AddCircle W) =
        fourier (-k) (y : AddCircle W) * h y
      rw [AddCircle.liftIoc_coe_apply (by rw [show -W / 2 + W = W / 2 by ring]; exact hy)]
    have hs0 : Summable (fourierCoeff g) := summable_zero.congr fun k => (hg_fc k).symm
    have hpt := has_pointwise_sum_fourier_series_of_summable hs0 (t : AddCircle W)
    simp only [hg_fc, zero_smul] at hpt
    have hg0 : g (t : AddCircle W) = 0 := hpt.unique hasSum_zero
    by_cases htl : t = -W / 2
    · subst htl
      have heq : ((-W / 2 : ℝ) : AddCircle W) = ((W / 2 : ℝ) : AddCircle W) := by
        simpa [show -W / 2 + W = W / 2 by ring] using (AddCircle.coe_add_period W (-W / 2)).symm
      rw [heq] at hg0
      change AddCircle.liftIoc W (-W / 2) h ((W / 2 : ℝ) : AddCircle W) = 0 at hg0
      rw [AddCircle.liftIoc_coe_apply (by rw [show -W / 2 + W = W / 2 by ring]; exact ⟨hlt, le_rfl⟩), hper] at hg0
      exact hg0
    · have hmem : t ∈ Set.Ioc (-W / 2) (-W / 2 + W) := by
        rw [show -W / 2 + W = W / 2 by ring]
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm htl), ht.2⟩
      rwa [show g (t : AddCircle W) = h t from AddCircle.liftIoc_coe_apply hmem] at hg0
  -- Peel off `n0`, `n1`, `n2` in sequence using `fourier3DCoeff_eq_iterated` + `h1d_zero`!
  have hpeel1 : ∀ (x0 : ℝ), x0 ∈ Set.Icc (-W / 2) (W / 2) → ∀ (n1 n2 : ℤ),
      fourierCoeffOn hlt (fun x1 => fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![x0, x1, x2])) n2) n1 = 0 := by
    intro x0 hx0 n1 n2
    let h0 : ℝ → ℂ := fun t => fourierCoeffOn hlt (fun x1 => fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![t, x1, x2])) n2) n1
    have h0_cont : Continuous h0 := by
      have hc2 : Continuous (fun p : ℝ × ℝ => fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![p.1, p.2, x2])) n2) := by
        have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            fourier1DExp W (-n2) q.2 * D (WithLp.toLp 2 ![q.1.1, q.1.2, q.2])) :=
          ((continuous_fourier1DExp W (-n2)).comp continuous_snd).mul
            (hD_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_fst.comp continuous_fst
              · exact continuous_snd.comp continuous_fst
              · exact continuous_snd)))
        have heq : (fun p : ℝ × ℝ => fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![p.1, p.2, x2])) n2) =
            fun p => ((W⁻¹ : ℝ) : ℂ) * ∫ x2 in (-W / 2)..(W / 2),
              fourier1DExp W (-n2) x2 * D (WithLp.toLp 2 ![p.1, p.2, x2]) :=
          funext fun p => fourierCoeffOn_symm_eq hW _ n2
        rw [heq]; exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _)
      have heq : h0 = fun t => ((W⁻¹ : ℝ) : ℂ) * ∫ x1 in (-W / 2)..(W / 2),
          fourier1DExp W (-n1) x1 * fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![t, x1, x2])) n2 :=
        funext fun t => fourierCoeffOn_symm_eq hW _ n1
      rw [heq]
      exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((continuous_fourier1DExp W (-n1)).comp continuous_snd).mul hc2) _ _)
    have h0_per : h0 (W / 2) = h0 (-W / 2) := by
      dsimp only [h0]
      congr 1; funext x1; congr 1; funext x2
      have hp := hD_per (WithLp.toLp 2 ![0, x1, x2]) 0
      have h1 : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, x1, x2] : Vec3).ofLp 0 (W / 2)) : Vec3) =
          WithLp.toLp 2 ![W / 2, x1, x2] := by ext i; fin_cases i <;> rfl
      have h2 : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, x1, x2] : Vec3).ofLp 0 (-W / 2)) : Vec3) =
          WithLp.toLp 2 ![-W / 2, x1, x2] := by ext i; fin_cases i <;> rfl
      rwa [h1, h2] at hp
    have h0_fc : ∀ n0 : ℤ, fourierCoeffOn hlt h0 n0 = 0 := fun n0 => by
      have h := fourier3DCoeff_eq_iterated hW hD_cont ![n0, n1, n2]
      rw [hD_fc0 ![n0, n1, n2]] at h
      exact h.symm
    exact h1d_zero h0 h0_cont h0_per h0_fc x0 hx0
  have hpeel2 : ∀ (x0 x1 : ℝ), x0 ∈ Set.Icc (-W / 2) (W / 2) → x1 ∈ Set.Icc (-W / 2) (W / 2) →
      ∀ (n2 : ℤ), fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![x0, x1, x2])) n2 = 0 := by
    intro x0 x1 hx0 hx1 n2
    let h1 : ℝ → ℂ := fun t => fourierCoeffOn hlt (fun x2 => D (WithLp.toLp 2 ![x0, t, x2])) n2
    have h1_cont : Continuous h1 := by
      have hcont : Continuous (fun q : ℝ × ℝ =>
          fourier1DExp W (-n2) q.2 * D (WithLp.toLp 2 ![x0, q.1, q.2])) :=
        ((continuous_fourier1DExp W (-n2)).comp continuous_snd).mul
          (hD_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_fst
            · exact continuous_snd)))
      have heq : h1 = fun t => ((W⁻¹ : ℝ) : ℂ) * ∫ x2 in (-W / 2)..(W / 2),
          fourier1DExp W (-n2) x2 * D (WithLp.toLp 2 ![x0, t, x2]) :=
        funext fun t => fourierCoeffOn_symm_eq hW _ n2
      rw [heq]; exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont _ _)
    have h1_per : h1 (W / 2) = h1 (-W / 2) := by
      dsimp only [h1]; congr 1; funext x2
      have hp := hD_per (WithLp.toLp 2 ![x0, 0, x2]) 1
      have ha : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, 0, x2] : Vec3).ofLp 1 (W / 2)) : Vec3) =
          WithLp.toLp 2 ![x0, W / 2, x2] := by ext i; fin_cases i <;> rfl
      have hb : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x0, 0, x2] : Vec3).ofLp 1 (-W / 2)) : Vec3) =
          WithLp.toLp 2 ![x0, -W / 2, x2] := by ext i; fin_cases i <;> rfl
      rwa [ha, hb] at hp
    exact h1d_zero h1 h1_cont h1_per (fun n1 => hpeel1 x0 hx0 n1 n2) x1 hx1
  have hD_x : D x = 0 := by
    have hx' := (mem_closedCenteredCube_iff.1 hx)
    let h2 : ℝ → ℂ := fun t => D (WithLp.toLp 2 ![x 0, x 1, t])
    have h2_cont : Continuous h2 :=
      hD_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id))
    have h2_per : h2 (W / 2) = h2 (-W / 2) := by
      dsimp only [h2]
      have hp := hD_per (WithLp.toLp 2 ![x 0, x 1, 0]) 2
      have ha : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x 0, x 1, 0] : Vec3).ofLp 2 (W / 2)) : Vec3) =
          WithLp.toLp 2 ![x 0, x 1, W / 2] := by ext i; fin_cases i <;> rfl
      have hb : (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x 0, x 1, 0] : Vec3).ofLp 2 (-W / 2)) : Vec3) =
          WithLp.toLp 2 ![x 0, x 1, -W / 2] := by ext i; fin_cases i <;> rfl
      rwa [ha, hb] at hp
    have hz := h1d_zero h2 h2_cont h2_per
      (fun n2 => hpeel2 (x 0) (x 1) (hx' 0) (hx' 1) n2) (x 2) (hx' 2)
    have hxeq : (WithLp.toLp 2 ![x 0, x 1, x 2] : Vec3) = x := by ext i; fin_cases i <;> rfl
    rwa [show h2 (x 2) = D x by dsimp only [h2]; rw [hxeq]] at hz
  have hSv : S x = v x := sub_eq_zero.1 hD_x
  change HasSum _ (v x)
  rw [← hSv]
  refine (hsumm_S x).hasSum.congr_fun fun n => ?_
  rw [hcoeff_eq n]

end Fourier3D

/-! ### Section 4: Bounded Sobolev Embedding `sobolevEmbed` into `C(closedCenteredCube n_e, Vec3C)` -/

section SobolevEmbed

/-- Index type `(Fin 3 → ℤ) × Fin 3` for 3D vector-valued Fourier coefficients. -/
abbrev SobolevIdx := (Fin 3 → ℤ) × Fin 3

/-- Hilbert space `ℓ²(ℤ³ × Fin 3; ℂ)` of weighted Fourier coefficients. -/
abbrev SobolevL2 := lp (fun _ : SobolevIdx => ℂ) 2

lemma sobolevL2_norm_sq_eq (a : SobolevL2) :
    ‖a‖ ^ 2 = ∑' p : SobolevIdx, ‖a p‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.tsum_eq.symm

lemma sobolevL2_summable_norm_sq (a : SobolevL2) :
    Summable fun p : SobolevIdx => ‖a p‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.summable

/-- Pointwise evaluation of the Sobolev Fourier series `∑_n (1 + (2π/W)² |n|²)⁻¹ a(n, i) e_n(x)`. -/
def sobolevEvalVec (W : ℝ) (a : SobolevL2) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i : Fin 3 =>
    ∑' n : Fin 3 → ℤ, (((sobolevWeight W n)⁻¹ : ℝ) : ℂ) * a (n, i) * fourier3DMode W n x

lemma summable_sobolevEval_term {W : ℝ} (hW : 0 < W) (a : SobolevL2) (i : Fin 3) (x : Vec3) :
    Summable fun n : Fin 3 → ℤ =>
      (((sobolevWeight W n)⁻¹ : ℝ) : ℂ) * a (n, i) * fourier3DMode W n x := by
  have hs1 := summable_sobolevWeight_inv_sq hW
  have hs2 : Summable fun n : Fin 3 → ℤ => ‖a (n, i)‖ ^ 2 :=
    (sobolevL2_summable_norm_sq a).comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((hs1.add hs2).mul_left (1 / 2)))
  rw [norm_mul, norm_mul, norm_fourier3DMode, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le)]
  nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖a (n, i)‖)]

lemma norm_sobolevEvalVec_sq_le {W : ℝ} (hW : 0 < W) (a : SobolevL2) (x : Vec3) :
    ‖sobolevEvalVec W a x‖ ^ 2 ≤ sobolevWeightSum W * ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcomp : ∀ i : Fin 3,
      ‖(sobolevEvalVec W a x) i‖ ^ 2 ≤ sobolevWeightSum W * ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 := fun i => by
    have hs1 := summable_sobolevWeight_inv_sq hW
    have hs2 : Summable fun n : Fin 3 → ℤ => ‖a (n, i)‖ ^ 2 :=
      (sobolevL2_summable_norm_sq a).comp_injective (fun _ _ h => (Prod.mk.inj h).1)
    have htr : ‖∑' n : Fin 3 → ℤ, (((sobolevWeight W n)⁻¹ : ℝ) : ℂ) * a (n, i) * fourier3DMode W n x‖ ≤
        ∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a (n, i)‖ := by
      have hsm : Summable fun n : Fin 3 → ℤ => (sobolevWeight W n)⁻¹ * ‖a (n, i)‖ :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg (inv_nonneg.2 (sobolevWeight_pos W _).le) (norm_nonneg _))
          (fun n => by nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖a (n, i)‖)])
          ((hs1.add hs2).mul_left (1 / 2))
      refine (norm_tsum_le_tsum_norm (summable_sobolevEval_term hW a i x).norm).trans ?_
      refine le_of_eq (tsum_congr fun n => ?_)
      rw [norm_mul, norm_mul, norm_fourier3DMode, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le)]
    have hcs : (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ * ‖a (n, i)‖) ^ 2 ≤
        sobolevWeightSum W * ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 := by
      unfold sobolevWeightSum
      have hsm : Summable fun n : Fin 3 → ℤ => (sobolevWeight W n)⁻¹ * ‖a (n, i)‖ :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg (inv_nonneg.2 (sobolevWeight_pos W _).le) (norm_nonneg _))
          (fun n => by nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖a (n, i)‖)])
          ((hs1.add hs2).mul_left (1 / 2))
      have hle_fin : ∀ s : Finset (Fin 3 → ℤ),
          (∑ n ∈ s, (sobolevWeight W n)⁻¹ * ‖a (n, i)‖) ^ 2 ≤
            (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ ^ 2) * ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 := fun s => by
        calc (∑ n ∈ s, (sobolevWeight W n)⁻¹ * ‖a (n, i)‖) ^ 2
            ≤ (∑ n ∈ s, (sobolevWeight W n)⁻¹ ^ 2) * ∑ n ∈ s, ‖a (n, i)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq s _ _
          _ ≤ (∑' n : Fin 3 → ℤ, (sobolevWeight W n)⁻¹ ^ 2) * ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 :=
              mul_le_mul (hs1.sum_le_tsum s fun _ _ => sq_nonneg _)
                (hs2.sum_le_tsum s fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (tsum_nonneg fun _ => sq_nonneg _)
      exact le_of_tendsto (hsm.hasSum.pow 2) (Eventually.of_forall hle_fin)
    exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hcs
  calc ∑ i : Fin 3, ‖(sobolevEvalVec W a x) i‖ ^ 2
      ≤ ∑ i : Fin 3, sobolevWeightSum W * ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = sobolevWeightSum W * ∑ i : Fin 3, ∑' n : Fin 3 → ℤ, ‖a (n, i)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = sobolevWeightSum W * ‖a‖ ^ 2 := by
        congr 1
        rw [sobolevL2_norm_sq_eq]
        have hs_sw : Summable fun q : Fin 3 × (Fin 3 → ℤ) => ‖a (q.2, q.1)‖ ^ 2 :=
          (Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).summable_iff.2 (sobolevL2_summable_norm_sq a)
        have h1 : ∑' p : SobolevIdx, ‖a p‖ ^ 2 = ∑' q : Fin 3 × (Fin 3 → ℤ), ‖a (q.2, q.1)‖ ^ 2 :=
          ((Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).tsum_eq fun p : SobolevIdx => ‖a p‖ ^ 2).symm
        rw [h1, hs_sw.tsum_prod' fun i => (sobolevL2_summable_norm_sq a).comp_injective
          (fun _ _ h => (Prod.mk.inj h).1), tsum_fintype]

lemma continuous_sobolevEvalVec {W : ℝ} (hW : 0 < W) (a : SobolevL2) :
    Continuous (sobolevEvalVec W a) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
  have hs1 := summable_sobolevWeight_inv_sq hW
  have hs2 : Summable fun n : Fin 3 → ℤ => ‖a (n, i)‖ ^ 2 :=
    (sobolevL2_summable_norm_sq a).comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hsm : Summable fun n : Fin 3 → ℤ => (sobolevWeight W n)⁻¹ * ‖a (n, i)‖ :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (inv_nonneg.2 (sobolevWeight_pos W _).le) (norm_nonneg _))
      (fun n => by nlinarith [sq_nonneg ((sobolevWeight W n)⁻¹ - ‖a (n, i)‖)])
      ((hs1.add hs2).mul_left (1 / 2))
  exact continuous_tsum (fun n => continuous_const.mul (continuous_fourier3DMode W n)) hsm fun n x => by
    rw [norm_mul, norm_mul, norm_fourier3DMode, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (sobolevWeight_pos W n).le)]

/-- **Bounded Sobolev embedding** `sobolevEmbed n_e hn : ℓ²(ℤ³ × Fin 3; ℂ) →L[ℂ] C(closedCenteredCube n_e, Vec3C)`
using the padded periodic cube of side `W = n_e + 2`. -/
def sobolevEmbed (n_e : ℝ) (hn : 0 < n_e) :
    SobolevL2 →L[ℂ] C(closedCenteredCube n_e, Vec3C) :=
  have hW : 0 < n_e + 2 := by linarith
  LinearMap.mkContinuous
    { toFun := fun a =>
        ⟨fun x => sobolevEvalVec (n_e + 2) a x.1,
          (continuous_sobolevEvalVec hW a).comp continuous_subtype_val⟩
      map_add' := fun a b => by
        ext x i
        change ∑' n : Fin 3 → ℤ, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * (a (n, i) + b (n, i)) *
            fourier3DMode (n_e + 2) n x.1 =
          (∑' n, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * a (n, i) * fourier3DMode (n_e + 2) n x.1) +
          (∑' n, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * b (n, i) * fourier3DMode (n_e + 2) n x.1)
        rw [← (summable_sobolevEval_term hW a i x.1).tsum_add (summable_sobolevEval_term hW b i x.1)]
        refine tsum_congr fun n => by ring
      map_smul' := fun c a => by
        ext x i
        change ∑' n : Fin 3 → ℤ, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * (c * a (n, i)) *
            fourier3DMode (n_e + 2) n x.1 =
          c * ∑' n, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * a (n, i) * fourier3DMode (n_e + 2) n x.1
        rw [← tsum_mul_left]
        refine tsum_congr fun n => by ring }
    (√(sobolevWeightSum (n_e + 2)))
    fun a => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      intro x
      change ‖sobolevEvalVec (n_e + 2) a x.1‖ ≤ √(sobolevWeightSum (n_e + 2)) * ‖a‖
      have hsq : ‖sobolevEvalVec (n_e + 2) a x.1‖ ^ 2 ≤ (√(sobolevWeightSum (n_e + 2)) * ‖a‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sobolevWeightSum_pos hW).le]
        exact norm_sobolevEvalVec_sq_le hW a x.1
      have hrhs : 0 ≤ √(sobolevWeightSum (n_e + 2)) * ‖a‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (sobolevEvalVec (n_e + 2) a x.1)]

lemma norm_sobolevEmbed_le {n_e : ℝ} (hn : 0 < n_e) :
    ‖sobolevEmbed n_e hn‖ ≤ √(sobolevWeightSum (n_e + 2)) := by
  have hW : 0 < n_e + 2 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun a => ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro x
  change ‖sobolevEvalVec (n_e + 2) a x.1‖ ≤ √(sobolevWeightSum (n_e + 2)) * ‖a‖
  have hsq : ‖sobolevEvalVec (n_e + 2) a x.1‖ ^ 2 ≤ (√(sobolevWeightSum (n_e + 2)) * ‖a‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sobolevWeightSum_pos hW).le]
    exact norm_sobolevEvalVec_sq_le hW a x.1
  have hrhs : 0 ≤ √(sobolevWeightSum (n_e + 2)) * ‖a‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (sobolevEvalVec (n_e + 2) a x.1)]

lemma norm_sobolevEmbed_sq_le {n_e : ℝ} (hn : 0 < n_e) (a : SobolevL2) :
    ‖sobolevEmbed n_e hn a‖ ^ 2 ≤ sobolevWeightSum (n_e + 2) * ‖a‖ ^ 2 := by
  have h1 : ‖sobolevEmbed n_e hn a‖ ≤ √(sobolevWeightSum (n_e + 2)) * ‖a‖ :=
    ((sobolevEmbed n_e hn).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (norm_sobolevEmbed_le hn) (norm_nonneg a))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow, Real.sq_sqrt (sobolevWeightSum_pos (by linarith : 0 < n_e + 2)).le] at hsq

/-- Exact recovery of a smooth vector field `u ∈ C²(ℝ³; ℂ³)` on `closedCenteredCube n_e`
from its `(1 - Δ)(χ_W u)` Fourier coefficients via `sobolevEmbed`. -/
theorem sobolevEmbed_apply_of_contDiff {n_e : ℝ} (hn : 0 < n_e) {u : Vec3 → Vec3C}
    (hu : ∀ i : Fin 3, ContDiff ℝ 2 (fun x => u x i))
    (a : SobolevL2)
    (ha : ∀ (n : Fin 3 → ℤ) (i : Fin 3),
      a (n, i) = fourier3DCoeff (n_e + 2) (oneSubLapCutoff (n_e + 2) (fun x => u x i)) n)
    (x : closedCenteredCube n_e) :
    sobolevEmbed n_e hn a x = u x.1 := by
  have hW : 0 < n_e + 2 := by linarith
  ext i
  change ∑' n : Fin 3 → ℤ, (((sobolevWeight (n_e + 2) n)⁻¹ : ℝ) : ℂ) * a (n, i) *
      fourier3DMode (n_e + 2) n x.1 = u x.1 i
  simp_rw [ha]
  have hmem : x.1 ∈ closedCenteredCube (n_e + 2) := closedCenteredCube_mono (by linarith) x.2
  have hsum := hasSum_fourier3D_cutoff_mul hW (hu i) hmem
  rw [cutoff3D_eq_one_of_mem x.2, Complex.ofReal_one, one_mul] at hsum
  exact hsum.tsum_eq

end SobolevEmbed

/-! ### Section 5: Universal Existence of a `J`-Real Hilbert Basis -/

section RealHilbertBasis

/-- Real subspace of `J`-invariant vectors `{x : ℌ | J x = x}` endowed with the induced real inner product. -/
def realFixedSubspace {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) : Submodule ℝ ℌ where
  carrier := {x : ℌ | J.IsReal x}
  zero_mem' := J.toEquiv.map_zero
  add_mem' := fun hx hy => by
    change J.toEquiv (_ + _) = _
    rw [map_add, hx, hy]
  smul_mem' := fun c x hx => by
    change J.toEquiv (c • x) = c • x
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hx, Complex.coe_smul]

lemma isClosed_realFixedSubspace {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) : IsClosed (realFixedSubspace J : Set ℌ) :=
  isClosed_eq J.toEquiv.continuous continuous_id

/-- For `J`-real vectors `x, y`, `⟪x, y⟫_ℂ` is real (equal to `(⟪x, y⟫_ℂ).re`). -/
lemma inner_eq_ofReal_of_isReal {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {J : Conjugation ℌ} {x y : ℌ} (hx : J.IsReal x) (hy : J.IsReal y) :
    ⟪x, y⟫_ℂ = ((⟪x, y⟫_ℂ).re : ℂ) := by
  have hconj : starRingEnd ℂ ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [inner_conj_symm, ← J.inner_map_map y x, hx, hy]
  have him : (⟪x, y⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

/-- **Universal existence of a `J`-real Hilbert basis** for any complex Hilbert space `ℌ`
equipped with an antiunitary involution `J : Conjugation ℌ`. -/
theorem exists_real_hilbertBasis {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ ℌ), ∀ i : ι, J.IsReal (b i) := by
  classical
  let _ : InnerProductSpace ℝ ℌ := InnerProductSpace.complexToReal
  let R : Submodule ℝ ℌ := realFixedSubspace J
  have _ : CompleteSpace R := (isClosed_realFixedSubspace J).completeSpace_coe
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℝ R
  have horth : Orthonormal ℂ (fun i : ι => ((e i : R) : ℌ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hre : ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ = ((⟪e i, e j⟫_ℝ : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ =
          ⟪((e i : R) : ℌ), ((e j : R) : ℌ)⟫_ℂ := by
        rw [inner_conj_symm, ← J.inner_map_map ((e j : R) : ℌ) ((e i : R) : ℌ), (e i).2, (e j).2]
      exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
    rw [hre, (orthonormal_iff_ite.1 e.orthonormal) i j]
    split_ifs <;> simp
  have hbot : (Submodule.span ℂ (Set.range fun i : ι => ((e i : R) : ℌ)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    -- Decompose `w = x + i y` with `x, y ∈ R`; orthogonality to `e i` over `ℂ` forces `x = y = 0`.
    let x : ℌ := ((1 / 2 : ℝ) : ℂ) • (w + J.toEquiv w)
    let y : ℌ := (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (w - J.toEquiv w)
    have hxR : x ∈ R := by
      change J.toEquiv x = x
      dsimp only [x]
      rw [map_smulₛₗ, Complex.conj_ofReal, map_add, J.involutive, add_comm]
    have hyR : y ∈ R := by
      change J.toEquiv y = y
      dsimp only [y]
      rw [map_smulₛₗ, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
        map_sub, J.involutive]
      rw [← neg_sub w (J.toEquiv w), smul_neg, ← neg_smul]
      congr 1; ring
    have hw_decomp : w = x + Complex.I • y := by
      dsimp only [x, y]
      rw [smul_smul, show Complex.I * (-Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by
        push_cast
        have hI : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
        linear_combination -(1 / 2 : ℂ) * hI]
      rw [← smul_add, show (w + J.toEquiv w) + (w - J.toEquiv w) = (2 : ℂ) • w by
        rw [two_smul]; abel, smul_smul]
      norm_num
    have hwi : ∀ i : ι, ⟪((e i : R) : ℌ), w⟫_ℂ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp hw ((e i : R) : ℌ) (Submodule.subset_span ⟨i, rfl⟩)
    have hxi : ∀ i : ι, ⟪e i, (⟨x, hxR⟩ : R)⟫_ℝ = 0 := fun i => by
      have h1 : ⟪((e i : R) : ℌ), x⟫_ℂ = 0 := by
        dsimp only [x]
        rw [inner_smul_right, inner_add_right, hwi i, zero_add]
        have hJ := J.inner_map_map ((e i : R) : ℌ) w
        rw [(e i).2] at hJ
        rw [hJ, ← inner_conj_symm, hwi i, map_zero, mul_zero]
      exact congrArg Complex.re h1
    have hyi : ∀ i : ι, ⟪e i, (⟨y, hyR⟩ : R)⟫_ℝ = 0 := fun i => by
      have h1 : ⟪((e i : R) : ℌ), y⟫_ℂ = 0 := by
        dsimp only [y]
        rw [inner_smul_right, inner_sub_right, hwi i, zero_sub]
        have hJ := J.inner_map_map ((e i : R) : ℌ) w
        rw [(e i).2] at hJ
        rw [hJ, ← inner_conj_symm, hwi i, map_zero, neg_zero, mul_zero]
      exact congrArg Complex.re h1
    have hx0 : x = 0 := congrArg Subtype.val (show (⟨x, hxR⟩ : R) = 0 by
      rw [← (e.hasSum_repr ⟨x, hxR⟩).tsum_eq]
      simp [e.repr_apply_apply, hxi])
    have hy0 : y = 0 := congrArg Subtype.val (show (⟨y, hyR⟩ : R) = 0 by
      rw [← (e.hasSum_repr ⟨y, hyR⟩).tsum_eq]
      simp [e.repr_apply_apply, hyi])
    rw [hw_decomp, hx0, hy0]
    simp
  refine ⟨↥ι, HilbertBasis.mkOfOrthogonalEqBot horth hbot, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (e i).2

end RealHilbertBasis

end PauliFierzUV.PaperI
