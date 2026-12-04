import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Analysis.Sobolev.Laplacian
import PauliFierzUV.PaperI.FrameJensen
import PauliFierzUV.PaperI.MinimizerODE
import PauliFierzUV.PaperI.TorusGeometry

/-!
# Paper I, Section 4.3: Coherent State Trace Bound (Proposition 4.3, Remarks 4.4 and 4.5)

Paper I is arXiv:2610.34122. This module proves the full coherent-state upper bound for the
square-root trace `Tr((Π' ρ Π')^{1/2})` on `ℝ³` and on the torus `𝕋_L` as `L → ∞`:

1. **Gaussian coherent window & moments**:
   `coherentPhi0 t y = (2π t²)^{-3/4} exp(-‖y‖² / (4 t²))`, exact `L²` normalization,
   exact physics Fourier transform `physFourierInt (coherentPhi0 t)`, centered Gaussian momentum
   density `coherentGammaHat t η = (2π)⁻³ |φ̂₀(η)|²`, exact 3D Gaussian moments `𝔼[‖Z‖²]`,
   `𝔼[‖Z‖⁶]`, and the exponential Chernoff bound for `‖ξ‖ > π`.
2. **Vector-valued `L²(ℝ³; ℂ³)` Fourier transform, band projection `Π'`, and Parseval frame**:
   `vec3PhysFourierₗᵢ`, `bandProjR3`, measurable real orthonormal polarization frame `polFrame`,
   coherent states `coherentState t x ξ j` with `‖Φ_{x,ξ,j}‖ = 1`, and the exact Parseval frame
   identity for `FrameJensen.paperI_lemma_4_2_frame`.
3. **Regularized profiles `CoherentProfile φ R L₁ L₂`**:
   Covers both compactly supported `C²` functions (`coherentProfile_of_contDiff_two`) and the
   exact `C^{1,1}` Nash minimizer `uStar` of Proposition B.1 (`coherentProfile_uStar`), together
   with `L²`-norm-preserving dilation `coherentProfile_rescale`, and yields the uniform and
   far-field exponentially decaying `‖(1 - Δ) h_x‖₂` estimates.
4. **Proposition 4.3(a) (`paperI_proposition_4_3_a`)**:
   Full-space trace bound on `ℝ³` with explicit absolute constant `C_coh`.
5. **Step-function Riemann-sum DCT & Proposition 4.3(b) (`paperI_proposition_4_3_b`)**:
   Reusable `tendsto_torusBall_riemannSum` convergence on the open ball `0 < ‖k‖ < π`, finite-rank
   torus band operator `torusRhoOp L φ`, and the `L → ∞` `limsup` bound matching (a).
6. **Remark 4.4 (`paperI_remark_4_4_coherent_rescaled`) & Remark 4.5 (`paperI_remark_4_5_upper_rate`)**:
   Rescaled relative-error bound `(π/3) ‖φ_R‖₁ (1 + C/t + C_u t/R)` for `1 ≤ t ≤ 2R` and
   `O(R^{-1/2})` rate with `t = ⌈√R⌉`, including directly for the `C^{1,1}` minimizer `uStar`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier

/-! ### Section 1: Gaussian Coherent Window, Fourier Transform, Moments, and Chernoff Bound -/

section GaussianWindow

/-- Coherent state spatial profile `φ₀(y) = (2π t²)^{-3/4} exp(-‖y‖² / (4 t²))` (`sec4_upper`). -/
def coherentPhi0 (t : ℝ) (y : Vec3) : ℝ :=
  (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / (4 * t ^ 2))

/-- Centered Gaussian momentum density `γ̂(η) = (2 t² / π)^{3/2} exp(-(2 t²) ‖η‖²)` (`sec4_upper`). -/
def coherentGammaHat (t : ℝ) (η : Vec3) : ℝ :=
  (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (-(2 * t ^ 2) * ‖η‖ ^ 2)

lemma coherentPhi0_nonneg {t : ℝ} (ht : 0 < t) (y : Vec3) : 0 ≤ coherentPhi0 t y := by
  unfold coherentPhi0
  have hpi := pi_pos
  positivity

lemma coherentGammaHat_nonneg {t : ℝ} (ht : 0 < t) (η : Vec3) : 0 ≤ coherentGammaHat t η := by
  unfold coherentGammaHat
  have hpi := pi_pos
  positivity

lemma continuous_coherentPhi0 (t : ℝ) : Continuous (coherentPhi0 t) := by
  unfold coherentPhi0; fun_prop

lemma continuous_coherentGammaHat (t : ℝ) : Continuous (coherentGammaHat t) := by
  unfold coherentGammaHat; fun_prop

/-- Exact 3D Gaussian integral `∫_{ℝ³} exp(-b ‖v‖²) dv = (π / b)^{3/2}` for `b > 0`. -/
theorem integral_rexp_neg_mul_sq_norm_vec3 {b : ℝ} (hb : 0 < b) :
    ∫ v : Vec3, Real.exp (-b * ‖v‖ ^ 2) = (π / b) ^ ((3 : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec3) hb
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  simpa [hdim] using h

lemma integrable_rexp_neg_mul_sq_norm_vec3 {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vec3 => Real.exp (-b * ‖v‖ ^ 2)) volume := by
  have hprod : Integrable (fun f : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-b * (f i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-b * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hb)
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hcomp := (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2 hprod
  refine hcomp.congr (Eventually.of_forall fun v => ?_)
  change ∏ i : Fin 3, Real.exp (-b * (v i) ^ 2) = Real.exp (-b * ‖v‖ ^ 2)
  rw [← Real.exp_sum, ← Finset.mul_sum, ← norm_sq_vec]

/-- `∫_{ℝ³} φ₀(y)² dy = 1` for `t > 0`. -/
theorem integral_coherentPhi0_sq {t : ℝ} (ht : 0 < t) :
    ∫ y : Vec3, coherentPhi0 t y ^ 2 = 1 := by
  have hpi := pi_pos
  have hrew : (fun y : Vec3 => coherentPhi0 t y ^ 2) =
      fun y => (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / (2 * t ^ 2)) * ‖y‖ ^ 2) := by
    funext y
    unfold coherentPhi0
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      ← Real.exp_nat_mul]
    congr 2 <;> ring
  rw [hrew, integral_const_mul, integral_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (2 * t ^ 2))]
  have hdiv : π / (1 / (2 * t ^ 2)) = 2 * π * t ^ 2 := by field_simp [ht.ne']
  rw [hdiv, ← Real.rpow_add (by positivity : 0 < 2 * π * t ^ 2)]
  norm_num

/-- `∫_{ℝ³} γ̂(η) dη = 1` for `t > 0`. -/
theorem integral_coherentGammaHat {t : ℝ} (ht : 0 < t) :
    ∫ η : Vec3, coherentGammaHat t η = 1 := by
  have hpi := pi_pos
  unfold coherentGammaHat
  rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 2 * t ^ 2)]
  have hinv : π / (2 * t ^ 2) = (2 * t ^ 2 / π)⁻¹ := by field_simp [ht.ne', hpi.ne']
  rw [hinv, Real.inv_rpow (by positivity), mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne']

lemma integrable_coherentPhi0_complex {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : Vec3 => (coherentPhi0 t y : ℂ)) volume := by
  have h1 := (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).const_mul
    ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))
  have hreal : Integrable (coherentPhi0 t) volume := by
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only; unfold coherentPhi0; congr 2; ring
  exact Complex.ofRealCLM.integrable_comp hreal

lemma memLp_coherentPhi0_complex {t : ℝ} (ht : 0 < t) :
    MemLp (fun y : Vec3 => (coherentPhi0 t y : ℂ)) 2 volume := by
  refine memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (continuous_coherentPhi0 t)).aestronglyMeasurable |>.2 ?_
  have h1 := (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (2 * t ^ 2))).const_mul
    ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 2))
  refine h1.congr (Eventually.of_forall fun y => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.norm_real, Real.norm_of_nonneg (coherentPhi0_nonneg ht y)]
  unfold coherentPhi0
  rw [mul_pow, ← Real.rpow_natCast ((2 * π * t ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
    ← Real.exp_nat_mul]
  congr 2 <;> ring

/-- Exact physics Fourier transform of `coherentPhi0 t`:
`φ̂₀(η) = (8 π t²)^{3/4} exp(-t² ‖η‖²)`. -/
theorem physFourierInt_coherentPhi0 {t : ℝ} (ht : 0 < t) (η : Vec3) :
    physFourierInt (fun y : Vec3 => (coherentPhi0 t y : ℂ)) η =
      (((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  have hpi := pi_pos
  unfold physFourierInt coherentPhi0
  have hpull : ∫ y : Vec3, Complex.exp (-Complex.I * (⟪η, y⟫_ℝ : ℂ)) *
        (((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / (4 * t ^ 2)) : ℝ) : ℂ)
      = (((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ) *
        ∫ y : Vec3, Complex.exp (-((1 / (4 * t ^ 2) : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 +
          (-Complex.I) * (⟪η, y⟫_ℝ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    push_cast
    rw [← mul_assoc, mul_comm _ ((((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ)),
      mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hpull]
  have hb : (0 : ℝ) < (((1 / (4 * t ^ 2) : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]; positivity
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec3) hb (-Complex.I) η
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [hdim] at hgauss
  rw [hgauss]
  have hpi_div : (π : ℂ) / ((1 / (4 * t ^ 2) : ℝ) : ℂ) = ((4 * π * t ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [ht.ne']
  have hexp_arg : (-Complex.I) ^ 2 * (‖η‖ : ℂ) ^ 2 / (4 * ((1 / (4 * t ^ 2) : ℝ) : ℂ))
      = ((-t ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) := by
    have hI2 : (-Complex.I) ^ 2 = -1 := by simp [Complex.I_sq]
    rw [hI2]
    push_cast
    field_simp [ht.ne']
  have hpow : ((4 * π * t ^ 2 : ℝ) : ℂ) ^ ((3 : ℕ) / 2 : ℂ)
      = (((4 * π * t ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hpi_div, hpow, hexp_arg, ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  -- Simplify `(2π t²)^{-3/4} * (4π t²)^{3/2} = (8π t²)^{3/4}`.
  have hpos1 : (0 : ℝ) < 2 * π * t ^ 2 := by positivity
  have h4 : (4 * π * t ^ 2) ^ ((3 : ℝ) / 2) = 2 ^ ((3 : ℝ) / 2) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hpos1.le]; congr 1; ring
  have h8 : (8 * π * t ^ 2) ^ ((3 : ℝ) / 4) = 2 ^ ((3 : ℝ) / 2) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 4) := by
    have h2 : (4 : ℝ) ^ ((3 : ℝ) / 4) = 2 ^ ((3 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h2, ← Real.mul_rpow (by positivity) hpos1.le]; congr 1; ring
  rw [h4, h8]
  have hcomb : (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 2)
      = (2 * π * t ^ 2) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hpos1]; norm_num
  calc (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * (2 ^ ((3 : ℝ) / 2) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 2))
        * Real.exp (-t ^ 2 * ‖η‖ ^ 2)
      = 2 ^ ((3 : ℝ) / 2) * ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 2))
        * Real.exp (-t ^ 2 * ‖η‖ ^ 2) := by ring
    _ = 2 ^ ((3 : ℝ) / 2) * (2 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖η‖ ^ 2) := by
        rw [hcomb]

/-- Exact relation `(2π)⁻³ ‖φ̂₀(η)‖² = γ̂(η)`. -/
theorem norm_sq_physFourierInt_coherentPhi0 {t : ℝ} (ht : 0 < t) (η : Vec3) :
    ((2 * π) ^ 3)⁻¹ * ‖physFourierInt (fun y : Vec3 => (coherentPhi0 t y : ℂ)) η‖ ^ 2
      = coherentGammaHat t η := by
  have hpi := pi_pos
  rw [physFourierInt_coherentPhi0 ht η, Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    mul_pow ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4)) (Real.exp (-t ^ 2 * ‖η‖ ^ 2)),
    ← Real.rpow_natCast ((8 * π * t ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
  unfold coherentGammaHat
  have hpre : ((2 * π) ^ 3)⁻¹ * (8 * π * t ^ 2) ^ ((3 : ℝ) / 4 * (2 : ℕ))
      = (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 4 * (2 : ℕ) = (3 : ℝ) / 2 by norm_num]
    have h8 : (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) = (4 * π ^ 2) ^ ((3 : ℝ) / 2) * (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hpi.ne']; ring
    have h4pi : (4 * π ^ 2) ^ ((3 : ℝ) / 2) = (2 * π) ^ 3 := by
      rw [show 4 * π ^ 2 = (2 * π) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h8, h4pi, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← mul_assoc, hpre]
  congr 2; ring

/-- Exact 1D Gaussian moment recurrence for `m : ℕ`:
`∫ x : ℝ, x^{2(m+1)} exp(-a x²) = ((2m+1) / (2a)) ∫ x : ℝ, x^{2m} exp(-a x²)`. -/
private lemma integral_even_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * m) * Real.exp (-a * x ^ 2)) volume ∧
    (∫ x : ℝ, x ^ (2 * (m + 1)) * Real.exp (-a * x ^ 2)
      = ((2 * (m : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
  have hint_all : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-a * x ^ 2)) volume := by
    intro k
    have hdom : Integrable (fun x : ℝ =>
        ((Nat.factorial k : ℝ) * (2 / a) ^ k) * Real.exp (-(a / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (half_pos ha)).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_nonneg _))]
    have hu : 0 ≤ (a / 2) * x ^ 2 := by positivity
    have hpow : ((a / 2) * x ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
      Real.pow_div_factorial_le_exp _ hu k
    have hxk : x ^ (2 * k) * Real.exp (-(a / 2) * x ^ 2) ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k := by
      have h1 : x ^ (2 * k) ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp ((a / 2) * x ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k by positivity)
        have hsimp : (Nat.factorial k : ℝ) * (2 / a) ^ k * (((a / 2) * x ^ 2) ^ k / (Nat.factorial k : ℝ))
            = x ^ (2 * k) := by
          rw [mul_pow, ← pow_mul]
          have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
          have h2a : (2 / a) ^ k * (a / 2) ^ k = 1 := by
            rw [← mul_pow, show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], one_pow]
          calc (Nat.factorial k : ℝ) * (2 / a) ^ k * ((a / 2) ^ k * x ^ (2 * k) / (Nat.factorial k : ℝ))
              = ((Nat.factorial k : ℝ) / (Nat.factorial k : ℝ)) * ((2 / a) ^ k * (a / 2) ^ k) * x ^ (2 * k) := by ring
            _ = x ^ (2 * k) := by rw [div_self hfac, h2a, one_mul, one_mul]
        rwa [hsimp] at hmul
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(a / 2) * x ^ 2))
      rwa [mul_assoc, ← Real.exp_add, show (a / 2) * x ^ 2 + -(a / 2) * x ^ 2 = 0 by ring,
        Real.exp_zero, mul_one] at h2
    have hsplit : Real.exp (-a * x ^ 2) = Real.exp (-(a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hxk (Real.exp_nonneg _)
  refine ⟨hint_all m, ?_⟩
  -- Apply 1D IBP (`integral_mul_deriv_eq_deriv_mul_of_integrable`) to `u(x) = x^{2m+1}`, `v(x) = -exp(-a x²) / (2a)`.
  let u : ℝ → ℝ := fun x => x ^ (2 * m + 1)
  let u' : ℝ → ℝ := fun x => ((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m)
  let v : ℝ → ℝ := fun x => -Real.exp (-a * x ^ 2) / (2 * a)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-a * x ^ 2)
  have hu : ∀ x, HasDerivAt u (u' x) x := fun x => by
    simpa [u, u'] using hasDerivAt_pow (2 * m + 1) x
  have hv : ∀ x, HasDerivAt v (v' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-a)
    have h2 := h1.exp.fun_neg.div_const (2 * a)
    convert h2 using 1
    simp only [v']; field_simp [ha.ne']
  have huv' : Integrable (fun x => u x * v' x) volume := by
    refine (hint_all (m + 1)).congr (Eventually.of_forall fun x => ?_)
    simp only [u, v']; ring
  have hu'v : Integrable (fun x => u' x * v x) volume := by
    refine ((hint_all m).const_mul (-((2 * m + 1 : ℕ) : ℝ) / (2 * a))).congr
      (Eventually.of_forall fun x => ?_)
    simp only [u', v]; ring
  have huv_int : Integrable (fun x => u x * v x) volume := by
    have hdom : Integrable (fun x => (1 / (2 * a)) * (x ^ (2 * m) * Real.exp (-a * x ^ 2)
        + x ^ (2 * (m + 1)) * Real.exp (-a * x ^ 2))) volume :=
      ((hint_all m).add (hint_all (m + 1))).const_mul (1 / (2 * a))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    simp only [u, v, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * a), abs_pow]
    have hax : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hpow_le : |x| ^ (2 * m + 1) ≤ x ^ (2 * m) + x ^ (2 * (m + 1)) := by
      rw [pow_succ]
      have h1 : |x| ^ (2 * m) = x ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hax (show 0 ≤ x ^ (2 * m) by rw [pow_mul]; positivity)
      calc x ^ (2 * m) * |x| ≤ x ^ (2 * m) * (1 + x ^ 2) := h2
        _ = x ^ (2 * m) + x ^ (2 * (m + 1)) := by
            rw [mul_add, mul_one, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]
    have hmul := mul_le_mul_of_nonneg_right hpow_le
      (div_nonneg (Real.exp_nonneg (-a * x ^ 2)) (by positivity : 0 ≤ 2 * a))
    linarith [show (x ^ (2 * m) + x ^ (2 * (m + 1))) * (Real.exp (-a * x ^ 2) / (2 * a)) =
      1 / (2 * a) * (x ^ (2 * m) * Real.exp (-a * x ^ 2) + x ^ (2 * (m + 1)) * Real.exp (-a * x ^ 2))
      by ring]
  have hu_fd : ∀ x : ℝ, fderiv ℝ u x 1 = u' x := fun x => by
    rw [(hu x).hasFDerivAt.fderiv]; simp
  have hv_fd : ∀ x : ℝ, fderiv ℝ v x 1 = v' x := fun x => by
    rw [(hv x).hasFDerivAt.fderiv]; simp
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u) (g := v) (v := (1 : ℝ))
    (by simp_rw [hu_fd]; exact hu'v)
    (by simp_rw [hv_fd]; exact huv')
    huv_int
    (fun x _ => (hu x).differentiableAt)
    (fun x _ => (hv x).differentiableAt)
  simp_rw [hu_fd, hv_fd] at hibp
  have hlhs : ∫ x : ℝ, u x * v' x = ∫ x : ℝ, x ^ (2 * (m + 1)) * Real.exp (-a * x ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [u, v']; ring
  have hrhs : -∫ x : ℝ, u' x * v x = ((2 * (m : ℝ) + 1) / (2 * a)) *
      ∫ x : ℝ, x ^ (2 * m) * Real.exp (-a * x ^ 2) := by
    have hfn : (fun x : ℝ => u' x * v x) =
        fun x => (-((2 * (m : ℝ) + 1) / (2 * a))) * (x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
      funext x; simp only [u', v]; push_cast; ring
    rw [hfn, integral_const_mul]; ring
  rw [← hlhs, hibp, hrhs]

/-- Exact 3D Gaussian second moment `∫ ‖v‖² exp(-a ‖v‖²) dv = (3 / (2a)) (π / a)^{3/2}`. -/
theorem integral_norm_sq_mul_rexp_vec3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => ‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) volume ∧
    ∫ v : Vec3, ‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2) = (3 / (2 * a)) * (π / a) ^ ((3 : ℝ) / 2) := by
  have hpi := pi_pos
  have hm0 := (integral_even_pow_mul_exp_neg_sq ha 0).2
  have hm0' : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = (1 / (2 * a)) * √(π / a) := by
    have h0 : ∫ x : ℝ, x ^ (2 * 0) * Real.exp (-a * x ^ 2) = √(π / a) := by
      simpa using integral_gaussian a
    have h1 : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) =
        ((2 * (0 : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ (2 * 0) * Real.exp (-a * x ^ 2) := by
      simpa using hm0
    rw [h1, h0]; ring
  have hcoord : ∀ j : Fin 3,
      Integrable (fun v : Vec3 => (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) volume ∧
      ∫ v : Vec3, (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2) = (1 / (2 * a)) * (π / a) ^ ((3 : ℝ) / 2) := by
    intro j
    let f : Fin 3 → ℝ → ℝ := fun i x => if i = j then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)
    have hf_int : ∀ i : Fin 3, Integrable (f i) volume := fun i => by
      by_cases hij : i = j
      · simpa [f, hij] using (integral_even_pow_mul_exp_neg_sq ha 1).1
      · simpa [f, hij] using integrable_exp_neg_mul_sq ha
    have hprod_int : Integrable (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) volume :=
      Integrable.fintype_prod hf_int
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have heq_fn : ∀ v : Vec3, (∏ i : Fin 3, f i (v i)) = (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2) := by
      intro v
      have hexp3 : Real.exp (-a * (v 0) ^ 2) * Real.exp (-a * (v 1) ^ 2) * Real.exp (-a * (v 2) ^ 2)
          = Real.exp (-a * ‖v‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, norm_sq_vec, Fin.sum_univ_three]; congr 1; ring
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc (v 0 ^ 2 * Real.exp (-a * v 0 ^ 2)) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)
            = v 0 ^ 2 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 0 ^ 2 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc Real.exp (-a * v 0 ^ 2) * (v 1 ^ 2 * Real.exp (-a * v 1 ^ 2)) * Real.exp (-a * v 2 ^ 2)
            = v 1 ^ 2 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 1 ^ 2 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * (v 2 ^ 2 * Real.exp (-a * v 2 ^ 2))
            = v 2 ^ 2 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 2 ^ 2 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
    have hint : Integrable (fun v : Vec3 => (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) volume :=
      ((hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2 hprod_int).congr
        (Eventually.of_forall heq_fn)
    refine ⟨hint, ?_⟩
    have hval := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i))
    have hval' : ∫ v : Vec3, (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2) =
        ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, f i (y i) := by
      rw [← hval]
      exact integral_congr_ae (Eventually.of_forall fun v => (heq_fn v).symm)
    rw [hval', integral_fintype_prod_volume_eq_prod]
    have h3 : √(π / a) * √(π / a) * √(π / a) = (π / a) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, hm0', integral_gaussian a]
      linear_combination (1 / (2 * a)) * h3
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, hm0', integral_gaussian a]
      linear_combination (1 / (2 * a)) * h3
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, hm0', integral_gaussian a]
      linear_combination (1 / (2 * a)) * h3
  have hsum_fn : (fun v : Vec3 => ‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2))
      = fun v => ∑ j : Fin 3, (v j) ^ 2 * Real.exp (-a * ‖v‖ ^ 2) := by
    funext v; rw [norm_sq_vec, Finset.sum_mul]
  rw [hsum_fn]
  refine ⟨integrable_finsetSum _ fun j _ => (hcoord j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (hcoord j).1]
  simp only [(hcoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- 3D Gaussian sixth-moment upper bound:
`∫ ‖v‖⁶ exp(-a ‖v‖²) dv ≤ (405 / (8 a³)) (π / a)^{3/2}`. -/
theorem integral_norm_pow6_mul_rexp_vec3_le {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => ‖v‖ ^ 6 * Real.exp (-a * ‖v‖ ^ 2)) volume ∧
    ∫ v : Vec3, ‖v‖ ^ 6 * Real.exp (-a * ‖v‖ ^ 2) ≤ (405 / (8 * a ^ 3)) * (π / a) ^ ((3 : ℝ) / 2) := by
  have hpi := pi_pos
  have hm0 := (integral_even_pow_mul_exp_neg_sq ha 0).2
  have hm1 := (integral_even_pow_mul_exp_neg_sq ha 1).2
  have hm2 := (integral_even_pow_mul_exp_neg_sq ha 2).2
  have h6_1d : ∫ x : ℝ, x ^ 6 * Real.exp (-a * x ^ 2) = (15 / (8 * a ^ 3)) * √(π / a) := by
    have hg0 : ∫ x : ℝ, x ^ (2 * 0) * Real.exp (-a * x ^ 2) = √(π / a) := by
      simpa using integral_gaussian a
    have h0 : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = (1 / (2 * a)) * √(π / a) := by
      have h1 : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) =
          ((2 * (0 : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ (2 * 0) * Real.exp (-a * x ^ 2) := by
        simpa using hm0
      rw [h1, hg0]; ring
    have h1 : ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) = (3 / (4 * a ^ 2)) * √(π / a) := by
      have hm1' : ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) =
          ((2 * (1 : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) := by
        simpa using hm1
      rw [hm1', h0]; ring
    have hm2' : ∫ x : ℝ, x ^ 6 * Real.exp (-a * x ^ 2) =
        ((2 * (2 : ℝ) + 1) / (2 * a)) * ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) := by
      simpa using hm2
    rw [hm2', h1]; ring
  have hcoord : ∀ j : Fin 3,
      Integrable (fun v : Vec3 => (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2)) volume ∧
      ∫ v : Vec3, (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2) = (15 / (8 * a ^ 3)) * (π / a) ^ ((3 : ℝ) / 2) := by
    intro j
    let f : Fin 3 → ℝ → ℝ := fun i x => if i = j then x ^ 6 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)
    have hf_int : ∀ i : Fin 3, Integrable (f i) volume := fun i => by
      by_cases hij : i = j
      · simpa [f, hij] using (integral_even_pow_mul_exp_neg_sq ha 3).1
      · simpa [f, hij] using integrable_exp_neg_mul_sq ha
    have hprod_int : Integrable (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) volume :=
      Integrable.fintype_prod hf_int
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have heq_fn : ∀ v : Vec3, (∏ i : Fin 3, f i (v i)) = (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by
      intro v
      have hexp3 : Real.exp (-a * (v 0) ^ 2) * Real.exp (-a * (v 1) ^ 2) * Real.exp (-a * (v 2) ^ 2)
          = Real.exp (-a * ‖v‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, norm_sq_vec, Fin.sum_univ_three]; congr 1; ring
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc (v 0 ^ 6 * Real.exp (-a * v 0 ^ 2)) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)
            = v 0 ^ 6 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 0 ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc Real.exp (-a * v 0 ^ 2) * (v 1 ^ 6 * Real.exp (-a * v 1 ^ 2)) * Real.exp (-a * v 2 ^ 2)
            = v 1 ^ 6 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 1 ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
      · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte]
        calc Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * (v 2 ^ 6 * Real.exp (-a * v 2 ^ 2))
            = v 2 ^ 6 * (Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by ring
          _ = v 2 ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by rw [hexp3]
    have hint : Integrable (fun v : Vec3 => (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2)) volume :=
      ((hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2 hprod_int).congr
        (Eventually.of_forall heq_fn)
    refine ⟨hint, ?_⟩
    have hval := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i))
    have hval' : ∫ v : Vec3, (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2) =
        ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, f i (y i) := by
      rw [← hval]
      exact integral_congr_ae (Eventually.of_forall fun v => (heq_fn v).symm)
    rw [hval', integral_fintype_prod_volume_eq_prod]
    have h3 : √(π / a) * √(π / a) * √(π / a) = (π / a) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, h6_1d, integral_gaussian a]
      linear_combination (15 / (8 * a ^ 3)) * h3
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, h6_1d, integral_gaussian a]
      linear_combination (15 / (8 * a ^ 3)) * h3
    · simp only [f, Fin.prod_univ_three, Fin.reduceEq, ↓reduceIte, h6_1d, integral_gaussian a]
      linear_combination (15 / (8 * a ^ 3)) * h3
  have hpt_le : ∀ v : Vec3, ‖v‖ ^ 6 ≤ 9 * ∑ j : Fin 3, (v j) ^ 6 := by
    intro v
    have h6 : ‖v‖ ^ 6 = (‖v‖ ^ 2) ^ 3 := by ring
    rw [h6, norm_sq_vec, Fin.sum_univ_three, Fin.sum_univ_three]
    set x := (v 0) ^ 2; set y := (v 1) ^ 2; set z := (v 2) ^ 2
    have hx : 0 ≤ x := sq_nonneg _; have hy : 0 ≤ y := sq_nonneg _; have hz : 0 ≤ z := sq_nonneg _
    have hxy : x ^ 2 * y + x * y ^ 2 ≤ x ^ 3 + y ^ 3 := by nlinarith [sq_nonneg (x - y)]
    have hyz : y ^ 2 * z + y * z ^ 2 ≤ y ^ 3 + z ^ 3 := by nlinarith [sq_nonneg (y - z)]
    have hzx : z ^ 2 * x + z * x ^ 2 ≤ z ^ 3 + x ^ 3 := by nlinarith [sq_nonneg (z - x)]
    have hxyz : 3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h3 : (x + y + z) ^ 3 ≤ 9 * (x ^ 3 + y ^ 3 + z ^ 3) := by linarith [
      show (x + y + z) ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 + 3 * (x ^ 2 * y + x * y ^ 2) +
        3 * (y ^ 2 * z + y * z ^ 2) + 3 * (z ^ 2 * x + z * x ^ 2) + 6 * x * y * z by ring]
    simpa only [x, y, z, show ∀ r : ℝ, (r ^ 2) ^ 3 = r ^ 6 by intro r; ring] using h3
  have hmaj_int : Integrable (fun v : Vec3 => 9 * ∑ j : Fin 3, (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2)) volume :=
    (integrable_finsetSum _ fun j _ => (hcoord j).1).const_mul 9
  have hmain_int : Integrable (fun v : Vec3 => ‖v‖ ^ 6 * Real.exp (-a * ‖v‖ ^ 2)) volume := by
    refine hmaj_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpt_le v) (Real.exp_nonneg _)
  refine ⟨hmain_int, ?_⟩
  calc ∫ v : Vec3, ‖v‖ ^ 6 * Real.exp (-a * ‖v‖ ^ 2)
      ≤ ∫ v : Vec3, 9 * ∑ j : Fin 3, (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by
        refine integral_mono hmain_int hmaj_int fun v => ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpt_le v) (Real.exp_nonneg _)
    _ = 9 * ∑ j : Fin 3, ∫ v : Vec3, (v j) ^ 6 * Real.exp (-a * ‖v‖ ^ 2) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hcoord j).1]
    _ = (405 / (8 * a ^ 3)) * (π / a) ^ ((3 : ℝ) / 2) := by
        simp only [(hcoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Exact second moment of the Gaussian momentum density `γ̂`:
`∫ ‖z‖² γ̂(z) dz = 3 / (4 t²)`. -/
theorem integral_norm_sq_coherentGammaHat {t : ℝ} (ht : 0 < t) :
    ∫ z : Vec3, ‖z‖ ^ 2 * coherentGammaHat t z = 3 / (4 * t ^ 2) := by
  have hpi := pi_pos
  have hfn : (fun z : Vec3 => ‖z‖ ^ 2 * coherentGammaHat t z)
      = fun z => (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * (‖z‖ ^ 2 * Real.exp (-(2 * t ^ 2) * ‖z‖ ^ 2)) := by
    funext z; unfold coherentGammaHat; ring
  rw [hfn, integral_const_mul, (integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 2 * t ^ 2)).2]
  have hinv : π / (2 * t ^ 2) = (2 * t ^ 2 / π)⁻¹ := by field_simp [ht.ne', hpi.ne']
  rw [hinv, Real.inv_rpow (by positivity)]
  have hcancel : (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * (3 / (2 * (2 * t ^ 2)) * ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2))⁻¹)
      = 3 / (2 * (2 * t ^ 2)) * ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2))⁻¹) := by ring
    _ = 3 / (4 * t ^ 2) := by rw [hcancel]; ring

/-- Exponential Chernoff tail bound for the Gaussian momentum density `γ̂` (`sec4_upper`):
for `t > 0` and `‖ξ‖ > π`, `∫_{‖k‖ < π} γ̂(k - ξ) dk ≤ exp(-2 t² (‖ξ‖ - π)²)`. -/
theorem chernoff_coherentGammaHat_ball {t : ℝ} (ht : 0 < t) {ξ : Vec3} (hξ : π < ‖ξ‖) :
    ∫ k in Metric.ball (0 : Vec3) π, coherentGammaHat t (k - ξ)
      ≤ Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) := by
  have hpi := pi_pos
  have hξ_pos : 0 < ‖ξ‖ := lt_trans hpi hξ
  set u : Vec3 := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
  set lam : ℝ := 4 * t ^ 2 * (‖ξ‖ - π)
  have hsub_pos : 0 < ‖ξ‖ - π := by linarith
  have hlam : 0 < lam := by positivity
  -- Change variable `z = k - ξ`: `k ∈ B(0, π) ↔ ξ + z ∈ B(0, π)`, where `-⟪u, z⟫ > ‖ξ‖ - π`.
  have hshift : ∫ k in Metric.ball (0 : Vec3) π, coherentGammaHat t (k - ξ)
      = ∫ z : Vec3, (Metric.ball (0 : Vec3) π).indicator (fun k => coherentGammaHat t (k - ξ)) (ξ + z) := by
    rw [← integral_indicator measurableSet_ball,
      integral_add_left_eq_self (fun y => (Metric.ball (0 : Vec3) π).indicator (fun k => coherentGammaHat t (k - ξ)) y) ξ]
  rw [hshift]
  -- Exact Gaussian MGF `∫ exp(-lam ⟪u, z⟫) γ̂(z) dz = exp(lam² / (8 t²))`.
  have hmgf_int : Integrable (fun z : Vec3 => Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z) volume := by
    have hdom : Integrable (fun z : Vec3 =>
        ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (lam ^ 2 / (4 * t ^ 2))) *
          Real.exp (-t ^ 2 * ‖z‖ ^ 2)) volume :=
      (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < t ^ 2)).const_mul _
    have hcont_mgf : Continuous (fun z : Vec3 => Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
        (continuous_coherentGammaHat t)
    refine hdom.mono' hcont_mgf.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (coherentGammaHat_nonneg ht z))]
    unfold coherentGammaHat
    have hcs : -lam * ⟪u, z⟫_ℝ ≤ lam * ‖z‖ := by
      calc -lam * ⟪u, z⟫_ℝ ≤ |-lam * ⟪u, z⟫_ℝ| := le_abs_self _
        _ = lam * |⟪u, z⟫_ℝ| := by rw [abs_mul, abs_neg, abs_of_pos hlam]
        _ ≤ lam * (‖u‖ * ‖z‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) hlam.le
        _ = lam * ‖z‖ := by rw [hu, one_mul]
    have hsq : lam * ‖z‖ - 2 * t ^ 2 * ‖z‖ ^ 2 ≤ lam ^ 2 / (4 * t ^ 2) - t ^ 2 * ‖z‖ ^ 2 := by
      have h0 : 0 ≤ (t * ‖z‖ - lam / (2 * t)) ^ 2 := sq_nonneg _
      have hexp : (t * ‖z‖ - lam / (2 * t)) ^ 2 = t ^ 2 * ‖z‖ ^ 2 - lam * ‖z‖ + lam ^ 2 / (4 * t ^ 2) := by
        field_simp [ht.ne']; ring
      linarith
    calc Real.exp (-lam * ⟪u, z⟫_ℝ) * ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (-(2 * t ^ 2) * ‖z‖ ^ 2))
        = (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (-lam * ⟪u, z⟫_ℝ + (-(2 * t ^ 2) * ‖z‖ ^ 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (lam ^ 2 / (4 * t ^ 2) + (-t ^ 2 * ‖z‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
      _ = (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) * Real.exp (lam ^ 2 / (4 * t ^ 2)) * Real.exp (-t ^ 2 * ‖z‖ ^ 2) := by
          rw [Real.exp_add]; ring
  have hmgf : ∫ z : Vec3, Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z = Real.exp (lam ^ 2 / (8 * t ^ 2)) := by
    apply Complex.ofReal_inj.1
    change Complex.ofRealCLM (∫ z : Vec3, Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hmgf_int]
    have hrew : (fun z : Vec3 => Complex.ofRealCLM (Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z))
        = fun z => (((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-((2 * t ^ 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 + ((-lam : ℝ) : ℂ) * (⟪u, z⟫_ℝ : ℂ)) := by
      funext z
      simp only [Complex.ofRealCLM_apply, coherentGammaHat]
      push_cast
      rw [← mul_assoc,
        mul_comm _ ((((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)), mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hrew, integral_const_mul]
    have hb : (0 : ℝ) < (((2 * t ^ 2 : ℝ) : ℂ)).re := by simp only [Complex.ofReal_re]; positivity
    have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec3) hb ((-lam : ℝ) : ℂ) u
    have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, hu] at hgauss
    rw [hgauss]
    have hpow : (π / ((2 * t ^ 2 : ℝ) : ℂ)) ^ ((3 : ℕ) / 2 : ℂ)
        = (((π / (2 * t ^ 2)) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have hexp_arg : ((-lam : ℝ) : ℂ) ^ 2 * ((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 * t ^ 2 : ℝ) : ℂ))
        = ((lam ^ 2 / (8 * t ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hpow, hexp_arg, ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul]
    have hinv : π / (2 * t ^ 2) = (2 * t ^ 2 / π)⁻¹ := by field_simp [ht.ne', hpi.ne']
    rw [hinv, Real.inv_rpow (by positivity),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', Complex.ofReal_one, one_mul]
  have hint_lhs : Integrable (fun z : Vec3 =>
      (Metric.ball (0 : Vec3) π).indicator (fun k => coherentGammaHat t (k - ξ)) (ξ + z)) volume := by
    have h1 : IntegrableOn (fun k => coherentGammaHat t (k - ξ)) (Metric.ball (0 : Vec3) π) volume :=
      (((continuous_coherentGammaHat t).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
    rw [← integrable_indicator_iff measurableSet_ball] at h1
    exact h1.comp_add_left ξ
  calc ∫ z : Vec3, (Metric.ball (0 : Vec3) π).indicator (fun k => coherentGammaHat t (k - ξ)) (ξ + z)
      ≤ ∫ z : Vec3, Real.exp (-lam * (‖ξ‖ - π)) * (Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z) := by
        refine integral_mono hint_lhs (hmgf_int.const_mul _) fun z => ?_
        by_cases hz : ξ + z ∈ Metric.ball (0 : Vec3) π
        · rw [Set.indicator_of_mem hz, add_sub_cancel_left]
          have hnorm : ‖ξ + z‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have hu_ξ : ⟪u, ξ⟫_ℝ = ‖ξ‖ := by
            simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp [hξ_pos.ne']
          have hinner : ‖ξ‖ + ⟪u, z⟫_ℝ < π := by
            calc ‖ξ‖ + ⟪u, z⟫_ℝ = ⟪u, ξ + z⟫_ℝ := by rw [inner_add_right, hu_ξ]
              _ ≤ ‖u‖ * ‖ξ + z‖ := real_inner_le_norm u (ξ + z)
              _ = ‖ξ + z‖ := by rw [hu, one_mul]
              _ < π := hnorm
          have hexp_ge : 1 ≤ Real.exp (-lam * (‖ξ‖ - π)) * Real.exp (-lam * ⟪u, z⟫_ℝ) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          calc coherentGammaHat t z = 1 * coherentGammaHat t z := (one_mul _).symm
            _ ≤ (Real.exp (-lam * (‖ξ‖ - π)) * Real.exp (-lam * ⟪u, z⟫_ℝ)) * coherentGammaHat t z :=
                mul_le_mul_of_nonneg_right hexp_ge (coherentGammaHat_nonneg ht z)
            _ = Real.exp (-lam * (‖ξ‖ - π)) * (Real.exp (-lam * ⟪u, z⟫_ℝ) * coherentGammaHat t z) := by ring
        · rw [Set.indicator_of_notMem hz]
          exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (coherentGammaHat_nonneg ht z))
    _ = Real.exp (-lam * (‖ξ‖ - π)) * Real.exp (lam ^ 2 / (8 * t ^ 2)) := by
        rw [integral_const_mul, hmgf]
    _ = Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) := by
        rw [← Real.exp_add]
        congr 1; simp only [lam]; field_simp [ht.ne']; ring

end GaussianWindow

/-! ### Section 2: Vector-Valued Fourier Transform, Band Projection `Π'`, and Coherent Frame -/

section VectorFourierAndFrame

/-- Complex transverse projection `P_⊥(k) v` on `ℂ³` (`0` at `k = 0`). -/
def transverseProjC (k : Vec3) (v : Vec3C) : Vec3C :=
  if k = 0 then 0
  else v - (⟪vecToComplex 3 k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex 3 k

lemma norm_transverseProjC_le (k : Vec3) (v : Vec3C) : ‖transverseProjC k v‖ ≤ ‖v‖ := by
  unfold transverseProjC
  split_ifs with hk
  · simp
  · have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.2 hk) 2
    set w : Vec3C := vecToComplex 3 k
    have hw : ‖w‖ = ‖k‖ := (vecToComplex 3).norm_map k
    set c : ℂ := ⟪w, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)
    have hsq : ‖v - c • w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖v - c • w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, c • w⟫_ℂ).re + ‖c • w‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) v (c • w)
      rw [h1]
      have h2 : (⟪v, c • w⟫_ℂ).re = ‖⟪w, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by
        rw [inner_smul_right, ← inner_conj_symm v w]
        have hmul : c * starRingEnd ℂ ⟪w, v⟫_ℂ = (((‖⟪w, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 : ℝ)) : ℂ) := by
          simp only [c, div_mul_eq_mul_div, Complex.mul_conj', Complex.ofReal_div, Complex.ofReal_pow]
        rw [hmul, Complex.ofReal_re]
      have h3 : ‖c • w‖ ^ 2 = ‖⟪w, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by
        rw [norm_smul, mul_pow, hw]
        simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖), div_pow]
        field_simp [hk2.ne']
      rw [h2, h3]
      have hnn : 0 ≤ ‖⟪w, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by positivity
      linarith
    nlinarith [norm_nonneg (v - c • w), norm_nonneg v]

lemma transverseProjC_vecToComplex {k : Vec3} (hk : k ≠ 0) (u : Vec3) :
    transverseProjC k (vecToComplex 3 u) = vecToComplex 3 (transverseProjVec k u) := by
  unfold transverseProjC transverseProjVec
  simp only [hk, ↓reduceIte]
  have hinner : ⟪vecToComplex 3 k, vecToComplex 3 u⟫_ℂ = (⟪k, u⟫_ℝ : ℂ) := by
    simp only [PiLp.inner_apply, vecToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal,
      conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, vecToComplex_apply, hinner, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]

lemma transverseProjC_idempotent (k : Vec3) (v : Vec3C) :
    transverseProjC k (transverseProjC k v) = transverseProjC k v := by
  unfold transverseProjC
  split_ifs with hk
  · rfl
  · have hk2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_pos (norm_pos_iff.2 hk) 2).ne'
    have hkk : ⟪vecToComplex 3 k, vecToComplex 3 k⟫_ℂ = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), (vecToComplex 3).norm_map k]; push_cast; rfl
    have horth : ⟪vecToComplex 3 k, v - (⟪vecToComplex 3 k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex 3 k⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hkk, div_mul_cancel₀ _ hk2, sub_self]
    simp only [horth, zero_div, zero_smul, sub_zero]

lemma inner_transverseProjC_self (k : Vec3) (v w : Vec3C) :
    ⟪v, transverseProjC k w⟫_ℂ = ⟪transverseProjC k v, w⟫_ℂ := by
  unfold transverseProjC
  split_ifs with hk
  · simp
  · simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      map_div₀, Complex.conj_ofReal, inner_conj_symm]
    ring

lemma transverseProjC_add (k : Vec3) (v w : Vec3C) :
    transverseProjC k (v + w) = transverseProjC k v + transverseProjC k w := by
  unfold transverseProjC
  split_ifs with hk
  · simp
  · simp only [inner_add_right, add_div, add_smul]
    abel

lemma transverseProjC_smul (k : Vec3) (c : ℂ) (v : Vec3C) :
    transverseProjC k (c • v) = c • transverseProjC k v := by
  unfold transverseProjC
  split_ifs with hk
  · simp
  · simp only [inner_smul_right, mul_div_assoc, smul_sub, smul_smul]

lemma measurable_transverseProjC :
    Measurable (fun p : Vec3 × Vec3C => transverseProjC p.1 p.2) := by
  unfold transverseProjC
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
  have h1 : Measurable (fun p : Vec3 × Vec3C => vecToComplex 3 p.1) :=
    (vecToComplex 3).continuous.measurable.comp measurable_fst
  have h2 : Measurable (fun p : Vec3 × Vec3C => ⟪vecToComplex 3 p.1, p.2⟫_ℂ) :=
    continuous_inner.measurable.comp (h1.prodMk measurable_snd)
  have h3 : Measurable (fun p : Vec3 × Vec3C => ((‖p.1‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp measurable_fst
  exact measurable_snd.sub ((h2.div h3).smul h1)

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma continuousAt_transverseProjC {k : Vec3} (hk0 : k ≠ 0) (v : Vec3C) :
    ContinuousAt (fun x : Vec3 => transverseProjC x v) k := by
  have hev : (fun x : Vec3 => transverseProjC x v)
      =ᶠ[nhds k] fun x => v -
        (⟪vecToComplex 3 x, v⟫_ℂ / ((‖x‖ ^ 2 : ℝ) : ℂ)) • vecToComplex 3 x := by
    filter_upwards [isOpen_ne.mem_nhds hk0] with x hx
    simp [transverseProjC, hx]
  refine ContinuousAt.congr ?_ hev.symm
  have hne : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (norm_pos_iff.2 hk0) 2).ne'
  have hnum : ContinuousAt (fun x : Vec3 => ⟪vecToComplex 3 x, v⟫_ℂ) k :=
    (continuous_inner.comp ((vecToComplex 3).continuous.prodMk continuous_const)).continuousAt
  have hden : ContinuousAt (fun x : Vec3 => ((‖x‖ ^ 2 : ℝ) : ℂ)) k :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt
  exact continuousAt_const.sub ((hnum.div hden hne).smul (vecToComplex 3).continuous.continuousAt)

/-- Continuous linear map extracting coordinate `i : Fin 3` from `Vec3C`. -/
def vec3CProjCLM (i : Fin 3) : Vec3C →L[ℂ] ℂ :=
  EuclideanSpace.proj i

/-- Unnormalized vector-valued physics Fourier integral `(f̂(k))_i = physFourierInt (f · i) k`. -/
def vec3PhysFourierInt (f : Vec3 → Vec3C) (k : Vec3) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => physFourierInt (fun x => f x i) k

lemma vec3PhysFourierInt_apply (f : Vec3 → Vec3C) (k : Vec3) (i : Fin 3) :
    vec3PhysFourierInt f k i = physFourierInt (fun x => f x i) k := rfl

/-- Helper `MemLp` proof for inverse of `lpVec3CEquiv`. -/
private lemma memLp_lpVec3CInv (g : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3))) :
    MemLp (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
      ((g.ofLp i : Lp ℂ 2 volume) : Vec3 → ℂ) x) 2 volume := by
  have hsum_eq : (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
        ((g.ofLp i : Lp ℂ 2 volume) : Vec3 → ℂ) x)
      = fun x => ∑ i : Fin 3, (((g.ofLp i : Lp ℂ 2 volume) : Vec3 → ℂ) x) • stdBasisC i := by
    funext x; ext j
    simp [Finset.sum_apply, stdBasisC_apply]
  rw [hsum_eq]
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  have hm := (Lp.memLp (g.ofLp i)).norm
  refine hm.mono' ((Lp.aestronglyMeasurable (g.ofLp i)).smul aestronglyMeasurable_const)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, show ‖(stdBasisC i : Vec3C)‖ = 1 by simp [stdBasisC], mul_one]

/-- Coordinatewise `L²` equivalence `Lp Vec3C 2 volume ≃ₗᵢ[ℂ] WithLp 2 (Fin 3 → Lp ℂ 2 volume)`. -/
def lpVec3CEquiv :
    Lp Vec3C 2 (volume : Measure Vec3) ≃ₗᵢ[ℂ]
      WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
  let toFun : Lp Vec3C 2 volume → WithLp 2 (Fin 3 → Lp ℂ 2 volume) := fun f =>
    (WithLp.equiv 2 (Fin 3 → Lp ℂ 2 volume)).symm fun i =>
      ((vec3CProjCLM i).compLp f)
  let invFun : WithLp 2 (Fin 3 → Lp ℂ 2 volume) → Lp Vec3C 2 volume := fun g =>
    (memLp_lpVec3CInv g).toLp _
  have hnorm : ∀ f : Lp Vec3C 2 volume, ‖toFun f‖ = ‖f‖ := fun f => by
    suffices hsq : ‖toFun f‖ ^ 2 = ‖f‖ ^ 2 by nlinarith [norm_nonneg (toFun f), norm_nonneg f]
    have hL : ‖toFun f‖ ^ 2 = ∑ i : Fin 3, ‖(vec3CProjCLM i).compLp f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    have hcomp_int : ∀ i : Fin 3, Integrable (fun x : Vec3 => ‖((f : Vec3 → Vec3C) x) i‖ ^ 2) volume := fun i => by
      refine (Lp.memLp f).norm.integrable_sq.mono'
        (((vec3CProjCLM i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).norm.pow 2)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_vecC]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖((f : Vec3 → Vec3C) x) j‖) (Finset.mem_univ i)
    have hcomp_sq : ∀ i : Fin 3, ‖(vec3CProjCLM i).compLp f‖ ^ 2
        = ∫ x : Vec3, ‖((f : Vec3 → Vec3C) x) i‖ ^ 2 := fun i => by
      have h1 : ((‖(vec3CProjCLM i).compLp f‖ ^ 2 : ℝ) : ℂ) = ⟪(vec3CProjCLM i).compLp f, (vec3CProjCLM i).compLp f⟫_ℂ := by
        simp [Complex.ofReal_pow]
      have h2 : ⟪(vec3CProjCLM i).compLp f, (vec3CProjCLM i).compLp f⟫_ℂ
          = ((∫ x : Vec3, ‖((f : Vec3 → Vec3C) x) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have h3 : ∫ x : Vec3, ⟪(((vec3CProjCLM i).compLp f : Lp ℂ 2 volume) : Vec3 → ℂ) x,
              (((vec3CProjCLM i).compLp f : Lp ℂ 2 volume) : Vec3 → ℂ) x⟫_ℂ
            = ∫ x : Vec3, ((‖((f : Vec3 → Vec3C) x) i‖ ^ 2 : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [(vec3CProjCLM i).coeFn_compLp f] with x hx
          rw [hx, Complex.ofReal_pow]
          exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vec3CProjCLM i ((f : Vec3 → Vec3C) x))
        rw [h3]
        exact Complex.ofRealCLM.integral_comp_comm (hcomp_int i)
      exact Complex.ofReal_inj.1 (h1.trans h2)
    have hR : ‖f‖ ^ 2 = ∫ x : Vec3, ‖(f : Vec3 → Vec3C) x‖ ^ 2 := by
      have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
        simp [Complex.ofReal_pow]
      have h2 : ⟪f, f⟫_ℂ = ((∫ x : Vec3, ‖(f : Vec3 → Vec3C) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hpt : (fun x : Vec3 => ⟪(f : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ) =
            fun x => ((‖(f : Vec3 → Vec3C) x‖ ^ 2 : ℝ) : ℂ) := by
          funext x; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
        rw [hpt]
        exact Complex.ofRealCLM.integral_comp_comm (Lp.memLp f).norm.integrable_sq
      exact Complex.ofReal_inj.1 (h1.trans h2)
    rw [hL, hR]
    simp_rw [hcomp_sq]
    rw [← integral_finsetSum _ fun i _ => hcomp_int i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (norm_sq_vecC _).symm
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        map_add' := fun f g => by
          apply (WithLp.equiv 2 _).injective
          funext i
          apply Lp.ext
          filter_upwards [(vec3CProjCLM i).coeFn_compLp (f + g),
            Lp.coeFn_add ((vec3CProjCLM i).compLp f) ((vec3CProjCLM i).compLp g),
            (vec3CProjCLM i).coeFn_compLp f, (vec3CProjCLM i).coeFn_compLp g,
            Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
          change ((vec3CProjCLM i).compLp (f + g) : Vec3 → ℂ) x =
            (((vec3CProjCLM i).compLp f + (vec3CProjCLM i).compLp g : Lp ℂ 2 volume) : Vec3 → ℂ) x
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
        map_smul' := fun c f => by
          apply (WithLp.equiv 2 _).injective
          funext i
          apply Lp.ext
          filter_upwards [(vec3CProjCLM i).coeFn_compLp (c • f),
            Lp.coeFn_smul c ((vec3CProjCLM i).compLp f),
            (vec3CProjCLM i).coeFn_compLp f, Lp.coeFn_smul c f] with x h1 h2 h3 h4
          change ((vec3CProjCLM i).compLp (c • f) : Vec3 → ℂ) x =
            ((c • (vec3CProjCLM i).compLp f : Lp ℂ 2 volume) : Vec3 → ℂ) x
          rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]
        left_inv := fun f => by
          apply Lp.ext
          filter_upwards [(memLp_lpVec3CInv (toFun f)).coeFn_toLp,
            (vec3CProjCLM 0).coeFn_compLp f,
            (vec3CProjCLM 1).coeFn_compLp f,
            (vec3CProjCLM 2).coeFn_compLp f] with x hx h0 h1 h2
          rw [hx]
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        right_inv := fun g => by
          apply (WithLp.equiv 2 _).injective
          funext i
          apply Lp.ext
          filter_upwards [(vec3CProjCLM i).coeFn_compLp (invFun g), (memLp_lpVec3CInv g).coeFn_toLp] with x h1 h2
          change ((vec3CProjCLM i).compLp (invFun g) : Vec3 → ℂ) x = ((g.ofLp i : Lp ℂ 2 volume) : Vec3 → ℂ) x
          rw [h1, h2]; rfl }
    norm_map' := hnorm }

/-- Unitary physics-convention Fourier transform on `L²(ℝ³; ℂ³)` acting coordinatewise. -/
def vec3PhysFourierₗᵢ :
    Lp Vec3C 2 (volume : Measure Vec3) ≃ₗᵢ[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  let coordFourier : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) ≃ₗᵢ[ℂ]
      WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
    { toLinearEquiv :=
        { toFun := fun g => (WithLp.equiv 2 _).symm fun i => physFourierₗᵢ 3 (g.ofLp i)
          invFun := fun g => (WithLp.equiv 2 _).symm fun i => (physFourierₗᵢ 3).symm (g.ofLp i)
          map_add' := fun g h => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact map_add (physFourierₗᵢ 3) (g.ofLp i) (h.ofLp i)
          map_smul' := fun c g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact map_smul (physFourierₗᵢ 3) c (g.ofLp i)
          left_inv := fun g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact (physFourierₗᵢ 3).symm_apply_apply (g.ofLp i)
          right_inv := fun g => by
            apply (WithLp.equiv 2 _).injective; funext i
            exact (physFourierₗᵢ 3).apply_symm_apply (g.ofLp i) }
      norm_map' := fun g => by
        let w : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
          (WithLp.equiv 2 _).symm fun i => physFourierₗᵢ 3 (g.ofLp i)
        change ‖w‖ = ‖g‖
        suffices hsq : ‖w‖ ^ 2 = ‖g‖ ^ 2 by nlinarith [norm_nonneg w, norm_nonneg g]
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖physFourierₗᵢ 3 (g.ofLp i)‖ ^ 2 = ‖g.ofLp i‖ ^ 2
        rw [norm_physFourierₗᵢ] }
  lpVec3CEquiv.trans (coordFourier.trans lpVec3CEquiv.symm)

/-- On `L¹ ∩ L²(ℝ³; ℂ³)`, `vec3PhysFourierₗᵢ` agrees a.e. with `(2π)^{-3/2} vec3PhysFourierInt f`. -/
theorem vec3PhysFourierₗᵢ_eq_int_ae {f : Vec3 → Vec3C}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((vec3PhysFourierₗᵢ (hf2.toLp f) : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) • vec3PhysFourierInt f k) := by
  have hcoord : ∀ i : Fin 3,
      ((vec3CProjCLM i).compLp (hf2.toLp f) : Lp ℂ 2 volume)
        = ((vec3CProjCLM i).comp_memLp' hf2).toLp (⇑(vec3CProjCLM i) ∘ f) := by
    intro i
    apply Lp.ext
    filter_upwards [(vec3CProjCLM i).coeFn_compLp (hf2.toLp f), hf2.coeFn_toLp,
      ((vec3CProjCLM i).comp_memLp' hf2).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, Function.comp_apply]
  have hae_coord : ∀ i : Fin 3,
      ((physFourierₗᵢ 3 ((vec3CProjCLM i).compLp (hf2.toLp f)) : Lp ℂ 2 volume) : Vec3 → ℂ) =ᵐ[volume]
        fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (fun x => f x i) k) := by
    intro i
    rw [hcoord i]
    have h1 : Integrable (⇑(vec3CProjCLM i) ∘ f) volume := (vec3CProjCLM i).integrable_comp hf1
    have h2 : MemLp (⇑(vec3CProjCLM i) ∘ f) 2 volume := (vec3CProjCLM i).comp_memLp' hf2
    refine (physFourierₗᵢ_eq_physFourierInt_ae h1 h2).trans (Eventually.of_forall fun k => ?_)
    have hfn : (⇑(vec3CProjCLM i) ∘ f) = fun x => f x i := rfl
    rw [hfn]; norm_num
  let w : WithLp 2 (Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :=
    (WithLp.equiv 2 _).symm fun i => physFourierₗᵢ 3 ((vec3CProjCLM i).compLp (hf2.toLp f))
  filter_upwards [(memLp_lpVec3CInv w).coeFn_toLp, hae_coord 0, hae_coord 1, hae_coord 2] with k hk h0 h1 h2
  change (((memLp_lpVec3CInv w).toLp _ : Lp Vec3C 2 volume) : Vec3 → Vec3C) k = _
  rw [hk]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma memLp_momBandProjR3 (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => if ‖k‖ < π then transverseProjC k ((g : Vec3 → Vec3C) k) else 0) 2 volume := by
  have hm : AEStronglyMeasurable (fun k : Vec3 =>
      if ‖k‖ < π then transverseProjC k ((g : Vec3 → Vec3C) k) else 0) volume := by
    have htr : AEStronglyMeasurable (fun k : Vec3 => transverseProjC k ((g : Vec3 → Vec3C) k)) volume :=
      (measurable_transverseProjC.comp_aemeasurable
        (aemeasurable_id.prodMk (Lp.aestronglyMeasurable g).aemeasurable)).aestronglyMeasurable
    have hopen : IsOpen {k : Vec3 | ‖k‖ < π} := isOpen_lt continuous_norm continuous_const
    exact (htr.indicator hopen.measurableSet).congr
      (Eventually.of_forall fun k => by simp [Set.indicator])
  refine (Lp.memLp g).norm.mono' hm (Eventually.of_forall fun k => ?_)
  split_ifs
  · exact norm_transverseProjC_le k _
  · simp

/-- Momentum-space transverse band projection `1_{|k| < π} P_⊥(k)` on `L²(ℝ³; ℂ³)`. -/
private def momBandProjR3LM :
    Lp Vec3C 2 (volume : Measure Vec3) →ₗ[ℂ] Lp Vec3C 2 (volume : Measure Vec3) where
  toFun := fun g => (memLp_momBandProjR3 g).toLp _
  map_add' := fun g h => by
    apply Lp.ext
    filter_upwards [(memLp_momBandProjR3 (g + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_momBandProjR3 g).toLp _) ((memLp_momBandProjR3 h).toLp _),
      (memLp_momBandProjR3 g).coeFn_toLp, (memLp_momBandProjR3 h).coeFn_toLp,
      Lp.coeFn_add g h] with k h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
    split_ifs
    · exact transverseProjC_add k _ _
    · simp
  map_smul' := fun c g => by
    apply Lp.ext
    filter_upwards [(memLp_momBandProjR3 (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_momBandProjR3 g).toLp _),
      (memLp_momBandProjR3 g).coeFn_toLp, Lp.coeFn_smul c g] with k h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
    split_ifs
    · exact transverseProjC_smul k c _
    · simp

def momBandProjR3 :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous momBandProjR3LM 1 fun g => by
    change ‖(memLp_momBandProjR3 g).toLp _‖ ≤ 1 * ‖g‖
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne ?_
    rw [eLpNorm_congr_ae (memLp_momBandProjR3 g).coeFn_toLp]
    refine eLpNorm_mono_ae (memLp_momBandProjR3 g).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    split_ifs
    · exact norm_transverseProjC_le k _
    · simp

lemma momBandProjR3_coeFn_ae (g : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((momBandProjR3 g : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => if ‖k‖ < π then transverseProjC k ((g : Vec3 → Vec3C) k) else 0 :=
  (memLp_momBandProjR3 g).coeFn_toLp

lemma momBandProjR3_adjoint : momBandProjR3.adjoint = momBandProjR3 := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [momBandProjR3_coeFn_ae g, momBandProjR3_coeFn_ae f] with k hg hf
  rw [hg, hf]
  split_ifs
  · exact (inner_transverseProjC_self k _ _).symm
  · simp

lemma momBandProjR3_comp_self : momBandProjR3.comp momBandProjR3 = momBandProjR3 := by
  ext1 g
  apply Lp.ext
  filter_upwards [momBandProjR3_coeFn_ae (momBandProjR3 g), momBandProjR3_coeFn_ae g] with k h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2]
  split_ifs
  · exact transverseProjC_idempotent k _
  · rfl

/-- Full-space transverse band projection `Π' = ℱ⁻¹ (1_{|k| < π} P_⊥(k)) ℱ` on `L²(ℝ³; ℂ³)`. -/
def bandProjR3 :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  vec3PhysFourierₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    (momBandProjR3.comp vec3PhysFourierₗᵢ.toLinearIsometry.toContinuousLinearMap)

lemma bandProjR3_adjoint : bandProjR3.adjoint = bandProjR3 := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ g)), f⟫_ℂ =
    ⟪g, vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ f))⟫_ℂ
  rw [← vec3PhysFourierₗᵢ.inner_map_map, vec3PhysFourierₗᵢ.apply_symm_apply,
    ← vec3PhysFourierₗᵢ.inner_map_map g, vec3PhysFourierₗᵢ.apply_symm_apply]
  have h := ContinuousLinearMap.adjoint_inner_right momBandProjR3 (vec3PhysFourierₗᵢ g) (vec3PhysFourierₗᵢ f)
  rw [momBandProjR3_adjoint] at h
  exact h.symm

lemma bandProjR3_comp_self : bandProjR3.comp bandProjR3 = bandProjR3 := by
  ext1 f
  change vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ
    (vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ f))))) =
    vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ f))
  rw [vec3PhysFourierₗᵢ.apply_symm_apply]
  congr 1
  simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (vec3PhysFourierₗᵢ f)) momBandProjR3_comp_self

lemma norm_bandProjR3_sq (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ‖bandProjR3 f‖ ^ 2 = ∫ k in Metric.ball (0 : Vec3) π,
      ‖transverseProjC k ((vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k)‖ ^ 2 := by
  have hnorm : ‖bandProjR3 f‖ = ‖momBandProjR3 (vec3PhysFourierₗᵢ f)‖ := by
    change ‖vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ f))‖ = _
    exact vec3PhysFourierₗᵢ.symm.norm_map _
  rw [hnorm]
  have hsq : ‖momBandProjR3 (vec3PhysFourierₗᵢ f)‖ ^ 2
      = ∫ k : Vec3, ‖(momBandProjR3 (vec3PhysFourierₗᵢ f) : Vec3 → Vec3C) k‖ ^ 2 := by
    have h1 : ((‖momBandProjR3 (vec3PhysFourierₗᵢ f)‖ ^ 2 : ℝ) : ℂ) =
        ⟪momBandProjR3 (vec3PhysFourierₗᵢ f), momBandProjR3 (vec3PhysFourierₗᵢ f)⟫_ℂ := by
      simp [Complex.ofReal_pow]
    have h2 : ⟪momBandProjR3 (vec3PhysFourierₗᵢ f), momBandProjR3 (vec3PhysFourierₗᵢ f)⟫_ℂ
        = ((∫ k : Vec3, ‖(momBandProjR3 (vec3PhysFourierₗᵢ f) : Vec3 → Vec3C) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun k : Vec3 => ⟪(momBandProjR3 (vec3PhysFourierₗᵢ f) : Vec3 → Vec3C) k,
            (momBandProjR3 (vec3PhysFourierₗᵢ f) : Vec3 → Vec3C) k⟫_ℂ)
          = fun k => ((‖(momBandProjR3 (vec3PhysFourierₗᵢ f) : Vec3 → Vec3C) k‖ ^ 2 : ℝ) : ℂ) := by
        funext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hpt]
      exact Complex.ofRealCLM.integral_comp_comm (Lp.memLp _).norm.integrable_sq
    exact Complex.ofReal_inj.1 (h1.trans h2)
  rw [hsq, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ f)] with k hk
  rw [hk]
  by_cases hball : k ∈ Metric.ball (0 : Vec3) π
  · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hball
    simp only [Set.indicator_of_mem hball, hlt, ↓reduceIte]
  · have hge : ¬‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hball
    simp only [Set.indicator_of_notMem hball, hge, ↓reduceIte, norm_zero, zero_pow two_ne_zero]

private lemma memLp_mulRealOpVec3 {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => (φ x : ℂ) • (f : Vec3 → Vec3C) x) 2 volume := by
  refine ((Lp.memLp f).norm.const_mul M).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- Bounded real multiplication operator `M_φ` on `L²(ℝ³; ℂ³)`. -/
def mulRealOpVec3 {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulRealOpVec3 hφ_meas hM f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mulRealOpVec3 hφ_meas hM (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulRealOpVec3 hφ_meas hM f).toLp _) ((memLp_mulRealOpVec3 hφ_meas hM g).toLp _),
          (memLp_mulRealOpVec3 hφ_meas hM f).coeFn_toLp, (memLp_mulRealOpVec3 hφ_meas hM g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mulRealOpVec3 hφ_meas hM (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulRealOpVec3 hφ_meas hM f).toLp _),
          (memLp_mulRealOpVec3 hφ_meas hM f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    M fun f => by
      change ‖(memLp_mulRealOpVec3 hφ_meas hM f).toLp _‖ ≤ M * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      conv_rhs => rw [← ENNReal.toReal_ofReal hM_nn, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) ?_
      rw [eLpNorm_congr_ae (memLp_mulRealOpVec3 hφ_meas hM f).coeFn_toLp]
      have hsc : eLpNorm ((M : ℂ) • (f : Vec3 → Vec3C)) 2 volume =
          ENNReal.ofReal M * eLpNorm f 2 volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM_nn]
      rw [← hsc]
      refine eLpNorm_mono_ae (memLp_mulRealOpVec3 hφ_meas hM f).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      change ‖(φ x : ℂ) • (f : Vec3 → Vec3C) x‖ ≤ ‖(M : ℂ) • (f : Vec3 → Vec3C) x‖
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

lemma mulRealOpVec3_coeFn_ae {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((mulRealOpVec3 hφ_meas hM_nn hM f : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => (φ x : ℂ) • (f : Vec3 → Vec3C) x :=
  (memLp_mulRealOpVec3 hφ_meas hM f).coeFn_toLp

lemma mulRealOpVec3_adjoint {φ : Vec3 → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) :
    (mulRealOpVec3 hφ_meas hM_nn hM).adjoint = mulRealOpVec3 hφ_meas hM_nn hM := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulRealOpVec3_coeFn_ae hφ_meas hM_nn hM g,
    mulRealOpVec3_coeFn_ae hφ_meas hM_nn hM f] with x hg hf
  rw [hg, hf, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Measurable real orthonormal polarization frame `e_0(ξ), e_1(ξ) ⊥ ξ`, `e_2(ξ) = ξ̂` for `ξ ≠ 0`
(via `PhysicsFourier.householderToUnit`), and standard basis at `ξ = 0`. -/
def polFrame (ξ : Vec3) (j : Fin 3) : Vec3 :=
  if hξ : ξ = 0 then stdBasis j
  else
    let u : Vec3 := ‖ξ‖⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']
    let Q := householderToUnit (by norm_num) u hu
    if j = 0 then Q (stdBasis 1)
    else if j = 1 then Q (stdBasis 2)
    else Q (stdBasis 0)

lemma polFrame_two {ξ : Vec3} (hξ : ξ ≠ 0) : polFrame ξ 2 = ‖ξ‖⁻¹ • ξ := by
  simp only [polFrame, Fin.reduceEq, ↓reduceIte]
  rw [dite_eq_right_of_eq_false (eq_false hξ)]
  exact householderToUnit_apply_zero (by norm_num) (‖ξ‖⁻¹ • ξ) _

lemma polFrame_orthonormal (ξ : Vec3) : Orthonormal ℝ (polFrame ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have heq : polFrame 0 = stdBasis := by funext j; simp [polFrame]
    rw [heq]; exact orthonormal_stdBasis 3
  · have hu : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']
    let Q := householderToUnit (by norm_num) (‖ξ‖⁻¹ • ξ) hu
    let perm : Fin 3 → Fin 3 := fun j => if j = 0 then 1 else if j = 1 then 2 else 0
    have hperm_inj : Function.Injective perm := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [perm]
    have hpol : ∀ j, polFrame ξ j = Q (stdBasis (perm j)) := fun j => by
      fin_cases j <;> simp [polFrame, hξ, Q, perm]
    rw [orthonormal_iff_ite]
    intro i j
    rw [hpol i, hpol j, Q.inner_map_map, (orthonormal_iff_ite.1 (orthonormal_stdBasis 3)) (perm i) (perm j)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hperm_inj.ne hij]

lemma norm_polFrame (ξ : Vec3) (j : Fin 3) : ‖polFrame ξ j‖ = 1 :=
  (polFrame_orthonormal ξ).1 j

lemma sum_norm_inner_polFrame_sq (ξ : Vec3) (v : Vec3C) :
    ∑ j : Fin 3, ‖⟪vecToComplex 3 (polFrame ξ j), v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have horthC : Orthonormal ℂ (fun j : Fin 3 => vecToComplex 3 (polFrame ξ j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hre : ⟪vecToComplex 3 (polFrame ξ i), vecToComplex 3 (polFrame ξ j)⟫_ℂ
        = (⟪polFrame ξ i, polFrame ξ j⟫_ℝ : ℂ) := by
      simp only [PiLp.inner_apply, vecToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal,
        conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hre, (orthonormal_iff_ite.1 (polFrame_orthonormal ξ)) i j]
    split_ifs <;> simp
  let b : OrthonormalBasis (Fin 3) ℂ Vec3C := OrthonormalBasis.mkOfOrthogonalEqBot horthC (by
    have hspan : Submodule.span ℂ (Set.range fun j : Fin 3 => vecToComplex 3 (polFrame ξ j)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card horthC.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    rw [hspan, Submodule.top_orthogonal_eq_bot])
  have hsum := b.sum_sq_norm_inner_right v
  have hcoe : ∀ j : Fin 3, (b j : Vec3C) = vecToComplex 3 (polFrame ξ j) := fun j => by
    simp [b]
  simpa only [hcoe] using hsum

lemma measurable_polFrame (j : Fin 3) : Measurable (fun ξ : Vec3 => polFrame ξ j) := by
  let v : Vec3 := if j = 0 then stdBasis 1 else if j = 1 then stdBasis 2 else stdBasis 0
  let e0 : Vec3 := stdBasis 0
  let u : Vec3 → Vec3 := fun ξ => ‖ξ‖⁻¹ • ξ
  have hu_meas : Measurable u :=
    (continuous_norm.measurable.inv).smul measurable_id
  let w : Vec3 → Vec3 := fun ξ => ‖u ξ - e0‖⁻¹ • (u ξ - e0)
  have hw_meas : Measurable w :=
    ((hu_meas.sub measurable_const).norm.inv).smul (hu_meas.sub measurable_const)
  let refl : Vec3 → Vec3 := fun ξ => v - (2 * ⟪w ξ, v⟫_ℝ) • w ξ
  have hrefl_meas : Measurable refl := by
    have hsc : Measurable (fun ξ : Vec3 => 2 * ⟪w ξ, v⟫_ℝ) :=
      measurable_const.mul (continuous_inner.measurable.comp (hw_meas.prodMk measurable_const))
    exact measurable_const.sub (hsc.smul hw_meas)
  have heq : (fun ξ : Vec3 => polFrame ξ j) = fun ξ =>
      if ξ = 0 then stdBasis j
      else if u ξ = e0 then v
      else refl ξ := by
    funext ξ
    by_cases hξ : ξ = 0
    · simp [polFrame, hξ]
    · simp only [hξ, ↓reduceIte, ↓reduceDIte, polFrame]
      have hmatch : (if j = 0 then householderToUnit (by norm_num) (u ξ)
            (by simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']) (stdBasis 1)
          else if j = 1 then householderToUnit (by norm_num) (u ξ)
            (by simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']) (stdBasis 2)
          else householderToUnit (by norm_num) (u ξ)
            (by simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']) (stdBasis 0))
          = householderToUnit (by norm_num) (u ξ) (by
              simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']) v := by
        fin_cases j <;> rfl
      rw [hmatch]
      dsimp only [householderToUnit]
      split_ifs with hu0 h1 h2
      · rfl
      · exact absurd hu0 h1
      · exact absurd h2 hu0
      · rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hu_meas measurable_const) measurable_const hrefl_meas)

/-- Pointwise coherent state function `Φ_{x, ξ, j}(y) = e^{i ⟪ξ, y⟫} φ₀(y - x) e_j(ξ)`. -/
def coherentStateFn (t : ℝ) (x ξ : Vec3) (j : Fin 3) (y : Vec3) : Vec3C :=
  (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ)) •
    vecToComplex 3 (polFrame ξ j)

lemma memLp_coherentStateFn {t : ℝ} (ht : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    MemLp (coherentStateFn t x ξ j) 2 volume := by
  have hcont : Continuous (coherentStateFn t x ξ j) := by
    unfold coherentStateFn coherentPhi0; fun_prop
  refine memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable |>.2 ?_
  have h1 : Integrable (fun y : Vec3 => coherentPhi0 t (y - x) ^ 2) volume := by
    have h0 := (memLp_coherentPhi0_complex ht).norm.integrable_sq
    have h0' : Integrable (fun z : Vec3 => coherentPhi0 t z ^ 2) volume := by
      refine h0.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (coherentPhi0_nonneg ht z)]
    exact h0'.comp_sub_right x
  refine h1.congr (Eventually.of_forall fun y => ?_)
  dsimp only; unfold coherentStateFn
  rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (coherentPhi0_nonneg ht _), (vecToComplex 3).norm_map,
    norm_polFrame ξ j, mul_one]

lemma integrable_coherentStateFn {t : ℝ} (ht : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    Integrable (coherentStateFn t x ξ j) volume := by
  have hcont : Continuous (coherentStateFn t x ξ j) := by
    unfold coherentStateFn coherentPhi0; fun_prop
  have hdom : Integrable (fun y : Vec3 => coherentPhi0 t (y - x)) volume := by
    have h0 := (integrable_coherentPhi0_complex ht).norm
    have h0' : Integrable (coherentPhi0 t) volume := by
      refine h0.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (coherentPhi0_nonneg ht z)]
    exact h0'.comp_sub_right x
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  unfold coherentStateFn
  rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (coherentPhi0_nonneg ht _), (vecToComplex 3).norm_map,
    norm_polFrame ξ j, mul_one]

/-- Coherent state vector `Φ_{x, ξ, j} ∈ L²(ℝ³; ℂ³)`. -/
def coherentState {t : ℝ} (ht : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    Lp Vec3C 2 (volume : Measure Vec3) :=
  (memLp_coherentStateFn ht x ξ j).toLp (coherentStateFn t x ξ j)

lemma norm_coherentState {t : ℝ} (ht : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    ‖coherentState ht x ξ j‖ = 1 := by
  suffices hsq : ‖coherentState ht x ξ j‖ ^ 2 = 1 by nlinarith [norm_nonneg (coherentState ht x ξ j)]
  have h1 : ((‖coherentState ht x ξ j‖ ^ 2 : ℝ) : ℂ) =
      ⟪coherentState ht x ξ j, coherentState ht x ξ j⟫_ℂ := by
    simp [Complex.ofReal_pow]
  have h2 : ⟪coherentState ht x ξ j, coherentState ht x ξ j⟫_ℂ = 1 := by
    rw [L2.inner_def]
    have h3 : ∫ y : Vec3, ⟪(coherentState ht x ξ j : Vec3 → Vec3C) y,
          (coherentState ht x ξ j : Vec3 → Vec3C) y⟫_ℂ
        = ∫ y : Vec3, ((coherentPhi0 t (y - x) ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_coherentStateFn ht x ξ j).coeFn_toLp] with y hy
      change ⟪((memLp_coherentStateFn ht x ξ j).toLp (coherentStateFn t x ξ j) : Vec3 → Vec3C) y,
        ((memLp_coherentStateFn ht x ξ j).toLp (coherentStateFn t x ξ j) : Vec3 → Vec3C) y⟫_ℂ = _
      have hny : ‖coherentStateFn t x ξ j y‖ = coherentPhi0 t (y - x) := by
        unfold coherentStateFn
        rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (coherentPhi0_nonneg ht _), (vecToComplex 3).norm_map,
          norm_polFrame ξ j, mul_one]
      rw [hy, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hny, Complex.ofReal_pow]; rfl
    rw [h3]
    have h0_z : Integrable (fun z : Vec3 => coherentPhi0 t z ^ 2) volume :=
      (memLp_coherentPhi0_complex ht).norm.integrable_sq.congr
        (Eventually.of_forall fun z => by
          dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (coherentPhi0_nonneg ht z)])
    have h0 : Integrable (fun y : Vec3 => coherentPhi0 t (y - x) ^ 2) volume :=
      h0_z.comp_sub_right x
    change ∫ y : Vec3, Complex.ofRealCLM (coherentPhi0 t (y - x) ^ 2) = 1
    rw [Complex.ofRealCLM.integral_comp_comm h0, integral_sub_right_eq_self (fun z => coherentPhi0 t z ^ 2) x,
      integral_coherentPhi0_sq ht, Complex.ofRealCLM_apply, Complex.ofReal_one]
  exact Complex.ofReal_inj.1 (h1.trans h2)

/-- Exact physics Fourier integral of `coherentStateFn t x ξ j`:
`Φ̂_{x, ξ, j}(k) = e^{-i ⟪k - ξ, x⟫} φ̂₀(k - ξ) e_j(ξ)`. -/
theorem vec3PhysFourierInt_coherentStateFn {t : ℝ} (_ht : 0 < t) (x ξ : Vec3) (j : Fin 3) (k : Vec3) :
    vec3PhysFourierInt (coherentStateFn t x ξ j) k =
      (Complex.exp (-Complex.I * (⟪k - ξ, x⟫_ℝ : ℂ)) *
        physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)) •
        vecToComplex 3 (polFrame ξ j) := by
  ext i
  rw [vec3PhysFourierInt_apply, PiLp.smul_apply, smul_eq_mul]
  unfold physFourierInt coherentStateFn
  have hshift := integral_add_left_eq_self (μ := (volume : Measure Vec3))
    (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
      (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ) *
        vecToComplex 3 (polFrame ξ j) i)) x
  change ∫ y : Vec3, Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
      (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ) *
        vecToComplex 3 (polFrame ξ j) i) = _
  rw [← hshift, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [add_sub_cancel_left]
  have hexp : Complex.exp (-Complex.I * (⟪k, x + z⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x + z⟫_ℝ : ℂ))
      = Complex.exp (-Complex.I * (⟪k - ξ, x⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪k - ξ, z⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [inner_add_right, inner_sub_left, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  calc Complex.exp (-Complex.I * (⟪k, x + z⟫_ℝ : ℂ)) *
        (Complex.exp (Complex.I * (⟪ξ, x + z⟫_ℝ : ℂ)) * (coherentPhi0 t z : ℂ) *
          vecToComplex 3 (polFrame ξ j) i)
      = (Complex.exp (-Complex.I * (⟪k, x + z⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x + z⟫_ℝ : ℂ))) *
        (coherentPhi0 t z : ℂ) * vecToComplex 3 (polFrame ξ j) i := by ring
    _ = Complex.exp (-Complex.I * (⟪k - ξ, x⟫_ℝ : ℂ)) *
        (Complex.exp (-Complex.I * (⟪k - ξ, z⟫_ℝ : ℂ)) * (coherentPhi0 t z : ℂ)) *
        vecToComplex 3 (polFrame ξ j) i := by rw [hexp]; ring

/-- Phase-space measure `dx dξ / (2π)³ ⊗ counting(j)` on `(ℝ³ × ℝ³) × Fin 3`. -/
def coherentFrameMeasure : Measure ((Vec3 × Vec3) × Fin 3) :=
  ENNReal.ofReal (((2 * π) ^ 3)⁻¹) •
    (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod Measure.count)

private lemma aemeasurable_slice_coherentFrameMeasure {β : Type*} [MeasurableSpace β]
    {F : (Vec3 × Vec3) × Fin 3 → β} (hF : AEMeasurable F coherentFrameMeasure) (j : Fin 3) :
    AEMeasurable (fun p : Vec3 × Vec3 => F (p, j)) (volume.prod volume) := by
  have hpi := pi_pos
  have hc_ne : ENNReal.ofReal (((2 * π) ^ 3)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hac : (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod Measure.count) ≪ coherentFrameMeasure :=
    Measure.AbsolutelyContinuous.mk fun s _ hs => by
      unfold coherentFrameMeasure at hs
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_left hc_ne
  have hF' : AEMeasurable F (((volume : Measure Vec3).prod volume).prod Measure.count) :=
    hF.mono_ac hac
  have hswap_ae : ∀ᵐ q ∂(Measure.count.prod ((volume : Measure Vec3).prod volume)),
      F (q.2, q.1) = hF'.mk F (q.2, q.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF'.ae_eq_mk
  have hcount := Measure.ae_ae_of_ae_prod hswap_ae
  have hj : ∀ᵐ p ∂(volume.prod volume), F (p, j) = hF'.mk F (p, j) := by
    by_contra hnot
    have hpos : (0 : ℝ≥0∞) < Measure.count ({j} : Set (Fin 3)) := by simp
    have hsub : ({j} : Set (Fin 3)) ⊆ {j' | ¬∀ᵐ p ∂(volume.prod volume), F (p, j') = hF'.mk F (p, j')} :=
      Set.singleton_subset_iff.2 hnot
    have hzero : Measure.count {j' : Fin 3 | ¬∀ᵐ p ∂(volume.prod volume), F (p, j') = hF'.mk F (p, j')} = 0 :=
      ae_iff.1 hcount
    exact not_lt_of_ge (hzero ▸ measure_mono hsub) hpos
  exact (hF'.measurable_mk.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr
    (hj.mono fun p hp => hp.symm)

lemma lintegral_coherentFrameMeasure (F : (Vec3 × Vec3) × Fin 3 → ℝ≥0∞) (hF : AEMeasurable F coherentFrameMeasure) :
    ∫⁻ a, F a ∂coherentFrameMeasure =
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ∑ j : Fin 3, ∫⁻ x : Vec3, ∫⁻ ξ : Vec3, F ((x, ξ), j) := by
  have hpi := pi_pos
  have hc_ne : ENNReal.ofReal (((2 * π) ^ 3)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hac : (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod Measure.count) ≪ coherentFrameMeasure :=
    Measure.AbsolutelyContinuous.mk fun s _ hs => by
      unfold coherentFrameMeasure at hs
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_left hc_ne
  have hF' : AEMeasurable F (((volume : Measure Vec3).prod volume).prod Measure.count) :=
    hF.mono_ac hac
  rw [coherentFrameMeasure, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [lintegral_prod_symm _ hF', lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact lintegral_prod _ (aemeasurable_slice_coherentFrameMeasure hF j)

/-- Explicit Fourier representation of `⟪Φ_{x, ξ, j}, f⟫_ℂ` for any `f ∈ L²(ℝ³; ℂ³)`. -/
lemma inner_coherentState_eq_fourier {t : ℝ} (ht : 0 < t) (x ξ : Vec3) (j : Fin 3)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ⟪coherentState ht x ξ j, f⟫_ℂ =
      ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) *
        physFourierInt (fun k : Vec3 =>
          physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ) *
            ⟪vecToComplex 3 (polFrame ξ j), (vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k⟫_ℂ) (-x) := by
  rw [← vec3PhysFourierₗᵢ.inner_map_map, L2.inner_def]
  change _ = _ * ∫ k : Vec3, Complex.exp (-Complex.I * (⟪-x, k⟫_ℝ : ℂ)) *
    (physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ) *
      ⟪vecToComplex 3 (polFrame ξ j), (vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k⟫_ℂ)
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [vec3PhysFourierₗᵢ_eq_int_ae (integrable_coherentStateFn ht x ξ j)
    (memLp_coherentStateFn ht x ξ j)] with k hk
  change ⟪(vec3PhysFourierₗᵢ ((memLp_coherentStateFn ht x ξ j).toLp (coherentStateFn t x ξ j)) : Vec3 → Vec3C) k,
    (vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k⟫_ℂ = _
  rw [hk, vec3PhysFourierInt_coherentStateFn ht x ξ j k, smul_smul, inner_smul_left]
  have hreal : starRingEnd ℂ (physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ))
      = physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ) := by
    rw [physFourierInt_coherentPhi0 ht (k - ξ), Complex.conj_ofReal]
  have hconj_exp : starRingEnd ℂ (Complex.exp (-Complex.I * (⟪k - ξ, x⟫_ℝ : ℂ)))
      = Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * Complex.exp (-Complex.I * (⟪-x, k⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, inner_sub_left,
      inner_neg_left, real_inner_comm x k, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  simp only [map_mul, Complex.conj_ofReal, hreal, hconj_exp]
  ring

lemma aemeasurable_inner_coherentState {t : ℝ} (ht : 0 < t)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 => ⟪coherentState ht a.1.1 a.1.2 a.2, f⟫_ℂ)
      coherentFrameMeasure := by
  have hrew : ∀ a : (Vec3 × Vec3) × Fin 3,
      ⟪coherentState ht a.1.1 a.1.2 a.2, f⟫_ℂ =
        ∫ y : Vec3, (Complex.exp (-Complex.I * (⟪a.1.2, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - a.1.1) : ℂ)) *
          ⟪vecToComplex 3 (polFrame a.1.2 a.2), (f : Vec3 → Vec3C) y⟫_ℂ := fun ⟨⟨x, ξ⟩, j⟩ => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coherentStateFn ht x ξ j).coeFn_toLp] with y hy
    change ⟪((memLp_coherentStateFn ht x ξ j).toLp (coherentStateFn t x ξ j) : Vec3 → Vec3C) y,
      (f : Vec3 → Vec3C) y⟫_ℂ = _
    rw [hy]
    unfold coherentStateFn
    rw [inner_smul_left, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp_rw [hrew]
  have hm_all : AEStronglyMeasurable
      (fun p : ((Vec3 × Vec3) × Fin 3) × Vec3 =>
        (Complex.exp (-Complex.I * (⟪p.1.1.2, p.2⟫_ℝ : ℂ)) * (coherentPhi0 t (p.2 - p.1.1.1) : ℂ)) *
          ⟪vecToComplex 3 (polFrame p.1.1.2 p.1.2), (f : Vec3 → Vec3C) p.2⟫_ℂ)
      (coherentFrameMeasure.prod volume) := by
    have h1 : Measurable (fun p : ((Vec3 × Vec3) × Fin 3) × Vec3 =>
        Complex.exp (-Complex.I * (⟪p.1.1.2, p.2⟫_ℝ : ℂ)) * (coherentPhi0 t (p.2 - p.1.1.1) : ℂ)) := by
      have ha : Continuous (fun p : ((Vec3 × Vec3) × Fin 3) × Vec3 =>
          Complex.exp (-Complex.I * (⟪p.1.1.2, p.2⟫_ℝ : ℂ)) * (coherentPhi0 t (p.2 - p.1.1.1) : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_inner.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))))).mul
          (Complex.continuous_ofReal.comp ((continuous_coherentPhi0 t).comp
            (continuous_snd.sub (continuous_fst.comp (continuous_fst.comp continuous_fst)))))
      exact ha.measurable
    have hpol_m : Measurable (fun a : (Vec3 × Vec3) × Fin 3 => vecToComplex 3 (polFrame a.1.2 a.2)) := by
      have hpf : Measurable (fun p : Vec3 × Fin 3 => polFrame p.1 p.2) := by
        have hrew : (fun p : Vec3 × Fin 3 => polFrame p.1 p.2) = fun p =>
            if p.2 = 0 then polFrame p.1 0 else if p.2 = 1 then polFrame p.1 1 else polFrame p.1 2 := by
          funext ⟨ξ, j⟩; fin_cases j <;> simp
        rw [hrew]
        refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
          ((measurable_polFrame 0).comp measurable_fst)
          (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
            ((measurable_polFrame 1).comp measurable_fst)
            ((measurable_polFrame 2).comp measurable_fst))
      exact (vecToComplex 3).continuous.measurable.comp
        (hpf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h2 : AEStronglyMeasurable (fun p : ((Vec3 × Vec3) × Fin 3) × Vec3 =>
        ⟪vecToComplex 3 (polFrame p.1.1.2 p.1.2), (f : Vec3 → Vec3C) p.2⟫_ℂ)
        (coherentFrameMeasure.prod volume) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hpol_m.comp measurable_fst).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable f).comp_snd)
    exact h1.aestronglyMeasurable.mul h2
  exact hm_all.integral_prod_right'.aemeasurable

/-- **Parseval frame identity** (`sec4_upper`, lines 92–96):
`∫⁻ a, ENNReal.ofReal (‖⟪Φ_a, f⟫‖²) ∂coherentFrameMeasure = ENNReal.ofReal (‖f‖²)` for all `f ∈ L²(ℝ³; ℂ³)`. -/
theorem coherentState_parseval {t : ℝ} (ht : 0 < t) (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ∫⁻ a, ENNReal.ofReal (‖⟪coherentState ht a.1.1 a.1.2 a.2, f⟫_ℂ‖ ^ 2) ∂coherentFrameMeasure =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have hpi := pi_pos
  have hmeas_a : AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (‖⟪coherentState ht a.1.1 a.1.2 a.2, f⟫_ℂ‖ ^ 2)) coherentFrameMeasure :=
    ((aemeasurable_inner_coherentState ht f).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_coherentFrameMeasure _ hmeas_a]
  -- For fixed `(ξ, j)`, apply Plancherel in `x`!
  let fhat : Vec3 → Vec3C := (vec3PhysFourierₗᵢ f : Vec3 → Vec3C)
  have hfhat_mem : MemLp fhat 2 volume := Lp.memLp (vec3PhysFourierₗᵢ f)
  have hslice : ∀ (j : Fin 3) (ξ : Vec3),
      ∫⁻ x : Vec3, ENNReal.ofReal (‖⟪coherentState ht x ξ j, f⟫_ℂ‖ ^ 2) =
        ∫⁻ k : Vec3, ENNReal.ofReal
          (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
            ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2) := by
    intro j ξ
    let g : Vec3 → ℂ := fun k =>
      physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ) *
        ⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ
    have hg_phi_cont : Continuous (fun k : Vec3 =>
        physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)) := by
      have : (fun k : Vec3 => physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ))
          = fun k => (((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖k - ξ‖ ^ 2) : ℝ) : ℂ) :=
        funext fun k => physFourierInt_coherentPhi0 ht (k - ξ)
      rw [this]; fun_prop
    have hg_phi_bdd : ∀ k : Vec3, ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖
        ≤ (8 * π * t ^ 2) ^ ((3 : ℝ) / 4) := fun k => by
      rw [physFourierInt_coherentPhi0 ht (k - ξ), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖k - ξ‖]))
    have hg_inner_mem : MemLp (fun k : Vec3 => ⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ) 2 volume := by
      refine hfhat_mem.norm.mono'
        (continuous_inner.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk hfhat_mem.aestronglyMeasurable))
        (Eventually.of_forall fun k => ?_)
      calc ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖
          ≤ ‖vecToComplex 3 (polFrame ξ j)‖ * ‖fhat k‖ := norm_inner_le_norm _ _
        _ = ‖fhat k‖ := by rw [(vecToComplex 3).norm_map, norm_polFrame, one_mul]
    have hg_phi_mem : MemLp (fun k : Vec3 =>
        physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)) 2 volume := by
      refine memLp_two_iff_integrable_sq_norm hg_phi_cont.aestronglyMeasurable |>.2 ?_
      have h1 : Integrable (fun k : Vec3 => (2 * π) ^ 3 * coherentGammaHat t (k - ξ)) volume := by
        have h0 : Integrable (fun k : Vec3 => coherentGammaHat t (k - ξ)) volume :=
          ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 2 * t ^ 2)).const_mul
            ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2))).comp_sub_right ξ
        exact h0.const_mul ((2 * π) ^ 3)
      refine h1.congr (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [← norm_sq_physFourierInt_coherentPhi0 ht (k - ξ), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hg1 : Integrable g volume := hg_phi_mem.integrable_mul hg_inner_mem
    have hg2 : MemLp g 2 volume := by
      refine (hg_inner_mem.norm.const_mul ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4))).mono'
        (hg_phi_cont.aestronglyMeasurable.mul hg_inner_mem.aestronglyMeasurable)
        (Eventually.of_forall fun k => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg_phi_bdd k) (norm_nonneg _)
    have hplanch := plancherel_physFourierInt hg1 hg2
    have hpt : ∀ x : Vec3, ‖⟪coherentState ht x ξ j, f⟫_ℂ‖ ^ 2
        = ((2 * π) ^ 3)⁻¹ * ‖physFourierInt g (-x)‖ ^ 2 := fun x => by
      rw [inner_coherentState_eq_fourier ht x ξ j f]
      have hexp1 : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
        have : -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [g, fhat, norm_mul, mul_pow, hexp1, mul_one, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) _)]
      congr 1
      rw [← Real.rpow_natCast ((2 * π) ^ _) 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        show (2 * π) ^ (3 : ℝ) = (2 * π) ^ (3 : ℕ) by norm_cast]
      ring
    simp_rw [hpt]
    have hint_x : Integrable (fun x : Vec3 => ((2 * π) ^ 3)⁻¹ * ‖physFourierInt g (-x)‖ ^ 2) volume :=
      (hplanch.1.norm.integrable_sq.comp_neg).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ => by positivity),
      integral_const_mul, integral_neg_eq_self (fun y => ‖physFourierInt g y‖ ^ 2) volume,
      hplanch.2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hint_k : Integrable (fun k : Vec3 =>
        ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
          ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2) volume := by
      refine hg2.norm.integrable_sq.congr (Eventually.of_forall fun k => ?_)
      dsimp only [g]; rw [norm_mul, mul_pow]
    have heq_lin : ENNReal.ofReal (∫ k : Vec3, ‖g k‖ ^ 2) =
        ∫⁻ k : Vec3, ENNReal.ofReal
          (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
            ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg2.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun k => ?_
      simp only [g, norm_mul, mul_pow]
    exact heq_lin
  -- Swap `x` and `ξ` in each `j`-term, apply `hslice`, sum over `j`, then swap `ξ` and `k`!
  have hswap1 : ∀ j : Fin 3,
      ∫⁻ x : Vec3, ∫⁻ ξ : Vec3, ENNReal.ofReal (‖⟪coherentState ht x ξ j, f⟫_ℂ‖ ^ 2) =
        ∫⁻ ξ : Vec3, ∫⁻ x : Vec3, ENNReal.ofReal (‖⟪coherentState ht x ξ j, f⟫_ℂ‖ ^ 2) := fun j =>
    lintegral_lintegral_swap (aemeasurable_slice_coherentFrameMeasure hmeas_a j)
  simp_rw [hswap1, hslice]
  -- Move `∑ j` inside `∫⁻ ξ ∫⁻ k`.
  have hmeas_jk : ∀ j : Fin 3, AEMeasurable (fun p : Vec3 × Vec3 =>
      ENNReal.ofReal (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2 *
        ‖⟪vecToComplex 3 (polFrame p.1 j), fhat p.2⟫_ℂ‖ ^ 2)) (volume.prod volume) := by
    intro j
    have h1 : Continuous (fun p : Vec3 × Vec3 =>
        ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2) := by
      have : (fun p : Vec3 × Vec3 =>
            ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2)
          = fun p => ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖p.2 - p.1‖ ^ 2)) ^ 2 := by
        funext p
        rw [physFourierInt_coherentPhi0 ht (p.2 - p.1), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [this]; fun_prop
    have h2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        ⟪vecToComplex 3 (polFrame p.1 j), fhat p.2⟫_ℂ) (volume.prod volume) :=
      continuous_inner.comp_aestronglyMeasurable
        (((vecToComplex 3).continuous.measurable.comp (measurable_polFrame j)).comp measurable_fst |>.aestronglyMeasurable.prodMk
          hfhat_mem.aestronglyMeasurable.comp_snd)
    exact (h1.aestronglyMeasurable.mul (h2.norm.pow 2)).aemeasurable.ennreal_ofReal
  have hmeas_int_j : ∀ j : Fin 3, AEMeasurable (fun ξ : Vec3 =>
      ∫⁻ k : Vec3, ENNReal.ofReal
        (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
          ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2)) volume :=
    fun j => (hmeas_jk j).lintegral_prod_right'
  rw [← lintegral_finsetSum' _ fun j _ => hmeas_int_j j]
  have hsum_k : ∀ ξ : Vec3,
      (∑ j : Fin 3, ∫⁻ k : Vec3, ENNReal.ofReal
        (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
          ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2))
      = ∫⁻ k : Vec3, ENNReal.ofReal
        (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 * ‖fhat k‖ ^ 2) := by
    intro ξ
    have hm_k : ∀ j : Fin 3, AEMeasurable (fun k : Vec3 =>
        ENNReal.ofReal (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 *
          ‖⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ‖ ^ 2)) volume := by
      intro j
      have h1 : Continuous (fun k : Vec3 =>
          ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2) := by
        have : (fun k : Vec3 => ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2)
            = fun k => ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖k - ξ‖ ^ 2)) ^ 2 := by
          funext k; rw [physFourierInt_coherentPhi0 ht (k - ξ), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [this]; fun_prop
      have h2 : AEStronglyMeasurable (fun k : Vec3 => ⟪vecToComplex 3 (polFrame ξ j), fhat k⟫_ℂ) volume :=
        continuous_inner.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk hfhat_mem.aestronglyMeasurable)
      exact (h1.aestronglyMeasurable.mul (h2.norm.pow 2)).aemeasurable.ennreal_ofReal
    rw [← lintegral_finsetSum' _ fun j _ => hm_k j]
    refine lintegral_congr fun k => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← Finset.mul_sum,
      sum_norm_inner_polFrame_sq ξ (fhat k)]
  simp_rw [hsum_k]
  have hmeas_prod : AEMeasurable (fun p : Vec3 × Vec3 =>
      ENNReal.ofReal (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2 *
        ‖fhat p.2‖ ^ 2)) (volume.prod volume) := by
    have h1 : Continuous (fun p : Vec3 × Vec3 =>
        ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2) := by
      have : (fun p : Vec3 × Vec3 =>
            ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (p.2 - p.1)‖ ^ 2)
          = fun p => ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) * Real.exp (-t ^ 2 * ‖p.2 - p.1‖ ^ 2)) ^ 2 := by
        funext p; rw [physFourierInt_coherentPhi0 ht (p.2 - p.1), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this]; fun_prop
    exact (h1.aestronglyMeasurable.mul (hfhat_mem.aestronglyMeasurable.comp_snd.norm.pow 2)).aemeasurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas_prod, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hinner_k : ∀ k : Vec3,
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ∫⁻ ξ : Vec3, ENNReal.ofReal
          (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 * ‖fhat k‖ ^ 2)
      = ENNReal.ofReal (‖fhat k‖ ^ 2) := by
    intro k
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∀ ξ : Vec3,
        ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
          ENNReal.ofReal (‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (k - ξ)‖ ^ 2 * ‖fhat k‖ ^ 2)
        = ENNReal.ofReal (coherentGammaHat t (k - ξ)) * ENNReal.ofReal (‖fhat k‖ ^ 2) := fun ξ => by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        norm_sq_physFourierInt_coherentPhi0 ht (k - ξ),
        ENNReal.ofReal_mul (coherentGammaHat_nonneg ht _)]
    simp_rw [hpt]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hgam_int : Integrable (fun ξ : Vec3 => coherentGammaHat t (k - ξ)) volume := by
      have h0 : Integrable (coherentGammaHat t) volume :=
        (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 2 * t ^ 2)).const_mul _
      exact h0.comp_sub_left k
    rw [← ofReal_integral_eq_lintegral_ofReal hgam_int (Eventually.of_forall fun _ => coherentGammaHat_nonneg ht _),
      integral_sub_left_eq_self (coherentGammaHat t) volume k, integral_coherentGammaHat ht,
      ENNReal.ofReal_one, one_mul]
  simp_rw [hinner_k]
  rw [← ofReal_integral_eq_lintegral_ofReal hfhat_mem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  have hnorm_fhat : ‖vec3PhysFourierₗᵢ f‖ ^ 2 = ∫ k : Vec3, ‖fhat k‖ ^ 2 := by
    have h1 : ((‖vec3PhysFourierₗᵢ f‖ ^ 2 : ℝ) : ℂ) = ⟪vec3PhysFourierₗᵢ f, vec3PhysFourierₗᵢ f⟫_ℂ := by
      simp [Complex.ofReal_pow]
    have h2 : ⟪vec3PhysFourierₗᵢ f, vec3PhysFourierₗᵢ f⟫_ℂ = ((∫ k : Vec3, ‖fhat k‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun k : Vec3 => ⟪fhat k, fhat k⟫_ℂ) = fun k => ((‖fhat k‖ ^ 2 : ℝ) : ℂ) := by
        funext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hpt]
      exact Complex.ofRealCLM.integral_comp_comm hfhat_mem.norm.integrable_sq
    exact Complex.ofReal_inj.1 (h1.trans h2)
  rw [← hnorm_fhat, vec3PhysFourierₗᵢ.norm_map]

end VectorFourierAndFrame

/-! ### Section 3: Regularized Profiles `CoherentProfile` and `(1 - Δ) h_x` Bounds -/

section ProfileAndErrorEstimates

/-- Explicit spatial gradient of `coherentPhi0 t`: `∇φ₀(z) = -(z / (2 t²)) φ₀(z)`. -/
def gradCoherentPhi0 (t : ℝ) (z : Vec3) : Vec3 :=
  (-(1 / (2 * t ^ 2)) * coherentPhi0 t z) • z

/-- Explicit Laplacian of `coherentPhi0 t`: `Δφ₀(z) = (‖z‖² / (4 t⁴) - 3 / (2 t²)) φ₀(z)`. -/
def lapCoherentPhi0 (t : ℝ) (z : Vec3) : ℝ :=
  (‖z‖ ^ 2 / (4 * t ^ 4) - 3 / (2 * t ^ 2)) * coherentPhi0 t z

lemma hasFDerivAt_coherentPhi0 {t : ℝ} (ht : 0 < t) (z : Vec3) :
    HasFDerivAt (coherentPhi0 t) (innerSL ℝ (gradCoherentPhi0 t z)) z := by
  have h1 : HasFDerivAt (fun y : Vec3 => -‖y‖ ^ 2 / (4 * t ^ 2))
      ((-(1 / (2 * t ^ 2))) • innerSL ℝ z) z := by
    have hsq := (hasFDerivAt_id z).norm_sq
    have h2 := hsq.neg.const_mul (1 / (4 * t ^ 2))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [Pi.neg_apply, id_eq]; ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, id_eq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    field_simp [ht.ne']; ring
  have h2 := h1.exp.const_mul ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))
  refine h2.congr_fderiv ?_
  ext v
  simp only [gradCoherentPhi0, coherentPhi0, innerSL_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul]
  ring

lemma hasFDerivAt_partial_coherentPhi0 {t : ℝ} (ht : 0 < t) (i : Fin 3) (z : Vec3) :
    HasFDerivAt (fun y : Vec3 => fderiv ℝ (coherentPhi0 t) y (stdBasis i))
      ((-(1 / (2 * t ^ 2)) * coherentPhi0 t z) • innerSL ℝ (stdBasis i) +
        (z i / (4 * t ^ 4) * coherentPhi0 t z) • innerSL ℝ z) z := by
  have hfn : (fun y : Vec3 => fderiv ℝ (coherentPhi0 t) y (stdBasis i))
      = fun y => (-(1 / (2 * t ^ 2))) * (coherentPhi0 t y * y i) := by
    funext y
    rw [(hasFDerivAt_coherentPhi0 ht y).fderiv]
    simp only [gradCoherentPhi0, innerSL_apply_apply, real_inner_smul_left, inner_stdBasis_right]
    ring
  rw [hfn]
  have hcoord : HasFDerivAt (fun y : Vec3 => y i) (innerSL ℝ (stdBasis i)) z := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)
    refine h.congr_fderiv ?_
    ext v; simp
  have hprod := ((hasFDerivAt_coherentPhi0 ht z).mul hcoord).const_mul (-(1 / (2 * t ^ 2)))
  refine hprod.congr_fderiv ?_
  ext v
  simp only [gradCoherentPhi0, add_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, inner_stdBasis_left, smul_eq_mul]
  ring

lemma laplacian_coherentPhi0 {t : ℝ} (ht : 0 < t) (z : Vec3) :
    ∑ i : Fin 3, fderiv ℝ (fun y : Vec3 => fderiv ℝ (coherentPhi0 t) y (stdBasis i)) z (stdBasis i)
      = lapCoherentPhi0 t z := by
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y : Vec3 => fderiv ℝ (coherentPhi0 t) y (stdBasis i)) z (stdBasis i)
        = (-(1 / (2 * t ^ 2)) + (z i) ^ 2 / (4 * t ^ 4)) * coherentPhi0 t z := by
    intro i
    rw [(hasFDerivAt_partial_coherentPhi0 ht i z).fderiv]
    simp only [add_apply, smul_apply,
      innerSL_apply_apply, inner_stdBasis_right, real_inner_self_eq_norm_sq, norm_stdBasis,
      one_pow, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← norm_sq_vec]
  unfold lapCoherentPhi0; ring

/-- Exact Fourier-Laplacian identity for the shifted Gaussian `y ↦ φ₀(y - x)`:
`physFourierInt (Δ φ₀(· - x)) k = -‖k‖² physFourierInt (φ₀(· - x)) k`. -/
theorem physFourierInt_lapCoherentPhi0_shift {t : ℝ} (ht : 0 < t) (x k : Vec3) :
    physFourierInt (fun y : Vec3 => (lapCoherentPhi0 t (y - x) : ℂ)) k
      = -((‖k‖ ^ 2 : ℝ) : ℂ) * physFourierInt (fun y : Vec3 => (coherentPhi0 t (y - x) : ℂ)) k := by
  -- Use two applications of `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` on `Vec3`!
  let e : Vec3 → ℂ := fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))
  have he_diff : ∀ y : Vec3, HasFDerivAt e
      (((-Complex.I * e y) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) y := fun y => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y (innerSL ℝ k).hasFDerivAt).const_mul (-Complex.I)
    refine h1.cexp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, Function.comp_apply, smul_eq_mul, e]
    ring
  have he_fd : ∀ i : Fin 3, ∀ y : Vec3, fderiv ℝ e y (stdBasis i) = (-Complex.I * (k i : ℂ)) * e y := by
    intro i y
    rw [(he_diff y).fderiv]
    simp [inner_stdBasis_right]; ring
  have hφ_int : Integrable (fun y : Vec3 => (coherentPhi0 t (y - x) : ℂ)) volume :=
    (integrable_coherentPhi0_complex ht).comp_sub_right x
  have h1_int : ∀ i : Fin 3, Integrable (fun y : Vec3 =>
      (fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) : ℂ)) volume := by
    intro i
    have hrew : (fun y : Vec3 => (fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) : ℂ))
        = fun y => ((-(1 / (2 * t ^ 2)) * (y - x) i * coherentPhi0 t (y - x) : ℝ) : ℂ) := by
      funext y
      rw [(hasFDerivAt_coherentPhi0 ht (y - x)).fderiv]
      simp [gradCoherentPhi0, inner_stdBasis_right]; ring
    rw [hrew]
    have hdom : Integrable (fun z : Vec3 => (1 / (2 * t ^ 2)) * (1 + ‖z‖ ^ 2) * coherentPhi0 t z) volume := by
      have h0 : Integrable (coherentPhi0 t) volume :=
        ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).const_mul
          ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0; congr 2; ring)
      have h2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * coherentPhi0 t z) volume :=
        ((integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).1.const_mul
          ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0
            have : -(1 / (4 * t ^ 2)) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * t ^ 2) := by ring
            rw [this]; ring)
      exact ((h0.add h2).const_mul (1 / (2 * t ^ 2))).congr
        (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
    have hcont1 : Continuous (fun y : Vec3 =>
        ((-(1 / (2 * t ^ 2)) * (y - x) i * coherentPhi0 t (y - x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_id.sub continuous_const))).mul
          ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)))
    refine (hdom.comp_sub_right x).mono' hcont1.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / (2 * t ^ 2)), abs_of_nonneg (coherentPhi0_nonneg ht _)]
    have hle : |(y - x) i| ≤ 1 + ‖y - x‖ ^ 2 := by
      have h1 : |(y - x) i| ≤ ‖y - x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
      nlinarith [sq_nonneg (‖y - x‖ - 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (coherentPhi0_nonneg ht _)
  have h2_int : ∀ i : Fin 3, Integrable (fun y : Vec3 =>
      (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ)) volume := by
    intro i
    have hrew : (fun y : Vec3 =>
          (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ))
        = fun y => (((-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)) * coherentPhi0 t (y - x) : ℝ) : ℂ) := by
      funext y
      rw [(hasFDerivAt_partial_coherentPhi0 ht i (y - x)).fderiv]
      simp [inner_stdBasis_right, norm_stdBasis]; ring
    rw [hrew]
    have h0 : Integrable (coherentPhi0 t) volume :=
      ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).const_mul
        ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
          dsimp only; unfold coherentPhi0; congr 2; ring)
    have h2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * coherentPhi0 t z) volume :=
      ((integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).1.const_mul
        ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
          dsimp only; unfold coherentPhi0
          have : -(1 / (4 * t ^ 2)) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * t ^ 2) := by ring
          rw [this]; ring)
    have hdom := ((h0.const_mul (1 / (2 * t ^ 2))).add (h2.const_mul (1 / (4 * t ^ 4)))).comp_sub_right x
    have hcont2 : Continuous (fun y : Vec3 =>
        (((-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)) * coherentPhi0 t (y - x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_id.sub continuous_const)).pow 2).div_const _)).mul
          ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)))
    refine hdom.mono' hcont2.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (coherentPhi0_nonneg ht _)]
    have hcoord : ((y - x) i) ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [norm_sq_vec]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have habs : |-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)|
        ≤ 1 / (2 * t ^ 2) + ‖y - x‖ ^ 2 / (4 * t ^ 4) := by
      calc |-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)|
          ≤ |-(1 / (2 * t ^ 2))| + |((y - x) i) ^ 2 / (4 * t ^ 4)| := abs_add_le _ _
        _ = 1 / (2 * t ^ 2) + ((y - x) i) ^ 2 / (4 * t ^ 4) := by
            rw [abs_neg, abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 1 / (2 * t ^ 2) + ‖y - x‖ ^ 2 / (4 * t ^ 4) := by gcongr
    have hmul := mul_le_mul_of_nonneg_right habs (coherentPhi0_nonneg ht (y - x))
    dsimp only [Pi.add_apply]
    linarith [show (1 / (2 * t ^ 2) + ‖y - x‖ ^ 2 / (4 * t ^ 4)) * coherentPhi0 t (y - x) =
      1 / (2 * t ^ 2) * coherentPhi0 t (y - x) + 1 / (4 * t ^ 4) * (‖y - x‖ ^ 2 * coherentPhi0 t (y - x))
      by ring]
  have he_mul_int : ∀ {g : Vec3 → ℂ}, Integrable g volume → Integrable (fun y => e y * g y) volume := by
    intro g hg
    have he_cont : Continuous e := by unfold e; fun_prop
    refine hg.norm.mono' (he_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have he_norm : ‖e y‖ = 1 := by
      unfold e
      rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he_norm, one_mul]
  have hstep : ∀ i : Fin 3,
      ∫ y : Vec3, e y * (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ)
        = -(((k i) ^ 2 : ℝ) : ℂ) * ∫ y : Vec3, e y * (coherentPhi0 t (y - x) : ℂ) := by
    intro i
    let g0 : Vec3 → ℂ := fun y => (coherentPhi0 t (y - x) : ℂ)
    let g1 : Vec3 → ℂ := fun y => (fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) : ℂ)
    have hg0_hd : ∀ y, HasFDerivAt g0
        (Complex.ofRealCLM.comp ((innerSL ℝ (gradCoherentPhi0 t (y - x))).comp
          (ContinuousLinearMap.id ℝ Vec3))) y := fun y =>
      (Complex.ofRealCLM.hasFDerivAt.comp y
        ((hasFDerivAt_coherentPhi0 ht (y - x)).comp y ((hasFDerivAt_id y).sub_const x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hg0_diff : ∀ y, DifferentiableAt ℝ g0 y := fun y => (hg0_hd y).differentiableAt
    have hg0_fd : ∀ y, fderiv ℝ g0 y (stdBasis i) = g1 y := fun y => by
      rw [(hg0_hd y).fderiv]
      simp [g1, (hasFDerivAt_coherentPhi0 ht (y - x)).fderiv]
    have hg1_hd : ∀ y, HasFDerivAt g1
        (Complex.ofRealCLM.comp
          ((((-(1 / (2 * t ^ 2)) * coherentPhi0 t (y - x)) • innerSL ℝ (stdBasis i) +
            ((y - x) i / (4 * t ^ 4) * coherentPhi0 t (y - x)) • innerSL ℝ (y - x))).comp
            (ContinuousLinearMap.id ℝ Vec3))) y := fun y =>
      (Complex.ofRealCLM.hasFDerivAt.comp y
        ((hasFDerivAt_partial_coherentPhi0 ht i (y - x)).comp y ((hasFDerivAt_id y).sub_const x))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hg1_diff : ∀ y, DifferentiableAt ℝ g1 y := fun y => (hg1_hd y).differentiableAt
    have hg1_fd : ∀ y, fderiv ℝ g1 y (stdBasis i)
        = (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ) := fun y => by
      rw [(hg1_hd y).fderiv]
      simp [(hasFDerivAt_partial_coherentPhi0 ht i (y - x)).fderiv]
    have hibp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := e) (g := g1)
      (v := stdBasis i)
      (by
        have hrew1 : (fun y : Vec3 => fderiv ℝ e y (stdBasis i) * g1 y) =
            fun y => (-Complex.I * (k i : ℂ)) * (e y * g1 y) := by
          funext y; rw [he_fd i y]; ring
        rw [hrew1]; exact (he_mul_int (h1_int i)).const_mul _)
      (by simp_rw [hg1_fd]; exact he_mul_int (h2_int i))
      (he_mul_int (h1_int i))
      (fun y _ => (he_diff y).differentiableAt)
      (fun y _ => hg1_diff y)
    have hibp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := e) (g := g0)
      (v := stdBasis i)
      (by
        have hrew2 : (fun y : Vec3 => fderiv ℝ e y (stdBasis i) * g0 y) =
            fun y => (-Complex.I * (k i : ℂ)) * (e y * g0 y) := by
          funext y; rw [he_fd i y]; ring
        rw [hrew2]; exact (he_mul_int hφ_int).const_mul _)
      (by simp_rw [hg0_fd]; exact he_mul_int (h1_int i))
      (he_mul_int hφ_int)
      (fun y _ => (he_diff y).differentiableAt)
      (fun y _ => hg0_diff y)
    have hibp1' : ∫ y : Vec3, e y * (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ)
        = -((-Complex.I * (k i : ℂ)) * ∫ y : Vec3, e y * g1 y) := by
      simp_rw [hg1_fd] at hibp1
      have hrew1 : (fun y : Vec3 => fderiv ℝ e y (stdBasis i) * g1 y) =
          fun y => (-Complex.I * (k i : ℂ)) * (e y * g1 y) := by
        funext y; rw [he_fd i y]; ring
      rw [hrew1, integral_const_mul] at hibp1
      exact hibp1
    have hibp2' : ∫ y : Vec3, e y * g1 y = -((-Complex.I * (k i : ℂ)) * ∫ y : Vec3, e y * g0 y) := by
      simp_rw [hg0_fd] at hibp2
      have hrew2 : (fun y : Vec3 => fderiv ℝ e y (stdBasis i) * g0 y) =
          fun y => (-Complex.I * (k i : ℂ)) * (e y * g0 y) := by
        funext y; rw [he_fd i y]; ring
      rw [hrew2, integral_const_mul] at hibp2
      exact hibp2
    rw [hibp1', hibp2']
    have hI2 : (-Complex.I * (k i : ℂ)) * (-Complex.I * (k i : ℂ)) = -(((k i) ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination ((k i : ℂ) ^ 2) * Complex.I_sq
    calc -((-Complex.I * (k i : ℂ)) * -((-Complex.I * (k i : ℂ)) * ∫ y, e y * g0 y))
        = ((-Complex.I * (k i : ℂ)) * (-Complex.I * (k i : ℂ))) * ∫ y, e y * g0 y := by ring
      _ = -(((k i) ^ 2 : ℝ) : ℂ) * ∫ y, e y * g0 y := by rw [hI2]
  unfold physFourierInt
  have hfn : (fun y : Vec3 => e y * (lapCoherentPhi0 t (y - x) : ℂ))
      = fun y => ∑ i : Fin 3, e y *
          (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ) := by
    funext y
    rw [← laplacian_coherentPhi0 ht (y - x), Complex.ofReal_sum, Finset.mul_sum]
  change ∫ y : Vec3, e y * (lapCoherentPhi0 t (y - x) : ℂ) = _
  rw [hfn, integral_finsetSum _ fun i _ => he_mul_int (h2_int i)]
  simp_rw [hstep]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← norm_sq_vec]

/-- Regularity & weak-Laplacian package for Proposition 4.3 (`prop:coherent`):
covers both `C²_c(ℝ³)` functions and `W^{2,∞}_c(ℝ³)` functions such as the `C^{1,1}` minimizer `uStar`. -/
structure CoherentProfile (φ : Vec3 → ℝ) (R L₁ L₂ : ℝ) : Type where
  R_nonneg : 0 ≤ R
  L₁_nonneg : 0 ≤ L₁
  L₂_nonneg : 0 ≤ L₂
  nonneg : ∀ x, 0 ≤ φ x
  continuous : Continuous φ
  support_ball : ∀ x, R < ‖x‖ → φ x = 0
  lipschitz : ∀ x y, |φ y - φ x| ≤ L₁ * ‖y - x‖
  grad : Vec3 → Vec3
  grad_meas : AEStronglyMeasurable grad volume
  grad_bound : ∀ y, ‖grad y‖ ≤ L₁
  grad_support : ∀ y, R < ‖y‖ → grad y = 0
  lap : Vec3 → ℝ
  lap_meas : AEStronglyMeasurable lap volume
  lap_bound : ∀ y, |lap y| ≤ L₂
  lap_support : ∀ y, R < ‖y‖ → lap y = 0
  fourier_lap : ∀ {t : ℝ} (_ht : 0 < t) (x k : Vec3),
    let h_x : Vec3 → ℝ := fun y => (φ y - φ x) * coherentPhi0 t (y - x)
    let g_x : Vec3 → ℝ := fun y => h_x y -
      (lap y * coherentPhi0 t (y - x) + 2 * ⟪grad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
        (φ y - φ x) * lapCoherentPhi0 t (y - x))
    (((1 + ‖k‖ ^ 2 : ℝ) : ℂ)) * physFourierInt (fun y => (h_x y : ℂ)) k
      = physFourierInt (fun y => (g_x y : ℂ)) k

/-- Auxiliary `(1 - Δ) h_x` function associated to a `CoherentProfile`. -/
def coherentErrorFn {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (t : ℝ) (x y : Vec3) : ℝ :=
  (φ y - φ x) * coherentPhi0 t (y - x) -
    (P.lap y * coherentPhi0 t (y - x) + 2 * ⟪P.grad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
      (φ y - φ x) * lapCoherentPhi0 t (y - x))

lemma coherentProfile_sup_bound {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) :
    ∀ x, |φ x| ≤ L₁ * (R + 1) := by
  intro x
  rw [abs_of_nonneg (P.nonneg x)]
  by_cases hx : R < ‖x‖
  · rw [P.support_ball x hx]; have := P.R_nonneg; have := P.L₁_nonneg; positivity
  · push Not at hx
    let y0 : Vec3 := (R + 1) • stdBasis 0
    have hy0_norm : ‖y0‖ = R + 1 := by
      simp [y0, norm_smul, norm_stdBasis, abs_of_pos (by linarith [P.R_nonneg] : 0 < R + 1)]
    have h0 : φ y0 = 0 := P.support_ball y0 (by linarith)
    have hlip := P.lipschitz y0 x
    rw [h0, sub_zero, abs_of_nonneg (P.nonneg x)] at hlip
    have hdist : ‖x - y0‖ ≤ 2 * (R + 1) := by
      calc ‖x - y0‖ ≤ ‖x‖ + ‖y0‖ := norm_sub_le x y0
        _ ≤ R + (R + 1) := add_le_add hx hy0_norm.le
        _ ≤ 2 * (R + 1) := by linarith [P.R_nonneg]
    -- Sharper bound using the closest point `(R + 1) x / |x|` when `x ≠ 0`!
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_sub, norm_neg, hy0_norm] at hlip; exact hlip
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      let y1 : Vec3 := ((R + 1) / ‖x‖) • x
      have hy1_norm : ‖y1‖ = R + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := P.R_nonneg; positivity),
          div_mul_cancel₀ _ hxn.ne']
      have h1 : φ y1 = 0 := P.support_ball y1 (by linarith)
      have hlip1 := P.lipschitz y1 x
      rw [h1, sub_zero, abs_of_nonneg (P.nonneg x)] at hlip1
      have hdiff : ‖x - y1‖ = R + 1 - ‖x‖ := by
        have hrew : x - y1 = (1 - (R + 1) / ‖x‖) • x := by simp [y1, sub_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs]
        have hneg : 1 - (R + 1) / ‖x‖ ≤ 0 := by
          rw [sub_nonpos, one_le_div hxn]; linarith
        rw [abs_of_nonpos hneg]
        field_simp [hxn.ne']; ring
      rw [hdiff] at hlip1
      exact hlip1.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) P.L₁_nonneg)

lemma coherentProfile_integrable {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) :
    Integrable φ volume := by
  have hcs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hx (P.support_ball x (lt_of_not_ge hgt))
  exact P.continuous.integrable_of_hasCompactSupport hcs

/-- Core `L²` bound for `(1 - Δ) h_x` (`sec4_upper`, lines 144–150):
for `t ≥ 1`, `‖(1 - Δ) h_x‖₂ ≤ 53 (L₁ t + L₂ + L₁ / t) * exp(-δ_x² / (8 t²))`,
with `δ_x = 0` for `‖x‖ < R + t` and `δ_x = ‖x‖ - R` for `‖x‖ ≥ R + t`. -/
theorem coherentErrorFn_L2_bound {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (ht : 1 ≤ t) (x : Vec3) :
    Integrable (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) volume ∧
    MemLp (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) 2 volume ∧
    Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)
      ≤ 53 * (L₁ * t + L₂ + L₁ / t) *
        (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hL1 := P.L₁_nonneg
  have hL2 := P.L₂_nonneg
  -- Pointwise upper bound on `|coherentErrorFn P t x y|`:
  have hpt : ∀ y : Vec3, |coherentErrorFn P t x y| ≤
      (L₁ * ‖y - x‖ + 5 / (2 * t ^ 2) * (L₁ * ‖y - x‖) +
        1 / (4 * t ^ 4) * (L₁ * ‖y - x‖ ^ 3) + L₂) * coherentPhi0 t (y - x) := by
    intro y
    set z : Vec3 := y - x
    have hrew : coherentErrorFn P t x y =
        ((φ y - φ x) * (1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)) +
          1 / t ^ 2 * ⟪P.grad y, z⟫_ℝ - P.lap y) * coherentPhi0 t z := by
      unfold coherentErrorFn gradCoherentPhi0 lapCoherentPhi0
      rw [real_inner_smul_right]; ring
    rw [hrew, abs_mul, abs_of_nonneg (coherentPhi0_nonneg htpos z)]
    refine mul_le_mul_of_nonneg_right ?_ (coherentPhi0_nonneg htpos z)
    have h1 : |φ y - φ x| ≤ L₁ * ‖z‖ := P.lipschitz x y
    have h2 : |⟪P.grad y, z⟫_ℝ| ≤ L₁ * ‖z‖ :=
      (abs_real_inner_le_norm (P.grad y) z).trans
        (mul_le_mul_of_nonneg_right (P.grad_bound y) (norm_nonneg z))
    have h3 : |P.lap y| ≤ L₂ := P.lap_bound y
    have h4 : |1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)| ≤
        1 + 3 / (2 * t ^ 2) + ‖z‖ ^ 2 / (4 * t ^ 4) := by
      calc |1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)|
          ≤ |1 + 3 / (2 * t ^ 2)| + |‖z‖ ^ 2 / (4 * t ^ 4)| := abs_sub _ _
        _ = 1 + 3 / (2 * t ^ 2) + ‖z‖ ^ 2 / (4 * t ^ 4) := by
            rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
    calc |(φ y - φ x) * (1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)) +
            1 / t ^ 2 * ⟪P.grad y, z⟫_ℝ - P.lap y|
        ≤ |(φ y - φ x) * (1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4))| +
          |1 / t ^ 2 * ⟪P.grad y, z⟫_ℝ| + |P.lap y| := by
            linarith [abs_sub ((φ y - φ x) * (1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)) +
              1 / t ^ 2 * ⟪P.grad y, z⟫_ℝ) (P.lap y),
              abs_add_le ((φ y - φ x) * (1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)))
                (1 / t ^ 2 * ⟪P.grad y, z⟫_ℝ)]
      _ = |φ y - φ x| * |1 + 3 / (2 * t ^ 2) - ‖z‖ ^ 2 / (4 * t ^ 4)| +
          (1 / t ^ 2) * |⟪P.grad y, z⟫_ℝ| + |P.lap y| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / t ^ 2)]
      _ ≤ (L₁ * ‖z‖) * (1 + 3 / (2 * t ^ 2) + ‖z‖ ^ 2 / (4 * t ^ 4)) +
          (1 / t ^ 2) * (L₁ * ‖z‖) + L₂ := by gcongr
      _ = L₁ * ‖z‖ + 5 / (2 * t ^ 2) * (L₁ * ‖z‖) + 1 / (4 * t ^ 4) * (L₁ * ‖z‖ ^ 3) + L₂ := by ring
  have hmeas : AEStronglyMeasurable (coherentErrorFn P t x) volume := by
    unfold coherentErrorFn gradCoherentPhi0 lapCoherentPhi0
    have hc1 : Continuous (fun y : Vec3 => (φ y - φ x) * coherentPhi0 t (y - x)) :=
      (P.continuous.sub continuous_const).mul ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const))
    have hc2 : Continuous (fun y : Vec3 => coherentPhi0 t (y - x)) :=
      (continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)
    have hc3 : Continuous (fun y : Vec3 => (-(1 / (2 * t ^ 2)) * coherentPhi0 t (y - x)) • (y - x)) :=
      (continuous_const.mul hc2).smul (continuous_id.sub continuous_const)
    have hc4 : Continuous (fun y : Vec3 => (φ y - φ x) *
        ((‖y - x‖ ^ 2 / (4 * t ^ 4) - 3 / (2 * t ^ 2)) * coherentPhi0 t (y - x))) :=
      (P.continuous.sub continuous_const).mul (((((continuous_id.sub continuous_const).norm.pow 2).div_const _).sub
        continuous_const).mul hc2)
    have hinner_m : AEStronglyMeasurable (fun y : Vec3 => ⟪P.grad y,
        (-(1 / (2 * t ^ 2)) * coherentPhi0 t (y - x)) • (y - x)⟫_ℝ) volume :=
      continuous_inner.comp_aestronglyMeasurable (P.grad_meas.prodMk hc3.aestronglyMeasurable)
    exact hc1.aestronglyMeasurable.sub
      (((P.lap_meas.mul hc2.aestronglyMeasurable).add (aestronglyMeasurable_const.mul hinner_m)).add
        hc4.aestronglyMeasurable)
  -- `L¹` integrability of `coherentErrorFn P t x` via `1 + ‖z‖⁶` domination against `coherentPhi0 t z`.
  have hL1_int : Integrable (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) volume := by
    have ha : 0 < 1 / (4 * t ^ 2) := by positivity
    have h0 := integrable_rexp_neg_mul_sq_norm_vec3 ha
    have h6 := (integral_norm_pow6_mul_rexp_vec3_le ha).1
    have hdom_z : Integrable (fun z : Vec3 =>
        ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * (L₁ * (1 + 5 / (2 * t ^ 2) + 1 / (4 * t ^ 4)) + L₂)) *
          (Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2) + ‖z‖ ^ 6 * Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2))) volume :=
      (h0.add h6).const_mul _
    refine (hdom_z.comp_sub_right x).mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas)
      (Eventually.of_forall fun y => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    set z : Vec3 := y - x
    have hzr1 : ‖z‖ ≤ 1 + ‖z‖ ^ 6 := by
      rcases le_total ‖z‖ 1 with h | h
      · linarith [pow_nonneg (norm_nonneg z) 6]
      · have : ‖z‖ ≤ ‖z‖ ^ 6 := by
          calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖z‖ ^ 6 := pow_le_pow_right₀ h (by norm_num)
        linarith
    have hzr3 : ‖z‖ ^ 3 ≤ 1 + ‖z‖ ^ 6 := by
      rcases le_total ‖z‖ 1 with h | h
      · have : ‖z‖ ^ 3 ≤ 1 := by
          calc ‖z‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (norm_nonneg z) h 3
            _ = 1 := one_pow 3
        linarith [pow_nonneg (norm_nonneg z) 6]
      · have : ‖z‖ ^ 3 ≤ ‖z‖ ^ 6 := pow_le_pow_right₀ h (by norm_num)
        linarith
    have hpoly : L₁ * ‖z‖ + 5 / (2 * t ^ 2) * (L₁ * ‖z‖) + 1 / (4 * t ^ 4) * (L₁ * ‖z‖ ^ 3) + L₂
        ≤ (L₁ * (1 + 5 / (2 * t ^ 2) + 1 / (4 * t ^ 4)) + L₂) * (1 + ‖z‖ ^ 6) := by
      have h1 := mul_le_mul_of_nonneg_left hzr1 hL1
      have h2 := mul_le_mul_of_nonneg_left hzr1 (show 0 ≤ 5 / (2 * t ^ 2) * L₁ by positivity)
      have h3 := mul_le_mul_of_nonneg_left hzr3 (show 0 ≤ 1 / (4 * t ^ 4) * L₁ by positivity)
      nlinarith [pow_nonneg (norm_nonneg z) 6]
    have hrew : (1 + ‖z‖ ^ 6) * coherentPhi0 t z =
        (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) *
          (Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2) + ‖z‖ ^ 6 * Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2)) := by
      unfold coherentPhi0
      rw [show -‖z‖ ^ 2 / (4 * t ^ 2) = -(1 / (4 * t ^ 2)) * ‖z‖ ^ 2 by ring]
      ring
    calc |coherentErrorFn P t x y|
        ≤ (L₁ * ‖z‖ + 5 / (2 * t ^ 2) * (L₁ * ‖z‖) + 1 / (4 * t ^ 4) * (L₁ * ‖z‖ ^ 3) + L₂) *
            coherentPhi0 t z := hpt y
      _ ≤ ((L₁ * (1 + 5 / (2 * t ^ 2) + 1 / (4 * t ^ 4)) + L₂) * (1 + ‖z‖ ^ 6)) *
            coherentPhi0 t z := mul_le_mul_of_nonneg_right hpoly (coherentPhi0_nonneg htpos z)
      _ = (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) * (L₁ * (1 + 5 / (2 * t ^ 2) + 1 / (4 * t ^ 4)) + L₂) *
            (Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2) + ‖z‖ ^ 6 * Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2)) := by
          rw [mul_assoc, hrew]; ring
  -- Now prove the `L²` bound using variance `2 t²` (which handles BOTH regions uniformly!).
  set a : ℝ := 1 / (4 * t ^ 2)
  have ha : 0 < a := by positivity
  set δ : ℝ := if R + t ≤ ‖x‖ then ‖x‖ - R else 0
  have hδ_nn : 0 ≤ δ := by
    simp only [δ]; split_ifs with h
    · linarith
    · exact le_rfl
  -- Pointwise squared majorant:
  -- `coherentErrorFn² ≤ exp(-δ² / (4 t²)) * 4 * (2π t²)^{-3/2} *
  --   [L₁² (1 + 25 / (4 t⁴)) ‖z‖² + (L₁² / (16 t⁸)) ‖z‖⁶ + L₂²] * exp(-a ‖z‖²)`.
  have hsq_pt : ∀ y : Vec3, coherentErrorFn P t x y ^ 2 ≤
      Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
        ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (‖y - x‖ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2)) +
         (L₁ ^ 2 / (16 * t ^ 8)) * (‖y - x‖ ^ 6 * Real.exp (-a * ‖y - x‖ ^ 2)) +
         L₂ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2)) := by
    intro y
    set z : Vec3 := y - x
    -- Check support when `R + t ≤ ‖x‖`: if `‖y‖ > R`, `coherentErrorFn P t x y = 0`!
    have hexp_decay : coherentPhi0 t z ^ 2 * (if R + t ≤ ‖x‖ ∧ R < ‖y‖ then (0 : ℝ) else 1)
        ≤ Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-a * ‖z‖ ^ 2) := by
      have hphi2 : coherentPhi0 t z ^ 2 =
          (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2)) *
            Real.exp (-a * ‖z‖ ^ 2) := by
        unfold coherentPhi0
        rw [mul_pow, ← Real.rpow_natCast ((2 * π * t ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
          ← Real.exp_nat_mul]
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        congr 1
        · congr 1; norm_num
        · congr 1; simp only [a]; ring
      split_ifs with hfar
      · rw [mul_zero]; positivity
      · rw [mul_one, hphi2]
        have hdec : Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2)) ≤ Real.exp (-δ ^ 2 / (4 * t ^ 2)) := by
          apply Real.exp_le_exp.2
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          apply neg_le_neg
          simp only [δ]
          split_ifs with hx_far
          · have hy_le : ‖y‖ ≤ R := le_of_not_gt fun hyR => hfar ⟨hx_far, hyR⟩
            have hz_ge : ‖x‖ - R ≤ ‖z‖ := by
              have htri : ‖x‖ ≤ ‖y‖ + ‖z‖ := by
                calc ‖x‖ = ‖y - z‖ := by simp [z]
                  _ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
              linarith
            exact pow_le_pow_left₀ (by linarith) hz_ge 2
          · rw [zero_pow two_ne_zero]; exact sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * t ^ 2) (-(3 : ℝ) / 2)))
          (Real.exp_nonneg (-a * ‖z‖ ^ 2))
        linarith
    by_cases hkill : R + t ≤ ‖x‖ ∧ R < ‖y‖
    · have hx0 : φ x = 0 := P.support_ball x (by linarith [hkill.1])
      have hy0 : φ y = 0 := P.support_ball y hkill.2
      have hgy0 : P.grad y = 0 := P.grad_support y hkill.2
      have hly0 : P.lap y = 0 := P.lap_support y hkill.2
      have hzero : coherentErrorFn P t x y = 0 := by
        simp [coherentErrorFn, hx0, hy0, hgy0, hly0]
      rw [hzero, zero_pow two_ne_zero]; positivity
    · have hsq4 : ∀ p q r s : ℝ, (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
        intro p q r s
        nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s),
          sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (r - s)]
      have h1 : coherentErrorFn P t x y ^ 2 ≤
          4 * ((L₁ * ‖z‖) ^ 2 + (5 / (2 * t ^ 2) * (L₁ * ‖z‖)) ^ 2 +
            (1 / (4 * t ^ 4) * (L₁ * ‖z‖ ^ 3)) ^ 2 + L₂ ^ 2) * coherentPhi0 t z ^ 2 := by
        have hle := pow_le_pow_left₀ (abs_nonneg _) (hpt y) 2
        rw [sq_abs, mul_pow] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (hsq4 _ _ _ _) (sq_nonneg _))
      have h2 := hexp_decay
      simp only [hkill, ↓reduceIte, mul_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ 4 * ((L₁ * ‖z‖) ^ 2 + (5 / (2 * t ^ 2) * (L₁ * ‖z‖)) ^ 2 +
          (1 / (4 * t ^ 4) * (L₁ * ‖z‖ ^ 3)) ^ 2 + L₂ ^ 2) by positivity)
      have h4 := h1.trans h3
      refine h4.trans_eq ?_; ring
  have hmaj_int : Integrable (fun y : Vec3 =>
      Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
        ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (‖y - x‖ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2)) +
         (L₁ ^ 2 / (16 * t ^ 8)) * (‖y - x‖ ^ 6 * Real.exp (-a * ‖y - x‖ ^ 2)) +
         L₂ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2))) volume := by
    have h0 := (integrable_rexp_neg_mul_sq_norm_vec3 ha).const_mul (L₂ ^ 2)
    have h2 := (integral_norm_sq_mul_rexp_vec3 ha).1.const_mul (L₁ ^ 2 * (1 + 25 / (4 * t ^ 4)))
    have h6 := (integral_norm_pow6_mul_rexp_vec3_le ha).1.const_mul (L₁ ^ 2 / (16 * t ^ 8))
    exact (((h2.add h6).add h0).const_mul _).comp_sub_right x
  have hsq_int : Integrable (fun y : Vec3 => coherentErrorFn P t x y ^ 2) volume :=
    hmaj_int.mono' (hmeas.pow 2) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_pt y)
  have hL2_mem : MemLp (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) 2 volume := by
    refine memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas) |>.2 ?_
    refine hsq_int.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hL1_int, hL2_mem, ?_⟩
  -- Evaluate the integral of the majorant!
  have hfactor : (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2) * (π / a) ^ ((3 : ℝ) / 2) = 2 ^ ((3 : ℝ) / 2) := by
    have hdiv : π / a = 2 * (2 * π * t ^ 2) := by simp only [a]; field_simp [htpos.ne']; ring
    have h2p : (0 : ℝ) < 2 * π * t ^ 2 := by positivity
    rw [hdiv, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h2p.le, ← mul_assoc,
      mul_comm ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)), mul_assoc, ← Real.rpow_add h2p]
    norm_num
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 3 ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have hbound_sq : ∫ y : Vec3, coherentErrorFn P t x y ^ 2 ≤
      (53 * (L₁ * t + L₂ + L₁ / t) * Real.exp (-δ ^ 2 / (8 * t ^ 2))) ^ 2 := by
    have h0 := integral_rexp_neg_mul_sq_norm_vec3 ha
    have h2 := (integral_norm_sq_mul_rexp_vec3 ha).2
    have h6 := (integral_norm_pow6_mul_rexp_vec3_le ha).2
    have hint_le : ∫ y : Vec3, coherentErrorFn P t x y ^ 2 ≤
        Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
          ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * ((3 / (2 * a)) * (π / a) ^ ((3 : ℝ) / 2)) +
           (L₁ ^ 2 / (16 * t ^ 8)) * ((405 / (8 * a ^ 3)) * (π / a) ^ ((3 : ℝ) / 2)) +
           L₂ ^ 2 * (π / a) ^ ((3 : ℝ) / 2)) := by
      calc ∫ y : Vec3, coherentErrorFn P t x y ^ 2
          ≤ ∫ y : Vec3, Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
              ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (‖y - x‖ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2)) +
               (L₁ ^ 2 / (16 * t ^ 8)) * (‖y - x‖ ^ 6 * Real.exp (-a * ‖y - x‖ ^ 2)) +
               L₂ ^ 2 * Real.exp (-a * ‖y - x‖ ^ 2)) :=
            integral_mono hsq_int hmaj_int hsq_pt
        _ = Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
              ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (∫ z : Vec3, ‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) +
               (L₁ ^ 2 / (16 * t ^ 8)) * (∫ z : Vec3, ‖z‖ ^ 6 * Real.exp (-a * ‖z‖ ^ 2)) +
               L₂ ^ 2 * (∫ z : Vec3, Real.exp (-a * ‖z‖ ^ 2))) := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun z : Vec3 =>
                (L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) +
                (L₁ ^ 2 / (16 * t ^ 8)) * (‖z‖ ^ 6 * Real.exp (-a * ‖z‖ ^ 2)) +
                L₂ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) x]
            have hi0 := (integrable_rexp_neg_mul_sq_norm_vec3 ha).const_mul (L₂ ^ 2)
            have hi2 := (integral_norm_sq_mul_rexp_vec3 ha).1.const_mul (L₁ ^ 2 * (1 + 25 / (4 * t ^ 4)))
            have hi6 := (integral_norm_pow6_mul_rexp_vec3_le ha).1.const_mul (L₁ ^ 2 / (16 * t ^ 8))
            have hi26 : Integrable (fun z : Vec3 =>
                L₁ ^ 2 * (1 + 25 / (4 * t ^ 4)) * (‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) +
                L₁ ^ 2 / (16 * t ^ 8) * (‖z‖ ^ 6 * Real.exp (-a * ‖z‖ ^ 2))) volume := hi2.add hi6
            rw [integral_add hi26 hi0, integral_add hi2 hi6,
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ _ := by
            rw [h2, h0]
            gcongr
    have hsimp : Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
          ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * ((3 / (2 * a)) * (π / a) ^ ((3 : ℝ) / 2)) +
           (L₁ ^ 2 / (16 * t ^ 8)) * ((405 / (8 * a ^ 3)) * (π / a) ^ ((3 : ℝ) / 2)) +
           L₂ ^ 2 * (π / a) ^ ((3 : ℝ) / 2))
        = Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * 2 ^ ((3 : ℝ) / 2)) *
          (6 * (L₁ * t) ^ 2 + 240 * (L₁ / t) ^ 2 + L₂ ^ 2) := by
      have ha1 : 3 / (2 * a) = 6 * t ^ 2 := by simp only [a]; field_simp [htpos.ne']; ring
      have ha3 : 405 / (8 * a ^ 3) = 3240 * t ^ 6 := by simp only [a]; field_simp [htpos.ne']; ring
      rw [ha1, ha3]
      calc Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 2)) *
              ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (6 * t ^ 2 * (π / a) ^ ((3 : ℝ) / 2)) +
               (L₁ ^ 2 / (16 * t ^ 8)) * (3240 * t ^ 6 * (π / a) ^ ((3 : ℝ) / 2)) +
               L₂ ^ 2 * (π / a) ^ ((3 : ℝ) / 2))
          = Real.exp (-δ ^ 2 / (4 * t ^ 2)) *
              (4 * ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 2) * (π / a) ^ ((3 : ℝ) / 2))) *
              ((L₁ ^ 2 * (1 + 25 / (4 * t ^ 4))) * (6 * t ^ 2) +
               (L₁ ^ 2 / (16 * t ^ 8)) * (3240 * t ^ 6) + L₂ ^ 2) := by ring
        _ = Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * 2 ^ ((3 : ℝ) / 2)) *
              (6 * (L₁ * t) ^ 2 + 240 * (L₁ / t) ^ 2 + L₂ ^ 2) := by
            rw [hfactor]; congr 1; field_simp [htpos.ne']; ring
    rw [hsimp] at hint_le
    -- Note `4 * 2^{3/2} * 240 ≤ 12 * 240 = 2880`? Wait: `54² = 2916`, and `2^{3/2} < 2.83`, so `4 * 2.83 * 240 = 2716.8 < 2809 = 53²`!
    have h2_tight : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 283 / 100 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (283 / 100 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
    have hcoeff : 4 * (2 : ℝ) ^ ((3 : ℝ) / 2) * 240 ≤ 53 ^ 2 := by linarith
    have hexp_sq : (Real.exp (-δ ^ 2 / (8 * t ^ 2))) ^ 2 = Real.exp (-δ ^ 2 / (4 * t ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpoly_le : 6 * (L₁ * t) ^ 2 + 240 * (L₁ / t) ^ 2 + L₂ ^ 2 ≤ 240 * (L₁ * t + L₂ + L₁ / t) ^ 2 := by
      have ha_nn : 0 ≤ L₁ * t := by positivity
      have hb_nn : 0 ≤ L₂ := hL2
      have hc_nn : 0 ≤ L₁ / t := by positivity
      nlinarith
    calc ∫ y : Vec3, coherentErrorFn P t x y ^ 2
        ≤ Real.exp (-δ ^ 2 / (4 * t ^ 2)) * (4 * 2 ^ ((3 : ℝ) / 2)) *
            (240 * (L₁ * t + L₂ + L₁ / t) ^ 2) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hpoly_le (by positivity))
      _ = (4 * 2 ^ ((3 : ℝ) / 2) * 240) * ((L₁ * t + L₂ + L₁ / t) ^ 2 * Real.exp (-δ ^ 2 / (4 * t ^ 2))) := by ring
      _ ≤ 53 ^ 2 * ((L₁ * t + L₂ + L₁ / t) ^ 2 * Real.exp (-δ ^ 2 / (4 * t ^ 2))) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (53 * (L₁ * t + L₂ + L₁ / t) * Real.exp (-δ ^ 2 / (8 * t ^ 2))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp_sq]; ring
  have hsqrt := (Real.sqrt_le_sqrt hbound_sq).trans_eq (Real.sqrt_sq (by positivity))
  refine hsqrt.trans_eq ?_
  simp only [δ]
  split_ifs <;> simp

/-- **Constructor 1 (`C²_c` profiles)**: every `0 ≤ φ ∈ C²(ℝ³)` supported in `closedBall 0 R`
with `‖∇φ‖_∞ ≤ L₁` and `‖Δφ‖_∞ ≤ L₂` defines a `CoherentProfile φ R L₁ L₂`. -/
def coherentProfile_of_contDiff_two {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ}
    (hR : 0 ≤ R) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x, R < ‖x‖ → φ x = 0)
    (hgrad_bd : ∀ y, ‖fderiv ℝ φ y‖ ≤ L₁)
    (hlap_bd : ∀ y, |∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i)| ≤ L₂) :
    CoherentProfile φ R L₁ L₂ where
  R_nonneg := hR
  L₁_nonneg := hL₁
  L₂_nonneg := hL₂
  nonneg := hφ_nn
  continuous := hφ_cd.continuous
  support_ball := hφ_supp
  lipschitz := fun x y => by
    have hdiff : ∀ z, DifferentiableAt ℝ φ z := fun z => hφ_cd.differentiable (by norm_num) z
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := φ)
      (fun z _ => hdiff z) (fun z _ => hgrad_bd z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
    simpa [Real.norm_eq_abs] using hconv
  grad := fun y => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => fderiv ℝ φ y (stdBasis i)
  grad_meas := by
    have hcont : Continuous (fun y : Vec3 =>
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => fderiv ℝ φ y (stdBasis i)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i =>
        (hφ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    exact hcont.aestronglyMeasurable
  grad_bound := fun y => by
    -- `‖∇φ(y)‖ = ‖fderiv ℝ φ y‖` by Riesz representation on `Vec3`!
    set v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => fderiv ℝ φ y (stdBasis i)
    have hlin : fderiv ℝ φ y v = ‖v‖ ^ 2 := by
      have hv : v = ∑ i : Fin 3, v i • stdBasis i := vec_eq_sum_stdBasis v
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [norm_sq_vec]
      refine Finset.sum_congr rfl fun i _ => ?_
      change v i * v i = (v i) ^ 2; rw [sq]
    have hle : ‖v‖ ^ 2 ≤ ‖fderiv ℝ φ y‖ * ‖v‖ := by
      calc ‖v‖ ^ 2 = ‖fderiv ℝ φ y v‖ := by rw [hlin, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖fderiv ℝ φ y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    have hvn : ‖v‖ ≤ ‖fderiv ℝ φ y‖ := by
      by_cases hv0 : v = 0
      · rw [hv0, norm_zero]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.2 hv0)
    exact hvn.trans (hgrad_bd y)
  grad_support := fun y hy => by
    have hev : φ =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact hφ_supp z hz
    have hfd : fderiv ℝ φ y = 0 := by rw [hev.fderiv_eq, fderiv_const]; rfl
    ext i; simp [hfd]
  lap := fun y => ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i)
  lap_meas := by
    have hcont : Continuous (fun y : Vec3 =>
        ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i)) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have hcd1 : ContDiff ℝ 1 (fun z : Vec3 => fderiv ℝ φ z (stdBasis i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
          (hφ_cd.fderiv_right (m := 1) (by norm_num))
      exact (hcd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hcont.aestronglyMeasurable
  lap_bound := hlap_bd
  lap_support := fun y hy => by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun z : Vec3 => fderiv ℝ φ z (stdBasis i)) =ᶠ[nhds y] Function.const Vec3 (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      have hev2 : φ =ᶠ[nhds z] Function.const Vec3 (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact hφ_supp w hw
      rw [hev2.fderiv_eq, fderiv_const]; rfl
    rw [hev.fderiv_eq, fderiv_const]; rfl
  fourier_lap := fun {t} ht x k => by
    -- Split `h_x(y) = u(y) - φ(x) φ₀(y - x)` where `u(y) = φ(y) φ₀(y - x) ∈ C²_c(ℝ³; ℂ)`!
    let u : Vec3 → ℂ := fun y => ((φ y * coherentPhi0 t (y - x) : ℝ) : ℂ)
    have hphi0_cd : ContDiff ℝ 2 (fun y : Vec3 => coherentPhi0 t (y - x)) := by
      unfold coherentPhi0
      have hsub : ContDiff ℝ 2 (fun y : Vec3 => y - x) := contDiff_id.sub contDiff_const
      exact contDiff_const.mul (Real.contDiff_exp.comp (((hsub.norm_sq ℝ).neg).div_const _))
    have hu_cd : ContDiff ℝ 2 u := Complex.ofRealCLM.contDiff.comp (hφ_cd.mul hphi0_cd)
    have hu_cs : HasCompactSupport u := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hy (by simp [u, hφ_supp y (lt_of_not_ge hgt)])
    have hlap_u := Foundations.Analysis.physFourierInt_laplacianC_contDiff hu_cd hu_cs k
    have hlap_phi := physFourierInt_lapCoherentPhi0_shift ht x k
    -- Identify `laplacianC u y` with the Leibniz product rule!
    have hlap_u_eq : ∀ y : Vec3, laplacianC u y =
        (((∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i)) *
            coherentPhi0 t (y - x) +
          2 * ⟪(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => fderiv ℝ φ y (stdBasis i)),
                gradCoherentPhi0 t (y - x)⟫_ℝ +
          φ y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ) := by
      intro y
      unfold laplacianC
      have hu_fd : ∀ z i, fderiv ℝ u z (stdBasis i) =
          ((fderiv ℝ φ z (stdBasis i) * coherentPhi0 t (z - x) +
            φ z * fderiv ℝ (coherentPhi0 t) (z - x) (stdBasis i) : ℝ) : ℂ) := by
        intro z i
        have hd1 : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ_cd.differentiable (by norm_num) z).hasFDerivAt
        have hd2 : HasFDerivAt (fun w : Vec3 => coherentPhi0 t (w - x))
            (fderiv ℝ (coherentPhi0 t) (z - x)) z := by
          have h := (hasFDerivAt_coherentPhi0 ht (z - x)).comp z ((hasFDerivAt_id z).sub_const x)
          rw [← (hasFDerivAt_coherentPhi0 ht (z - x)).fderiv] at h
          exact h.congr_fderiv (by ext v; simp)
        have hd : HasFDerivAt u
            (Complex.ofRealCLM.comp (φ z • fderiv ℝ (coherentPhi0 t) (z - x) +
              coherentPhi0 t (z - x) • fderiv ℝ φ z)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z (hd1.mul hd2)
        rw [hd.fderiv]
        simp [mul_comm, add_comm]
      have hterm : ∀ i : Fin 3,
          fderiv ℝ (fun z => fderiv ℝ u z (stdBasis i)) y (stdBasis i) =
            ((fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i) * coherentPhi0 t (y - x) +
              2 * (fderiv ℝ φ y (stdBasis i) * fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i)) +
              φ y * fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℝ) : ℂ) := by
        intro i
        have hfn : (fun z => fderiv ℝ u z (stdBasis i)) = fun z =>
            ((fderiv ℝ φ z (stdBasis i) * coherentPhi0 t (z - x) +
              φ z * fderiv ℝ (coherentPhi0 t) (z - x) (stdBasis i) : ℝ) : ℂ) :=
          funext fun z => hu_fd z i
        rw [hfn]
        have hcd1 : ContDiff ℝ 1 (fun z : Vec3 => fderiv ℝ φ z (stdBasis i)) :=
          (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp
            (hφ_cd.fderiv_right (m := 1) (by norm_num))
        have hd_dphi : HasFDerivAt (fun z => fderiv ℝ φ z (stdBasis i))
            (fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y) y :=
          (hcd1.differentiable (by norm_num) y).hasFDerivAt
        have hd_phi : HasFDerivAt φ (fderiv ℝ φ y) y :=
          (hφ_cd.differentiable (by norm_num) y).hasFDerivAt
        have hd_p0 : HasFDerivAt (fun z => coherentPhi0 t (z - x))
            (fderiv ℝ (coherentPhi0 t) (y - x)) y := by
          have h := (hasFDerivAt_coherentPhi0 ht (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
          rw [← (hasFDerivAt_coherentPhi0 ht (y - x)).fderiv] at h
          exact h.congr_fderiv (by ext v; simp)
        have hd_dp0 : HasFDerivAt (fun z => fderiv ℝ (coherentPhi0 t) (z - x) (stdBasis i))
            (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x)) y := by
          have h := (hasFDerivAt_partial_coherentPhi0 ht i (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
          rw [← (hasFDerivAt_partial_coherentPhi0 ht i (y - x)).fderiv] at h
          exact h.congr_fderiv (by ext v; simp)
        have hd : HasFDerivAt (fun z : Vec3 =>
              ((fderiv ℝ φ z (stdBasis i) * coherentPhi0 t (z - x) +
                φ z * fderiv ℝ (coherentPhi0 t) (z - x) (stdBasis i) : ℝ) : ℂ))
            (Complex.ofRealCLM.comp
              ((fderiv ℝ φ y (stdBasis i) • fderiv ℝ (coherentPhi0 t) (y - x) +
                coherentPhi0 t (y - x) • fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y) +
               (φ y • fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) +
                fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) • fderiv ℝ φ y))) y :=
          Complex.ofRealCLM.hasFDerivAt.comp y ((hd_dphi.mul hd_p0).add (hd_phi.mul hd_dp0))
        rw [hd.fderiv]
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
        push_cast; ring
      simp_rw [hterm, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum, laplacian_coherentPhi0 ht (y - x)]
      congr 2
      rw [PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hasFDerivAt_coherentPhi0 ht (y - x)).fderiv, innerSL_apply_apply,
        inner_stdBasis_right, RCLike.inner_apply, conj_trivial]
      change fderiv ℝ φ y (stdBasis i) * gradCoherentPhi0 t (y - x) i =
        gradCoherentPhi0 t (y - x) i * fderiv ℝ φ y (stdBasis i)
      ring
    -- Combine `u` and `φ(x) φ₀(· - x)`!
    have h_u_int : Integrable u volume := hu_cd.continuous.integrable_of_hasCompactSupport hu_cs
    have h_p0_int : Integrable (fun y : Vec3 => (coherentPhi0 t (y - x) : ℂ)) volume :=
      (integrable_coherentPhi0_complex ht).comp_sub_right x
    have h_lu_int : Integrable (laplacianC u) volume := by
      have hcont : Continuous (laplacianC u) := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hcd1 : ContDiff ℝ 1 (fun z : Vec3 => fderiv ℝ u z (stdBasis i)) :=
          (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp
            (hu_cd.fderiv_right (m := 1) (by norm_num))
        exact (hcd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hcs : HasCompactSupport (laplacianC u) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R) ?_
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt
        have hlt : R < ‖y‖ := lt_of_not_ge hgt
        have hzero : laplacianC u y = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hev2 : (fun z => fderiv ℝ u z (stdBasis i)) =ᶠ[nhds y] Function.const Vec3 (0 : ℂ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with z hz
            have hev3 : u =ᶠ[nhds z] Function.const Vec3 (0 : ℂ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
              simp [u, hφ_supp w hw]
            rw [hev3.fderiv_eq, fderiv_const]; rfl
          rw [hev2.fderiv_eq, fderiv_const]; rfl
        exact hy hzero
      exact hcont.integrable_of_hasCompactSupport hcs
    have h_lp0_int : Integrable (fun y : Vec3 => (lapCoherentPhi0 t (y - x) : ℂ)) volume := by
      have h0 : Integrable (coherentPhi0 t) volume :=
        ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).const_mul
          ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0; congr 2; ring)
      have h2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * coherentPhi0 t z) volume :=
        ((integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).1.const_mul
          ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0
            have : -(1 / (4 * t ^ 2)) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * t ^ 2) := by ring
            rw [this]; ring)
      have hreal : Integrable (lapCoherentPhi0 t) volume :=
        ((h2.const_mul (1 / (4 * t ^ 4))).sub (h0.const_mul (3 / (2 * t ^ 2)))).congr
          (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; unfold lapCoherentPhi0; ring)
      exact (Complex.ofRealCLM.integrable_comp hreal).comp_sub_right x
    have he_mul : ∀ {f : Vec3 → ℂ}, Integrable f volume →
        Integrable (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y) volume := by
      intro f hf
      refine hf.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      have he_n : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he_n, one_mul]
    have h_hx : physFourierInt (fun y => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) k
        = physFourierInt u k - (φ x : ℂ) * physFourierInt (fun y => (coherentPhi0 t (y - x) : ℂ)) k := by
      unfold physFourierInt
      rw [← integral_const_mul, ← integral_sub (he_mul h_u_int) ((he_mul h_p0_int).const_mul (φ x : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [u]; push_cast; ring
    have h_gx : physFourierInt (fun y =>
          (((φ y - φ x) * coherentPhi0 t (y - x) -
            ((∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis i)) y (stdBasis i)) *
                coherentPhi0 t (y - x) +
              2 * ⟪(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => fderiv ℝ φ y (stdBasis i)),
                    gradCoherentPhi0 t (y - x)⟫_ℝ +
              (φ y - φ x) * lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) k
        = (physFourierInt u k - (φ x : ℂ) * physFourierInt (fun y => (coherentPhi0 t (y - x) : ℂ)) k) -
          (physFourierInt (laplacianC u) k -
            (φ x : ℂ) * physFourierInt (fun y => (lapCoherentPhi0 t (y - x) : ℂ)) k) := by
      unfold physFourierInt
      have hd1 : Integrable (fun a : Vec3 => Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) * u a -
          (φ x : ℂ) * (Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) * (coherentPhi0 t (a - x) : ℂ))) volume :=
        (he_mul h_u_int).sub ((he_mul h_p0_int).const_mul (φ x : ℂ))
      have hd2 : Integrable (fun a : Vec3 => Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) * laplacianC u a -
          (φ x : ℂ) * (Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) * (lapCoherentPhi0 t (a - x) : ℂ))) volume :=
        (he_mul h_lu_int).sub ((he_mul h_lp0_int).const_mul (φ x : ℂ))
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (he_mul h_u_int) ((he_mul h_p0_int).const_mul (φ x : ℂ)),
        ← integral_sub (he_mul h_lu_int) ((he_mul h_lp0_int).const_mul (φ x : ℂ)),
        ← integral_sub hd1 hd2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hlap_u_eq y]; simp only [u]; push_cast; ring
    dsimp only
    rw [h_hx, h_gx, hlap_u, hlap_phi]
    push_cast; ring

/-- `L²`-norm-preserving rescaling `φ_S(x) = S^{-3/2} u(x / S)` of a `CoherentProfile` (`rem:coherent`). -/
def coherentProfile_rescale {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    {S : ℝ} (hS : 0 < S) :
    CoherentProfile (fun x => S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x))
      (S * Ru) (S ^ (-(5 : ℝ) / 2) * L1u) (S ^ (-(7 : ℝ) / 2) * L2u) where
  R_nonneg := mul_nonneg hS.le P.R_nonneg
  L₁_nonneg := mul_nonneg (Real.rpow_nonneg hS.le _) P.L₁_nonneg
  L₂_nonneg := mul_nonneg (Real.rpow_nonneg hS.le _) P.L₂_nonneg
  nonneg := fun x => mul_nonneg (Real.rpow_nonneg hS.le _) (P.nonneg _)
  continuous := continuous_const.mul (P.continuous.comp (continuous_const_smul S⁻¹))
  support_ball := fun x hx => by
    have hnorm : Ru < ‖S⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS), inv_mul_eq_div, lt_div_iff₀ hS]
      linarith
    rw [P.support_ball _ hnorm, mul_zero]
  lipschitz := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hS _)]
    have h1 := P.lipschitz (S⁻¹ • x) (S⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS)] at h1
    calc S ^ (-(3 : ℝ) / 2) * |u (S⁻¹ • y) - u (S⁻¹ • x)|
        ≤ S ^ (-(3 : ℝ) / 2) * (L1u * (S⁻¹ * ‖y - x‖)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hS.le _)
      _ = (S ^ (-(3 : ℝ) / 2) * S⁻¹) * L1u * ‖y - x‖ := by ring
      _ = S ^ (-(5 : ℝ) / 2) * L1u * ‖y - x‖ := by
          congr 2
          rw [← Real.rpow_neg_one S, ← Real.rpow_add hS]; norm_num
  grad := fun y => (S ^ (-(5 : ℝ) / 2)) • P.grad (S⁻¹ • y)
  grad_meas := by
    have hq : QuasiMeasurePreserving (fun y : Vec3 => S⁻¹ • y) volume volume := by
      refine ⟨(continuous_const_smul S⁻¹).measurable, ?_⟩
      rw [Measure.map_addHaar_smul (volume : Measure Vec3) (inv_ne_zero hS.ne')]
      exact Measure.smul_absolutelyContinuous
    exact (P.grad_meas.comp_quasiMeasurePreserving hq).const_smul (S ^ (-(5 : ℝ) / 2))
  grad_bound := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hS.le _)]
    exact mul_le_mul_of_nonneg_left (P.grad_bound _) (Real.rpow_nonneg hS.le _)
  grad_support := fun y hy => by
    have hnorm : Ru < ‖S⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS), inv_mul_eq_div, lt_div_iff₀ hS]
      linarith
    rw [P.grad_support _ hnorm, smul_zero]
  lap := fun y => S ^ (-(7 : ℝ) / 2) * P.lap (S⁻¹ • y)
  lap_meas := by
    have hq : QuasiMeasurePreserving (fun y : Vec3 => S⁻¹ • y) volume volume := by
      refine ⟨(continuous_const_smul S⁻¹).measurable, ?_⟩
      rw [Measure.map_addHaar_smul (volume : Measure Vec3) (inv_ne_zero hS.ne')]
      exact Measure.smul_absolutelyContinuous
    exact (P.lap_meas.comp_quasiMeasurePreserving hq).const_mul _
  lap_bound := fun y => by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hS _)]
    exact mul_le_mul_of_nonneg_left (P.lap_bound _) (Real.rpow_nonneg hS.le _)
  lap_support := fun y hy => by
    have hnorm : Ru < ‖S⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS), inv_mul_eq_div, lt_div_iff₀ hS]
      linarith
    rw [P.lap_support _ hnorm, mul_zero]
  fourier_lap := fun {t} ht x k => by
    -- Substitute `y = S • w`, reducing to `P.fourier_lap (ht := t / S > 0) (S⁻¹ • x) (S • k)`!
    have ht' : 0 < t / S := div_pos ht hS
    have hbase := P.fourier_lap ht' (S⁻¹ • x) (S • k)
    have hphi_scale : ∀ z : Vec3, coherentPhi0 t (S • z) = S ^ (-(3 : ℝ) / 2) * coherentPhi0 (t / S) z := by
      intro z
      unfold coherentPhi0
      rw [norm_smul, Real.norm_of_nonneg hS.le, mul_pow, div_pow]
      have harg : -(S ^ 2 * ‖z‖ ^ 2) / (4 * t ^ 2) = -‖z‖ ^ 2 / (4 * (t ^ 2 / S ^ 2)) := by
        field_simp [hS.ne', ht.ne']
      rw [harg, ← mul_assoc]
      congr 1
      have hpow : (2 * π * (t ^ 2 / S ^ 2)) ^ (-(3 : ℝ) / 4)
          = S ^ ((3 : ℝ) / 2) * (2 * π * t ^ 2) ^ (-(3 : ℝ) / 4) := by
        have h1 : 2 * π * (t ^ 2 / S ^ 2) = (S ^ (-(2 : ℝ))) * (2 * π * t ^ 2) := by
          rw [Real.rpow_neg hS.le, Real.rpow_two]; field_simp [hS.ne']
        rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS.le]
        norm_num
      rw [hpow, ← mul_assoc, ← Real.rpow_add hS]
      norm_num
    have hgrad_scale : ∀ z : Vec3, gradCoherentPhi0 t (S • z) =
        S ^ (-(5 : ℝ) / 2) • gradCoherentPhi0 (t / S) z := by
      intro z
      unfold gradCoherentPhi0
      rw [hphi_scale z, smul_smul, smul_smul]
      congr 1
      have h1 : S * S ^ (-(5 : ℝ) / 2) = S ^ (-(3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one S]
        rw [← Real.rpow_add hS]
        congr 1; norm_num
      rw [← h1]
      field_simp [hS.ne', ht.ne']
    have hlap_scale : ∀ z : Vec3, lapCoherentPhi0 t (S • z) =
        S ^ (-(7 : ℝ) / 2) * lapCoherentPhi0 (t / S) z := by
      intro z
      unfold lapCoherentPhi0
      rw [hphi_scale z, norm_smul, Real.norm_of_nonneg hS.le, mul_pow, div_pow, div_pow]
      have h1 : S ^ (-(3 : ℝ) / 2) / S ^ 2 = S ^ (-(7 : ℝ) / 2) := by
        rw [← Real.rpow_natCast S 2, ← Real.rpow_sub hS]; norm_num
      have h2 : (S ^ 2 * ‖z‖ ^ 2 / (4 * t ^ 4) - 3 / (2 * t ^ 2))
          = (‖z‖ ^ 2 / (4 * (t ^ 4 / S ^ 4)) - 3 / (2 * (t ^ 2 / S ^ 2))) / S ^ 2 := by
        field_simp [hS.ne', ht.ne']
      rw [h2]
      calc (‖z‖ ^ 2 / (4 * (t ^ 4 / S ^ 4)) - 3 / (2 * (t ^ 2 / S ^ 2))) / S ^ 2 *
              (S ^ (-(3 : ℝ) / 2) * coherentPhi0 (t / S) z)
          = (S ^ (-(3 : ℝ) / 2) / S ^ 2) *
              ((‖z‖ ^ 2 / (4 * (t ^ 4 / S ^ 4)) - 3 / (2 * (t ^ 2 / S ^ 2))) *
                coherentPhi0 (t / S) z) := by ring
        _ = _ := by rw [h1]
    -- Change of variable `y = S • w` in `physFourierInt` (Jacobian `S^3`):
    have hchg : ∀ (F : Vec3 → ℂ),
        physFourierInt F k = ((S ^ 3 : ℝ) : ℂ) * physFourierInt (fun w => F (S • w)) (S • k) := by
      intro F
      unfold physFourierInt
      have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3))
        (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * F y) S (hR := hS.le)
      have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
      rw [hdim, Complex.real_smul] at h
      have hS3 : ((S ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos hS 3).ne'
      have h2 := congrArg (fun z : ℂ => ((S ^ 3 : ℝ) : ℂ) * z) h
      simp only [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hS3, one_mul] at h2
      rw [← h2]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    have h_hx_eq : physFourierInt (fun y : Vec3 =>
          (((S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
            coherentPhi0 t (y - x) : ℝ) : ℂ)) k
        = physFourierInt (fun w : Vec3 =>
            (((u w - u (S⁻¹ • x)) * coherentPhi0 (t / S) (w - S⁻¹ • x) : ℝ) : ℂ)) (S • k) := by
      rw [hchg]
      unfold physFourierInt
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      have hsw : S⁻¹ • (S • w) = w := by rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
      have hdiff : S • w - x = S • (w - S⁻¹ • x) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
      rw [hsw, hdiff, hphi_scale]
      have hS0 : S ^ 3 * (S ^ (-(3 : ℝ) / 2) * S ^ (-(3 : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add hS, ← Real.rpow_natCast S 3, ← Real.rpow_add hS]; norm_num
      have hS0C : ((S : ℂ) ^ 3) * (((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) = 1 := by
        exact_mod_cast hS0
      push_cast
      linear_combination (Complex.exp (-Complex.I * (⟪S • k, w⟫_ℝ : ℂ)) *
        (((u w : ℂ) - (u (S⁻¹ • x) : ℂ)) * (coherentPhi0 (t / S) (w - S⁻¹ • x) : ℂ))) * hS0C
    -- Also rescale the Laplacian term (picks up `S^{-2}`):
    have h_lap_eq : physFourierInt (fun y : Vec3 =>
          (((S ^ (-(7 : ℝ) / 2) * P.lap (S⁻¹ • y) * coherentPhi0 t (y - x) +
            2 * ⟪S ^ (-(5 : ℝ) / 2) • P.grad (S⁻¹ • y), gradCoherentPhi0 t (y - x)⟫_ℝ +
            (S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
              lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) k
        = (((S ^ 2)⁻¹ : ℝ) : ℂ) * physFourierInt (fun w : Vec3 =>
            (((P.lap w * coherentPhi0 (t / S) (w - S⁻¹ • x) +
              2 * ⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ +
              (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (w - S⁻¹ • x)) : ℝ) : ℂ)) (S • k) := by
      rw [hchg]
      unfold physFourierInt
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      have hsw : S⁻¹ • (S • w) = w := by rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
      have hdiff : S • w - x = S • (w - S⁻¹ • x) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
      rw [hsw, hdiff, hphi_scale, hgrad_scale, hlap_scale]
      have h_in : ⟪S ^ (-(5 : ℝ) / 2) • P.grad w, S ^ (-(5 : ℝ) / 2) • gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ =
          (S ^ (-(5 : ℝ) / 2) * S ^ (-(5 : ℝ) / 2)) * ⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [h_in]
      have hS5 : S ^ 3 * (S ^ (-(7 : ℝ) / 2) * S ^ (-(3 : ℝ) / 2)) = (S ^ 2)⁻¹ := by
        rw [← Real.rpow_add hS, ← Real.rpow_natCast S 3, ← Real.rpow_add hS,
          show ((3 : ℕ) : ℝ) + (-(7 : ℝ) / 2 + -(3 : ℝ) / 2) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hS.le, Real.rpow_two]
      have hS5' : S ^ 3 * (S ^ (-(5 : ℝ) / 2) * S ^ (-(5 : ℝ) / 2)) = (S ^ 2)⁻¹ := by
        rw [← Real.rpow_add hS, ← Real.rpow_natCast S 3, ← Real.rpow_add hS,
          show ((3 : ℕ) : ℝ) + (-(5 : ℝ) / 2 + -(5 : ℝ) / 2) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hS.le, Real.rpow_two]
      have hS5'' : S ^ 3 * (S ^ (-(3 : ℝ) / 2) * S ^ (-(7 : ℝ) / 2)) = (S ^ 2)⁻¹ := by
        rw [mul_comm (S ^ (-(3 : ℝ) / 2))]; exact hS5
      have hS5C : ((S : ℂ) ^ 3) * (((S ^ (-(7 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 2)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5
      have hS5C' : ((S : ℂ) ^ 3) * (((S ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(5 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 2)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5'
      have hS5C'' : ((S : ℂ) ^ 3) * (((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(7 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 2)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5''
      push_cast at hS5C hS5C' hS5C'' ⊢
      linear_combination
        (Complex.exp (-Complex.I * (⟪S • k, w⟫_ℝ : ℂ)) * (P.lap w : ℂ) *
          (coherentPhi0 (t / S) (w - S⁻¹ • x) : ℂ)) * hS5C +
        (2 * Complex.exp (-Complex.I * (⟪S • k, w⟫_ℝ : ℂ)) *
          (⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ : ℂ)) * hS5C' +
        (Complex.exp (-Complex.I * (⟪S • k, w⟫_ℝ : ℂ)) * ((u w : ℂ) - (u (S⁻¹ • x) : ℂ)) *
          (lapCoherentPhi0 (t / S) (w - S⁻¹ • x) : ℂ)) * hS5C''
    -- Extract the Laplacian part from `hbase` and combine!
    have hsub_int : ∀ (f₁ f₂ : Vec3 → ℂ), Integrable f₁ volume → Integrable f₂ volume →
        physFourierInt (fun y => f₁ y - f₂ y) k = physFourierInt f₁ k - physFourierInt f₂ k := by
      intro f₁ f₂ hf₁ hf₂
      have he : ∀ {g : Vec3 → ℂ}, Integrable g volume →
          Integrable (fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * g y) volume := fun {g} hg =>
        hg.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hg.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            have he_n : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, he_n, one_mul])
      unfold physFourierInt
      rw [← integral_sub (he hf₁) (he hf₂)]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hsub_int' : ∀ (f₁ f₂ : Vec3 → ℂ), Integrable f₁ volume → Integrable f₂ volume →
        physFourierInt (fun w => f₁ w - f₂ w) (S • k) =
          physFourierInt f₁ (S • k) - physFourierInt f₂ (S • k) := by
      intro f₁ f₂ hf₁ hf₂
      have he : ∀ {g : Vec3 → ℂ}, Integrable g volume →
          Integrable (fun w => Complex.exp (-Complex.I * (⟪S • k, w⟫_ℝ : ℂ)) * g w) volume := fun {g} hg =>
        hg.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hg.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            have he_n : ‖Complex.exp (-Complex.I * (⟪S • k, y⟫_ℝ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (⟪S • k, y⟫_ℝ : ℂ) = ((-⟪S • k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, he_n, one_mul])
      unfold physFourierInt
      rw [← integral_sub (he hf₁) (he hf₂)]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    -- Integrability of `h_x` and `lap_term` at both scales (via Gaussian domination):
    have hint_h : ∀ {v : Vec3 → ℝ} {Rv L1v L2v : ℝ} (Pv : CoherentProfile v Rv L1v L2v)
        {τ : ℝ} (hτ : 0 < τ) (x₀ : Vec3),
        Integrable (fun y : Vec3 => (((v y - v x₀) * coherentPhi0 τ (y - x₀) : ℝ) : ℂ)) volume := by
      intro v Rv L1v L2v Pv τ hτ x₀
      have h0 : Integrable (coherentPhi0 τ) volume :=
        ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * τ ^ 2))).const_mul
          ((2 * π * τ ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0; congr 2; ring)
      have h2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * coherentPhi0 τ z) volume :=
        ((integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 1 / (4 * τ ^ 2))).1.const_mul
          ((2 * π * τ ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
            dsimp only; unfold coherentPhi0
            have : -(1 / (4 * τ ^ 2)) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * τ ^ 2) := by ring
            rw [this]; ring)
      have hdom := ((h0.add h2).const_mul L1v).comp_sub_right x₀
      refine hdom.mono' (Continuous.aestronglyMeasurable (by
        exact Complex.continuous_ofReal.comp ((Pv.continuous.sub continuous_const).mul
          ((continuous_coherentPhi0 τ).comp (continuous_id.sub continuous_const)))))
        (Eventually.of_forall fun y => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (coherentPhi0_nonneg hτ _)]
      have hlip := Pv.lipschitz x₀ y
      have h1 : ‖y - x₀‖ ≤ 1 + ‖y - x₀‖ ^ 2 := by nlinarith [sq_nonneg (‖y - x₀‖ - 1)]
      dsimp only [Pi.add_apply]
      calc |v y - v x₀| * coherentPhi0 τ (y - x₀)
          ≤ (L1v * ‖y - x₀‖) * coherentPhi0 τ (y - x₀) :=
            mul_le_mul_of_nonneg_right hlip (coherentPhi0_nonneg hτ _)
        _ ≤ (L1v * (1 + ‖y - x₀‖ ^ 2)) * coherentPhi0 τ (y - x₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Pv.L₁_nonneg) (coherentPhi0_nonneg hτ _)
        _ = L1v * (coherentPhi0 τ (y - x₀) + ‖y - x₀‖ ^ 2 * coherentPhi0 τ (y - x₀)) := by ring
    have hint_lap_u : Integrable (fun w : Vec3 =>
        (((P.lap w * coherentPhi0 (t / S) (w - S⁻¹ • x) +
          2 * ⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ +
          (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (w - S⁻¹ • x)) : ℝ) : ℂ)) volume := by
      -- Equal to `h_w - coherentErrorFn P (t/S) (S⁻¹•x) w`, and both are integrable (even for any `τ > 0`)!
      set a' : ℝ := 1 / (4 * (t / S) ^ 2)
      have ha' : 0 < a' := by positivity
      have h0 := integrable_rexp_neg_mul_sq_norm_vec3 ha'
      have h6 := (integral_norm_pow6_mul_rexp_vec3_le ha').1
      have hdom := ((h0.add h6).const_mul ((2 * π * (t / S) ^ 2) ^ (-(3 : ℝ) / 4) *
        (L2u + L1u * (5 / (2 * (t / S) ^ 2) + 1 / (4 * (t / S) ^ 4))))).comp_sub_right (S⁻¹ • x)
      have hm : AEStronglyMeasurable (fun w : Vec3 =>
          (((P.lap w * coherentPhi0 (t / S) (w - S⁻¹ • x) +
            2 * ⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ +
            (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (w - S⁻¹ • x)) : ℝ) : ℂ)) volume := by
        have hc2 : Continuous (fun w : Vec3 => coherentPhi0 (t / S) (w - S⁻¹ • x)) :=
          (continuous_coherentPhi0 (t / S)).comp (continuous_id.sub continuous_const)
        have hc3 : Continuous (fun w : Vec3 => gradCoherentPhi0 (t / S) (w - S⁻¹ • x)) := by
          unfold gradCoherentPhi0; exact (continuous_const.mul hc2).smul (continuous_id.sub continuous_const)
        have hc4 : Continuous (fun w : Vec3 => (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (w - S⁻¹ • x)) := by
          unfold lapCoherentPhi0
          exact (P.continuous.sub continuous_const).mul
            (((((continuous_id.sub continuous_const).norm.pow 2).div_const _).sub continuous_const).mul hc2)
        have hin := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (P.grad_meas.prodMk hc3.aestronglyMeasurable)
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((P.lap_meas.mul hc2.aestronglyMeasurable).add (aestronglyMeasurable_const.mul hin)).add
            hc4.aestronglyMeasurable)
      refine hdom.mono' hm (Eventually.of_forall fun w => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      set z : Vec3 := w - S⁻¹ • x
      have hzr1 : ‖z‖ ≤ 1 + ‖z‖ ^ 6 := by
        rcases le_total ‖z‖ 1 with h | h
        · linarith [pow_nonneg (norm_nonneg z) 6]
        · linarith [show ‖z‖ ≤ ‖z‖ ^ 6 from by simpa using pow_le_pow_right₀ h (by norm_num : 1 ≤ 6)]
      have hzr3 : ‖z‖ ^ 3 ≤ 1 + ‖z‖ ^ 6 := by
        rcases le_total ‖z‖ 1 with h | h
        · linarith [show ‖z‖ ^ 3 ≤ 1 from by simpa using pow_le_pow_left₀ (norm_nonneg z) h 3,
            pow_nonneg (norm_nonneg z) 6]
        · linarith [pow_le_pow_right₀ h (by norm_num : 3 ≤ 6)]
      have hrew : P.lap w * coherentPhi0 (t / S) z + 2 * ⟪P.grad w, gradCoherentPhi0 (t / S) z⟫_ℝ +
            (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) z
          = (P.lap w - 1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ +
              (u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))) *
              coherentPhi0 (t / S) z := by
        unfold gradCoherentPhi0 lapCoherentPhi0; rw [real_inner_smul_right]; ring
      rw [hrew, abs_mul, abs_of_nonneg (coherentPhi0_nonneg ht' z)]
      have h1 : |P.lap w| ≤ L2u := P.lap_bound w
      have h2 : |1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ| ≤ 1 / (t / S) ^ 2 * (L1u * ‖z‖) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (P.grad_bound w) (norm_nonneg z))) (by positivity)
      have h3 : |(u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))|
          ≤ L1u * ‖z‖ * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) + 3 / (2 * (t / S) ^ 2)) := by
        rw [abs_mul]
        refine mul_le_mul (P.lipschitz (S⁻¹ • x) w) ?_ (abs_nonneg _) (mul_nonneg P.L₁_nonneg (norm_nonneg z))
        calc |‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2)|
            ≤ |‖z‖ ^ 2 / (4 * (t / S) ^ 4)| + |3 / (2 * (t / S) ^ 2)| := abs_sub _ _
          _ = ‖z‖ ^ 2 / (4 * (t / S) ^ 4) + 3 / (2 * (t / S) ^ 2) := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      have hsum : |P.lap w - 1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ +
            (u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))|
          ≤ (L2u + L1u * (5 / (2 * (t / S) ^ 2) + 1 / (4 * (t / S) ^ 4))) * (1 + ‖z‖ ^ 6) := by
        have htri : |P.lap w - 1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ +
              (u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))|
            ≤ |P.lap w| + |1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ| +
              |(u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hcomb : |P.lap w| + |1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ| +
              |(u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))|
            ≤ L2u + L1u * (5 / (2 * (t / S) ^ 2)) * ‖z‖ + L1u * (1 / (4 * (t / S) ^ 4)) * ‖z‖ ^ 3 := by
          calc |P.lap w| + |1 / (t / S) ^ 2 * ⟪P.grad w, z⟫_ℝ| +
                |(u w - u (S⁻¹ • x)) * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) - 3 / (2 * (t / S) ^ 2))|
              ≤ L2u + 1 / (t / S) ^ 2 * (L1u * ‖z‖) +
                  L1u * ‖z‖ * (‖z‖ ^ 2 / (4 * (t / S) ^ 4) + 3 / (2 * (t / S) ^ 2)) := by linarith
            _ = L2u + L1u * (5 / (2 * (t / S) ^ 2)) * ‖z‖ + L1u * (1 / (4 * (t / S) ^ 4)) * ‖z‖ ^ 3 := by ring
        have hL1 := P.L₁_nonneg; have hL2 := P.L₂_nonneg
        have hb1 := mul_le_mul_of_nonneg_left hzr1 (show 0 ≤ L1u * (5 / (2 * (t / S) ^ 2)) by positivity)
        have hb3 := mul_le_mul_of_nonneg_left hzr3 (show 0 ≤ L1u * (1 / (4 * (t / S) ^ 4)) by positivity)
        nlinarith [pow_nonneg (norm_nonneg z) 6]
      have hphi_rew : (1 + ‖z‖ ^ 6) * coherentPhi0 (t / S) z =
          (2 * π * (t / S) ^ 2) ^ (-(3 : ℝ) / 4) *
            (Real.exp (-a' * ‖z‖ ^ 2) + ‖z‖ ^ 6 * Real.exp (-a' * ‖z‖ ^ 2)) := by
        unfold coherentPhi0
        rw [show -‖z‖ ^ 2 / (4 * (t / S) ^ 2) = -a' * ‖z‖ ^ 2 by simp only [a']; ring]
        ring
      calc _ ≤ ((L2u + L1u * (5 / (2 * (t / S) ^ 2) + 1 / (4 * (t / S) ^ 4))) * (1 + ‖z‖ ^ 6)) *
              coherentPhi0 (t / S) z := mul_le_mul_of_nonneg_right hsum (coherentPhi0_nonneg ht' z)
        _ = _ := by dsimp only [Pi.add_apply]; rw [mul_assoc, hphi_rew]; ring
    have hint_lap_s : Integrable (fun y : Vec3 =>
        (((S ^ (-(7 : ℝ) / 2) * P.lap (S⁻¹ • y) * coherentPhi0 t (y - x) +
          2 * ⟪S ^ (-(5 : ℝ) / 2) • P.grad (S⁻¹ • y), gradCoherentPhi0 t (y - x)⟫_ℝ +
          (S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
            lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) volume := by
      have h1 := (hint_lap_u.comp_smul (inv_ne_zero hS.ne')).const_mul ((((S ^ 5)⁻¹ : ℝ) : ℂ))
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      have hdiff : y - x = S • (S⁻¹ • y - S⁻¹ • x) := by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
      rw [hdiff, hphi_scale, hgrad_scale, hlap_scale, real_inner_smul_left, real_inner_smul_right]
      have hS5 : S ^ (-(7 : ℝ) / 2) * S ^ (-(3 : ℝ) / 2) = (S ^ 5)⁻¹ := by
        rw [← Real.rpow_add hS, show -(7 : ℝ) / 2 + -(3 : ℝ) / 2 = -(5 : ℝ) by norm_num,
          Real.rpow_neg hS.le]; norm_cast
      have hS5' : S ^ (-(5 : ℝ) / 2) * S ^ (-(5 : ℝ) / 2) = (S ^ 5)⁻¹ := by
        rw [← Real.rpow_add hS, show -(5 : ℝ) / 2 + -(5 : ℝ) / 2 = -(5 : ℝ) by norm_num,
          Real.rpow_neg hS.le]; norm_cast
      have hS5'' : S ^ (-(3 : ℝ) / 2) * S ^ (-(7 : ℝ) / 2) = (S ^ 5)⁻¹ := by
        rw [mul_comm]; exact hS5
      have hS5C : (((S ^ (-(7 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 5)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5
      have hS5C' : (((S ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(5 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 5)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5'
      have hS5C'' : (((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(7 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 5)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS5''
      push_cast at hS5C hS5C' hS5C'' ⊢
      linear_combination
        -((P.lap (S⁻¹ • y) : ℂ) * (coherentPhi0 (t / S) (S⁻¹ • y - S⁻¹ • x) : ℂ)) * hS5C -
        (2 * (⟪P.grad (S⁻¹ • y), gradCoherentPhi0 (t / S) (S⁻¹ • y - S⁻¹ • x)⟫_ℝ : ℂ)) * hS5C' -
        (((u (S⁻¹ • y) : ℂ) - (u (S⁻¹ • x) : ℂ)) * (lapCoherentPhi0 (t / S) (S⁻¹ • y - S⁻¹ • x) : ℂ)) * hS5C''
    have hint_h_s : Integrable (fun y : Vec3 =>
        (((S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
          coherentPhi0 t (y - x) : ℝ) : ℂ)) volume := by
      have h1 := ((hint_h P ht' (S⁻¹ • x)).comp_smul (inv_ne_zero hS.ne')).const_mul ((((S ^ 3)⁻¹ : ℝ) : ℂ))
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      have hdiff : y - x = S • (S⁻¹ • y - S⁻¹ • x) := by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
      rw [hdiff, hphi_scale]
      have hS3 : S ^ (-(3 : ℝ) / 2) * S ^ (-(3 : ℝ) / 2) = (S ^ 3)⁻¹ := by
        rw [← Real.rpow_add hS, show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num,
          Real.rpow_neg hS.le]; norm_cast
      have hS3C : (((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((S ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
          = ((((S ^ 3)⁻¹ : ℝ) : ℂ)) := by exact_mod_cast hS3
      push_cast at hS3C ⊢
      linear_combination -(((u (S⁻¹ • y) : ℂ) - (u (S⁻¹ • x) : ℂ)) *
        (coherentPhi0 (t / S) (S⁻¹ • y - S⁻¹ • x) : ℂ)) * hS3C
    -- Extract `-physFourierInt (lap_u) (S•k) = ‖S•k‖² physFourierInt (h_u) (S•k)` from `hbase`!
    dsimp only at hbase ⊢
    rw [show (fun y : Vec3 =>
        (((S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
            coherentPhi0 t (y - x) -
          (S ^ (-(7 : ℝ) / 2) * P.lap (S⁻¹ • y) * coherentPhi0 t (y - x) +
            2 * ⟪S ^ (-(5 : ℝ) / 2) • P.grad (S⁻¹ • y), gradCoherentPhi0 t (y - x)⟫_ℝ +
            (S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
              lapCoherentPhi0 t (y - x)) : ℝ) : ℂ))
        = fun y =>
          (((S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
            coherentPhi0 t (y - x) : ℝ) : ℂ) -
          (((S ^ (-(7 : ℝ) / 2) * P.lap (S⁻¹ • y) * coherentPhi0 t (y - x) +
            2 * ⟪S ^ (-(5 : ℝ) / 2) • P.grad (S⁻¹ • y), gradCoherentPhi0 t (y - x)⟫_ℝ +
            (S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • y) - S ^ (-(3 : ℝ) / 2) * u (S⁻¹ • x)) *
              lapCoherentPhi0 t (y - x)) : ℝ) : ℂ) by funext y; push_cast; rfl]
    rw [hsub_int _ _ hint_h_s hint_lap_s, h_hx_eq, h_lap_eq]
    rw [show (fun y : Vec3 =>
        (((u y - u (S⁻¹ • x)) * coherentPhi0 (t / S) (y - S⁻¹ • x) -
          (P.lap y * coherentPhi0 (t / S) (y - S⁻¹ • x) +
            2 * ⟪P.grad y, gradCoherentPhi0 (t / S) (y - S⁻¹ • x)⟫_ℝ +
            (u y - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (y - S⁻¹ • x)) : ℝ) : ℂ))
        = fun y =>
          (((u y - u (S⁻¹ • x)) * coherentPhi0 (t / S) (y - S⁻¹ • x) : ℝ) : ℂ) -
          (((P.lap y * coherentPhi0 (t / S) (y - S⁻¹ • x) +
            2 * ⟪P.grad y, gradCoherentPhi0 (t / S) (y - S⁻¹ • x)⟫_ℝ +
            (u y - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (y - S⁻¹ • x)) : ℝ) : ℂ) by funext y; push_cast; rfl] at hbase
    rw [hsub_int' _ _ (hint_h P ht' (S⁻¹ • x)) hint_lap_u] at hbase
    rw [norm_smul, Real.norm_of_nonneg hS.le, mul_pow] at hbase
    have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
    have hS2_ne : ((S : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hS_ne
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow] at hbase
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow]
    set I_u := physFourierInt (fun w : Vec3 =>
      (((u w - u (S⁻¹ • x)) * coherentPhi0 (t / S) (w - S⁻¹ • x) : ℝ) : ℂ)) (S • k)
    have hlap_val : physFourierInt (fun w : Vec3 =>
          (((P.lap w * coherentPhi0 (t / S) (w - S⁻¹ • x) +
            2 * ⟪P.grad w, gradCoherentPhi0 (t / S) (w - S⁻¹ • x)⟫_ℝ +
            (u w - u (S⁻¹ • x)) * lapCoherentPhi0 (t / S) (w - S⁻¹ • x)) : ℝ) : ℂ)) (S • k)
        = -((S : ℂ) ^ 2 * (‖k‖ : ℂ) ^ 2) * I_u := by
      linear_combination hbase
    rw [hlap_val]
    field_simp [hS_ne, hS2_ne]
    ring

end ProfileAndErrorEstimates

/-! ### Section 4: Proposition 4.3(a) (`prop:coherent` on `ℝ³`) -/

section Proposition4_3_a

/-- Main-term symbol `m_j(ξ) = ∫_{|k| < π} ‖P_⊥(k) e_j(ξ)‖² γ̂(k - ξ) dk` (`sec4_upper`, Eq. after (4.4)). -/
def coherentMainSymbol (t : ℝ) (j : Fin 3) (ξ : Vec3) : ℝ :=
  ∫ k in Metric.ball (0 : Vec3) π,
    ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ)

/-- Error-term symbol `n_x(ξ) = (2π)⁻³ ∫_{|k| < π} ‖ĥ_x(k - ξ)‖² dk` (`sec4_upper`). -/
def coherentErrorSymbol (φ : Vec3 → ℝ) (t : ℝ) (x ξ : Vec3) : ℝ :=
  ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
    ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2

lemma coherentMainSymbol_nonneg {t : ℝ} (ht : 0 < t) (j : Fin 3) (ξ : Vec3) :
    0 ≤ coherentMainSymbol t j ξ :=
  setIntegral_nonneg measurableSet_ball fun _ _ =>
    mul_nonneg (sq_nonneg _) (coherentGammaHat_nonneg ht _)

lemma coherentMainSymbol_le_one {t : ℝ} (ht : 0 < t) (j : Fin 3) (ξ : Vec3) :
    coherentMainSymbol t j ξ ≤ 1 := by
  have hint_g : Integrable (fun k : Vec3 => coherentGammaHat t (k - ξ)) volume :=
    ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 2 * t ^ 2)).const_mul _).comp_sub_right ξ
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (volume.restrict (Metric.ball 0 π)) := by
    have htr : Measurable (fun k : Vec3 => transverseProjC k (vecToComplex 3 (polFrame ξ j))) :=
      measurable_transverseProjC.comp (measurable_id.prodMk measurable_const)
    exact ((htr.norm.pow_const 2).mul ((continuous_coherentGammaHat t).measurable.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hint_lhs : IntegrableOn (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (Metric.ball 0 π) volume := by
    refine hint_g.integrableOn.mono' hmeas (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (coherentGammaHat_nonneg ht _))]
    have hle : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
      have h1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ≤ 1 :=
        (norm_transverseProjC_le k _).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
      nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))]
    exact mul_le_of_le_one_left (coherentGammaHat_nonneg ht _) hle
  calc coherentMainSymbol t j ξ
      ≤ ∫ k in Metric.ball (0 : Vec3) π, coherentGammaHat t (k - ξ) := by
        refine setIntegral_mono_on hint_lhs hint_g.integrableOn measurableSet_ball fun k _ => ?_
        have h1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ≤ 1 :=
          (norm_transverseProjC_le k _).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
        exact mul_le_of_le_one_left (coherentGammaHat_nonneg ht _) (by nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))])
    _ ≤ ∫ k : Vec3, coherentGammaHat t (k - ξ) :=
        setIntegral_le_integral hint_g (Eventually.of_forall fun k => coherentGammaHat_nonneg ht _)
    _ = 1 := by
        rw [integral_sub_right_eq_self (coherentGammaHat t) ξ, integral_coherentGammaHat ht]

lemma coherentMainSymbol_two_le {t : ℝ} (ht : 0 < t) {ξ : Vec3} (hξ : ξ ≠ 0) :
    coherentMainSymbol t 2 ξ ≤ 3 / (4 * t ^ 2 * ‖ξ‖ ^ 2) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hint_z2 : Integrable (fun k : Vec3 => ‖k - ξ‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t (k - ξ)) volume := by
    have h0 := (integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 2 * t ^ 2)).1.const_mul
      ((2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) / ‖ξ‖ ^ 2)
    have h1 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t z) volume := by
      refine h0.congr (Eventually.of_forall fun z => ?_)
      unfold coherentGammaHat; ring
    exact h1.comp_sub_right ξ
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ 2))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (volume.restrict (Metric.ball 0 π)) := by
    have htr : Measurable (fun k : Vec3 => transverseProjC k (vecToComplex 3 (polFrame ξ 2))) :=
      measurable_transverseProjC.comp (measurable_id.prodMk measurable_const)
    exact ((htr.norm.pow_const 2).mul ((continuous_coherentGammaHat t).measurable.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hpt : ∀ k : Vec3,
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ 2))‖ ^ 2 * coherentGammaHat t (k - ξ)
        ≤ ‖k - ξ‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t (k - ξ) := by
    intro k
    refine mul_le_mul_of_nonneg_right ?_ (coherentGammaHat_nonneg ht _)
    by_cases hk : k = 0
    · subst hk; simp [transverseProjC]; positivity
    · rw [polFrame_two hξ, transverseProjC_vecToComplex hk, (vecToComplex 3).norm_map]
      have hsin := coherent_transverse_projection_sin_bound hk hξ
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsin 2
      rwa [div_pow] at hsq
  have hint_lhs : IntegrableOn (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ 2))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (Metric.ball 0 π) volume :=
    hint_z2.integrableOn.mono' hmeas (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (coherentGammaHat_nonneg ht _))]; exact hpt k)
  calc coherentMainSymbol t 2 ξ
      ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖k - ξ‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t (k - ξ) :=
        setIntegral_mono_on hint_lhs hint_z2.integrableOn measurableSet_ball fun k _ => hpt k
    _ ≤ ∫ k : Vec3, ‖k - ξ‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t (k - ξ) :=
        setIntegral_le_integral hint_z2 (Eventually.of_forall fun k =>
          mul_nonneg (by positivity) (coherentGammaHat_nonneg ht (k - ξ)))
    _ = (‖ξ‖ ^ 2)⁻¹ * ∫ z : Vec3, ‖z‖ ^ 2 * coherentGammaHat t z := by
        rw [integral_sub_right_eq_self (fun z => ‖z‖ ^ 2 / ‖ξ‖ ^ 2 * coherentGammaHat t z) ξ,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    _ = 3 / (4 * t ^ 2 * ‖ξ‖ ^ 2) := by
        rw [integral_norm_sq_coherentGammaHat ht]; ring

lemma coherentMainSymbol_tail_le {t : ℝ} (ht : 0 < t) (j : Fin 3) {ξ : Vec3} (hξ : π < ‖ξ‖) :
    coherentMainSymbol t j ξ ≤ Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) := by
  have hint_g : IntegrableOn (fun k : Vec3 => coherentGammaHat t (k - ξ)) (Metric.ball 0 π) volume :=
    (((continuous_coherentGammaHat t).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (volume.restrict (Metric.ball 0 π)) := by
    have htr : Measurable (fun k : Vec3 => transverseProjC k (vecToComplex 3 (polFrame ξ j))) :=
      measurable_transverseProjC.comp (measurable_id.prodMk measurable_const)
    exact ((htr.norm.pow_const 2).mul ((continuous_coherentGammaHat t).measurable.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hint_lhs : IntegrableOn (fun k : Vec3 =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ))
      (Metric.ball 0 π) volume :=
    hint_g.mono' hmeas (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (coherentGammaHat_nonneg ht _))]
      have h1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ≤ 1 :=
        (norm_transverseProjC_le k _).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
      exact mul_le_of_le_one_left (coherentGammaHat_nonneg ht _) (by nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))]))
  calc coherentMainSymbol t j ξ
      ≤ ∫ k in Metric.ball (0 : Vec3) π, coherentGammaHat t (k - ξ) := by
        refine setIntegral_mono_on hint_lhs hint_g measurableSet_ball fun k _ => ?_
        have h1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ≤ 1 :=
          (norm_transverseProjC_le k _).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
        exact mul_le_of_le_one_left (coherentGammaHat_nonneg ht _) (by nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))])
    _ ≤ Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) := chernoff_coherentGammaHat_ball ht hξ

/-- Main-term integral bound (`sec4_upper`, line 128):
for `t ≥ 1`, `((2π)³)⁻¹ ∑ j, ∫ √(m_j(ξ)) dξ ≤ (π / 3) (1 + 3 / t)`. -/
theorem coherentMainSymbol_integral_bound {t : ℝ} (ht : 1 ≤ t) :
    ((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ)
      ≤ (π / 3) * (1 + 3 / t) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hvol_unit : (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
    rw [Measure.real, volume_ball_vec3 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  -- Tail radial integral: `∫_{‖ξ‖ ≥ π} exp(-t² (‖ξ‖ - π)²) dξ = 4π ∫_{τ > 0} (π + τ)² exp(-t² τ²) dτ`.
  let tailFn : ℝ → ℝ := fun r => if r ≤ π then 0 else Real.exp (-t ^ 2 * (r - π) ^ 2)
  have htail_rad : Integrable (fun ξ : Vec3 => tailFn ‖ξ‖) volume ∧
      ∫ ξ : Vec3, tailFn ‖ξ‖ = 4 * π * ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) := by
    have h1d_int : IntegrableOn (fun τ : ℝ => (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun τ : ℝ => (2 * π ^ 2 + 4 / t ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2))
          (Ioi 0) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 2 / 2)).const_mul _).integrableOn
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (π + τ) ^ 2 ≤ 2 * π ^ 2 + 2 * τ ^ 2 := by nlinarith [sq_nonneg (π - τ)]
      have hexp : (t ^ 2 / 2) * τ ^ 2 ≤ Real.exp ((t ^ 2 / 2) * τ ^ 2) := by
        linarith [Real.add_one_le_exp ((t ^ 2 / 2) * τ ^ 2)]
      have hsplit : Real.exp (-t ^ 2 * τ ^ 2) = Real.exp (-(t ^ 2 / 2) * τ ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have htau2 : 2 * τ ^ 2 * Real.exp (-(t ^ 2 / 2) * τ ^ 2) ≤ 4 / t ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 4 / t ^ 2 by positivity)
        have hEq : (4 / t ^ 2) * ((t ^ 2 / 2) * τ ^ 2) = 2 * τ ^ 2 := by field_simp [htpos.ne']; ring
        rw [hEq] at hmul
        have h2 := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg (-(t ^ 2 / 2) * τ ^ 2))
        rw [mul_assoc (4 / t ^ 2), ← Real.exp_add,
          show (t ^ 2 / 2) * τ ^ 2 + -(t ^ 2 / 2) * τ ^ 2 = 0 by ring,
          Real.exp_zero, mul_one] at h2
        exact h2
      have hconst : 2 * π ^ 2 * Real.exp (-(t ^ 2 / 2) * τ ^ 2) ≤ 2 * π ^ 2 :=
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg τ]))
      calc (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)
          ≤ (2 * π ^ 2 + 2 * τ ^ 2) * (Real.exp (-(t ^ 2 / 2) * τ ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2)) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (2 * π ^ 2 * Real.exp (-(t ^ 2 / 2) * τ ^ 2) + 2 * τ ^ 2 * Real.exp (-(t ^ 2 / 2) * τ ^ 2)) *
              Real.exp (-(t ^ 2 / 2) * τ ^ 2) := by ring
        _ ≤ (2 * π ^ 2 + 4 / t ^ 2) * Real.exp (-(t ^ 2 / 2) * τ ^ 2) :=
            mul_le_mul_of_nonneg_right (add_le_add hconst htau2) (Real.exp_nonneg _)
    -- Relate `Ioi 0` integral of `r² * tailFn r` to `Ioi 0` integral of `(π + τ)² exp(-t² τ²)`.
    have hshift_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 * tailFn r
        = ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (fun r => (Ioi (0 : ℝ)).indicator (fun s => s ^ 2 * tailFn s) r) π]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only [Set.indicator, Set.mem_Ioi, tailFn]
      by_cases hτ : 0 < τ
      · have h1 : 0 < π + τ := by linarith
        have h2 : ¬π + τ ≤ π := by linarith
        simp [hτ, h1, h2]
      · have h2 : π + τ ≤ π := by linarith
        by_cases h1 : 0 < π + τ <;> simp [hτ, h1, h2]
    have hint_r : IntegrableOn (fun r : ℝ => r ^ 2 * tailFn r) (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have h1 : Integrable (fun τ : ℝ => (Ioi (0 : ℝ)).indicator (fun s => (π + s) ^ 2 * Real.exp (-t ^ 2 * s ^ 2)) τ) volume :=
        (integrable_indicator_iff measurableSet_Ioi).2 h1d_int
      have h2 := h1.comp_sub_left π
      have h2' := (h1.comp_sub_right π)
      refine h2'.congr (Eventually.of_forall fun r => ?_)
      simp only [Set.indicator, Set.mem_Ioi, tailFn]
      by_cases hr : π < r
      · have h1 : 0 < r - π := by linarith
        have h2 : 0 < r := lt_trans hpi hr
        have h3 : ¬r ≤ π := by linarith
        simp only [h1, h2, h3, ↓reduceIte, add_sub_cancel]
      · have h1 : ¬0 < r - π := by linarith
        have h3 : r ≤ π := not_lt.1 hr
        by_cases h2 : 0 < r <;> simp [h1, h2, h3]
    have hint_vec : Integrable (fun ξ : Vec3 => tailFn ‖ξ‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      simpa [finrank_euclideanSpace_fin] using hint_r
    refine ⟨hint_vec, ?_⟩
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3)) tailFn,
      finrank_euclideanSpace_fin, hvol_unit]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    rw [hshift_eq]; ring
  -- Radial bound for `j = 0, 1`: `√(m_j(ξ)) ≤ 1_{closedBall 0 π}(ξ) + tailFn ‖ξ‖`.
  have hmeas_m : ∀ j : Fin 3, Measurable (coherentMainSymbol t j) := by
    intro j
    have hjoint : Measurable (fun p : Vec3 × Vec3 =>
        ‖transverseProjC p.2 (vecToComplex 3 (polFrame p.1 j))‖ ^ 2 * coherentGammaHat t (p.2 - p.1)) := by
      have htr := measurable_transverseProjC.comp
        (measurable_snd.prodMk ((vecToComplex 3).continuous.measurable.comp ((measurable_polFrame j).comp measurable_fst)))
      exact (htr.norm.pow_const 2).mul
        ((continuous_coherentGammaHat t).measurable.comp (measurable_snd.sub measurable_fst))
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hbound01 : ∀ j : Fin 3,
      Integrable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbol t j ξ)) volume ∧
      ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ) ≤
        4 * π / 3 * π ^ 3 + 4 * π * ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) := by
    intro j
    have hcb_int : Integrable (fun ξ : Vec3 => (Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hpt_cb : ∀ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ) ≤
        (Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ + tailFn ‖ξ‖ := by
      intro ξ
      by_cases hξ : ‖ξ‖ ≤ π
      · have hmem : ξ ∈ Metric.closedBall (0 : Vec3) π := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        rw [Set.indicator_of_mem hmem]
        have h1 : Real.sqrt (coherentMainSymbol t j ξ) ≤ 1 :=
          (Real.sqrt_le_sqrt (coherentMainSymbol_le_one htpos j ξ)).trans_eq Real.sqrt_one
        have ht0 : 0 ≤ tailFn ‖ξ‖ := by
          simp only [tailFn, hξ, ↓reduceIte]; exact le_rfl
        linarith
      · push Not at hξ
        have hnot : ξ ∉ Metric.closedBall (0 : Vec3) π := by simp [Metric.mem_closedBall, dist_zero_right]; linarith
        rw [Set.indicator_of_notMem hnot, zero_add]
        simp only [tailFn, not_le.2 hξ, ↓reduceIte]
        have htail := coherentMainSymbol_tail_le htpos j hξ
        have hsq : Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) = (Real.exp (-t ^ 2 * (‖ξ‖ - π) ^ 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hsq] at htail
        exact (Real.sqrt_le_sqrt htail).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
    have hint_j : Integrable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbol t j ξ)) volume :=
      (hcb_int.add htail_rad.1).mono' (Real.continuous_sqrt.measurable.comp (hmeas_m j)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt_cb ξ)
    refine ⟨hint_j, ?_⟩
    have hvol_cb : ∫ ξ : Vec3, (Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ
        = 4 * π / 3 * π ^ 3 := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_vec3 hpi.le,
        ENNReal.toReal_ofReal (by positivity)]
    calc ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ)
        ≤ ∫ ξ : Vec3, ((Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ + tailFn ‖ξ‖) :=
          integral_mono hint_j (hcb_int.add htail_rad.1) hpt_cb
      _ = (∫ ξ : Vec3, (Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ) +
          (∫ ξ : Vec3, tailFn ‖ξ‖) := integral_add hcb_int htail_rad.1
      _ = 4 * π / 3 * π ^ 3 + 4 * π * ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2) := by
          rw [hvol_cb, htail_rad.2]
  -- Stronger bound for longitudinal mode `j = 2` on `0 < ‖ξ‖ ≤ π`: `√(m_2(ξ)) ≤ √3 / (2 t ‖ξ‖)`.
  let longFn : ℝ → ℝ := fun r => if r ≤ π then √3 / (2 * t * r) else 0
  have hlong_rad : Integrable (fun ξ : Vec3 => longFn ‖ξ‖) volume ∧
      ∫ ξ : Vec3, longFn ‖ξ‖ = 4 * π * ∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2 := by
    have h1d_int : IntegrableOn (fun r : ℝ => r ^ 2 * longFn r) (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hcont : ContinuousOn (fun r : ℝ => √3 / (2 * t) * r) (Icc 0 π) :=
        (continuous_const.mul continuous_id).continuousOn
      have hio : IntegrableOn (fun r : ℝ => √3 / (2 * t) * r) (Ioc 0 π) volume :=
        (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [← integrable_indicator_iff measurableSet_Ioc] at hio
      refine hio.congr (Eventually.of_forall fun r => ?_)
      simp only [Set.indicator, Set.mem_Ioc, Set.mem_Ioi, longFn]
      by_cases h1 : 0 < r
      · by_cases h2 : r ≤ π
        · simp only [h1, h2, and_self, ↓reduceIte]; field_simp [htpos.ne', h1.ne']
        · simp [h1, h2]
      · simp [h1]
    have hint_vec : Integrable (fun ξ : Vec3 => longFn ‖ξ‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      simpa [finrank_euclideanSpace_fin] using h1d_int
    refine ⟨hint_vec, ?_⟩
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3)) longFn,
      finrank_euclideanSpace_fin, hvol_unit]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    have h1d_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 * longFn r = ∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2 := by
      rw [intervalIntegral.integral_of_le hpi.le, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, longFn]
      by_cases h1 : 0 < r
      · by_cases h2 : r ≤ π
        · simp [h1, h2, mul_comm]
        · simp [h1, h2]
      · simp [h1]
    rw [h1d_eq]; ring
  have hbound2 : ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 2 ξ) ≤
      (4 * π * ∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2) +
      (4 * π * ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) := by
    have hae : ∀ᵐ ξ : Vec3 ∂volume, Real.sqrt (coherentMainSymbol t 2 ξ) ≤ longFn ‖ξ‖ + tailFn ‖ξ‖ := by
      have hne0 : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ0
      by_cases hξ : ‖ξ‖ ≤ π
      · simp only [longFn, tailFn, hξ, ↓reduceIte, add_zero]
        have hle := coherentMainSymbol_two_le htpos hξ0
        have hsq : 3 / (4 * t ^ 2 * ‖ξ‖ ^ 2) = (√3 / (2 * t * ‖ξ‖)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [hsq] at hle
        exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by have := norm_pos_iff.2 hξ0; positivity))
      · push Not at hξ
        simp only [longFn, tailFn, not_le.2 hξ, ↓reduceIte, zero_add]
        have htail := coherentMainSymbol_tail_le htpos 2 hξ
        have hsq : Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) = (Real.exp (-t ^ 2 * (‖ξ‖ - π) ^ 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hsq] at htail
        exact (Real.sqrt_le_sqrt htail).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
    calc ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 2 ξ)
        ≤ ∫ ξ : Vec3, (longFn ‖ξ‖ + tailFn ‖ξ‖) :=
          integral_mono_ae (hbound01 2).1 (hlong_rad.1.add htail_rad.1) hae
      _ = (∫ ξ : Vec3, longFn ‖ξ‖) + (∫ ξ : Vec3, tailFn ‖ξ‖) :=
          integral_add hlong_rad.1 htail_rad.1
      _ = (4 * π * ∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2) +
          (4 * π * ∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) := by
          rw [hlong_rad.2, htail_rad.2]
  -- Sum over `j = 0, 1, 2` and apply `FrameJensen.coherent_main_integral_bound ht`!
  rw [Fin.sum_univ_three]
  have hsum : (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 0 ξ)) +
      (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 1 ξ)) +
      (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 2 ξ))
      ≤ 2 * (4 * π / 3 * π ^ 3) +
        4 * π * (∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2) +
        12 * π * (∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2)) := by
    have h0 := (hbound01 0).2
    have h1 := (hbound01 1).2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((2 * π) ^ 3)⁻¹)
  have hmain_pi3 : ((2 * π) ^ 3)⁻¹ * (2 * (4 * π / 3 * π ^ 3)) = π / 3 := by
    field_simp [hpi.ne']; ring
  have hcore := coherent_main_integral_bound ht
  calc ((2 * π) ^ 3)⁻¹ * ((∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 0 ξ)) +
          (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 1 ξ)) +
          (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t 2 ξ)))
      ≤ ((2 * π) ^ 3)⁻¹ * (2 * (4 * π / 3 * π ^ 3) +
          4 * π * (∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2) +
          12 * π * (∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2))) := hmul
    _ = π / 3 + ((4 * π / (2 * π) ^ 3) * (∫ r in (0 : ℝ)..π, √3 / (2 * t * r) * r ^ 2) +
          (12 * π / (2 * π) ^ 3) * (∫ τ in Ioi (0 : ℝ), (π + τ) ^ 2 * Real.exp (-t ^ 2 * τ ^ 2))) := by
        rw [mul_add, mul_add, hmain_pi3]; ring
    _ ≤ π / 3 + (π / 3) * (3 / t) := by linarith
    _ = (π / 3) * (1 + 3 / t) := by ring

/-- Weighted Cauchy–Schwarz bound for the error symbol `n_x(ξ)` on `ℝ³` (`sec4_upper`, line 141):
`((2π)³)⁻¹ ∫ √(n_x(ξ)) dξ ≤ ((1 + 2π²) / √48) * ‖(1 - Δ) h_x‖₂`. -/
theorem coherentErrorSymbol_integral_bound {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ}
    (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t) (x : Vec3) :
    ∫⁻ ξ : Vec3, ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbol φ t x ξ))
      ≤ ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  obtain ⟨hg1, hg2, _⟩ := coherentErrorFn_L2_bound P ht x
  have hplanch := plancherel_physFourierInt hg1 hg2
  -- Key identity: `‖ĥ_x(η)‖² = (1 + ‖η‖²)⁻² * ‖ĝ_x(η)‖²` from `P.fourier_lap`!
  have hfourier_sq : ∀ η : Vec3,
      ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2
        = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ * ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2 := by
    intro η
    have hfl := P.fourier_lap htpos x η
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hfl
    dsimp only at hnorm
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    have hpos : (1 + ‖η‖ ^ 2) ^ 2 ≠ 0 := by positivity
    calc ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2
        = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ *
            ((1 + ‖η‖ ^ 2) ^ 2 * ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2) := by
          field_simp [hpos]
      _ = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ * ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2 := by
          rw [hnorm]; rfl
  -- Pointwise bound on `w(ξ) * n_x(ξ)` where `w(ξ) = (1 + ‖ξ‖²)²`:
  let w : Vec3 → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ 2
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ => by simp only [w]; positivity
  -- Compute `∫⁻ ξ, ENNReal.ofReal (w(ξ) * n_x(ξ))` via Tonelli + `coherent_weight_shift` + Plancherel!
  have hgnorm_int : Integrable (fun η : Vec3 => ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) volume :=
    hplanch.1.norm.integrable_sq
  have hg_cont : Continuous (fun η : Vec3 => ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) :=
    ((continuous_physFourierInt hg1).norm).pow 2
  have hwn_le : ∫⁻ ξ : Vec3, ENNReal.ofReal (w ξ * coherentErrorSymbol φ t x ξ)
      ≤ ENNReal.ofReal ((π / 6) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
    -- Pointwise `w(ξ) * n_x(ξ) ≤ ((2π)³)⁻¹ * (1 + 2π²)² * ∫_{k ∈ B_π} ‖ĝ_x(k - ξ)‖² dk`.
    have hpt_w : ∀ ξ : Vec3, w ξ * coherentErrorSymbol φ t x ξ
        ≤ ((2 * π) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2 *
          ∫ k in Metric.ball (0 : Vec3) π,
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2 := by
      intro ξ
      unfold coherentErrorSymbol
      rw [← mul_assoc, mul_comm (w ξ), mul_assoc, mul_assoc (((2 * π) ^ 3)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← integral_const_mul, ← integral_const_mul]
      have hintL : IntegrableOn (fun k : Vec3 => w ξ *
            ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2)
            (Metric.ball 0 π) volume := by
        have hcont : Continuous (fun k : Vec3 => w ξ *
              ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2) := by
          have : (fun k : Vec3 => w ξ *
                ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2)
              = fun k => w ξ * (((1 + ‖k - ξ‖ ^ 2) ^ 2)⁻¹ *
                ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2) := by
            funext k; rw [hfourier_sq]
          rw [this]
          exact continuous_const.mul ((Continuous.inv₀ ((continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)).pow 2)
            fun k => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖k - ξ‖ ^ 2) 2).ne').mul
              (hg_cont.comp (continuous_id.sub continuous_const)))
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
      have hintR : IntegrableOn (fun k : Vec3 => (1 + 2 * π ^ 2) ^ 2 *
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2)
            (Metric.ball 0 π) volume :=
        (((continuous_const.mul (hg_cont.comp (continuous_id.sub continuous_const))).continuousOn).integrableOn_compact
          (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
      refine setIntegral_mono_on hintL hintR measurableSet_ball fun k hk => ?_
      have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      rw [hfourier_sq (k - ξ), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsh := coherent_weight_shift (k := k) (η := k - ξ) hk_lt
      have hsub : k - (k - ξ) = ξ := sub_sub_cancel k ξ
      rw [hsub] at hsh
      change w ξ * ((1 + ‖k - ξ‖ ^ 2) ^ 2)⁻¹ ≤ (1 + 2 * π ^ 2) ^ 2
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hsh
    -- Integrate the upper bound over `ξ` using Tonelli!
    have htonelli : ∫⁻ ξ : Vec3, ENNReal.ofReal
          (((2 * π) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2 *
            ∫ k in Metric.ball (0 : Vec3) π,
              ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2)
        = ENNReal.ofReal ((π / 6) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
      have hinner_eq : ∀ ξ : Vec3,
          ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2 *
            ∫ k in Metric.ball (0 : Vec3) π,
              ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2)
          = ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2) *
            ∫⁻ k in Metric.ball (0 : Vec3) π,
              ENNReal.ofReal (‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2) := by
        intro ξ
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hint : IntegrableOn (fun k : Vec3 =>
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2)
            (Metric.ball 0 π) volume :=
          ((hg_cont.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
        exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)
      simp_rw [hinner_eq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm : AEMeasurable (fun p : Vec3 × Vec3 =>
          ENNReal.ofReal (‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (p.2 - p.1)‖ ^ 2))
          (volume.prod (volume.restrict (Metric.ball 0 π))) :=
        ((hg_cont.comp (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal).aemeasurable
      rw [lintegral_lintegral_swap hm]
      have hslice_k : ∀ k : Vec3,
          ∫⁻ ξ : Vec3, ENNReal.ofReal (‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2)
          = ENNReal.ofReal ((2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hgnorm_int.comp_sub_left k)
          (Eventually.of_forall fun _ => sq_nonneg _),
          integral_sub_left_eq_self (fun η => ‖physFourierInt (fun y => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) volume k,
          hplanch.2]
        congr 2
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hslice_k]
      rw [setLIntegral_const, volume_ball_vec3 hpi.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hpi.ne']; ring
    exact (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hpt_w ξ)).trans_eq htonelli
  -- Now apply `ENNReal` Cauchy–Schwarz (`lintegral_mul_le_Lp_mul_Lq`) with `w^{-1/2}` and `w^{1/2} n_x^{1/2}`!
  have ha_meas : AEMeasurable (fun ξ : Vec3 => ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) volume :=
    (Real.continuous_sqrt.comp (Continuous.inv₀
      ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      fun ξ => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) 2).ne')).measurable.ennreal_ofReal.aemeasurable
  have hn_meas : Measurable (coherentErrorSymbol φ t x) := by
    have hjoint : Continuous (fun p : Vec3 × Vec3 =>
        ((1 + ‖p.2 - p.1‖ ^ 2) ^ 2)⁻¹ *
          ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (p.2 - p.1)‖ ^ 2) :=
      (Continuous.inv₀ ((continuous_const.add ((continuous_snd.sub continuous_fst).norm.pow 2)).pow 2)
        fun p => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖p.2 - p.1‖ ^ 2) 2).ne').mul
          (hg_cont.comp (continuous_snd.sub continuous_fst))
    have hrew : coherentErrorSymbol φ t x = fun ξ => ((2 * π) ^ 3)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) π,
          ((1 + ‖k - ξ‖ ^ 2) ^ 2)⁻¹ *
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) (k - ξ)‖ ^ 2 := by
      funext ξ; unfold coherentErrorSymbol; simp_rw [hfourier_sq]
    rw [hrew]
    exact measurable_const.mul hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hb_meas : AEMeasurable (fun ξ : Vec3 => ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))) volume := by
    have hw_meas : Measurable w := ((continuous_const.add (continuous_norm.pow 2)).pow 2).measurable
    exact (Real.continuous_sqrt.measurable.comp (hw_meas.mul hn_meas)).ennreal_ofReal.aemeasurable
  have hn_nn : ∀ ξ : Vec3, 0 ≤ coherentErrorSymbol φ t x ξ := fun ξ =>
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have hfactor : (fun ξ : Vec3 => ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbol φ t x ξ)))
      = fun ξ => ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
          (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹)) * ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))) := by
    funext ξ
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (hw_pos ξ).ne', one_mul]
  rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two ha_meas hb_meas
  have hA_sq : ∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ)
      = ENNReal.ofReal (π ^ 2) := by
    have hpt : (fun ξ : Vec3 => (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ))
        = fun ξ => ENNReal.ofReal ((w ξ)⁻¹) := by
      funext ξ
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.2 (hw_pos ξ).le)]
    rw [hpt]
    have hint_w : Integrable (fun ξ : Vec3 => (w ξ)⁻¹) volume := by
      -- `∫ (1 + ‖ξ‖²)⁻² = π²` (`coherent_weight_integral`), integrable since radial `r² / (1 + r²)²` is integrable!
      have hrad : IntegrableOn (fun r : ℝ => r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) (Ioi 0) volume := by
        have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun s => (Real.arctan s - s / (1 + s ^ 2)) / 2)
            (r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) r := by
          intro r _
          have hden : 1 + r ^ 2 ≠ 0 := by positivity
          have h1 := Real.hasDerivAt_arctan r
          have h2 := (hasDerivAt_id' r).div ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_pow 2 r)) hden
          convert (h1.fun_sub h2).div_const 2 using 1
          simp only [zero_add]; field_simp [hden]; ring
        have hlim : Tendsto (fun s : ℝ => (Real.arctan s - s / (1 + s ^ 2)) / 2) atTop (nhds (π / 4)) := by
          have hrat : Tendsto (fun r : ℝ => r / (1 + r ^ 2)) atTop (nhds 0) := by
            refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; positivity
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
              rw [div_le_iff₀ (by positivity)]
              have : r⁻¹ * (1 + r ^ 2) = r⁻¹ + r := by field_simp [hr.ne']
              nlinarith [inv_pos.2 hr]
          simpa [sub_zero, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using
            ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub hrat).div_const 2
        exact integrableOn_Ioi_deriv_of_nonneg' hF (fun r _ => by positivity) hlim
      let g : ℝ → ℝ := fun r => ((1 + r ^ 2) ^ 2)⁻¹
      change Integrable (fun ξ : Vec3 => g ‖ξ‖) volume
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      simpa [g, finrank_euclideanSpace_fin] using hrad
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun _ => by positivity),
      coherent_weight_integral]
  have hB_sq : ∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))) ^ (2 : ℝ)
      ≤ ENNReal.ofReal ((π / 6) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
    have hpt : (fun ξ : Vec3 => (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))) ^ (2 : ℝ))
        = fun ξ => ENNReal.ofReal (w ξ * coherentErrorSymbol φ t x ξ) := by
      funext ξ
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (hw_pos ξ).le (hn_nn ξ))]
    rw [hpt]; exact hwn_le
  have hE_nn : 0 ≤ ∫ y : Vec3, coherentErrorFn P t x y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcomb : ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((ENNReal.ofReal (π ^ 2)) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal ((π / 6) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)) ^ (1 / (2 : ℝ)))
      = ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have hrad : π ^ 2 * (π / 6 * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)
        = (((2 * π) ^ 3 * (1 + 2 * π ^ 2)) ^ 2 / 48) * ∫ y : Vec3, coherentErrorFn P t x y ^ 2 := by
      ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)]
    field_simp [hpi.ne']
  calc ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹)) * ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))
      ≤ ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbol φ t x ξ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hholder zero_le
    _ ≤ ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((ENNReal.ofReal (π ^ 2)) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal ((π / 6) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)) ^ (1 / (2 : ℝ))) := by
        rw [hA_sq]; gcongr
    _ = ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := hcomb

/-- Explicit absolute constant `C_coh` for Proposition 4.3 (`prop:coherent`). -/
def coherentConst : ℝ := 8000000

lemma coherentConst_pos : 0 < coherentConst := by unfold coherentConst; norm_num

/-- Far-field plus core spatial integral of the Gaussian tail factor (`sec4_upper`, line 151):
for `R ≥ 0` and `t ≥ 1`,
`∫_{ℝ³} (if R + t ≤ ‖x‖ then exp(-(‖x‖ - R)² / (8 t²)) else 1) dx ≤ (4π / 3 + 4π * 1160) (R + t)³`. -/
lemma coherent_spatial_tail_integral {R t : ℝ} (hR : 0 ≤ R) (ht : 1 ≤ t) :
    ∫⁻ x : Vec3, ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)
      ≤ ENNReal.ofReal ((4 * π / 3 + 4 * π * 1160) * (R + t) ^ 3) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hvol_unit : (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
    rw [Measure.real, volume_ball_vec3 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  let f : ℝ → ℝ := fun r => if R + t ≤ r then Real.exp (-(r - R) ^ 2 / (8 * t ^ 2)) else 0
  have hf_int : Integrable (fun x : Vec3 => f ‖x‖) volume ∧
      ∫ x : Vec3, f ‖x‖ = 4 * π * ∫ τ in Ioi t, (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2)) := by
    have h1d_tail : IntegrableOn (fun τ : ℝ => (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2))) (Ioi t) volume := by
      set a : ℝ := 1 / (8 * t ^ 2)
      have ha : 0 < a := by positivity
      have h0 := integrable_exp_neg_mul_sq ha
      have h2 := (integral_even_pow_mul_exp_neg_sq ha 1).1
      have hdom : IntegrableOn (fun τ : ℝ => 2 * R ^ 2 * Real.exp (-a * τ ^ 2) + 2 * (τ ^ 2 * Real.exp (-a * τ ^ 2)))
          (Ioi t) volume := ((h0.const_mul (2 * R ^ 2)).add (h2.const_mul 2)).integrableOn
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun τ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (R + τ) ^ 2 ≤ 2 * R ^ 2 + 2 * τ ^ 2 := by nlinarith [sq_nonneg (R - τ)]
      have heq : -τ ^ 2 / (8 * t ^ 2) = -a * τ ^ 2 := by simp only [a]; ring
      rw [heq]
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-a * τ ^ 2))]
    have hshift_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r
        = ∫ τ in Ioi t, (R + τ) ^ 2 * Real.exp (-τ ^ 2 / (8 * t ^ 2)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (fun r => (Ioi (0 : ℝ)).indicator (fun s => s ^ 2 * f s) r) R]
      have hne_pt : (fun τ : ℝ => (Ioi (0 : ℝ)).indicator (fun s => s ^ 2 * f s) (R + τ))
          =ᵐ[volume] fun τ => (Ioi t).indicator (fun s => (R + s) ^ 2 * Real.exp (-s ^ 2 / (8 * t ^ 2))) τ := by
        have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t := by rw [ae_iff]; simp
        filter_upwards [hne] with τ hτ
        simp only [Set.indicator, Set.mem_Ioi, f]
        by_cases hgt : t < τ
        · have h1 : 0 < R + τ := by linarith
          have h2 : R + t ≤ R + τ := by linarith
          simp only [hgt, h1, h2, ↓reduceIte, add_sub_cancel_left]
        · have hlt : τ < t := lt_of_le_of_ne (not_lt.1 hgt) hτ
          have h2 : ¬R + t ≤ R + τ := by linarith
          by_cases h1 : 0 < R + τ <;> simp [hgt, h1, h2]
      exact integral_congr_ae hne_pt
    have hint_r : IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).2 h1d_tail).comp_sub_right R
      refine h1.congr ?_
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ R + t := by rw [ae_iff]; simp
      filter_upwards [hne] with r hr
      simp only [Set.indicator, Set.mem_Ioi, f]
      by_cases hgt : R + t < r
      · have h1' : t < r - R := by linarith
        have h2' : 0 < r := by linarith
        have h3' : R + t ≤ r := hgt.le
        simp only [h1', h2', h3', ↓reduceIte, add_sub_cancel]
      · have hlt : r < R + t := lt_of_le_of_ne (not_lt.1 hgt) hr
        have h1' : ¬t < r - R := by linarith
        have h3' : ¬R + t ≤ r := by linarith
        by_cases h2' : 0 < r <;> simp [h1', h2', h3']
    have hint_vec : Integrable (fun x : Vec3 => f ‖x‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      simpa [finrank_euclideanSpace_fin] using hint_r
    refine ⟨hint_vec, ?_⟩
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3)) f,
      finrank_euclideanSpace_fin, hvol_unit]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    rw [hshift_eq]; ring
  have hpt : ∀ x : Vec3,
      ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)
        = (Metric.ball (0 : Vec3) (R + t)).indicator (fun _ => (1 : ℝ≥0∞)) x +
          ENNReal.ofReal (f ‖x‖) := by
    intro x
    by_cases hx : R + t ≤ ‖x‖
    · have hnot : x ∉ Metric.ball (0 : Vec3) (R + t) := by
        simp [Metric.mem_ball, dist_zero_right]; linarith
      simp [hx, hnot, f]
    · have hmem : x ∈ Metric.ball (0 : Vec3) (R + t) := by
        simp [Metric.mem_ball, dist_zero_right]; linarith
      simp [hx, hmem, f]
  simp_rw [hpt]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul,
    volume_ball_vec3 (by linarith),
    ← ofReal_integral_eq_lintegral_ofReal hf_int.1 (Eventually.of_forall fun x => by
      simp only [f]; split_ifs <;> positivity),
    ← ENNReal.ofReal_add (by positivity) (integral_nonneg fun x => by simp only [f]; split_ifs <;> positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hf_int.2]
  have htail := coherent_tail_integral_bound hR ht
  have ht_le : t * (R + t) ^ 2 ≤ (R + t) ^ 3 := by nlinarith [sq_nonneg (R + t)]
  nlinarith

/-- Bounded self-adjoint multiplication operator `M_φ` on `L²(ℝ³; ℂ³)` for a `CoherentProfile`. -/
def coherentMulOp {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  mulRealOpVec3 P.continuous.aestronglyMeasurable
    (mul_nonneg P.L₁_nonneg (by linarith [P.R_nonneg])) (coherentProfile_sup_bound P)

lemma coherentMulOp_adjoint {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) :
    (coherentMulOp P).adjoint = coherentMulOp P :=
  mulRealOpVec3_adjoint _ _ _

/-- Pointwise coherent-state lower-symbol triangle bound on `ℝ³` (Proposition 4.3(a) Step 3). -/
private lemma coherent_sym_bound_R3 {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (htpos : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    ‖bandProjR3 (coherentMulOp P (coherentState htpos x ξ j))‖
      ≤ φ x * Real.sqrt (coherentMainSymbol t j ξ) + Real.sqrt (coherentErrorSymbol φ t x ξ) := by
  have hpi := pi_pos
  let chiFn : Vec3 → Vec3C := fun y =>
    (((φ y - φ x : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ))) •
      vecToComplex 3 (polFrame ξ j)
  have hchi_cont : Continuous chiFn := by
    unfold chiFn
    exact (((Complex.continuous_ofReal.comp (P.continuous.sub continuous_const)).mul
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_ofReal.comp ((continuous_coherentPhi0 t).comp
          (continuous_id.sub continuous_const))))).smul continuous_const)
  have hchi_int : Integrable chiFn volume := by
    refine ((integrable_coherentStateFn htpos x ξ j).norm.const_mul (2 * (L₁ * (R + 1)))).mono'
      hchi_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [chiFn, coherentStateFn, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd : |φ y - φ x| ≤ 2 * (L₁ * (R + 1)) := by
      linarith [abs_sub (φ y) (φ x), coherentProfile_sup_bound P y, coherentProfile_sup_bound P x]
    calc |φ y - φ x| * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)|) *
            ‖vecToComplex 3 (polFrame ξ j)‖
        ≤ (2 * (L₁ * (R + 1))) * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)|) *
            ‖vecToComplex 3 (polFrame ξ j)‖ := by gcongr
      _ = 2 * (L₁ * (R + 1)) * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)| *
            ‖vecToComplex 3 (polFrame ξ j)‖) := by ring
  have hchi_mem : MemLp chiFn 2 volume := by
    refine ((memLp_coherentStateFn htpos x ξ j).norm.const_mul (2 * (L₁ * (R + 1)))).mono'
      hchi_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [chiFn, coherentStateFn, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd : |φ y - φ x| ≤ 2 * (L₁ * (R + 1)) := by
      linarith [abs_sub (φ y) (φ x), coherentProfile_sup_bound P y, coherentProfile_sup_bound P x]
    calc |φ y - φ x| * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)|) *
            ‖vecToComplex 3 (polFrame ξ j)‖
        ≤ (2 * (L₁ * (R + 1))) * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)|) *
            ‖vecToComplex 3 (polFrame ξ j)‖ := by gcongr
      _ = 2 * (L₁ * (R + 1)) * (‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))‖ * |coherentPhi0 t (y - x)| *
            ‖vecToComplex 3 (polFrame ξ j)‖) := by ring
  have hsplit : coherentMulOp P (coherentState htpos x ξ j) =
      (φ x : ℂ) • coherentState htpos x ξ j + hchi_mem.toLp chiFn := by
    apply Lp.ext
    filter_upwards [mulRealOpVec3_coeFn_ae _ _ _ (coherentState htpos x ξ j),
      Lp.coeFn_add ((φ x : ℂ) • coherentState htpos x ξ j) (hchi_mem.toLp chiFn),
      Lp.coeFn_smul (φ x : ℂ) (coherentState htpos x ξ j),
      (memLp_coherentStateFn htpos x ξ j).coeFn_toLp, hchi_mem.coeFn_toLp] with y h1 h2 h3 h4 h5
    dsimp only [coherentMulOp]
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h5]
    dsimp only [coherentState]
    rw [h4]
    simp only [coherentStateFn, chiFn, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  have htri : ‖bandProjR3 (coherentMulOp P (coherentState htpos x ξ j))‖ ≤
      φ x * ‖bandProjR3 (coherentState htpos x ξ j)‖ + ‖bandProjR3 (hchi_mem.toLp chiFn)‖ := by
    rw [hsplit, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (P.nonneg x)]
  have hmain_eq : ‖bandProjR3 (coherentState htpos x ξ j)‖ = Real.sqrt (coherentMainSymbol t j ξ) := by
    suffices hsq : ‖bandProjR3 (coherentState htpos x ξ j)‖ ^ 2 = coherentMainSymbol t j ξ by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_bandProjR3_sq]
    unfold coherentMainSymbol
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [vec3PhysFourierₗᵢ_eq_int_ae (integrable_coherentStateFn htpos x ξ j)
      (memLp_coherentStateFn htpos x ξ j)] with k hk _
    dsimp only [coherentState]
    rw [hk, vec3PhysFourierInt_coherentStateFn htpos x ξ j k, smul_smul,
      transverseProjC_smul, norm_smul, mul_pow, norm_mul, norm_mul,
      norm_cexp_neg_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    norm_cast
    rw [norm_sq_physFourierInt_coherentPhi0 htpos (k - ξ), mul_comm]
  have herr_le : ‖bandProjR3 (hchi_mem.toLp chiFn)‖ ≤ Real.sqrt (coherentErrorSymbol φ t x ξ) := by
    suffices hsq : ‖bandProjR3 (hchi_mem.toLp chiFn)‖ ^ 2 ≤ coherentErrorSymbol φ t x ξ by
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [norm_bandProjR3_sq]
    unfold coherentErrorSymbol
    rw [← integral_const_mul]
    have hchi_fourier : ∀ k : Vec3,
        vec3PhysFourierInt chiFn k =
          physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ) •
            vecToComplex 3 (polFrame ξ j) := by
      intro k
      ext i
      rw [vec3PhysFourierInt_apply, PiLp.smul_apply, smul_eq_mul]
      unfold physFourierInt chiFn
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hexp : Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))
          = Complex.exp (-Complex.I * (⟪k - ξ, y⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp only [inner_sub_left, Complex.ofReal_sub]; ring
      change Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
          ((((φ y - φ x : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ))) *
            vecToComplex 3 (polFrame ξ j) i) = _
      push_cast
      calc Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
            (((φ y : ℂ) - (φ x : ℂ)) * (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ)) *
              vecToComplex 3 (polFrame ξ j) i)
          = (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ))) *
            (((φ y : ℂ) - (φ x : ℂ)) * (coherentPhi0 t (y - x) : ℂ)) *
            vecToComplex 3 (polFrame ξ j) i := by ring
        _ = Complex.exp (-Complex.I * (⟪k - ξ, y⟫_ℝ : ℂ)) *
            (((φ y : ℂ) - (φ x : ℂ)) * (coherentPhi0 t (y - x) : ℂ)) *
            vecToComplex 3 (polFrame ξ j) i := by rw [hexp]
    set Fchi : Lp Vec3C 2 volume := vec3PhysFourierₗᵢ (hchi_mem.toLp chiFn)
    have hintL : IntegrableOn (fun k : Vec3 =>
        ‖transverseProjC k ((Fchi : Vec3 → Vec3C) k)‖ ^ 2)
        (Metric.ball 0 π) volume := by
      refine (Lp.memLp Fchi).norm.integrable_sq.integrableOn.mono' ?_
        (Eventually.of_forall fun k => ?_)
      · exact ((measurable_transverseProjC.comp_aemeasurable
          (aemeasurable_id.prodMk (Lp.aestronglyMeasurable Fchi).aemeasurable)).norm.pow_const 2).aestronglyMeasurable.restrict
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
    have hintR : IntegrableOn (fun k : Vec3 => ((2 * π) ^ 3)⁻¹ *
        ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2)
        (Metric.ball 0 π) volume := by
      have hcont : Continuous (fun k : Vec3 => ((2 * π) ^ 3)⁻¹ *
          ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2) := by
        have hh1 : Integrable (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) volume := by
          refine ((integrable_coherentPhi0_complex htpos).comp_sub_right x).norm.const_mul (2 * (L₁ * (R + 1)))
            |>.mono' (Continuous.aestronglyMeasurable (by
              exact Complex.continuous_ofReal.comp ((P.continuous.sub continuous_const).mul
                ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)))))
            (Eventually.of_forall fun y => ?_)
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          have hbd : |φ y - φ x| ≤ 2 * (L₁ * (R + 1)) := by
            linarith [abs_sub (φ y) (φ x), coherentProfile_sup_bound P y, coherentProfile_sup_bound P x]
          exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
        exact continuous_const.mul (((continuous_physFourierInt hh1).comp (continuous_id.sub continuous_const)).norm.pow 2)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 π)).mono_set Metric.ball_subset_closedBall
    refine setIntegral_mono_ae_restrict hintL hintR ?_
    filter_upwards [ae_restrict_of_ae (vec3PhysFourierₗᵢ_eq_int_ae hchi_int hchi_mem)] with k hk
    rw [hk, hchi_fourier k, smul_smul, transverseProjC_smul, norm_smul, mul_pow]
    have hP1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
      have h1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ≤ 1 :=
        (norm_transverseProjC_le k _).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
      nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))]
    have hpre : ‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ))‖ ^ 2
        = ((2 * π) ^ 3)⁻¹ * ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (k - ξ)‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      norm_cast
    rw [hpre]
    exact mul_le_of_le_one_right (by positivity) hP1
  rw [hmain_eq] at htri
  linarith [htri, herr_le]

private lemma coherent_main_lintegral_R3 {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (ht : 1 ≤ t) :
    AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2))) coherentFrameMeasure ∧
    ∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2)) ∂coherentFrameMeasure
      ≤ ENNReal.ofReal ((π / 3) * (1 + 3 / t) * (∫ x : Vec3, φ x)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hmeas_j : ∀ j : Fin 3, Measurable (coherentMainSymbol t j) := fun j => by
    have hjoint : Measurable (fun p : Vec3 × Vec3 =>
        ‖transverseProjC p.2 (vecToComplex 3 (polFrame p.1 j))‖ ^ 2 * coherentGammaHat t (p.2 - p.1)) := by
      have htr := measurable_transverseProjC.comp
        (measurable_snd.prodMk ((vecToComplex 3).continuous.measurable.comp ((measurable_polFrame j).comp measurable_fst)))
      exact (htr.norm.pow_const 2).mul
        ((continuous_coherentGammaHat t).measurable.comp (measurable_snd.sub measurable_fst))
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hmeas_main : AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2))) coherentFrameMeasure := by
    have hm1 : Measurable (fun a : (Vec3 × Vec3) × Fin 3 => φ a.1.1) :=
      P.continuous.measurable.comp (measurable_fst.comp measurable_fst)
    have hmj : ∀ j : Fin 3, Measurable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbol t j ξ)) := fun j =>
      Real.continuous_sqrt.measurable.comp (hmeas_j j)
    have hm2 : Measurable (fun p : Vec3 × Fin 3 => Real.sqrt (coherentMainSymbol t p.2 p.1)) := by
      have hrew : (fun p : Vec3 × Fin 3 => Real.sqrt (coherentMainSymbol t p.2 p.1)) =
          fun p => if p.2 = 0 then Real.sqrt (coherentMainSymbol t 0 p.1)
            else if p.2 = 1 then Real.sqrt (coherentMainSymbol t 1 p.1)
            else Real.sqrt (coherentMainSymbol t 2 p.1) := by
        funext ⟨ξ, j⟩; fin_cases j <;> rfl
      rw [hrew]
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ((hmj 0).comp measurable_fst)
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ((hmj 1).comp measurable_fst)
          ((hmj 2).comp measurable_fst))
    exact (hm1.mul (hm2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal.aemeasurable
  refine ⟨hmeas_main, ?_⟩
  rw [lintegral_coherentFrameMeasure _ hmeas_main]
  have hm_int : ∀ j : Fin 3, Integrable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbol t j ξ)) volume := by
    intro j
    have hcb : Integrable (fun ξ : Vec3 => (Metric.closedBall (0 : Vec3) π).indicator (fun _ => (1 : ℝ)) ξ) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have htail : Integrable (fun ξ : Vec3 => if ‖ξ‖ ≤ π then (0 : ℝ) else Real.exp (-t ^ 2 * (‖ξ‖ - π) ^ 2)) volume := by
      have h0 : Integrable (fun ξ : Vec3 => Real.exp (-(t ^ 2 / 2) * ‖ξ‖ ^ 2) * Real.exp (t ^ 2 * π ^ 2)) volume :=
        (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < t ^ 2 / 2)).mul_const _
      refine h0.mono' (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_const (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((continuous_norm.measurable.sub measurable_const).pow_const 2)))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      split_ifs with hξ
      · simp; positivity
      · rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        apply Real.exp_le_exp.2; nlinarith [sq_nonneg (‖ξ‖ - 2 * π)]
    refine (hcb.add htail).mono' (Real.continuous_sqrt.measurable.comp (hmeas_j j)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hξ : ‖ξ‖ ≤ π
    · have hmem : ξ ∈ Metric.closedBall (0 : Vec3) π := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      simp only [Pi.add_apply, Set.indicator_of_mem hmem, hξ, ↓reduceIte, add_zero]
      exact (Real.sqrt_le_sqrt (coherentMainSymbol_le_one htpos j ξ)).trans_eq Real.sqrt_one
    · push Not at hξ
      have hnot : ξ ∉ Metric.closedBall (0 : Vec3) π := by simp [Metric.mem_closedBall, dist_zero_right]; linarith
      simp only [Pi.add_apply, Set.indicator_of_notMem hnot, not_le.2 hξ, ↓reduceIte, zero_add]
      have hsq : Real.exp (-2 * t ^ 2 * (‖ξ‖ - π) ^ 2) = (Real.exp (-t ^ 2 * (‖ξ‖ - π) ^ 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact (Real.sqrt_le_sqrt ((coherentMainSymbol_tail_le htpos j hξ).trans_eq hsq)).trans_eq
        (Real.sqrt_sq (Real.exp_nonneg _))
  have hsep : ∀ j : Fin 3,
      ∫⁻ x : Vec3, ∫⁻ ξ : Vec3, ENNReal.ofReal (φ x * Real.sqrt (coherentMainSymbol t j ξ))
        = ENNReal.ofReal (∫ x : Vec3, φ x) * ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentMainSymbol t j ξ)) := by
    intro j
    have hpt : ∀ x ξ : Vec3, ENNReal.ofReal (φ x * Real.sqrt (coherentMainSymbol t j ξ))
        = ENNReal.ofReal (φ x) * ENNReal.ofReal (Real.sqrt (coherentMainSymbol t j ξ)) := fun x ξ =>
      ENNReal.ofReal_mul (P.nonneg x)
    have hfin_j : ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentMainSymbol t j ξ)) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hm_int j) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_ne_top
    simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ hfin_j]
    rw [ofReal_integral_eq_lintegral_ofReal (coherentProfile_integrable P) (Eventually.of_forall P.nonneg)]
  simp_rw [hsep, ← Finset.mul_sum]
  have hsum_eq : ∑ j : Fin 3, ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentMainSymbol t j ξ))
      = ENNReal.ofReal (∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun _ => Real.sqrt_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hm_int j) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)).symm
  rw [hsum_eq, ← mul_assoc, mul_comm (ENNReal.ofReal (((2 * π) ^ 3)⁻¹)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (integral_nonneg P.nonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (∫ x : Vec3, φ x)]
  exact mul_le_mul_of_nonneg_right (coherentMainSymbol_integral_bound ht) (integral_nonneg P.nonneg)

private lemma coherent_err_lintegral_R3 {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ a, ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2)) ∂coherentFrameMeasure
      ≤ ENNReal.ofReal (coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hmeas_err : AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2))) coherentFrameMeasure := by
    have hm_fourier : Measurable (fun q : (Vec3 × Vec3) × Vec3 =>
        physFourierInt (fun y : Vec3 => (((φ y - φ q.1.1) * coherentPhi0 t (y - q.1.1) : ℝ) : ℂ)) (q.2 - q.1.2)) := by
      have hcont_full : Continuous (fun p : ((Vec3 × Vec3) × Vec3) × Vec3 =>
          Complex.exp (-Complex.I * (⟪p.1.2 - p.1.1.2, p.2⟫_ℝ : ℂ)) *
            (((φ p.2 - φ p.1.1.1) * coherentPhi0 t (p.2 - p.1.1.1) : ℝ) : ℂ)) := by
        have h1 : Continuous (fun p : ((Vec3 × Vec3) × Vec3) × Vec3 =>
            Complex.exp (-Complex.I * (⟪p.1.2 - p.1.1.2, p.2⟫_ℝ : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_inner (𝕜 := ℝ)).comp
              (((continuous_snd.comp continuous_fst).sub
                (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd))))
        have h2 : Continuous (fun p : ((Vec3 × Vec3) × Vec3) × Vec3 =>
            (((φ p.2 - φ p.1.1.1) * coherentPhi0 t (p.2 - p.1.1.1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((P.continuous.comp continuous_snd).sub
              (P.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))).mul
              ((continuous_coherentPhi0 t).comp
                (continuous_snd.sub (continuous_fst.comp (continuous_fst.comp continuous_fst)))))
        exact h1.mul h2
      exact hcont_full.stronglyMeasurable.integral_prod_right.measurable
    have hm_n : Measurable (fun p : Vec3 × Vec3 => coherentErrorSymbol φ t p.1 p.2) := by
      unfold coherentErrorSymbol
      exact measurable_const.mul
        ((hm_fourier.norm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable)
    exact (Real.continuous_sqrt.measurable.comp (hm_n.comp measurable_fst)).ennreal_ofReal.aemeasurable
  rw [lintegral_coherentFrameMeasure _ hmeas_err]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc,
    mul_comm (ENNReal.ofReal (((2 * π) ^ 3)⁻¹)), mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hslice : ∀ x : Vec3,
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t x ξ))
        ≤ ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) := by
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrew : (fun ξ : Vec3 => ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t x ξ)))
        = fun ξ => ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbol φ t x ξ)) := by
      funext ξ; exact (ENNReal.ofReal_mul (by positivity)).symm
    rw [hrew]
    refine (coherentErrorSymbol_integral_bound P ht x).trans ?_
    rw [← ENNReal.ofReal_mul (by have := P.L₁_nonneg; have := P.L₂_nonneg; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hL2 := (coherentErrorFn_L2_bound P ht x).2.2
    calc (1 + 2 * π ^ 2) / √48 * Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)
        ≤ (1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t) *
            (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)) :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = (1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t)) *
            (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) := by ring
  calc ENNReal.ofReal 3 * ∫⁻ x : Vec3,
          ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t x ξ))
      ≤ ENNReal.ofReal 3 * ∫⁻ x : Vec3,
          ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hslice) zero_le
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ∫⁻ x : Vec3, ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal ((1 + 2 * π ^ 2) / √48 * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ENNReal.ofReal ((4 * π / 3 + 4 * π * 1160) * (R + t) ^ 3)) := by
        gcongr; exact coherent_spatial_tail_integral P.R_nonneg ht
    _ = ENNReal.ofReal ((3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
          (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpi_lt : π < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
        have hsqrt48 : (69 / 10 : ℝ) ≤ √48 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hnum : 1 + 2 * π ^ 2 ≤ 1 + 2 * (3.15 : ℝ) ^ 2 := by nlinarith
        have hdiv : (1 + 2 * π ^ 2) / √48 ≤ (1 + 2 * (3.15 : ℝ) ^ 2) / (69 / 10 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hsqrt48
        have h4pi : 4 * π / 3 + 4 * π * 1160 ≤ 4 * 3.15 / 3 + 4 * 3.15 * 1160 := by linarith
        have hconst_le : 3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160) ≤ coherentConst := by
          unfold coherentConst
          have h1 : 3 * ((1 + 2 * π ^ 2) / √48) * 53 ≤ 3 * ((1 + 2 * (3.15 : ℝ) ^ 2) / (69 / 10 : ℝ)) * 53 := by
            linarith
          nlinarith [show (0 : ℝ) ≤ 4 * π / 3 + 4 * π * 1160 by positivity]
        have hfac_nn : 0 ≤ (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t) := by
          have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg; positivity
        calc (3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
                (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)
            = (3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
                ((R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by ring
          _ ≤ coherentConst * ((R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) :=
              mul_le_mul_of_nonneg_right hconst_le hfac_nn
          _ = coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t) := by ring

private lemma opTrace_opSqrt_comp_adjoint_le_lintegral {H₁ H₂ α : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [MeasurableSpace α] {μ : Measure α}
    {ι₁ ι₂ : Type*} [Countable ι₁]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (Φ : α → H₁) (hnorm : ∀ a, ‖Φ a‖ = 1)
    (hmeas : ∀ f : H₁, AEMeasurable (fun a => ⟪Φ a, f⟫_ℂ) μ)
    (hframe : ∀ f : H₁, ∫⁻ a, ENNReal.ofReal (‖⟪Φ a, f⟫_ℂ‖ ^ 2) ∂μ = ENNReal.ofReal (‖f‖ ^ 2))
    (T : H₁ →L[ℂ] H₂) {U : α → ℝ} (hU : ∀ a, ‖T (Φ a)‖ ≤ U a) :
    opTrace b₂ (opSqrt (T.comp T.adjoint)) ≤ ∫⁻ a, ENNReal.ofReal (U a) ∂μ := by
  rw [← opTrace_opSqrt_adjoint_mul_self_eq b₁ b₂ T]
  have hBpos : (T.adjoint.comp T).IsPositive := by
    have h := ContinuousLinearMap.isPositive_self_comp_adjoint T.adjoint
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  refine (paperI_lemma_4_2_frame (μ := μ) b₁ Φ hmeas hframe hBpos).trans (lintegral_mono fun a => ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [hnorm a, one_mul]
  have hre : (⟪Φ a, (T.adjoint.comp T) (Φ a)⟫_ℂ).re = ‖T (Φ a)‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T (Φ a))
  rw [hre, Real.sqrt_sq (norm_nonneg _)]
  exact hU a

/-- **Proposition 4.3(a) (`prop:coherent` on `ℝ³`)**:
For every `CoherentProfile φ R L₁ L₂`, every `t ≥ 1`, and every countable Hilbert basis `b`
of `L²(ℝ³; ℂ³)`, with `M_φ` multiplication by `φ`, `M_{φ²}` multiplication by `φ²`,
`Tr((Π' M_{φ²} Π')^{1/2}) ≤ (π / 3) (1 + C_coh / t) ‖φ‖₁ + C_coh (R + t)³ (L₁ t + L₂ + L₁ / t)`. -/
theorem paperI_proposition_4_3_a {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (ht : 1 ≤ t) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    opTrace b (opSqrt (bandProjR3.comp (((coherentMulOp P).comp (coherentMulOp P)).comp bandProjR3)))
      ≤ ENNReal.ofReal ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
          coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  let T := bandProjR3.comp (coherentMulOp P)
  have hTT : T.comp T.adjoint =
      bandProjR3.comp (((coherentMulOp P).comp (coherentMulOp P)).comp bandProjR3) := by
    ext1 f
    simp only [T, ContinuousLinearMap.adjoint_comp, bandProjR3_adjoint, coherentMulOp_adjoint,
      ContinuousLinearMap.comp_apply]
  rw [← hTT]
  have hframe_le := opTrace_opSqrt_comp_adjoint_le_lintegral (μ := coherentFrameMeasure) b b
    (fun a => coherentState htpos a.1.1 a.1.2 a.2)
    (fun a => norm_coherentState htpos a.1.1 a.1.2 a.2)
    (aemeasurable_inner_coherentState htpos) (coherentState_parseval htpos) T
    (U := fun a => φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2) +
      Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2))
    (fun a => by
      rw [ContinuousLinearMap.comp_apply]
      exact coherent_sym_bound_R3 P htpos a.1.1 a.1.2 a.2)
  have hmain := coherent_main_lintegral_R3 P ht
  have herr := coherent_err_lintegral_R3 P ht
  have h3_le : (3 : ℝ) / t ≤ coherentConst / t :=
    div_le_div_of_nonneg_right (by unfold coherentConst; norm_num) htpos.le
  calc opTrace b (opSqrt (T.comp T.adjoint))
      ≤ ∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2) +
          Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2)) ∂coherentFrameMeasure := hframe_le
    _ = ∫⁻ a, (ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2)) +
          ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2))) ∂coherentFrameMeasure :=
        lintegral_congr fun a =>
          ENNReal.ofReal_add (mul_nonneg (P.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = (∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbol t a.2 a.1.2)) ∂coherentFrameMeasure) +
        (∫⁻ a, ENNReal.ofReal (Real.sqrt (coherentErrorSymbol φ t a.1.1 a.1.2)) ∂coherentFrameMeasure) :=
        lintegral_add_left' hmain.1 _
    _ ≤ ENNReal.ofReal ((π / 3) * (1 + 3 / t) * (∫ x : Vec3, φ x)) +
        ENNReal.ofReal (coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) :=
        add_le_add hmain.2 herr
    _ = ENNReal.ofReal ((π / 3) * (1 + 3 / t) * (∫ x : Vec3, φ x) +
        coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) :=
        (ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg P.nonneg))
          (by have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg; have := coherentConst_pos; positivity)).symm
    _ ≤ ENNReal.ofReal ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
        coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        apply ENNReal.ofReal_le_ofReal
        have hint_nn : 0 ≤ ∫ x : Vec3, φ x := integral_nonneg P.nonneg
        have h1 : (π / 3) * (1 + 3 / t) ≤ (π / 3) * (1 + coherentConst / t) :=
          mul_le_mul_of_nonneg_left (by linarith [h3_le]) (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hint_nn) le_rfl

end Proposition4_3_a

/-! ### Section 5: Step-Function Riemann-Sum DCT and Proposition 4.3(b) (`𝕋_L`, `L → ∞`) -/

section Proposition4_3_b

/-- **Reusable Riemann-sum convergence on the punctured ball `0 < ‖k‖ < π`**:
for any Banach space `E` and any function `g : Vec3 → E` that is bounded on `ball 0 π`
(`‖g k‖ ≤ M` for `0 < ‖k‖ < π`) and continuous at every `k ∈ ball 0 π \ {0}`, the torus
Riemann sums `(2π / L)³ ∑_{m ∈ torusBallModes L} g((2π / L) m)` converge to
`∫ k in Metric.ball 0 π, g k` as `L → ∞`.
Used in both Proposition 4.3(b) (`m_j^L → m_j`) and Corollary 6.7(c) (`K_L → K`). -/
theorem tendsto_torusBall_riemannSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : Vec3 → E} {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ k : Vec3, k ≠ 0 → ‖k‖ < π → ‖g k‖ ≤ M)
    (hg_cont : ∀ k : Vec3, k ≠ 0 → ‖k‖ < π → ContinuousAt g k) :
    Tendsto (fun L : ℕ => (((2 * π / (L : ℝ)) ^ 3) : ℝ) •
        ∑ m ∈ torusBallModes L, g ((2 * π / (L : ℝ)) • intVec m))
      atTop (nhds (∫ k in Metric.ball (0 : Vec3) π, g k)) := by
  have hpi := pi_pos
  -- For each `L ≥ 4`, define the piecewise-constant step function on `ℝ³` over open cells
  -- `C(L, m) = (2π/L) • openCube (intVec m) 1` (midpoint `(2π/L) m`, side `2π/L`), and `0` for `L < 4`.
  let stepFn : ℕ → Vec3 → E := fun L k =>
    if L < 4 then 0
    else
      let m : Fin 3 → ℤ := fun i => round ((L : ℝ) / (2 * π) * k i)
      if m ∈ torusBallModes L then g ((2 * π / (L : ℝ)) • intVec m) else 0
  let cell : ℕ → (Fin 3 → ℤ) → Set Vec3 := fun L m =>
    openBox (fun i => (2 * π / (L : ℝ)) * ((m i : ℝ) - 1 / 2))
            (fun i => (2 * π / (L : ℝ)) * ((m i : ℝ) + 1 / 2))
  have hcell_meas : ∀ L m, MeasurableSet (cell L m) := fun _ _ => measurableSet_openBox _ _
  have hstep_ae : ∀ L : ℕ, 4 ≤ L →
      stepFn L =ᵐ[volume] fun k =>
        ∑ m ∈ torusBallModes L, (cell L m).indicator (fun _ => g ((2 * π / (L : ℝ)) • intVec m)) k := by
    intro L hL4
    have hLpos : 0 < L := by omega
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hstep_pos : (0 : ℝ) < 2 * π / (L : ℝ) := by positivity
    have hcell_disj : Set.PairwiseDisjoint (torusBallModes L : Set (Fin 3 → ℤ)) (cell L) := by
      intro m _ n _ hmn
      rw [Function.onFun, Set.disjoint_left]
      intro k hkm hkn
      apply hmn; funext i
      have hm := hkm i; have hn := hkn i
      simp only [Set.mem_Ioo] at hm hn
      have h1 : (m i : ℝ) - 1 / 2 < (n i : ℝ) + 1 / 2 :=
        lt_of_mul_lt_mul_left (lt_trans hm.1 hn.2) hstep_pos.le
      have h2 : (n i : ℝ) - 1 / 2 < (m i : ℝ) + 1 / 2 :=
        lt_of_mul_lt_mul_left (lt_trans hn.1 hm.2) hstep_pos.le
      have h1' : m i < n i + 1 := by exact_mod_cast (show (m i : ℝ) < (n i : ℝ) + 1 by linarith)
      have h2' : n i < m i + 1 := by exact_mod_cast (show (n i : ℝ) < (m i : ℝ) + 1 by linarith)
      omega
    let bad : Set Vec3 := ⋃ (i : Fin 3) (n : ℤ), {k : Vec3 | (L : ℝ) / (2 * π) * k i = (n : ℝ) + 1 / 2}
    have hbad_zero : (volume : Measure Vec3) bad = 0 := by
      refine measure_iUnion_null fun i => measure_iUnion_null fun n => ?_
      have hsub : {k : Vec3 | (L : ℝ) / (2 * π) * k i = (n : ℝ) + 1 / 2}
          = {k : Vec3 | k i = (2 * π / (L : ℝ)) * ((n : ℝ) + 1 / 2)} := by
        ext k
        change (L : ℝ) / (2 * π) * k i = (n : ℝ) + 1 / 2 ↔ k i = (2 * π / (L : ℝ)) * ((n : ℝ) + 1 / 2)
        constructor <;> intro h
        · field_simp [hLr.ne', hpi.ne'] at h ⊢; linarith
        · rw [h]; field_simp [hLr.ne', hpi.ne']
      rw [hsub]
      have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
        PiLp.volume_preserving_toLp (Fin 3)
      rw [← hmp.measure_preimage (by
        exact (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const).measurableSet.nullMeasurableSet)]
      have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹'
          {k : Vec3 | k i = (2 * π / (L : ℝ)) * ((n : ℝ) + 1 / 2)}
          = Set.univ.pi (fun j : Fin 3 => if j = i then {(2 * π / (L : ℝ)) * ((n : ℝ) + 1 / 2)} else Set.univ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro hx j
          split_ifs with hji
          · subst hji; exact hx
          · trivial
        · intro h; simpa using h i
      rw [hpre, MeasureTheory.volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    filter_upwards [compl_mem_ae_iff.2 hbad_zero] with k hk
    have hnot_half : ∀ i : Fin 3, ∀ n : ℤ, (L : ℝ) / (2 * π) * k i ≠ (n : ℝ) + 1 / 2 := by
      intro i n heq
      apply hk
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨n, heq⟩⟩
    let mk : Fin 3 → ℤ := fun i => round ((L : ℝ) / (2 * π) * k i)
    have hk_in_cell : k ∈ cell L mk := by
      intro i
      have habs : |(L : ℝ) / (2 * π) * k i - (mk i : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hlr := abs_le.1 habs
      have hne1 : (L : ℝ) / (2 * π) * k i ≠ (mk i : ℝ) + 1 / 2 := hnot_half i (mk i)
      have hne2 : (L : ℝ) / (2 * π) * k i ≠ ((mk i - 1 : ℤ) : ℝ) + 1 / 2 := hnot_half i (mk i - 1)
      have hlt1 : (mk i : ℝ) - 1 / 2 < (L : ℝ) / (2 * π) * k i := by
        have : (mk i : ℝ) - 1 / 2 ≠ (L : ℝ) / (2 * π) * k i := by
          intro h; apply hne2; push_cast; linarith
        exact lt_of_le_of_ne (by linarith) this
      have hlt2 : (L : ℝ) / (2 * π) * k i < (mk i : ℝ) + 1 / 2 :=
        lt_of_le_of_ne (by linarith) hne1
      have hmul1 := mul_lt_mul_of_pos_left hlt1 hstep_pos
      have hmul2 := mul_lt_mul_of_pos_left hlt2 hstep_pos
      have hcancel : (2 * π / (L : ℝ)) * ((L : ℝ) / (2 * π) * k i) = k i := by
        field_simp [hLr.ne', hpi.ne']
      rw [hcancel] at hmul1 hmul2
      exact ⟨hmul1, hmul2⟩
    have hnot_lt4 : ¬L < 4 := by omega
    simp only [stepFn, hnot_lt4, ↓reduceIte]
    by_cases hm : mk ∈ torusBallModes L
    · simp only [mk] at hm hk_in_cell
      simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single mk]
      · rw [Set.indicator_of_mem hk_in_cell]
      · intro m' hm' hne
        rw [Set.indicator_of_notMem]
        intro hkm'
        exact Set.disjoint_left.1 (hcell_disj hm' hm hne) hkm' hk_in_cell
      · intro hnot; exact (hnot hm).elim
    · simp only [mk] at hm hk_in_cell
      simp only [hm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun m' hm' => ?_
      rw [Set.indicator_of_notMem]
      intro hkm'
      have heq_m : m' = mk := by
        funext i
        have h1 := hkm' i; have h2 := hk_in_cell i
        simp only [Set.mem_Ioo] at h1 h2
        have ha : (m' i : ℝ) - 1 / 2 < (mk i : ℝ) + 1 / 2 :=
          lt_of_mul_lt_mul_left (lt_trans h1.1 h2.2) hstep_pos.le
        have hb : (mk i : ℝ) - 1 / 2 < (m' i : ℝ) + 1 / 2 :=
          lt_of_mul_lt_mul_left (lt_trans h2.1 h1.2) hstep_pos.le
        have ha' : m' i < mk i + 1 := by exact_mod_cast (show (m' i : ℝ) < (mk i : ℝ) + 1 by linarith)
        have hb' : mk i < m' i + 1 := by exact_mod_cast (show (mk i : ℝ) < (m' i : ℝ) + 1 by linarith)
        omega
      simp only [mk] at heq_m
      exact hm (by rwa [← heq_m])
  -- Show `∫ stepFn L = (2π/L)³ • ∑_{m ∈ torusBallModes L} g((2π/L) m)` for all `L ≥ 4`!
  have hstep_int : ∀ L : ℕ, 4 ≤ L →
      ∫ k : Vec3, stepFn L k =
        (((2 * π / (L : ℝ)) ^ 3) : ℝ) • ∑ m ∈ torusBallModes L, g ((2 * π / (L : ℝ)) • intVec m) := by
    intro L hL4
    have hLpos : 0 < L := by omega
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hstep_pos : (0 : ℝ) < 2 * π / (L : ℝ) := by positivity
    have hcell_vol : ∀ m, (volume : Measure Vec3) (cell L m) = ENNReal.ofReal ((2 * π / (L : ℝ)) ^ 3) := by
      intro m
      simp only [cell]
      rw [volume_openBox]
      have hsub : ∀ i : Fin 3,
          (2 * π / (L : ℝ)) * ((m i : ℝ) + 1 / 2) - (2 * π / (L : ℝ)) * ((m i : ℝ) - 1 / 2)
            = 2 * π / (L : ℝ) := fun i => by ring
      simp_rw [hsub]
      rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul hstep_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [integral_congr_ae (hstep_ae L hL4), integral_finsetSum _ fun m _ =>
      (integrableOn_const (by rw [hcell_vol m]; exact ENNReal.ofReal_ne_top)).integrable_indicator (hcell_meas L m)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_indicator (hcell_meas L m), setIntegral_const, Measure.real, hcell_vol m,
      ENNReal.toReal_ofReal (by positivity)]
  -- Apply DCT on `ℝ³` to `stepFn L → (Metric.ball 0 π).indicator g`!
  have htarget : ∫ k in Metric.ball (0 : Vec3) π, g k = ∫ k : Vec3, (Metric.ball (0 : Vec3) π).indicator g k :=
    (integral_indicator measurableSet_ball).symm
  rw [htarget]
  have hev_eq : (fun L : ℕ => (((2 * π / (L : ℝ)) ^ 3) : ℝ) •
        ∑ m ∈ torusBallModes L, g ((2 * π / (L : ℝ)) • intVec m))
      =ᶠ[atTop] fun L => ∫ k : Vec3, stepFn L k := by
    filter_upwards [eventually_ge_atTop 4] with L hL
    exact (hstep_int L hL).symm
  refine Tendsto.congr' (hev_eq.mono fun _ h => h.symm) ?_
  let bound : Vec3 → ℝ := (Metric.ball (0 : Vec3) (π + 2)).indicator (fun _ => M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by rw [volume_ball_vec3 (by positivity)]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_ball
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro L
    by_cases hL4 : L < 4
    · simp only [stepFn, hL4, ↓reduceIte]; exact aestronglyMeasurable_const
    · push Not at hL4
      refine AEStronglyMeasurable.congr ?_ (hstep_ae L hL4).symm
      have hrew : (fun k => ∑ m ∈ torusBallModes L,
            (cell L m).indicator (fun _ => g ((2 * π / (L : ℝ)) • intVec m)) k) =
          ∑ m ∈ torusBallModes L,
            (cell L m).indicator (fun _ => g ((2 * π / (L : ℝ)) • intVec m)) := by
        funext k; simp [Finset.sum_apply]
      rw [hrew]
      exact Finset.aestronglyMeasurable_sum (torusBallModes L) fun m _ =>
        aestronglyMeasurable_const.indicator (hcell_meas L m)
  · intro L
    refine Eventually.of_forall fun k => ?_
    by_cases hL4 : L < 4
    · simp only [stepFn, hL4, ↓reduceIte, norm_zero, bound, Set.indicator]
      split_ifs <;> linarith
    · push Not at hL4
      have hnot_lt4 : ¬L < 4 := by omega
      have hLpos : 0 < L := by omega
      have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
      simp only [stepFn, hnot_lt4, ↓reduceIte]
      set m : Fin 3 → ℤ := fun i => round ((L : ℝ) / (2 * π) * k i)
      by_cases hm : m ∈ torusBallModes L
      · simp only [hm, ↓reduceIte]
        have hmem := mem_torusBallModes.1 hm
        have hκ_ne : (2 * π / (L : ℝ)) • intVec m ≠ 0 := by
          intro h0
          have h1 := smul_eq_zero.1 h0
          rcases h1 with hc | hm0
          · have : (0 : ℝ) < 2 * π / (L : ℝ) := by positivity
            linarith
          · exact hmem.1 (intVec_injective (hm0.trans intVec_zero.symm))
        have hκ_lt : ‖(2 * π / (L : ℝ)) • intVec m‖ < π := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 := mul_lt_mul_of_pos_left hmem.2 (show 0 < 2 * π / (L : ℝ) by positivity)
          have h2 : 2 * π / (L : ℝ) * ((L : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
          rwa [h2] at h1
        have hdist : ‖k - (2 * π / (L : ℝ)) • intVec m‖ ≤ √3 * π / (L : ℝ) := by
          have hsq : ‖k - (2 * π / (L : ℝ)) • intVec m‖ ^ 2 ≤ (√3 * π / (L : ℝ)) ^ 2 := by
            rw [norm_sq_vec]
            have hcoord : ∀ i : Fin 3, ((k - (2 * π / (L : ℝ)) • intVec m) i) ^ 2 ≤ (π / (L : ℝ)) ^ 2 := by
              intro i
              have habs : |(L : ℝ) / (2 * π) * k i - (m i : ℝ)| ≤ 1 / 2 := abs_sub_round _
              have hsc : |k i - (2 * π / (L : ℝ)) * (m i : ℝ)| ≤ π / (L : ℝ) := by
                have hrew : k i - (2 * π / (L : ℝ)) * (m i : ℝ)
                    = (2 * π / (L : ℝ)) * ((L : ℝ) / (2 * π) * k i - (m i : ℝ)) := by
                  field_simp [hLr_pos.ne', hpi.ne']
                rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / (L : ℝ))]
                calc 2 * π / (L : ℝ) * |(L : ℝ) / (2 * π) * k i - (m i : ℝ)|
                    ≤ 2 * π / (L : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
                  _ = π / (L : ℝ) := by ring
              have h1 := pow_le_pow_left₀ (abs_nonneg _) hsc 2
              simpa [sq_abs] using h1
            calc ∑ i : Fin 3, ((k - (2 * π / (L : ℝ)) • intVec m) i) ^ 2
                ≤ ∑ _i : Fin 3, (π / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
              _ = 3 * (π / (L : ℝ)) ^ 2 := by simp
              _ = (√3 * π / (L : ℝ)) ^ 2 := by rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          nlinarith [norm_nonneg (k - (2 * π / (L : ℝ)) • intVec m),
            show (0 : ℝ) ≤ √3 * π / (L : ℝ) by positivity]
        have hsqrt3_pi : √3 * π / (L : ℝ) < 2 := by
          have hsqrt3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hpi4 : π < 4 := Real.pi_lt_four
          rw [div_lt_iff₀ hLr_pos]
          nlinarith
        have hk_ball : k ∈ Metric.ball (0 : Vec3) (π + 2) := by
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖k‖ ≤ ‖(2 * π / (L : ℝ)) • intVec m‖ + ‖k - (2 * π / (L : ℝ)) • intVec m‖ := by
            calc ‖k‖ = ‖(2 * π / (L : ℝ)) • intVec m + (k - (2 * π / (L : ℝ)) • intVec m)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith
        rw [show bound k = M by simp [bound, hk_ball]]
        exact hg_bdd _ hκ_ne hκ_lt
      · simp only [hm, ↓reduceIte, norm_zero]
        simp only [bound, Set.indicator]; split_ifs <;> linarith
  · -- Pointwise a.e. convergence away from `{0} ∪ sphere 0 π`!
    have hnull : (volume : Measure Vec3) ({(0 : Vec3)} ∪ Metric.sphere (0 : Vec3) π) = 0 :=
      measure_union_null (by simp) (Measure.addHaar_sphere volume 0 π)
    filter_upwards [compl_mem_ae_iff.2 hnull] with k hk
    have hk0 : k ≠ 0 := fun h => hk (Or.inl h)
    have hk_ne_pi : ‖k‖ ≠ π := fun h => hk (Or.inr (by simpa [Metric.mem_sphere, dist_zero_right] using h))
    have hκ_tend : Tendsto (fun L : ℕ => (2 * π / (L : ℝ)) • intVec (fun i => round ((L : ℝ) / (2 * π) * k i)))
        atTop (nhds k) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (√3 * π / ε)
      refine ⟨max N 1, fun L hL => ?_⟩
      have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
      have hLN : N ≤ L := le_trans (le_max_left _ _) hL
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      rw [dist_eq_norm, norm_sub_rev]
      have hdist : ‖k - (2 * π / (L : ℝ)) • intVec (fun i => round ((L : ℝ) / (2 * π) * k i))‖
          ≤ √3 * π / (L : ℝ) := by
        have hsq : ‖k - (2 * π / (L : ℝ)) • intVec (fun i => round ((L : ℝ) / (2 * π) * k i))‖ ^ 2
            ≤ (√3 * π / (L : ℝ)) ^ 2 := by
          rw [norm_sq_vec]
          have hcoord : ∀ i : Fin 3,
              ((k - (2 * π / (L : ℝ)) • intVec (fun j => round ((L : ℝ) / (2 * π) * k j))) i) ^ 2
                ≤ (π / (L : ℝ)) ^ 2 := by
            intro i
            have habs : |(L : ℝ) / (2 * π) * k i - (round ((L : ℝ) / (2 * π) * k i) : ℝ)| ≤ 1 / 2 :=
              abs_sub_round _
            have hsc : |k i - (2 * π / (L : ℝ)) * (round ((L : ℝ) / (2 * π) * k i) : ℝ)| ≤ π / (L : ℝ) := by
              have hrew : k i - (2 * π / (L : ℝ)) * (round ((L : ℝ) / (2 * π) * k i) : ℝ)
                  = (2 * π / (L : ℝ)) * ((L : ℝ) / (2 * π) * k i - (round ((L : ℝ) / (2 * π) * k i) : ℝ)) := by
                field_simp [hLr_pos.ne', hpi.ne']
              rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / (L : ℝ))]
              calc 2 * π / (L : ℝ) * |(L : ℝ) / (2 * π) * k i - (round ((L : ℝ) / (2 * π) * k i) : ℝ)|
                  ≤ 2 * π / (L : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
                _ = π / (L : ℝ) := by ring
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hsc 2
            simpa [sq_abs] using h1
          calc ∑ i : Fin 3, ((k - (2 * π / (L : ℝ)) • intVec (fun j => round ((L : ℝ) / (2 * π) * k j))) i) ^ 2
              ≤ ∑ _i : Fin 3, (π / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
            _ = 3 * (π / (L : ℝ)) ^ 2 := by simp
            _ = (√3 * π / (L : ℝ)) ^ 2 := by rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        nlinarith [norm_nonneg (k - (2 * π / (L : ℝ)) • intVec (fun i => round ((L : ℝ) / (2 * π) * k i))),
          show (0 : ℝ) ≤ √3 * π / (L : ℝ) by positivity]
      have hlt : √3 * π / (L : ℝ) < ε := by
        rw [div_lt_iff₀ hLr_pos]
        have hN_le : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLN
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      exact lt_of_le_of_lt hdist hlt
    rcases lt_or_gt_of_ne hk_ne_pi with hk_lt | hk_gt
    · have hk_mem : k ∈ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hk_lt
      rw [Set.indicator_of_mem hk_mem]
      have hev_mem : ∀ᶠ L : ℕ in atTop,
          stepFn L k = g ((2 * π / (L : ℝ)) • intVec (fun i => round ((L : ℝ) / (2 * π) * k i))) := by
        have hopen : IsOpen {v : Vec3 | v ≠ 0 ∧ ‖v‖ < π} :=
          isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
        have hev_v := hκ_tend.eventually (hopen.mem_nhds ⟨hk0, hk_lt⟩)
        filter_upwards [hev_v, eventually_ge_atTop 4] with L ⟨hne, hlt⟩ hL4
        have hnot_lt4 : ¬L < 4 := by omega
        have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        simp only [stepFn, hnot_lt4, ↓reduceIte]
        have hm_in : (fun i => round ((L : ℝ) / (2 * π) * k i)) ∈ torusBallModes L := by
          rw [mem_torusBallModes]
          refine ⟨fun h0 => hne (by rw [h0, intVec_zero, smul_zero]), ?_⟩
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hlt
          have h1 := mul_lt_mul_of_pos_left hlt (show 0 < (L : ℝ) / (2 * π) by positivity)
          have h2 : (L : ℝ) / (2 * π) * (2 * π / (L : ℝ) * ‖intVec (fun i => round ((L : ℝ) / (2 * π) * k i))‖)
              = ‖intVec (fun i => round ((L : ℝ) / (2 * π) * k i))‖ := by
            field_simp [hLr_pos.ne', hpi.ne']
          have h3 : (L : ℝ) / (2 * π) * π = (L : ℝ) / 2 := by field_simp [hpi.ne']
          rwa [h2, h3] at h1
        simp only [hm_in, ↓reduceIte]
      exact ((hg_cont k hk0 hk_lt).tendsto.comp hκ_tend).congr' (hev_mem.mono fun _ h => h.symm)
    · have hk_not : k ∉ Metric.ball (0 : Vec3) π := by simp [Metric.mem_ball, dist_zero_right]; linarith
      rw [Set.indicator_of_notMem hk_not]
      have hev_zero : ∀ᶠ L : ℕ in atTop, stepFn L k = 0 := by
        have hopen : IsOpen {v : Vec3 | π < ‖v‖} := isOpen_lt continuous_const continuous_norm
        have hev_v := hκ_tend.eventually (hopen.mem_nhds hk_gt)
        filter_upwards [hev_v, eventually_ge_atTop 4] with L hgt hL4
        have hnot_lt4 : ¬L < 4 := by omega
        have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        simp only [stepFn, hnot_lt4, ↓reduceIte]
        have hm_not : (fun i => round ((L : ℝ) / (2 * π) * k i)) ∉ torusBallModes L := by
          intro hm_in
          have hlt := (mem_torusBallModes.1 hm_in).2
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hgt
          have h1 := mul_lt_mul_of_pos_left hlt (show 0 < 2 * π / (L : ℝ) by positivity)
          have h2 : 2 * π / (L : ℝ) * ((L : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
          linarith
        simp only [hm_not, ↓reduceIte]
      exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm)

/-- Finite-dimensional torus physical-mode evaluation operator
`S_L : L²(ℝ³; ℂ³) → ℂ^{torusBallModes L × Fin 3}` on the centered cube `(-L/2, L/2)³`:
`(S_L f)(m, i) = L^{-3/2} ∫_{(-L/2, L/2)³} e^{-i ⟪κ_m, y⟫} (P_⊥(κ_m) f(y))_i dy`.
Then `S_L† S_L = 1_{𝒟_L} Π'_L 1_{𝒟_L}` and `S_L M_{φ²} S_L†` is the exact finite-dimensional
matrix `Π'_L ρ Π'_L` for any `φ` supported in `closedBall 0 R ⊂ (-L/2, L/2)³` (`L > 2R`). -/
def torusModeEval (L : ℕ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ]
      EuclideanSpace ℂ (torusBallModes L × Fin 3) :=
  let toFun : Lp Vec3C 2 volume → EuclideanSpace ℂ (torusBallModes L × Fin 3) := fun f =>
    (WithLp.equiv 2 _).symm fun p =>
      (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ y in openCube (0 : Vec3) (L : ℝ),
          Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
            (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2
  have hint_cube : ∀ (f : Lp Vec3C 2 volume) (p : torusBallModes L × Fin 3),
      IntegrableOn (fun y : Vec3 =>
        Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
          (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2)
        (openCube (0 : Vec3) (L : ℝ)) volume := by
    intro f p
    have hvol_fin : (volume : Measure Vec3) (openCube (0 : Vec3) (L : ℝ)) < ⊤ := by
      rw [volume_openCube 0 (Nat.cast_nonneg L)]; exact ENNReal.ofReal_lt_top
    have hf1 : IntegrableOn (fun y : Vec3 => ‖(f : Vec3 → Vec3C) y‖) (openCube (0 : Vec3) (L : ℝ)) volume := by
      have : IsFiniteMeasure (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
      exact ((Lp.memLp f).restrict _).integrable one_le_two |>.norm
    refine hf1.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have he : Continuous (fun y : Vec3 =>
          Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ))) := by fun_prop
      have htr : AEStronglyMeasurable (fun y : Vec3 =>
          (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2)
          (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        ((vec3CProjCLM p.2).continuous.measurable.comp
          (measurable_transverseProjC.comp (measurable_const.prodMk measurable_id))).comp_aemeasurable
            ((Lp.aestronglyMeasurable f).restrict.aemeasurable) |>.aestronglyMeasurable
      exact he.aestronglyMeasurable.mul htr
    · rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul]
      exact (PiLp.norm_apply_le _ p.2).trans (norm_transverseProjC_le _ _)
  have hcoord_bd : ∀ (f : Lp Vec3C 2 volume) (p : torusBallModes L × Fin 3),
      ‖toFun f p‖ ≤ ((L : ℝ) ^ (-(3 : ℝ) / 2)) * ((L : ℝ) ^ ((3 : ℝ) / 2) * ‖f‖) := by
    intro f p
    change ‖(((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg L) _)
    -- Cauchy–Schwarz on `openCube 0 L` (`vol = L³`): `∫_{Q} ‖f‖ ≤ L^{3/2} ‖f‖₂`!
    have hnorm_le : ‖∫ y in openCube (0 : Vec3) (L : ℝ),
          Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
            (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2‖
        ≤ ∫ y in openCube (0 : Vec3) (L : ℝ), ‖(f : Vec3 → Vec3C) y‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hvol_fin : (volume : Measure Vec3) (openCube (0 : Vec3) (L : ℝ)) < ⊤ := by
        rw [volume_openCube 0 (Nat.cast_nonneg L)]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
      have hf1 : IntegrableOn (fun y : Vec3 => ‖(f : Vec3 → Vec3C) y‖) (openCube (0 : Vec3) (L : ℝ)) volume :=
        ((Lp.memLp f).restrict _).integrable one_le_two |>.norm
      refine integral_mono (hint_cube f p).norm hf1 fun y => ?_
      rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul]
      exact (PiLp.norm_apply_le _ p.2).trans (norm_transverseProjC_le _ _)
    refine hnorm_le.trans ?_
    have hcs : ∫ y in openCube (0 : Vec3) (L : ℝ), ‖(f : Vec3 → Vec3C) y‖
        ≤ Real.sqrt ((L : ℝ) ^ 3) * Real.sqrt (∫ y : Vec3, ‖(f : Vec3 → Vec3C) y‖ ^ 2) := by
      have hvol_fin : (volume : Measure Vec3) (openCube (0 : Vec3) (L : ℝ)) < ⊤ := by
        rw [volume_openCube 0 (Nat.cast_nonneg L)]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin⟩
      have h2 : MemLp (fun _ : Vec3 => (1 : ℝ)) 2 (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        memLp_const 1
      have h3 : MemLp (fun y : Vec3 => ‖(f : Vec3 → Vec3C) y‖) 2 (volume.restrict (openCube (0 : Vec3) (L : ℝ))) :=
        (Lp.memLp f).norm.restrict _
      have hle := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (Eventually.of_forall fun _ => zero_le_one)
        (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using h2) (by simpa using h3)
      simp only [one_mul, one_pow, Real.rpow_two, ← Real.sqrt_eq_rpow] at hle
      refine hle.trans ?_
      have hvol_eq : ∫ _y in openCube (0 : Vec3) (L : ℝ), (1 : ℝ) = (L : ℝ) ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_openCube 0 (Nat.cast_nonneg L),
          ENNReal.toReal_ofReal (by positivity)]
      rw [hvol_eq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral
        (Lp.memLp f).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _))) (Real.sqrt_nonneg _)
    have hnorm_f : Real.sqrt (∫ y : Vec3, ‖(f : Vec3 → Vec3C) y‖ ^ 2) = ‖f‖ := by
      have hsq : ∫ y : Vec3, ‖(f : Vec3 → Vec3C) y‖ ^ 2 = ‖f‖ ^ 2 := by
        have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
        have h2 : ⟪f, f⟫_ℂ = ((∫ y : Vec3, ‖(f : Vec3 → Vec3C) y‖ ^ 2 : ℝ) : ℂ) := by
          rw [L2.inner_def]
          have hpt : (fun y : Vec3 => ⟪(f : Vec3 → Vec3C) y, (f : Vec3 → Vec3C) y⟫_ℂ) =
              fun y => ((‖(f : Vec3 → Vec3C) y‖ ^ 2 : ℝ) : ℂ) := by
            funext y; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
          rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm (Lp.memLp f).norm.integrable_sq
        exact (Complex.ofReal_inj.1 (h1.trans h2)).symm
      rw [hsq, Real.sqrt_sq (norm_nonneg f)]
    have hsqrt_L : Real.sqrt ((L : ℝ) ^ 3) = (L : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg L)]
      norm_num
    rwa [hnorm_f, hsqrt_L] at hcs
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun f g => by
        ext p
        change (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * _ = _
        have hcongr : ∫ y in openCube (0 : Vec3) (L : ℝ),
              Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
                (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) (((f + g : Lp Vec3C 2 volume) : Vec3 → Vec3C) y)) p.2
            = (∫ y in openCube (0 : Vec3) (L : ℝ),
                Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
                  (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2) +
              (∫ y in openCube (0 : Vec3) (L : ℝ),
                Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
                  (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((g : Vec3 → Vec3C) y)) p.2) := by
          rw [← integral_add (hint_cube f p) (hint_cube g p)]
          refine setIntegral_congr_ae (measurableSet_openCube 0 (L : ℝ)) ?_
          filter_upwards [Lp.coeFn_add f g] with y hy _
          rw [hy, Pi.add_apply, transverseProjC_add, PiLp.add_apply, mul_add]
        rw [hcongr, mul_add]; rfl
      map_smul' := fun c f => by
        ext p
        change (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * _ = _
        have hcongr : ∫ y in openCube (0 : Vec3) (L : ℝ),
              Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
                (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) (((c • f : Lp Vec3C 2 volume) : Vec3 → Vec3C) y)) p.2
            = c * ∫ y in openCube (0 : Vec3) (L : ℝ),
                Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec p.1.1, y⟫_ℝ : ℂ)) *
                  (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1) ((f : Vec3 → Vec3C) y)) p.2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_ae (measurableSet_openCube 0 (L : ℝ)) ?_
          filter_upwards [Lp.coeFn_smul c f] with y hy _
          rw [hy, Pi.smul_apply, transverseProjC_smul, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcongr]; simp only [toFun, RingHom.id_apply, PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul]; ring }
    (Real.sqrt (Fintype.card (torusBallModes L × Fin 3) : ℝ)) fun f => by
      have hsq : ‖toFun f‖ ^ 2 ≤ (Fintype.card (torusBallModes L × Fin 3) : ℝ) * ‖f‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ p : torusBallModes L × Fin 3, ‖toFun f p‖ ^ 2 ≤ ‖f‖ ^ 2 := by
          intro p
          have h1 := hcoord_bd f p
          have hcancel : (L : ℝ) ^ (-(3 : ℝ) / 2) * ((L : ℝ) ^ ((3 : ℝ) / 2) * ‖f‖) ≤ ‖f‖ := by
            by_cases hL0 : L = 0
            · subst hL0; simp [Real.zero_rpow (by norm_num : -(3 : ℝ) / 2 ≠ 0)]
            · have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
              rw [← mul_assoc, ← Real.rpow_add hLr, show -(3 : ℝ) / 2 + (3 : ℝ) / 2 = 0 by norm_num,
                Real.rpow_zero, one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hcancel) 2
        calc ∑ p : torusBallModes L × Fin 3, ‖toFun f p‖ ^ 2
            ≤ ∑ _p : torusBallModes L × Fin 3, ‖f‖ ^ 2 := Finset.sum_le_sum fun p _ => hterm p
          _ = (Fintype.card (torusBallModes L × Fin 3) : ℝ) * ‖f‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg f)] at hsqrt
      exact hsqrt

/-- For `f ∈ L¹ ∩ L²` supported inside `(-L/2, L/2)³`, `‖torusModeEval L f‖²` equals the exact
discrete Fourier seminorm `𝒩_L(f)² = L⁻³ ∑_{m ∈ torusBallModes L} ‖P_⊥(κ_m) f̂(κ_m)‖²`. -/
lemma norm_torusModeEval_sq_of_support {L : ℕ} (hL : 0 < L) {f : Vec3 → Vec3C}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hsupp : ∀ y : Vec3, y ∉ openCube (0 : Vec3) (L : ℝ) → f y = 0) :
    ‖torusModeEval L (hf2.toLp f)‖ ^ 2 =
      ((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L,
        ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m)
          (vec3PhysFourierInt f ((2 * π / (L : ℝ)) • intVec m))‖ ^ 2 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hterm : ∀ m : torusBallModes L,
      ∑ i : Fin 3, ‖torusModeEval L (hf2.toLp f) (m, i)‖ ^ 2 =
        ((L : ℝ) ^ 3)⁻¹ *
          ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m.1)
            (vec3PhysFourierInt f ((2 * π / (L : ℝ)) • intVec m.1))‖ ^ 2 := by
    intro m
    set κ : Vec3 := (2 * π / (L : ℝ)) • intVec m.1
    -- For each `i`, pull `transverseProjC κ` outside the Bochner integral over `y`!
    let Pκ : Vec3C →L[ℂ] Vec3C := LinearMap.mkContinuous
      { toFun := transverseProjC κ
        map_add' := transverseProjC_add κ
        map_smul' := transverseProjC_smul κ } 1
      fun v => by rw [one_mul]; exact norm_transverseProjC_le κ v
    have hcoord : ∀ i : Fin 3,
        torusModeEval L (hf2.toLp f) (m, i) =
          (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (transverseProjC κ (vec3PhysFourierInt f κ)) i := by
      intro i
      change (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * _ = _
      congr 1
      have hcomm : ∫ y in openCube (0 : Vec3) (L : ℝ),
            Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) * (transverseProjC κ ((hf2.toLp f : Vec3 → Vec3C) y)) i
          = ∫ y : Vec3, ((vec3CProjCLM i).comp Pκ)
              (Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) • f y) := by
        have h1 : ∫ y in openCube (0 : Vec3) (L : ℝ),
              Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) * (transverseProjC κ ((hf2.toLp f : Vec3 → Vec3C) y)) i
            = ∫ y in openCube (0 : Vec3) (L : ℝ),
                ((vec3CProjCLM i).comp Pκ) (Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) • f y) := by
          refine setIntegral_congr_ae (measurableSet_openCube 0 (L : ℝ)) ?_
          filter_upwards [hf2.coeFn_toLp] with y hy _
          rw [hy]
          simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, Pκ, vec3CProjCLM]
          rfl
        rw [h1, ← integral_indicator (measurableSet_openCube 0 (L : ℝ))]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ openCube (0 : Vec3) (L : ℝ)
        · rw [Set.indicator_of_mem hy]
        · dsimp only; rw [Set.indicator_of_notMem hy, hsupp y hy, smul_zero, map_zero]
      rw [hcomm]
      have hint_ef : Integrable (fun y : Vec3 => Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) • f y) volume := by
        refine hf1.norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul hf1.aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul, norm_cexp_neg_I_mul_ofReal, one_mul]
      rw [((vec3CProjCLM i).comp Pκ).integral_comp_comm hint_ef]
      have hint_vec : ∫ y : Vec3, Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) • f y = vec3PhysFourierInt f κ := by
        ext j
        change (vec3CProjCLM j) (∫ y : Vec3, Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) • f y) = _
        rw [vec3PhysFourierInt_apply, ← (vec3CProjCLM j).integral_comp_comm hint_ef]
        rfl
      rw [hint_vec]; rfl
    simp_rw [hcoord, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hLr.le _), ← Finset.mul_sum, ← norm_sq_vecC]
    congr 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLr.le,
      show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr.le]
    norm_cast
  simp_rw [hterm, ← Finset.mul_sum]
  exact (Finset.sum_coe_sort (torusBallModes L) (fun m =>
    ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m)
      (vec3PhysFourierInt f ((2 * π / (L : ℝ)) • intVec m))‖ ^ 2)).symm ▸ rfl

/-- Discrete torus main-term symbol `m_j^L(ξ)` (`sec4_upper`, line 158):
`m_j^L(ξ) = L⁻³ ∑_{m ∈ torusBallModes L} ‖P_⊥(κ_m) e_j(ξ)‖² ‖φ̂₀(κ_m - ξ)‖²`. -/
def coherentMainSymbolTorus (L : ℕ) (t : ℝ) (j : Fin 3) (ξ : Vec3) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L,
    ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
      ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2

/-- Discrete torus error-term symbol `n_x^L(ξ)` (`sec4_upper`, line 159):
`n_x^L(ξ) = L⁻³ ∑_{m ∈ torusBallModes L} ‖ĥ_x(κ_m - ξ)‖²`. -/
def coherentErrorSymbolTorus (L : ℕ) (φ : Vec3 → ℝ) (t : ℝ) (x ξ : Vec3) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L,
    ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ))
      ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2

/-- Dominated convergence of torus main-term integrals `∫ √(m_j^L) → ∫ √(m_j)` as `L → ∞` (`sec4_upper`, line 161). -/
theorem tendsto_integral_sqrt_coherentMainSymbolTorus {t : ℝ} (ht : 1 ≤ t) (j : Fin 3) :
    Tendsto (fun L : ℕ => ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ))
      atTop (nhds (∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ))) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  -- Uniform integrable majorant for `L ≥ 4`: `√((π/2) (8π t²)^{3/2}) * exp(-t² (max (‖ξ‖ - π) 0)²)`.
  set A : ℝ := Real.sqrt ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2))
  let bound : Vec3 → ℝ := fun ξ => A * Real.exp (-t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)
  have hbound_int : Integrable bound volume := by
    have hdom : Integrable (fun ξ : Vec3 =>
        (A * Real.exp (t ^ 2 * π ^ 2)) * Real.exp (-(t ^ 2 / 2) * ‖ξ‖ ^ 2)) volume :=
      (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < t ^ 2 / 2)).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold bound; fun_prop))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [bound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    by_cases hξ : ‖ξ‖ ≤ π
    · have hmax : max (‖ξ‖ - π) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, zero_pow two_ne_zero, mul_zero]
      have hsq : ‖ξ‖ ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
      nlinarith
    · push Not at hξ
      have hmax : max (‖ξ‖ - π) 0 = ‖ξ‖ - π := max_eq_left (by linarith)
      rw [hmax]; nlinarith [sq_nonneg (‖ξ‖ - 2 * π)]
  rw [← Filter.tendsto_add_atTop_iff_nat 4]
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro L
    have hm : Measurable (coherentMainSymbolTorus (L + 4) t j) := by
      unfold coherentMainSymbolTorus
      refine measurable_const.mul (Finset.measurable_sum _ fun m _ => ?_)
      have h1 : Measurable (fun ξ : Vec3 =>
          ‖transverseProjC ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2) :=
        (measurable_transverseProjC.comp
          (measurable_const.prodMk ((vecToComplex 3).continuous.measurable.comp (measurable_polFrame j)))).norm.pow_const 2
      have h2 : Continuous (fun ξ : Vec3 =>
          ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ ^ 2) := by
        have : (fun ξ : Vec3 => ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
              ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ ^ 2)
            = fun ξ => ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) *
              Real.exp (-t ^ 2 * ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ‖ ^ 2)) ^ 2 := by
          funext ξ; rw [physFourierInt_coherentPhi0 htpos, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [this]; fun_prop
      exact h1.mul h2.measurable
    exact (Real.continuous_sqrt.measurable.comp hm).aestronglyMeasurable
  · intro L
    have hL4 : 4 ≤ L + 4 := Nat.le_add_left 4 L
    refine Eventually.of_forall fun ξ => ?_
    have hLpos : 0 < L + 4 := by omega
    have hLr_pos : (0 : ℝ) < ((L + 4 : ℕ) : ℝ) := by exact_mod_cast hLpos
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle : coherentMainSymbolTorus (L + 4) t j ξ ≤
        ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2)) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2) := by
      unfold coherentMainSymbolTorus
      have hterm : ∀ m ∈ torusBallModes (L + 4),
          ‖transverseProjC ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
            ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ ^ 2
          ≤ (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2) := by
        intro m hm
        have hP1 : ‖transverseProjC ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
          have h1 := (norm_transverseProjC_le ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m)
            (vecToComplex 3 (polFrame ξ j))).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
          nlinarith [norm_nonneg (transverseProjC ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j)))]
        have hphi : ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
              ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ ^ 2
            = (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ‖ ^ 2) := by
          rw [physFourierInt_coherentPhi0 htpos, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
          congr 2 <;> norm_num; ring
        rw [hphi]
        refine (mul_le_of_le_one_left (by positivity) hP1).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hκ_lt : ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m‖ < π := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 := mul_lt_mul_of_pos_left (mem_torusBallModes.1 hm).2 (show 0 < 2 * π / ((L + 4 : ℕ) : ℝ) by positivity)
          have h2 : 2 * π / ((L + 4 : ℕ) : ℝ) * (((L + 4 : ℕ) : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
          rwa [h2] at h1
        have hge : max (‖ξ‖ - π) 0 ≤ ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ‖ := by
          apply max_le _ (norm_nonneg _)
          have htri : ‖ξ‖ ≤ ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m‖ + ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ‖ := by
            calc ‖ξ‖ = ‖(2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ := by abel_nf
              _ ≤ _ := norm_sub_le _ _
          linarith
        have hsq := pow_le_pow_left₀ (le_max_right _ _) hge 2
        nlinarith [sq_pos_of_pos htpos]
      have hcard : (((L + 4 : ℕ) : ℝ) ^ 3)⁻¹ * (torusBallModes (L + 4)).card ≤ π / 2 := by
        have hrho := rhoMTorus_lt_pi hL4
        unfold rhoMTorus torusBallModeCount at hrho
        linarith [show (((L + 4 : ℕ) : ℝ) ^ 3)⁻¹ * (torusBallModes (L + 4)).card =
          (2 * (torusBallModes (L + 4)).card / ((L + 4 : ℕ) : ℝ) ^ 3) / 2 by ring]
      calc (((L + 4 : ℕ) : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes (L + 4),
              ‖transverseProjC ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
                ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / ((L + 4 : ℕ) : ℝ)) • intVec m - ξ)‖ ^ 2
          ≤ (((L + 4 : ℕ) : ℝ) ^ 3)⁻¹ * ∑ _m ∈ torusBallModes (L + 4),
              ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((((L + 4 : ℕ) : ℝ) ^ 3)⁻¹ * (torusBallModes (L + 4)).card) *
              ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (π / 2) * ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    have hsq_b : ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2)) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)
        = (bound ξ) ^ 2 := by
      have hA_sq : A ^ 2 = (π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) := Real.sq_sqrt (by positivity)
      rw [show (bound ξ) ^ 2 = A ^ 2 * (Real.exp (-t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) ^ 2 by
        simp only [bound, mul_pow], hA_sq, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hsq_b] at hle
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  · -- Pointwise convergence `√(m_j^{L+4}(ξ)) → √(m_j(ξ))` via `tendsto_torusBall_riemannSum`!
    refine Eventually.of_forall fun ξ => ?_
    refine (Filter.tendsto_add_atTop_iff_nat (f := fun L => Real.sqrt (coherentMainSymbolTorus L t j ξ)) 4).2 ?_
    apply (Real.continuous_sqrt.tendsto _).comp
    let g : Vec3 → ℝ := fun k =>
      ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 * coherentGammaHat t (k - ξ)
    have hrew : ∀ L : ℕ, 1 ≤ L →
        coherentMainSymbolTorus L t j ξ = ((2 * π / (L : ℝ)) ^ 3) *
          ∑ m ∈ torusBallModes L, g ((2 * π / (L : ℝ)) • intVec m) := by
      intro L hL1
      unfold coherentMainSymbolTorus
      have hfac : ((L : ℝ) ^ 3)⁻¹ = (2 * π / (L : ℝ)) ^ 3 * ((2 * π) ^ 3)⁻¹ := by
        field_simp [hpi.ne', (show (L : ℝ) ≠ 0 by exact_mod_cast (show L ≠ 0 by omega))]
      rw [hfac, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g, ← norm_sq_physFourierInt_coherentPhi0 htpos]; ring
    have hlim := tendsto_torusBall_riemannSum (g := g) (M := (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2))
      (by positivity)
      (fun k _ _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (coherentGammaHat_nonneg htpos _))]
        have hP1 : ‖transverseProjC k (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
          have h1 := (norm_transverseProjC_le k (vecToComplex 3 (polFrame ξ j))).trans
            (by rw [(vecToComplex 3).norm_map, norm_polFrame])
          nlinarith [norm_nonneg (transverseProjC k (vecToComplex 3 (polFrame ξ j)))]
        have hg_le : coherentGammaHat t (k - ξ) ≤ (2 * t ^ 2 / π) ^ ((3 : ℝ) / 2) := by
          unfold coherentGammaHat
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖k - ξ‖]))
        exact (mul_le_of_le_one_left (coherentGammaHat_nonneg htpos _) hP1).trans hg_le)
      (fun k hk0 _ =>
        ((continuousAt_transverseProjC hk0 (vecToComplex 3 (polFrame ξ j))).norm.pow 2).mul
          ((continuous_coherentGammaHat t).continuousAt.comp (continuousAt_id.sub continuousAt_const)))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL1
    simpa only [smul_eq_mul] using (hrew L hL1).symm

/-- Weighted Cauchy–Schwarz bound for the discrete torus error symbol `n_x^L(ξ)` (`sec4_upper`, line 161):
for `L ≥ 4`,
`((2π)³)⁻¹ ∫ √(n_x^L(ξ)) dξ ≤ √(rhoMTorus L / (π / 3)) * ((1 + 2π²) / √48) * ‖(1 - Δ) h_x‖₂`. -/
theorem coherentErrorSymbolTorus_integral_bound {L : ℕ} (hL4 : 4 ≤ L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t) (x : Vec3) :
    ∫⁻ ξ : Vec3, ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbolTorus L φ t x ξ))
      ≤ ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
          Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  obtain ⟨hg1, hg2, _⟩ := coherentErrorFn_L2_bound P ht x
  have hplanch := plancherel_physFourierInt hg1 hg2
  have hfourier_sq : ∀ η : Vec3,
      ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2
        = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ * ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2 := by
    intro η
    have hfl := P.fourier_lap htpos x η
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hfl
    dsimp only at hnorm
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    have hpos : (1 + ‖η‖ ^ 2) ^ 2 ≠ 0 := by positivity
    calc ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2
        = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ *
            ((1 + ‖η‖ ^ 2) ^ 2 * ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) η‖ ^ 2) := by
          field_simp [hpos]
      _ = ((1 + ‖η‖ ^ 2) ^ 2)⁻¹ * ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2 := by
          rw [hnorm]; rfl
  let w : Vec3 → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ 2
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ => by simp only [w]; positivity
  have hgnorm_int : Integrable (fun η : Vec3 => ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) volume :=
    hplanch.1.norm.integrable_sq
  have hg_cont : Continuous (fun η : Vec3 => ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) :=
    ((continuous_physFourierInt hg1).norm).pow 2
  have hwn_le : ∫⁻ ξ : Vec3, ENNReal.ofReal (w ξ * coherentErrorSymbolTorus L φ t x ξ)
      ≤ ENNReal.ofReal ((rhoMTorus L / 2) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
    have hpt_w : ∀ ξ : Vec3, w ξ * coherentErrorSymbolTorus L φ t x ξ
        ≤ ((L : ℝ) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2 *
          ∑ m ∈ torusBallModes L,
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ))
              ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2 := by
      intro ξ
      unfold coherentErrorSymbolTorus
      rw [← mul_assoc, mul_comm (w ξ), mul_assoc, mul_assoc (((L : ℝ) ^ 3)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      set κ : Vec3 := (2 * π / (L : ℝ)) • intVec m
      have hκ_lt : ‖κ‖ < π := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 := mul_lt_mul_of_pos_left (mem_torusBallModes.1 hm).2 (show 0 < 2 * π / (L : ℝ) by positivity)
        have h2 : 2 * π / (L : ℝ) * ((L : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
        rwa [h2] at h1
      rw [hfourier_sq (κ - ξ), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsh := coherent_weight_shift (k := κ) (η := κ - ξ) hκ_lt
      rw [sub_sub_cancel κ ξ] at hsh
      change w ξ * ((1 + ‖κ - ξ‖ ^ 2) ^ 2)⁻¹ ≤ (1 + 2 * π ^ 2) ^ 2
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hsh
    have hint_rhs : Integrable (fun ξ : Vec3 => ((L : ℝ) ^ 3)⁻¹ * (1 + 2 * π ^ 2) ^ 2 *
          ∑ m ∈ torusBallModes L,
            ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ))
              ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2) volume :=
      (integrable_finsetSum _ fun m _ => hgnorm_int.comp_sub_left _).const_mul _
    refine (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hpt_w ξ)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall fun _ => by positivity),
      integral_const_mul, integral_finsetSum _ fun m _ => hgnorm_int.comp_sub_left _]
    congr 1
    have hterm : ∀ m ∈ torusBallModes L,
        ∫ ξ : Vec3, ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ))
            ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2
          = (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2 := by
      intro m _
      rw [integral_sub_left_eq_self (fun η => ‖physFourierInt (fun y => (coherentErrorFn P t x y : ℂ)) η‖ ^ 2) volume,
        hplanch.2]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    unfold rhoMTorus torusBallModeCount
    ring
  -- Apply `ENNReal` Cauchy–Schwarz exactly as on `ℝ³`!
  have ha_meas : AEMeasurable (fun ξ : Vec3 => ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) volume :=
    (Real.continuous_sqrt.comp (Continuous.inv₀
      ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      fun ξ => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) 2).ne')).measurable.ennreal_ofReal.aemeasurable
  have hn_cont : Continuous (coherentErrorSymbolTorus L φ t x) := by
    have hrew : coherentErrorSymbolTorus L φ t x = fun ξ => ((L : ℝ) ^ 3)⁻¹ *
        ∑ m ∈ torusBallModes L, ((1 + ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ ^ 2) ^ 2)⁻¹ *
          ‖physFourierInt (fun y : Vec3 => (coherentErrorFn P t x y : ℂ)) ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2 := by
      funext ξ; unfold coherentErrorSymbolTorus; simp_rw [hfourier_sq]
    rw [hrew]
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)
    exact (Continuous.inv₀ ((continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2)).pow 2)
      fun ξ => (pow_pos (by positivity : (0 : ℝ) < 1 + ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ ^ 2) 2).ne').mul
        (hg_cont.comp (continuous_const.sub continuous_id))
  have hb_meas : AEMeasurable (fun ξ : Vec3 => ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))) volume :=
    (Real.continuous_sqrt.comp (((continuous_const.add (continuous_norm.pow 2)).pow 2).mul hn_cont)).measurable.ennreal_ofReal.aemeasurable
  have hn_nn : ∀ ξ : Vec3, 0 ≤ coherentErrorSymbolTorus L φ t x ξ := fun ξ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfactor : (fun ξ : Vec3 => ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbolTorus L φ t x ξ)))
      = fun ξ => ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
          (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹)) * ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))) := by
    funext ξ
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (hw_pos ξ).ne', one_mul]
  rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two ha_meas hb_meas
  have hA_sq : ∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ) = ENNReal.ofReal (π ^ 2) := by
    have hpt : (fun ξ : Vec3 => (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ))
        = fun ξ => ENNReal.ofReal ((w ξ)⁻¹) := by
      funext ξ
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.2 (hw_pos ξ).le)]
    rw [hpt]
    have hint_w : Integrable (fun ξ : Vec3 => (w ξ)⁻¹) volume := by
      have hrad : IntegrableOn (fun r : ℝ => r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) (Ioi 0) volume := by
        have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun s => (Real.arctan s - s / (1 + s ^ 2)) / 2)
            (r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) r := by
          intro r _
          have hden : 1 + r ^ 2 ≠ 0 := by positivity
          have h2 := (hasDerivAt_id' r).div ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_pow 2 r)) hden
          convert ((Real.hasDerivAt_arctan r).fun_sub h2).div_const 2 using 1
          simp only [zero_add]; field_simp [hden]; ring
        have hlim : Tendsto (fun s : ℝ => (Real.arctan s - s / (1 + s ^ 2)) / 2) atTop (nhds (π / 4)) := by
          have hrat : Tendsto (fun r : ℝ => r / (1 + r ^ 2)) atTop (nhds 0) := by
            refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; positivity
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
              rw [div_le_iff₀ (by positivity)]
              have : r⁻¹ * (1 + r ^ 2) = r⁻¹ + r := by field_simp [hr.ne']
              nlinarith [inv_pos.2 hr]
          simpa [sub_zero, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using
            ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub hrat).div_const 2
        exact integrableOn_Ioi_deriv_of_nonneg' hF (fun r _ => by positivity) hlim
      let g : ℝ → ℝ := fun r => ((1 + r ^ 2) ^ 2)⁻¹
      change Integrable (fun ξ : Vec3 => g ‖ξ‖) volume
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      simpa [g, finrank_euclideanSpace_fin] using hrad
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun _ => by positivity),
      coherent_weight_integral]
  have hB_sq : ∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))) ^ (2 : ℝ)
      ≤ ENNReal.ofReal ((rhoMTorus L / 2) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
    have hpt : (fun ξ : Vec3 => (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))) ^ (2 : ℝ))
        = fun ξ => ENNReal.ofReal (w ξ * coherentErrorSymbolTorus L φ t x ξ) := by
      funext ξ
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg (hw_pos ξ).le (hn_nn ξ))]
    rw [hpt]; exact hwn_le
  have hrho_nn : 0 ≤ rhoMTorus L := by unfold rhoMTorus; positivity
  have hE_nn : 0 ≤ ∫ y : Vec3, coherentErrorFn P t x y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcomb : ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((ENNReal.ofReal (π ^ 2)) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal ((rhoMTorus L / 2) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)) ^ (1 / (2 : ℝ)))
      = ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
          Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have hrad : π ^ 2 * (rhoMTorus L / 2 * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)
        = (rhoMTorus L / (π / 3)) * ((((2 * π) ^ 3 * (1 + 2 * π ^ 2)) ^ 2 / 48) * ∫ y : Vec3, coherentErrorFn P t x y ^ 2) := by
      field_simp [hpi.ne']; ring
    have hmid : Real.sqrt (((2 * π) ^ 3 * (1 + 2 * π ^ 2)) ^ 2 / 48)
        = (2 * π) ^ 3 * (1 + 2 * π ^ 2) / √48 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hmid]
    field_simp [hpi.ne']
  calc ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹)) * ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))
      ≤ ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt ((w ξ)⁻¹))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ ξ : Vec3, (ENNReal.ofReal (Real.sqrt (w ξ * coherentErrorSymbolTorus L φ t x ξ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hholder zero_le
    _ ≤ ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ((ENNReal.ofReal (π ^ 2)) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal ((rhoMTorus L / 2) * (1 + 2 * π ^ 2) ^ 2 * (2 * π) ^ 3 * ∫ y : Vec3, coherentErrorFn P t x y ^ 2)) ^ (1 / (2 : ℝ))) := by
        rw [hA_sq]; gcongr
    _ = ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
          Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)) := hcomb

/-- Pointwise coherent-state lower-symbol triangle bound on `𝕋_L` (`L > 2R`, Proposition 4.3(b) Step 2). -/
private lemma coherent_sym_bound_torus {L : ℕ} (hLpos : 0 < L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (hLR : 2 * R < (L : ℝ)) {t : ℝ} (htpos : 0 < t) (x ξ : Vec3) (j : Fin 3) :
    ‖torusModeEval L (coherentMulOp P (coherentState htpos x ξ j))‖
      ≤ φ x * Real.sqrt (coherentMainSymbolTorus L t j ξ) +
        Real.sqrt (coherentErrorSymbolTorus L φ t x ξ) := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  let fFn : Vec3 → Vec3C := fun y => (φ y : ℂ) • coherentStateFn t x ξ j y
  have hf_cont : Continuous fFn :=
    (Complex.continuous_ofReal.comp P.continuous).smul (by unfold coherentStateFn coherentPhi0; fun_prop)
  have hf1 : Integrable fFn volume := by
    refine (integrable_coherentStateFn htpos x ξ j).norm.const_mul (L₁ * (R + 1)) |>.mono'
      hf_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coherentProfile_sup_bound P y) (norm_nonneg _)
  have hf2 : MemLp fFn 2 volume := by
    refine ((memLp_coherentStateFn htpos x ξ j).norm.const_mul (L₁ * (R + 1))).mono'
      hf_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coherentProfile_sup_bound P y) (norm_nonneg _)
  have hf_eq : coherentMulOp P (coherentState htpos x ξ j) = hf2.toLp fFn := by
    apply Lp.ext
    filter_upwards [mulRealOpVec3_coeFn_ae _ _ _ (coherentState htpos x ξ j),
      (memLp_coherentStateFn htpos x ξ j).coeFn_toLp, hf2.coeFn_toLp] with y h1 h2 h3
    dsimp only [coherentMulOp]
    rw [h1, h3]
    change (φ y : ℂ) • ((memLp_coherentStateFn htpos x ξ j).toLp (coherentStateFn t x ξ j) : Vec3 → Vec3C) y = fFn y
    rw [h2]
  have hf_supp : ∀ y : Vec3, y ∉ openCube (0 : Vec3) (L : ℝ) → fFn y = 0 := by
    intro y hy
    have hgt : R < ‖y‖ := by
      by_contra hle; push Not at hle
      apply hy; intro i
      have hi : |y i| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i) hle
      have hlr := abs_le.1 hi
      have hz : (0 : Vec3) i = 0 := rfl
      change (0 : Vec3) i - (L : ℝ) / 2 < y i ∧ y i < (0 : Vec3) i + (L : ℝ) / 2
      rw [hz]
      exact ⟨by linarith, by linarith⟩
    simp [fFn, P.support_ball y hgt]
  rw [hf_eq]
  have hfour_split : ∀ κ : Vec3, vec3PhysFourierInt fFn κ =
      (φ x : ℂ) • vec3PhysFourierInt (coherentStateFn t x ξ j) κ +
      physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (κ - ξ) •
        vecToComplex 3 (polFrame ξ j) := by
    intro κ
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, vec3PhysFourierInt_apply,
      vec3PhysFourierInt_apply, smul_eq_mul, smul_eq_mul]
    unfold physFourierInt fFn coherentStateFn
    have hi1 : Integrable (fun y : Vec3 => Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) *
        ((φ x : ℂ) * (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ) *
          vecToComplex 3 (polFrame ξ j) i))) volume := by
      have h0 := (integrable_coherentStateFn htpos x ξ j).norm.const_mul |φ x|
      refine h0.mono' (Continuous.aestronglyMeasurable (by unfold coherentPhi0; fun_prop))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoord_le : ‖Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ) *
            vecToComplex 3 (polFrame ξ j) i‖ ≤ ‖coherentStateFn t x ξ j y‖ := by
        simpa [coherentStateFn, PiLp.smul_apply, smul_eq_mul] using
          PiLp.norm_apply_le (coherentStateFn t x ξ j y) i
      exact mul_le_mul_of_nonneg_left hcoord_le (abs_nonneg _)
    have hi2 : Integrable (fun y : Vec3 => Complex.exp (-Complex.I * (⟪κ - ξ, y⟫_ℝ : ℂ)) *
        (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ) * vecToComplex 3 (polFrame ξ j) i) volume := by
      have h0 := ((integrable_coherentPhi0_complex htpos).comp_sub_right x).norm.const_mul
        (2 * (L₁ * (R + 1)) * ‖vecToComplex 3 (polFrame ξ j) i‖)
      refine h0.mono' (Continuous.aestronglyMeasurable (by
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp
            ((P.continuous.sub continuous_const).mul ((continuous_coherentPhi0 t).comp
              (continuous_id.sub continuous_const))))).mul continuous_const))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hbd : |φ y - φ x| ≤ 2 * (L₁ * (R + 1)) := by
        linarith [abs_sub (φ y) (φ x), coherentProfile_sup_bound P y, coherentProfile_sup_bound P x]
      calc |φ y - φ x| * |coherentPhi0 t (y - x)| * ‖vecToComplex 3 (polFrame ξ j) i‖
          ≤ (2 * (L₁ * (R + 1))) * |coherentPhi0 t (y - x)| * ‖vecToComplex 3 (polFrame ξ j) i‖ := by gcongr
        _ = 2 * (L₁ * (R + 1)) * ‖vecToComplex 3 (polFrame ξ j) i‖ * |coherentPhi0 t (y - x)| := by ring
    rw [← integral_const_mul, ← integral_mul_const]
    have hi1' : Integrable (fun y : Vec3 => (φ x : ℂ) * (Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) *
        (Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * (coherentPhi0 t (y - x) : ℂ) *
          vecToComplex 3 (polFrame ξ j) i))) volume :=
      hi1.congr (Eventually.of_forall fun y => by ring)
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← integral_add hi1' hi2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hexp : Complex.exp (-Complex.I * (⟪κ - ξ, y⟫_ℝ : ℂ))
        = Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [inner_sub_left, Complex.ofReal_sub]; ring
    rw [hexp]
    push_cast; ring
  let v1 : EuclideanSpace ℂ (torusBallModes L × Fin 3) := (WithLp.equiv 2 _).symm fun p =>
    (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((φ x : ℂ) *
      (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1)
        (vec3PhysFourierInt (coherentStateFn t x ξ j) ((2 * π / (L : ℝ)) • intVec p.1.1))) p.2)
  let v2 : EuclideanSpace ℂ (torusBallModes L × Fin 3) := (WithLp.equiv 2 _).symm fun p =>
    (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      (transverseProjC ((2 * π / (L : ℝ)) • intVec p.1.1)
        (physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ))
          ((2 * π / (L : ℝ)) • intVec p.1.1 - ξ) • vecToComplex 3 (polFrame ξ j))) p.2
  have hnorm_sum : ‖torusModeEval L (hf2.toLp fFn)‖ = ‖v1 + v2‖ := by
    suffices hsq : ‖torusModeEval L (hf2.toLp fFn)‖ ^ 2 = ‖v1 + v2‖ ^ 2 by
      nlinarith [norm_nonneg (torusModeEval L (hf2.toLp fFn)), norm_nonneg (v1 + v2)]
    rw [norm_torusModeEval_sq_of_support hLpos hf1 hf2 hf_supp, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    have hterm : ∀ m : torusBallModes L,
        ∑ i : Fin 3, ‖(v1 + v2) (m, i)‖ ^ 2 =
          ((L : ℝ) ^ 3)⁻¹ *
            ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m.1)
              (vec3PhysFourierInt fFn ((2 * π / (L : ℝ)) • intVec m.1))‖ ^ 2 := by
      intro m
      set κ : Vec3 := (2 * π / (L : ℝ)) • intVec m.1
      have hpt_i : ∀ i : Fin 3, (v1 + v2) (m, i) =
          (((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (transverseProjC κ (vec3PhysFourierInt fFn κ)) i := by
        intro i
        rw [PiLp.add_apply, hfour_split κ, transverseProjC_add, transverseProjC_smul, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        simp only [v1, v2, WithLp.equiv_symm_apply]; ring
      simp_rw [hpt_i, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hLr_pos.le _), ← Finset.mul_sum, ← norm_sq_vecC]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLr_pos.le,
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr_pos.le]
      norm_cast
    simp_rw [hterm, ← Finset.mul_sum]
    exact (Finset.sum_coe_sort (torusBallModes L) (fun m =>
      ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m)
        (vec3PhysFourierInt fFn ((2 * π / (L : ℝ)) • intVec m))‖ ^ 2)).symm ▸ rfl
  have hv1 : ‖v1‖ = φ x * Real.sqrt (coherentMainSymbolTorus L t j ξ) := by
    suffices hsq : ‖v1‖ ^ 2 = (φ x) ^ 2 * coherentMainSymbolTorus L t j ξ by
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg v1), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (P.nonneg x)] at h1
      exact h1
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm : ∀ m : torusBallModes L,
        ∑ i : Fin 3, ‖v1 (m, i)‖ ^ 2 =
          ((L : ℝ) ^ 3)⁻¹ * (φ x) ^ 2 *
            (‖transverseProjC ((2 * π / (L : ℝ)) • intVec m.1) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
              ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
                ((2 * π / (L : ℝ)) • intVec m.1 - ξ)‖ ^ 2) := by
      intro m
      set κ : Vec3 := (2 * π / (L : ℝ)) • intVec m.1
      have hpt : ∀ i : Fin 3, ‖v1 (m, i)‖ ^ 2 =
          ((L : ℝ) ^ 3)⁻¹ * (φ x) ^ 2 *
            ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) (κ - ξ)‖ ^ 2 *
            ‖(transverseProjC κ (vecToComplex 3 (polFrame ξ j))) i‖ ^ 2 := by
        intro i
        change ‖(((L : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((φ x : ℂ) *
          (transverseProjC κ (vec3PhysFourierInt (coherentStateFn t x ξ j) κ)) i)‖ ^ 2 = _
        rw [vec3PhysFourierInt_coherentStateFn htpos x ξ j κ, transverseProjC_smul, PiLp.smul_apply, smul_eq_mul,
          norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          norm_cexp_neg_I_mul_ofReal, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hLr_pos.le _),
          Real.norm_of_nonneg (P.nonneg x), mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hLr_pos.le,
          show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr_pos.le]
        norm_cast; ring
      simp_rw [hpt, ← Finset.mul_sum, ← norm_sq_vecC]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    unfold coherentMainSymbolTorus
    have hsum_coe := Finset.sum_coe_sort (torusBallModes L) (fun m =>
      ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
        ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
          ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2)
    rw [hsum_coe]; ring
  have hv2 : ‖v2‖ ≤ Real.sqrt (coherentErrorSymbolTorus L φ t x ξ) := by
    suffices hsq : ‖v2‖ ^ 2 ≤ coherentErrorSymbolTorus L φ t x ξ by
      exact (Real.sqrt_sq (norm_nonneg v2)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm : ∀ m : torusBallModes L,
        ∑ i : Fin 3, ‖v2 (m, i)‖ ^ 2 ≤
          ((L : ℝ) ^ 3)⁻¹ *
            ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ))
              ((2 * π / (L : ℝ)) • intVec m.1 - ξ)‖ ^ 2 := by
      intro m
      set κ : Vec3 := (2 * π / (L : ℝ)) • intVec m.1
      have hpt : ∀ i : Fin 3, ‖v2 (m, i)‖ ^ 2 =
          ((L : ℝ) ^ 3)⁻¹ *
            ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) (κ - ξ)‖ ^ 2 *
            ‖(transverseProjC κ (vecToComplex 3 (polFrame ξ j))) i‖ ^ 2 := by
        intro i
        simp only [v2, WithLp.equiv_symm_apply, transverseProjC_smul, PiLp.smul_apply, smul_eq_mul]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hLr_pos.le _),
          mul_pow, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hLr_pos.le,
          show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr_pos.le]
        norm_cast; ring
      simp_rw [hpt, ← Finset.mul_sum, ← norm_sq_vecC]
      have hP1 : ‖transverseProjC κ (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
        have h1 := (norm_transverseProjC_le κ (vecToComplex 3 (polFrame ξ j))).trans
          (by rw [(vecToComplex 3).norm_map, norm_polFrame])
        nlinarith [norm_nonneg (transverseProjC κ (vecToComplex 3 (polFrame ξ j)))]
      exact mul_le_of_le_one_right (by positivity) hP1
    calc ∑ m : torusBallModes L, ∑ i : Fin 3, ‖v2 (m, i)‖ ^ 2
        ≤ ∑ m : torusBallModes L, ((L : ℝ) ^ 3)⁻¹ *
            ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ))
              ((2 * π / (L : ℝ)) • intVec m.1 - ξ)‖ ^ 2 := Finset.sum_le_sum fun m _ => hterm m
      _ = coherentErrorSymbolTorus L φ t x ξ := by
          rw [← Finset.mul_sum]; unfold coherentErrorSymbolTorus
          congr 1
          exact Finset.sum_coe_sort (torusBallModes L) (fun m =>
            ‖physFourierInt (fun y : Vec3 => (((φ y - φ x) * coherentPhi0 t (y - x) : ℝ) : ℂ))
              ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2)
  rw [hnorm_sum]
  exact (norm_add_le v1 v2).trans (by linarith)

private lemma coherent_main_lintegral_torus {L : ℕ} (hL4 : 4 ≤ L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t) :
    AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2))) coherentFrameMeasure ∧
    ∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2)) ∂coherentFrameMeasure
      = ENNReal.ofReal ((((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) *
          (∫ x : Vec3, φ x)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hm_j : ∀ j : Fin 3, Measurable (coherentMainSymbolTorus L t j) := fun j => by
    unfold coherentMainSymbolTorus
    refine measurable_const.mul (Finset.measurable_sum _ fun m _ => ?_)
    have h1 : Measurable (fun ξ : Vec3 =>
        ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2) :=
      (measurable_transverseProjC.comp
        (measurable_const.prodMk ((vecToComplex 3).continuous.measurable.comp (measurable_polFrame j)))).norm.pow_const 2
    have h2 : Continuous (fun ξ : Vec3 =>
        ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2) := by
      have : (fun ξ : Vec3 => ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
            ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2)
          = fun ξ => ((8 * π * t ^ 2) ^ ((3 : ℝ) / 4) *
            Real.exp (-t ^ 2 * ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ ^ 2)) ^ 2 := by
        funext ξ; rw [physFourierInt_coherentPhi0 htpos, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this]; fun_prop
    exact h1.mul h2.measurable
  have hmeas_main : AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2))) coherentFrameMeasure := by
    have hm1 : Measurable (fun a : (Vec3 × Vec3) × Fin 3 => φ a.1.1) :=
      P.continuous.measurable.comp (measurable_fst.comp measurable_fst)
    have hmj : ∀ j : Fin 3, Measurable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbolTorus L t j ξ)) := fun j =>
      Real.continuous_sqrt.measurable.comp (hm_j j)
    have hm2 : Measurable (fun p : Vec3 × Fin 3 => Real.sqrt (coherentMainSymbolTorus L t p.2 p.1)) := by
      have hrew : (fun p : Vec3 × Fin 3 => Real.sqrt (coherentMainSymbolTorus L t p.2 p.1)) =
          fun p => if p.2 = 0 then Real.sqrt (coherentMainSymbolTorus L t 0 p.1)
            else if p.2 = 1 then Real.sqrt (coherentMainSymbolTorus L t 1 p.1)
            else Real.sqrt (coherentMainSymbolTorus L t 2 p.1) := by
        funext ⟨ξ, j⟩; fin_cases j <;> rfl
      rw [hrew]
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ((hmj 0).comp measurable_fst)
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ((hmj 1).comp measurable_fst)
          ((hmj 2).comp measurable_fst))
    exact (hm1.mul (hm2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal.aemeasurable
  refine ⟨hmeas_main, ?_⟩
  have hmL_int : ∀ j : Fin 3, Integrable (fun ξ : Vec3 => Real.sqrt (coherentMainSymbolTorus L t j ξ)) volume := by
    intro j
    set A : ℝ := Real.sqrt ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2))
    have hdom : Integrable (fun ξ : Vec3 => (A * Real.exp (t ^ 2 * π ^ 2)) * Real.exp (-(t ^ 2 / 2) * ‖ξ‖ ^ 2)) volume :=
      (integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < t ^ 2 / 2)).const_mul _
    refine hdom.mono' (Real.continuous_sqrt.measurable.comp (hm_j j)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hcard : ((L : ℝ) ^ 3)⁻¹ * (torusBallModes L).card ≤ π / 2 := by
      have hrho := rhoMTorus_lt_pi hL4
      unfold rhoMTorus torusBallModeCount at hrho
      linarith [show ((L : ℝ) ^ 3)⁻¹ * (torusBallModes L).card = (2 * (torusBallModes L).card / (L : ℝ) ^ 3) / 2 by ring]
    have hle : coherentMainSymbolTorus L t j ξ ≤
        ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2)) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2) := by
      unfold coherentMainSymbolTorus
      have hterm : ∀ m ∈ torusBallModes L,
          ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
            ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2
          ≤ (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2) := by
        intro m hm
        have hP1 : ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 ≤ 1 := by
          have h1 := (norm_transverseProjC_le ((2 * π / (L : ℝ)) • intVec m)
            (vecToComplex 3 (polFrame ξ j))).trans (by rw [(vecToComplex 3).norm_map, norm_polFrame])
          nlinarith [norm_nonneg (transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j)))]
        have hphi : ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ))
              ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2
            = (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ ^ 2) := by
          rw [physFourierInt_coherentPhi0 htpos, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
          congr 2 <;> norm_num; ring
        rw [hphi]
        refine (mul_le_of_le_one_left (by positivity) hP1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
        have hκ_lt : ‖(2 * π / (L : ℝ)) • intVec m‖ < π := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 := mul_lt_mul_of_pos_left (mem_torusBallModes.1 hm).2 (show 0 < 2 * π / (L : ℝ) by positivity)
          have h2 : 2 * π / (L : ℝ) * ((L : ℝ) / 2) = π := by field_simp [hLr_pos.ne']
          rwa [h2] at h1
        have hge : max (‖ξ‖ - π) 0 ≤ ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ := by
          apply max_le _ (norm_nonneg _)
          have htri : ‖ξ‖ ≤ ‖(2 * π / (L : ℝ)) • intVec m‖ + ‖(2 * π / (L : ℝ)) • intVec m - ξ‖ := by
            calc ‖ξ‖ = ‖(2 * π / (L : ℝ)) • intVec m - ((2 * π / (L : ℝ)) • intVec m - ξ)‖ := by abel_nf
              _ ≤ _ := norm_sub_le _ _
          linarith
        have hsq := pow_le_pow_left₀ (le_max_right _ _) hge 2
        nlinarith [sq_pos_of_pos htpos]
      calc ((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L,
              ‖transverseProjC ((2 * π / (L : ℝ)) • intVec m) (vecToComplex 3 (polFrame ξ j))‖ ^ 2 *
                ‖physFourierInt (fun z : Vec3 => (coherentPhi0 t z : ℂ)) ((2 * π / (L : ℝ)) • intVec m - ξ)‖ ^ 2
          ≤ ((L : ℝ) ^ 3)⁻¹ * ∑ _m ∈ torusBallModes L,
              ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (((L : ℝ) ^ 3)⁻¹ * (torusBallModes L).card) *
              ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (π / 2) * ((8 * π * t ^ 2) ^ ((3 : ℝ) / 2) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    have hsq_b : ((π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2)) * Real.exp (-2 * t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)
        = (A * Real.exp (-t ^ 2 * (max (‖ξ‖ - π) 0) ^ 2)) ^ 2 := by
      have hA_sq : A ^ 2 = (π / 2) * (8 * π * t ^ 2) ^ ((3 : ℝ) / 2) := Real.sq_sqrt (by positivity)
      rw [mul_pow, hA_sq, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hsq_b] at hle
    have h1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    by_cases hξ : ‖ξ‖ ≤ π
    · rw [max_eq_right (by linarith), zero_pow two_ne_zero, mul_zero]
      nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) hξ 2]
    · push Not at hξ; rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (‖ξ‖ - 2 * π)]
  rw [lintegral_coherentFrameMeasure _ hmeas_main]
  have hsep : ∀ j : Fin 3,
      ∫⁻ x : Vec3, ∫⁻ ξ : Vec3, ENNReal.ofReal (φ x * Real.sqrt (coherentMainSymbolTorus L t j ξ))
        = ENNReal.ofReal (∫ x : Vec3, φ x) *
          ENNReal.ofReal (∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) := by
    intro j
    simp_rw [ENNReal.ofReal_mul (P.nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hmL_int j) (Eventually.of_forall fun _ => Real.sqrt_nonneg _),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal (coherentProfile_integrable P) (Eventually.of_forall P.nonneg)]
  simp_rw [hsep, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun _ => Real.sqrt_nonneg _)]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (((2 * π) ^ 3)⁻¹)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (integral_nonneg P.nonneg)]
  congr 1; ring

private lemma coherent_err_lintegral_torus {L : ℕ} (hL4 : 4 ≤ L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ a, ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2)) ∂coherentFrameMeasure
      ≤ ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hmeas_err : AEMeasurable (fun a : (Vec3 × Vec3) × Fin 3 =>
      ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2))) coherentFrameMeasure := by
    have hm_f : ∀ m : Fin 3 → ℤ, Measurable (fun p : Vec3 × Vec3 =>
        physFourierInt (fun y : Vec3 => (((φ y - φ p.1) * coherentPhi0 t (y - p.1) : ℝ) : ℂ))
          ((2 * π / (L : ℝ)) • intVec m - p.2)) := fun m => by
      have hcont : Continuous (fun q : (Vec3 × Vec3) × Vec3 =>
          Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec m - q.1.2, q.2⟫_ℝ : ℂ)) *
            (((φ q.2 - φ q.1.1) * coherentPhi0 t (q.2 - q.1.1) : ℝ) : ℂ)) := by
        have h1 : Continuous (fun q : (Vec3 × Vec3) × Vec3 =>
            Complex.exp (-Complex.I * (⟪(2 * π / (L : ℝ)) • intVec m - q.1.2, q.2⟫_ℝ : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_inner (𝕜 := ℝ)).comp
              ((continuous_const.sub (continuous_snd.comp continuous_fst)).prodMk continuous_snd))))
        have h2 : Continuous (fun q : (Vec3 × Vec3) × Vec3 =>
            (((φ q.2 - φ q.1.1) * coherentPhi0 t (q.2 - q.1.1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((P.continuous.comp continuous_snd).sub (P.continuous.comp (continuous_fst.comp continuous_fst))).mul
              ((continuous_coherentPhi0 t).comp (continuous_snd.sub (continuous_fst.comp continuous_fst))))
        exact h1.mul h2
      exact hcont.stronglyMeasurable.integral_prod_right.measurable
    have hm_n : Measurable (fun p : Vec3 × Vec3 => coherentErrorSymbolTorus L φ t p.1 p.2) := by
      unfold coherentErrorSymbolTorus
      exact measurable_const.mul (Finset.measurable_sum _ fun m _ => (hm_f m).norm.pow_const 2)
    exact (Real.continuous_sqrt.measurable.comp (hm_n.comp measurable_fst)).ennreal_ofReal.aemeasurable
  rw [lintegral_coherentFrameMeasure _ hmeas_err]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc,
    mul_comm (ENNReal.ofReal (((2 * π) ^ 3)⁻¹)), mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hslice : ∀ x : Vec3,
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t x ξ))
        ≤ ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) := by
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrew : (fun ξ : Vec3 => ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t x ξ)))
        = fun ξ => ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * Real.sqrt (coherentErrorSymbolTorus L φ t x ξ)) := by
      funext ξ; exact (ENNReal.ofReal_mul (by positivity)).symm
    rw [hrew]
    refine (coherentErrorSymbolTorus_integral_bound hL4 P ht x).trans ?_
    rw [← ENNReal.ofReal_mul (by have := P.L₁_nonneg; have := P.L₂_nonneg; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hL2 := (coherentErrorFn_L2_bound P ht x).2.2
    calc Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) * Real.sqrt (∫ y : Vec3, coherentErrorFn P t x y ^ 2)
        ≤ Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
            (53 * (L₁ * t + L₂ + L₁ / t) * (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)) :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = _ := by ring
  calc ENNReal.ofReal 3 * ∫⁻ x : Vec3,
          ENNReal.ofReal (((2 * π) ^ 3)⁻¹) * ∫⁻ ξ : Vec3, ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t x ξ))
      ≤ ENNReal.ofReal 3 * ∫⁻ x : Vec3,
          ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) * (53 * (L₁ * t + L₂ + L₁ / t))) *
          ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hslice) zero_le
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
          (53 * (L₁ * t + L₂ + L₁ / t))) *
          ∫⁻ x : Vec3, ENNReal.ofReal (if R + t ≤ ‖x‖ then Real.exp (-(‖x‖ - R) ^ 2 / (8 * t ^ 2)) else 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * ((1 + 2 * π ^ 2) / √48) *
          (53 * (L₁ * t + L₂ + L₁ / t))) * ENNReal.ofReal ((4 * π / 3 + 4 * π * 1160) * (R + t) ^ 3)) := by
        gcongr; exact coherent_spatial_tail_integral P.R_nonneg ht
    _ = ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) *
          (3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
          (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpi_lt : π < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
        have hsqrt48 : (69 / 10 : ℝ) ≤ √48 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hdiv : (1 + 2 * π ^ 2) / √48 ≤ (1 + 2 * (3.15 : ℝ) ^ 2) / (69 / 10 : ℝ) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hsqrt48
        have hconst_le : 3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160) ≤ coherentConst := by
          unfold coherentConst
          have h1 : 3 * ((1 + 2 * π ^ 2) / √48) * 53 ≤ 3 * ((1 + 2 * (3.15 : ℝ) ^ 2) / (69 / 10 : ℝ)) * 53 := by linarith
          have h4pi : 4 * π / 3 + 4 * π * 1160 ≤ 4 * 3.15 / 3 + 4 * 3.15 * 1160 := by linarith
          nlinarith [show (0 : ℝ) ≤ 4 * π / 3 + 4 * π * 1160 by positivity]
        have hfac_nn : 0 ≤ Real.sqrt (rhoMTorus L / (π / 3)) * ((R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
          have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg; positivity
        calc Real.sqrt (rhoMTorus L / (π / 3)) * (3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
                (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)
            = (3 * ((1 + 2 * π ^ 2) / √48) * 53 * (4 * π / 3 + 4 * π * 1160)) *
                (Real.sqrt (rhoMTorus L / (π / 3)) * ((R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))) := by ring
          _ ≤ coherentConst * (Real.sqrt (rhoMTorus L / (π / 3)) * ((R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))) :=
              mul_le_mul_of_nonneg_right hconst_le hfac_nn
          _ = _ := by ring

/-- Finite-`L` torus trace bound (`L > 2 R`, `L ≥ 4`) for `Π'_L ρ Π'_L` on the finite-dimensional
mode space `EuclideanSpace ℂ (torusBallModes L × Fin 3)` (Proposition 4.3(b) core). -/
theorem paperI_proposition_4_3_b_finiteL {L : ℕ} (hL4 : 4 ≤ L)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    (hLR : 2 * R < (L : ℝ)) {t : ℝ} (ht : 1 ≤ t)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let TLφ := (torusModeEval L).comp (coherentMulOp P)
    let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
    opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))
      ≤ ENNReal.ofReal ((((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) *
          (∫ x : Vec3, φ x) +
          Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  intro TLφ bL
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hLpos : 0 < L := by omega
  have hframe_le := opTrace_opSqrt_comp_adjoint_le_lintegral (μ := coherentFrameMeasure) b bL
    (fun a => coherentState htpos a.1.1 a.1.2 a.2)
    (fun a => norm_coherentState htpos a.1.1 a.1.2 a.2)
    (aemeasurable_inner_coherentState htpos) (coherentState_parseval htpos) TLφ
    (U := fun a => φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2) +
      Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2))
    (fun a => by
      rw [show TLφ (coherentState htpos a.1.1 a.1.2 a.2) =
        torusModeEval L (coherentMulOp P (coherentState htpos a.1.1 a.1.2 a.2)) from
        ContinuousLinearMap.comp_apply _ _ _]
      exact coherent_sym_bound_torus hLpos P hLR htpos a.1.1 a.1.2 a.2)
  have hmain := coherent_main_lintegral_torus hL4 P ht
  have herr_L := coherent_err_lintegral_torus hL4 P ht
  calc opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))
      ≤ ∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2) +
          Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2)) ∂coherentFrameMeasure := hframe_le
    _ = ∫⁻ a, (ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2)) +
          ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2))) ∂coherentFrameMeasure :=
        lintegral_congr fun a =>
          ENNReal.ofReal_add (mul_nonneg (P.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = (∫⁻ a, ENNReal.ofReal (φ a.1.1 * Real.sqrt (coherentMainSymbolTorus L t a.2 a.1.2)) ∂coherentFrameMeasure) +
        (∫⁻ a, ENNReal.ofReal (Real.sqrt (coherentErrorSymbolTorus L φ t a.1.1 a.1.2)) ∂coherentFrameMeasure) :=
        lintegral_add_left' hmain.1 _
    _ ≤ ENNReal.ofReal ((((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) *
          (∫ x : Vec3, φ x)) +
        ENNReal.ofReal (Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
        rw [hmain.2]; exact add_le_add le_rfl herr_L
    _ = ENNReal.ofReal ((((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) *
          (∫ x : Vec3, φ x) +
          Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) :=
        (ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _)) (integral_nonneg P.nonneg))
          (by have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg; have := coherentConst_pos; positivity)).symm

/-- **Proposition 4.3(b) (`prop:coherent` on `𝕋_L`, `L → ∞`)**:
For every `CoherentProfile φ R L₁ L₂` and every `t ≥ 1`, the limit superior as `L → ∞` of
`Tr((Π'_L ρ Π'_L)^{1/2})` satisfies the exact same bound as Proposition 4.3(a). -/
theorem paperI_proposition_4_3_b {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂)
    {t : ℝ} (ht : 1 ≤ t) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    Filter.limsup (fun L : ℕ =>
      let TLφ := (torusModeEval L).comp (coherentMulOp P)
      let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
      opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop
      ≤ ENNReal.ofReal ((π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
          coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  let U : ℕ → ℝ := fun L =>
    (((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ)) *
      (∫ x : Vec3, φ x) +
      Real.sqrt (rhoMTorus L / (π / 3)) * coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)
  let Ulim : ℝ :=
    (((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ)) *
      (∫ x : Vec3, φ x) +
      coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)
  have hU_tend : Tendsto U atTop (nhds Ulim) := by
    have hsum : Tendsto (fun L : ℕ => ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbolTorus L t j ξ))
        atTop (nhds (∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ))) :=
      tendsto_finsetSum Finset.univ fun j _ => tendsto_integral_sqrt_coherentMainSymbolTorus ht j
    have h1 := (hsum.const_mul (((2 * π) ^ 3)⁻¹)).mul_const (∫ x : Vec3, φ x)
    have hrho_div : Tendsto (fun L : ℕ => rhoMTorus L / (π / 3)) atTop (nhds 1) := by
      have h := rhoMTorus_tendsto.div_const (π / 3)
      rwa [div_self (by positivity : π / 3 ≠ 0)] at h
    have h2 : Tendsto (fun L : ℕ => Real.sqrt (rhoMTorus L / (π / 3)) *
          coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))
        atTop (nhds (coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t))) := by
      have h := ((Real.continuous_sqrt.tendsto 1).comp hrho_div).mul_const coherentConst
        |>.mul_const ((R + t) ^ 3) |>.mul_const (L₁ * t + L₂ + L₁ / t)
      rwa [Real.sqrt_one, one_mul] at h
    exact h1.add h2
  have hU_enn : Tendsto (fun L : ℕ => ENNReal.ofReal (U L)) atTop (nhds (ENNReal.ofReal Ulim)) :=
    (ENNReal.continuous_ofReal.tendsto Ulim).comp hU_tend
  have hev_le : ∀ᶠ L : ℕ in atTop,
      (let TLφ := (torusModeEval L).comp (coherentMulOp P)
       let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
       opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) ≤ ENNReal.ofReal (U L) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
    filter_upwards [eventually_ge_atTop (max 4 N)] with L hL
    have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL
    have hLN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hL
    exact paperI_proposition_4_3_b_finiteL hL4 P (lt_of_lt_of_le hN hLN) ht b
  have hlimsup_le : Filter.limsup (fun L : ℕ =>
      let TLφ := (torusModeEval L).comp (coherentMulOp P)
      let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
      opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop ≤ ENNReal.ofReal Ulim := by
    refine (Filter.limsup_le_limsup hev_le).trans_eq hU_enn.limsup_eq
  refine hlimsup_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmain := coherentMainSymbol_integral_bound ht
  have hint_nn : 0 ≤ ∫ x : Vec3, φ x := integral_nonneg P.nonneg
  have h3_le : (3 : ℝ) / t ≤ coherentConst / t :=
    div_le_div_of_nonneg_right (by unfold coherentConst; norm_num) htpos.le
  have hle : ((2 * π) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ ξ : Vec3, Real.sqrt (coherentMainSymbol t j ξ) ≤
      (π / 3) * (1 + coherentConst / t) :=
    hmain.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  dsimp only [Ulim]
  nlinarith

end Proposition4_3_b

/-! ### Section 6: Rescaled Profiles (Remark 4.4) and `C^{1,1}` Minimizer Rate (Remark 4.5) -/

section Remarks4_4_and_4_5

/-- Pointwise-equal transport of a `CoherentProfile`. -/
def coherentProfile_congr {φ₁ φ₂ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ₁ R L₁ L₂)
    (heq : ∀ x, φ₁ x = φ₂ x) : CoherentProfile φ₂ R L₁ L₂ := by
  have hfun : φ₁ = φ₂ := funext heq
  exact hfun ▸ P

/-- Nonnegative scalar multiplication of a `CoherentProfile`. -/
def coherentProfile_const_mul {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    {c : ℝ} (hc : 0 ≤ c) : CoherentProfile (fun x => c * u x) Ru (c * L1u) (c * L2u) where
  R_nonneg := P.R_nonneg
  L₁_nonneg := mul_nonneg hc P.L₁_nonneg
  L₂_nonneg := mul_nonneg hc P.L₂_nonneg
  nonneg := fun x => mul_nonneg hc (P.nonneg x)
  continuous := continuous_const.mul P.continuous
  support_ball := fun x hx => by rw [P.support_ball x hx, mul_zero]
  lipschitz := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.lipschitz x y) hc
  grad := fun y => c • P.grad y
  grad_meas := P.grad_meas.const_smul c
  grad_bound := fun y => by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (P.grad_bound y) hc
  grad_support := fun y hy => by rw [P.grad_support y hy, smul_zero]
  lap := fun y => c * P.lap y
  lap_meas := P.lap_meas.const_mul c
  lap_bound := fun y => by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (P.lap_bound y) hc
  lap_support := fun y hy => by rw [P.lap_support y hy, mul_zero]
  fourier_lap := fun {t} ht x k => by
    dsimp only
    have h1 : physFourierInt (fun y : Vec3 => (((c * u y - c * u x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) k
        = (c : ℂ) * physFourierInt (fun y : Vec3 => (((u y - u x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) k := by
      unfold physFourierInt
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      push_cast; ring
    have h2 : physFourierInt (fun y : Vec3 =>
          (((c * u y - c * u x) * coherentPhi0 t (y - x) -
            (c * P.lap y * coherentPhi0 t (y - x) + 2 * ⟪c • P.grad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
              (c * u y - c * u x) * lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) k
        = (c : ℂ) * physFourierInt (fun y : Vec3 =>
          (((u y - u x) * coherentPhi0 t (y - x) -
            (P.lap y * coherentPhi0 t (y - x) + 2 * ⟪P.grad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
              (u y - u x) * lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) k := by
      unfold physFourierInt
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [real_inner_smul_left]; push_cast; ring
    rw [h1, h2, ← mul_assoc, mul_comm (((1 + ‖k‖ ^ 2 : ℝ) : ℂ)) (c : ℂ), mul_assoc, P.fourier_lap ht x k]

/-- Exact `L¹` scaling of the `L²`-normalized dilation `φ_R(x) = R^{-3/2} u(x / R)`. -/
lemma integral_coherentProfile_rescale (u : Vec3 → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x) = R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, u x := by
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3)) u R⁻¹ (hR := inv_nonneg.2 hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]
  norm_num

/-- Explicit profile-dependent constant `C_u` of Remark 4.4 (`rem:coherent`). -/
def coherentRescaleConst (u : Vec3 → ℝ) (Ru L1u L2u : ℝ) : ℝ :=
  (3 / π) * coherentConst * (Ru + 2) ^ 3 * (2 * L1u + L2u) / (∫ x : Vec3, u x)

lemma coherentRescaleConst_nonneg {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) :
    0 ≤ coherentRescaleConst u Ru L1u L2u := by
  unfold coherentRescaleConst
  have := P.R_nonneg; have := P.L₁_nonneg; have := P.L₂_nonneg
  have := pi_pos; have := coherentConst_pos
  positivity

private lemma remark_4_4_rhs_le {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) {R t : ℝ} (hR : 1 ≤ R) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * R) :
    (π / 3) * (1 + coherentConst / t) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) +
        coherentConst * (R * Ru + t) ^ 3 *
          (R ^ (-(5 : ℝ) / 2) * L1u * t + R ^ (-(7 : ℝ) / 2) * L2u + R ^ (-(5 : ℝ) / 2) * L1u / t)
      ≤ (π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) *
          (1 + coherentConst / t + coherentRescaleConst u Ru L1u L2u * (t / R)) := by
  have hRpos : 0 < R := by linarith
  have htpos : 0 < t := by linarith
  have hpi := pi_pos
  have hRu := P.R_nonneg
  have hL1 := P.L₁_nonneg
  have hL2 := P.L₂_nonneg
  have hI_eq := integral_coherentProfile_rescale u hRpos
  have hcube : (R * Ru + t) ^ 3 ≤ (Ru + 2) ^ 3 * R ^ 3 := by
    have h1 : R * Ru + t ≤ (Ru + 2) * R := by linarith
    have h0 : 0 ≤ R * Ru + t := by positivity
    calc (R * Ru + t) ^ 3 ≤ ((Ru + 2) * R) ^ 3 := pow_le_pow_left₀ h0 h1 3
      _ = (Ru + 2) ^ 3 * R ^ 3 := mul_pow _ _ _
  have hR52 : R ^ (-(5 : ℝ) / 2) = R ^ (-(3 : ℝ) / 2) * R⁻¹ := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos]; norm_num
  have hR72 : R ^ (-(7 : ℝ) / 2) = R ^ (-(3 : ℝ) / 2) * R⁻¹ * R⁻¹ := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]; norm_num
  have hderiv : R ^ (-(5 : ℝ) / 2) * L1u * t + R ^ (-(7 : ℝ) / 2) * L2u + R ^ (-(5 : ℝ) / 2) * L1u / t
      ≤ R ^ (-(3 : ℝ) / 2) * (t / R) * (2 * L1u + L2u) := by
    rw [hR52, hR72]
    have hinvR : R⁻¹ ≤ t := (inv_le_one_of_one_le₀ hR).trans ht1
    have hinvt : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht1).trans ht1
    have ht1_le : R ^ (-(3 : ℝ) / 2) * R⁻¹ * L1u * t = R ^ (-(3 : ℝ) / 2) * (t / R) * L1u := by
      rw [div_eq_mul_inv]; ring
    have ht2_le : R ^ (-(3 : ℝ) / 2) * R⁻¹ * R⁻¹ * L2u ≤ R ^ (-(3 : ℝ) / 2) * (t / R) * L2u := by
      have h1 : R⁻¹ * R⁻¹ ≤ t / R := by
        rw [div_eq_mul_inv, mul_comm t R⁻¹]
        exact mul_le_mul_of_nonneg_left hinvR (inv_nonneg.2 hRpos.le)
      calc R ^ (-(3 : ℝ) / 2) * R⁻¹ * R⁻¹ * L2u
          = (R ^ (-(3 : ℝ) / 2) * L2u) * (R⁻¹ * R⁻¹) := by ring
        _ ≤ (R ^ (-(3 : ℝ) / 2) * L2u) * (t / R) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = R ^ (-(3 : ℝ) / 2) * (t / R) * L2u := by ring
    have ht3_le : R ^ (-(3 : ℝ) / 2) * R⁻¹ * L1u / t ≤ R ^ (-(3 : ℝ) / 2) * (t / R) * L1u := by
      have h1 : R⁻¹ * t⁻¹ ≤ t / R := by
        rw [div_eq_mul_inv, mul_comm t R⁻¹]
        exact mul_le_mul_of_nonneg_left hinvt (inv_nonneg.2 hRpos.le)
      calc R ^ (-(3 : ℝ) / 2) * R⁻¹ * L1u / t
          = (R ^ (-(3 : ℝ) / 2) * L1u) * (R⁻¹ * t⁻¹) := by rw [div_eq_mul_inv]; ring
        _ ≤ (R ^ (-(3 : ℝ) / 2) * L1u) * (t / R) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = R ^ (-(3 : ℝ) / 2) * (t / R) * L1u := by ring
    linarith
  have hR3_mul : R ^ 3 * R ^ (-(3 : ℝ) / 2) = R ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hRpos]; norm_num
  have herr_le : coherentConst * (R * Ru + t) ^ 3 *
        (R ^ (-(5 : ℝ) / 2) * L1u * t + R ^ (-(7 : ℝ) / 2) * L2u + R ^ (-(5 : ℝ) / 2) * L1u / t)
      ≤ (π / 3) * (R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, u x) *
          (coherentRescaleConst u Ru L1u L2u * (t / R)) := by
    have hcc := coherentConst_pos
    have hstep1 : coherentConst * (R * Ru + t) ^ 3 *
          (R ^ (-(5 : ℝ) / 2) * L1u * t + R ^ (-(7 : ℝ) / 2) * L2u + R ^ (-(5 : ℝ) / 2) * L1u / t)
        ≤ coherentConst * ((Ru + 2) ^ 3 * R ^ 3) * (R ^ (-(3 : ℝ) / 2) * (t / R) * (2 * L1u + L2u)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hcube hcc.le) hderiv (by positivity) (by positivity)
    refine hstep1.trans_eq ?_
    unfold coherentRescaleConst
    calc coherentConst * ((Ru + 2) ^ 3 * R ^ 3) * (R ^ (-(3 : ℝ) / 2) * (t / R) * (2 * L1u + L2u))
        = coherentConst * (Ru + 2) ^ 3 * (2 * L1u + L2u) * (R ^ 3 * R ^ (-(3 : ℝ) / 2)) * (t / R) := by ring
      _ = coherentConst * (Ru + 2) ^ 3 * (2 * L1u + L2u) * R ^ ((3 : ℝ) / 2) * (t / R) := by rw [hR3_mul]
      _ = (π / 3) * (R ^ ((3 : ℝ) / 2) * ∫ x : Vec3, u x) *
            ((3 / π) * coherentConst * (Ru + 2) ^ 3 * (2 * L1u + L2u) / (∫ x : Vec3, u x) * (t / R)) := by
          field_simp [hpi.ne', hIu.ne']
  rw [hI_eq]
  linarith

/-- **Remark 4.4 (`rem:coherent`, on `ℝ³`)**:
for any `CoherentProfile u Ru L1u L2u` with `∫ u > 0`, `R ≥ 1`, and `1 ≤ t ≤ 2 R`,
the rescaled profile `φ_R(x) = R^{-3/2} u(x / R)` satisfies
`Tr((Π' M_{φ_R²} Π')^{1/2}) ≤ (π / 3) ‖φ_R‖₁ (1 + C_coh / t + C_u t / R)`. -/
theorem paperI_remark_4_4_a {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) {R t : ℝ} (hR : 1 ≤ R) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale P (by linarith : 0 < R)
    opTrace b (opSqrt (bandProjR3.comp (((coherentMulOp PR).comp (coherentMulOp PR)).comp bandProjR3)))
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) *
          (1 + coherentConst / t + coherentRescaleConst u Ru L1u L2u * (t / R))) := by
  intro PR
  exact (paperI_proposition_4_3_a PR ht1 b).trans
    (ENNReal.ofReal_le_ofReal (remark_4_4_rhs_le P hIu hR ht1 ht2))

/-- **Remark 4.4 (`rem:coherent`, on `𝕋_L`, `L → ∞`)**:
identical relative-error bound for the torus `limsup` as `L → ∞`. -/
theorem paperI_remark_4_4_b {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) {R t : ℝ} (hR : 1 ≤ R) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale P (by linarith : 0 < R)
    Filter.limsup (fun L : ℕ =>
      let TLφ := (torusModeEval L).comp (coherentMulOp PR)
      let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
      opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) *
          (1 + coherentConst / t + coherentRescaleConst u Ru L1u L2u * (t / R))) := by
  intro PR
  exact (paperI_proposition_4_3_b PR ht1 b).trans
    (ENNReal.ofReal_le_ofReal (remark_4_4_rhs_le P hIu hR ht1 ht2))

private lemma ceil_sqrt_bounds {R : ℝ} (hR : 1 ≤ R) :
    (1 : ℝ) ≤ (Nat.ceil (Real.sqrt R) : ℝ) ∧
    (Nat.ceil (Real.sqrt R) : ℝ) ≤ 2 * Real.sqrt R ∧
    (Nat.ceil (Real.sqrt R) : ℝ) ≤ 2 * R := by
  have hsqrt_ge : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 hR
  have hceil_ge : Real.sqrt R ≤ (Nat.ceil (Real.sqrt R) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil (Real.sqrt R) : ℝ) < Real.sqrt R + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg R)
  have hsqrt_le : Real.sqrt R ≤ R := by
    nlinarith [Real.sq_sqrt (show 0 ≤ R by linarith)]
  exact ⟨hsqrt_ge.trans hceil_ge, by linarith, by linarith⟩

/-- **Remark 4.4 (`rem:coherent`, `t = ⌈√R⌉` rate on `ℝ³`)**:
for `R ≥ 1`, `Tr((Π' M_{φ_R²} Π')^{1/2}) ≤ (π / 3) ‖φ_R‖₁ (1 + (C_coh + 2 C_u) / √R)`. -/
theorem paperI_remark_4_4_rate_a {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale P (by linarith : 0 < R)
    opTrace b (opSqrt (bandProjR3.comp (((coherentMulOp PR).comp (coherentMulOp PR)).comp bandProjR3)))
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) *
          (1 + (coherentConst + 2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R)) := by
  intro PR
  set t : ℝ := (Nat.ceil (Real.sqrt R) : ℝ)
  obtain ⟨ht1, ht_sqrt, ht2⟩ := ceil_sqrt_bounds hR
  refine (paperI_remark_4_4_a P hIu hR ht1 ht2 b).trans (ENNReal.ofReal_le_ofReal ?_)
  have hRpos : 0 < R := by linarith
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  have hI_nn : 0 ≤ ∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x) := by
    rw [integral_coherentProfile_rescale u hRpos]; positivity
  have h1 : coherentConst / t ≤ coherentConst / Real.sqrt R :=
    div_le_div_of_nonneg_left coherentConst_pos.le hsqrt_pos (Nat.le_ceil _)
  have h2 : coherentRescaleConst u Ru L1u L2u * (t / R) ≤
      (2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R := by
    have hdiv : t / R ≤ 2 / Real.sqrt R := by
      calc t / R ≤ (2 * Real.sqrt R) / R := div_le_div_of_nonneg_right ht_sqrt hRpos.le
        _ = 2 / Real.sqrt R := by
            have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
            field_simp [hRpos.ne', hsqrt_pos.ne']; linarith
    calc coherentRescaleConst u Ru L1u L2u * (t / R)
        ≤ coherentRescaleConst u Ru L1u L2u * (2 / Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hdiv (coherentRescaleConst_nonneg P hIu)
      _ = (2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R := by ring
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hI_nn)
  rw [add_div]
  linarith

/-- **Remark 4.4 (`rem:coherent`, `t = ⌈√R⌉` rate on `𝕋_L`, `L → ∞`)**:
for `R ≥ 1`, `limsup_{L → ∞} Tr((Π'_L M_{φ_R²} Π'_L)^{1/2}) ≤ (π / 3) ‖φ_R‖₁ (1 + (C_coh + 2 C_u) / √R)`. -/
theorem paperI_remark_4_4_rate_b {u : Vec3 → ℝ} {Ru L1u L2u : ℝ} (P : CoherentProfile u Ru L1u L2u)
    (hIu : 0 < ∫ x : Vec3, u x) {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale P (by linarith : 0 < R)
    Filter.limsup (fun L : ℕ =>
      let TLφ := (torusModeEval L).comp (coherentMulOp PR)
      let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
      opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x)) *
          (1 + (coherentConst + 2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R)) := by
  intro PR
  set t : ℝ := (Nat.ceil (Real.sqrt R) : ℝ)
  obtain ⟨ht1, ht_sqrt, ht2⟩ := ceil_sqrt_bounds hR
  refine (paperI_remark_4_4_b P hIu hR ht1 ht2 b).trans (ENNReal.ofReal_le_ofReal ?_)
  have hRpos : 0 < R := by linarith
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  have hI_nn : 0 ≤ ∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * u (R⁻¹ • x) := by
    rw [integral_coherentProfile_rescale u hRpos]; positivity
  have h1 : coherentConst / t ≤ coherentConst / Real.sqrt R :=
    div_le_div_of_nonneg_left coherentConst_pos.le hsqrt_pos (Nat.le_ceil _)
  have h2 : coherentRescaleConst u Ru L1u L2u * (t / R) ≤
      (2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R := by
    have hdiv : t / R ≤ 2 / Real.sqrt R := by
      calc t / R ≤ (2 * Real.sqrt R) / R := div_le_div_of_nonneg_right ht_sqrt hRpos.le
        _ = 2 / Real.sqrt R := by
            have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
            field_simp [hRpos.ne', hsqrt_pos.ne']; linarith
    calc coherentRescaleConst u Ru L1u L2u * (t / R)
        ≤ coherentRescaleConst u Ru L1u L2u * (2 / Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hdiv (coherentRescaleConst_nonneg P hIu)
      _ = (2 * coherentRescaleConst u Ru L1u L2u) / Real.sqrt R := by ring
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hI_nn)
  rw [add_div]
  linarith

/-! #### Remark 4.5 (`rem:upper-rate`): `CoherentProfile` for `uRad` and `uStar` -/

/-- Explicit derivative of `uRadSlope` on `(0, x1Root)`. -/
private def uRadSlopeDeriv (r : ℝ) : ℝ :=
  (r ^ 2 * Real.sin r + 3 * r * Real.cos r - 3 * Real.sin r) / (r ^ 4 * Real.cos x1Root)

/-- Weak diagonal second derivative `∂_i (gradURad · i)` on `0 < ‖y‖ < x1Root`, extended by `0`. -/
private def partialGradURad (i : Fin 3) (y : Vec3) : ℝ :=
  if 0 < ‖y‖ ∧ ‖y‖ < x1Root then
    uRadSlope ‖y‖ + uRadSlopeDeriv ‖y‖ * (y i) ^ 2 / ‖y‖
  else 0

/-- Weak Laplacian of `uRad`: `1 - uRad y` on `‖y‖ ≤ x1Root`, `0` outside (`-Δ u + 1 = u`). -/
def lapURad (y : Vec3) : ℝ :=
  if ‖y‖ ≤ x1Root then 1 - uRad y else 0

private lemma abs_sin_sub_mul_cos_le' {r : ℝ} (hr : 0 ≤ r) :
    |Real.sin r - r * Real.cos r| ≤ r ^ 3 / 2 := by
  have hcos_lo : 1 - r ^ 2 / 2 ≤ Real.cos r := by
    have h := cosPoly_even_le_cos 0 hr
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl] at h
    simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h; linarith
  have hsin_lo : r - r ^ 3 / 6 ≤ Real.sin r := by
    have h := sinPoly_even_le_sin 0 hr
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl] at h
    simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h; linarith
  have hsin_hi : Real.sin r ≤ r := Real.sin_le hr
  have hcos_hi : Real.cos r ≤ 1 := Real.cos_le_one r
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg hr 3]

private lemma abs_uRadSlope_le (r : ℝ) (hr : 0 ≤ r) :
    |uRadSlope r| ≤ 1 / (2 * |Real.cos x1Root|) := by
  have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
  unfold uRadSlope
  split_ifs with hle h0
  · rw [abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hrpos 3)]
    calc |Real.sin r - r * Real.cos r| / (r ^ 3 * |Real.cos x1Root|)
        ≤ (r ^ 3 / 2) / (r ^ 3 * |Real.cos x1Root|) :=
          div_le_div_of_nonneg_right (abs_sin_sub_mul_cos_le' hr) (by positivity)
      _ = 1 / (2 * |Real.cos x1Root|) := by field_simp [(pow_pos hrpos 3).ne', habs_pos.ne']
  · rw [abs_zero]; positivity

private lemma abs_uRadSlopeDeriv_le {r : ℝ} (hr : 0 < r) :
    |uRadSlopeDeriv r| ≤ r / (2 * |Real.cos x1Root|) := by
  have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
  let f : ℝ → ℝ := fun t => t ^ 2 * Real.sin t + 3 * t * Real.cos t - 3 * Real.sin t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-t * (Real.sin t - t * Real.cos t)) t := fun t => by
    have h1 := (hasDerivAt_pow 2 t).mul (hasDerivAt_sin t)
    have h2 := ((hasDerivAt_id' t).const_mul 3).mul (hasDerivAt_cos t)
    have h3 := (hasDerivAt_sin t).const_mul 3
    refine ((h1.add h2).sub h3).congr_deriv ?_; ring
  have hf_bd : ∀ t ∈ Set.Icc (0 : ℝ) r, ‖deriv f t‖ ≤ r ^ 4 / 2 := fun t ht => by
    rw [(hf_deriv t).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht.1]
    have h1 := abs_sin_sub_mul_cos_le' ht.1
    have h2 : t * (t ^ 3 / 2) = t ^ 4 / 2 := by ring
    have h3 : t ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ ht.1 ht.2 4
    calc t * |Real.sin t - t * Real.cos t| ≤ t * (t ^ 3 / 2) := mul_le_mul_of_nonneg_left h1 ht.1
      _ = t ^ 4 / 2 := h2
      _ ≤ r ^ 4 / 2 := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.Icc 0 r)
    (fun t _ => (hf_deriv t).differentiableAt) hf_bd (convex_Icc 0 r)
    (Set.left_mem_Icc.2 hr.le) (Set.right_mem_Icc.2 hr.le)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr] at hmvt
  unfold uRadSlopeDeriv
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hr 4)]
  calc |f r| / (r ^ 4 * |Real.cos x1Root|)
      ≤ (r ^ 4 / 2 * r) / (r ^ 4 * |Real.cos x1Root|) :=
        div_le_div_of_nonneg_right hmvt (by positivity)
    _ = r / (2 * |Real.cos x1Root|) := by field_simp [(pow_pos hr 4).ne', habs_pos.ne']

private lemma abs_partialGradURad_le (i : Fin 3) (y : Vec3) :
    |partialGradURad i y| ≤ (1 + x1Root ^ 2) / (2 * |Real.cos x1Root|) := by
  have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
  unfold partialGradURad
  split_ifs with h
  · rcases h with ⟨hpos, hlt⟩
    have hcoord : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [norm_sq_vec]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 := abs_uRadSlope_le ‖y‖ hpos.le
    have h2 : |uRadSlopeDeriv ‖y‖ * (y i) ^ 2 / ‖y‖| ≤ x1Root ^ 2 / (2 * |Real.cos x1Root|) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y i)), abs_of_pos hpos]
      have hsd := abs_uRadSlopeDeriv_le hpos
      have hy_sq : ‖y‖ ^ 2 ≤ x1Root ^ 2 := pow_le_pow_left₀ hpos.le hlt.le 2
      calc |uRadSlopeDeriv ‖y‖| * (y i) ^ 2 / ‖y‖
          ≤ (‖y‖ / (2 * |Real.cos x1Root|)) * ‖y‖ ^ 2 / ‖y‖ := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul hsd hcoord (sq_nonneg _) (by positivity)) hpos.le
        _ = ‖y‖ ^ 2 / (2 * |Real.cos x1Root|) := by field_simp [hpos.ne', habs_pos.ne']
        _ ≤ x1Root ^ 2 / (2 * |Real.cos x1Root|) := div_le_div_of_nonneg_right hy_sq (by positivity)
    calc |uRadSlope ‖y‖ + uRadSlopeDeriv ‖y‖ * (y i) ^ 2 / ‖y‖|
        ≤ |uRadSlope ‖y‖| + |uRadSlopeDeriv ‖y‖ * (y i) ^ 2 / ‖y‖| := abs_add_le _ _
      _ ≤ 1 / (2 * |Real.cos x1Root|) + x1Root ^ 2 / (2 * |Real.cos x1Root|) := add_le_add h1 h2
      _ = (1 + x1Root ^ 2) / (2 * |Real.cos x1Root|) := by ring
  · rw [abs_zero]; positivity

private lemma hasDerivAt_uRadSlope_formula {r : ℝ} (hr0 : 0 < r) (hr1 : r < x1Root) :
    HasDerivAt uRadSlope (uRadSlopeDeriv r) r := by
  have hev : uRadSlope =ᶠ[nhds r] fun t => (Real.sin t - t * Real.cos t) / (t ^ 3 * Real.cos x1Root) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with t ⟨ht0, ht1⟩
    unfold uRadSlope
    simp only [abs_of_pos ht0, ht1.le, ↓reduceIte, ht0.ne']
  have hnum : HasDerivAt (fun t : ℝ => Real.sin t - t * Real.cos t) (r * Real.sin r) r := by
    have h := (hasDerivAt_sin r).fun_sub ((hasDerivAt_id' r).fun_mul (hasDerivAt_cos r))
    convert h using 1; ring
  have hden : HasDerivAt (fun t : ℝ => t ^ 3 * Real.cos x1Root) (3 * r ^ 2 * Real.cos x1Root) r := by
    have h := (hasDerivAt_pow 3 r).mul_const (Real.cos x1Root)
    convert h using 1
  have hd := hnum.div hden (mul_ne_zero (pow_ne_zero 3 hr0.ne') x1Root_cos_neg.ne)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold uRadSlopeDeriv
  field_simp [hr0.ne', x1Root_cos_neg.ne]; ring

private lemma sum_partialGradURad_eq_lapURad {y : Vec3} (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < x1Root) :
    ∑ i : Fin 3, partialGradURad i y = lapURad y := by
  have hterm : ∀ i : Fin 3, partialGradURad i y = uRadSlope ‖y‖ + uRadSlopeDeriv ‖y‖ * (y i) ^ 2 / ‖y‖ :=
    fun i => by simp only [partialGradURad, hy0, hy1, and_self, ↓reduceIte]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← norm_sq_vec]
  unfold lapURad uRad uRad1D uRadSlope uRadSlopeDeriv
  simp only [hy1.le, abs_of_pos hy0, ↓reduceIte, hy0.ne', Real.sinc_of_ne_zero hy0.ne']
  field_simp [hy0.ne', x1Root_cos_neg.ne]; ring

private lemma measurable_partialGradURad (i : Fin 3) : Measurable (partialGradURad i) := by
  unfold partialGradURad
  refine Measurable.ite
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)) ?_ measurable_const
  have hm_slope : Measurable (fun y : Vec3 => uRadSlope ‖y‖) := by
    unfold uRadSlope
    refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp continuous_norm.measurable) measurable_const)
      (Measurable.ite (measurableSet_eq_fun continuous_norm.measurable measurable_const)
        measurable_const ?_) measurable_const
    exact ((Real.continuous_sin.measurable.comp continuous_norm.measurable).sub
      (continuous_norm.measurable.mul (Real.continuous_cos.measurable.comp continuous_norm.measurable))).div
      ((continuous_norm.measurable.pow_const 3).mul measurable_const)
  have hm_deriv : Measurable (fun y : Vec3 => uRadSlopeDeriv ‖y‖) := by
    unfold uRadSlopeDeriv
    exact (((continuous_norm.measurable.pow_const 2).mul (Real.continuous_sin.measurable.comp continuous_norm.measurable)).add
      ((measurable_const.mul continuous_norm.measurable).mul (Real.continuous_cos.measurable.comp continuous_norm.measurable))
      |>.sub (measurable_const.mul (Real.continuous_sin.measurable.comp continuous_norm.measurable))).div
      ((continuous_norm.measurable.pow_const 4).mul measurable_const)
  exact hm_slope.add ((hm_deriv.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).pow_const 2)).div
    continuous_norm.measurable)

private lemma gradURad_eq_zero_of_gt {y : Vec3} (hy : x1Root < ‖y‖) : gradURad y = 0 := by
  unfold gradURad uRadSlope
  have hnot : ¬ ‖y‖ ≤ x1Root := not_le.2 hy
  simp [abs_of_nonneg (norm_nonneg y), hnot]

/-- 1D-FTC integration by parts for `gradURad · i` along coordinate `i` against any `C¹` test function `w`. -/
private lemma integral_gradURad_ibp (i : Fin 3) {w dw : Vec3 → ℂ}
    (hw_cont : Continuous w) (hdw_cont : Continuous dw)
    (hdw : ∀ y : Vec3, HasDerivAt (fun s : ℝ => w (y + s • stdBasis i)) (dw y) 0) :
    ∫ y : Vec3, w y * (partialGradURad i y : ℂ) = - ∫ y : Vec3, dw y * (gradURad y i : ℂ) := by
  have hsucc := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  -- Combined measure-preserving equivalence `(ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3`:
  let eVec : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let toVec : ℝ × (Fin 2 → ℝ) → Vec3 := eVec
  have htoVec_cont : Continuous toVec := by
    have hrew : toVec = fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2) := rfl
    rw [hrew]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    refine i.succAboveCases ?_ ?_ j
    · simp only [Fin.insertNth_apply_same]; exact continuous_fst
    · intro k; simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply k).comp continuous_snd
  have hmp_comp : MeasurePreserving eVec (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp hsucc
  -- Integrability on `Vec3` (both integrands are bounded and supported in `closedBall 0 x1Root`):
  have hF1_int : Integrable (fun y : Vec3 => w y * (partialGradURad i y : ℂ)) volume := by
    have hM : ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : Vec3) x1Root, ‖w y‖ ≤ C :=
      (isCompact_closedBall (0 : Vec3) x1Root).exists_bound_of_continuousOn hw_cont.continuousOn
    rcases hM with ⟨C, hC⟩
    have hbd_nn : 0 ≤ max C 0 * ((1 + x1Root ^ 2) / (2 * |Real.cos x1Root|)) := by
      have := abs_pos.2 x1Root_cos_neg.ne; positivity
    have hdom : Integrable (fun y : Vec3 => (Metric.closedBall (0 : Vec3) x1Root).indicator
        (fun _ => max C 0 * ((1 + x1Root ^ 2) / (2 * |Real.cos x1Root|))) y) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hdom.mono'
      (hw_cont.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp (measurable_partialGradURad i)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Vec3) x1Root
    · simp only [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hC y hy).trans (le_max_left _ _)) (abs_partialGradURad_le i y)
        (abs_nonneg _) (le_max_right _ _)
    · simp only [Set.indicator_of_notMem hy]
      have hgt : x1Root < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have h0 : partialGradURad i y = 0 := by unfold partialGradURad; simp [not_lt.2 hgt.le]
      simp [h0]
  have hF2_int : Integrable (fun y : Vec3 => dw y * (gradURad y i : ℂ)) volume := by
    have hcont : Continuous (fun y : Vec3 => dw y * (gradURad y i : ℂ)) :=
      hdw_cont.mul (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_gradURad))
    have hcs : HasCompactSupport (fun y : Vec3 => dw y * (gradURad y i : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) x1Root) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hy (by simp [gradURad_eq_zero_of_gt hgt])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsum_int : Integrable (fun y : Vec3 =>
      w y * (partialGradURad i y : ℂ) + dw y * (gradURad y i : ℂ)) volume := hF1_int.add hF2_int
  -- It suffices to show `∫ y, (w y * partialGradURad i y + dw y * gradURad y i) = 0`.
  suffices hzero : ∫ y : Vec3, (w y * (partialGradURad i y : ℂ) + dw y * (gradURad y i : ℂ)) = 0 by
    rw [integral_add hF1_int hF2_int] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  -- Transport to `ℝ × (Fin 2 → ℝ)` and apply Fubini!
  let G : Vec3 → ℂ := fun y => w y * (partialGradURad i y : ℂ) + dw y * (gradURad y i : ℂ)
  rw [show ∫ y : Vec3, G y = ∫ p : ℝ × (Fin 2 → ℝ), G (toVec p) ∂(volume.prod volume) from
    (hmp_comp.integral_comp' G).symm]
  have hG_prod_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) => G (toVec p)) (volume.prod volume) :=
    (hmp_comp.integrable_comp_of_integrable hsum_int)
  rw [integral_prod_symm _ hG_prod_int]
  -- Show the inner `s`-integral vanishes for every `y_⊥ ≠ 0` (hence a.e. `y_⊥ : Fin 2 → ℝ`)!
  have hae_ne0 : ∀ᵐ yperp : Fin 2 → ℝ ∂volume, yperp ≠ 0 := by
    rw [ae_iff]; simp
  refine integral_eq_zero_of_ae (hae_ne0.mono fun yperp hyperp => ?_)
  let line : ℝ → Vec3 := fun s => toVec (s, yperp)
  have hline_norm_sq : ∀ s : ℝ, ‖line s‖ ^ 2 = s ^ 2 + ((yperp 0) ^ 2 + (yperp 1) ^ 2) := fun s => by
    rw [norm_sq_vec]
    have h1 : ∑ j : Fin 3, (line s j) ^ 2 = ∑ j : Fin 3, (Fin.insertNth i s yperp j) ^ 2 := rfl
    rw [h1, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_univ_two]
  have hrho_pos : 0 < (yperp 0) ^ 2 + (yperp 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : yperp 0 = 0 := by nlinarith [sq_nonneg (yperp 0), sq_nonneg (yperp 1)]
    have h1 : yperp 1 = 0 := by nlinarith [sq_nonneg (yperp 0), sq_nonneg (yperp 1)]
    exact hyperp (funext fun k => by fin_cases k <;> assumption)
  have hline_pos : ∀ s : ℝ, 0 < ‖line s‖ := fun s => by
    have hsq : 0 < ‖line s‖ ^ 2 := by rw [hline_norm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0, zero_pow two_ne_zero] at hsq; linarith)
  dsimp only [Pi.zero_apply]
  change ∫ s : ℝ, G (line s) = 0
  by_cases hcase : x1Root ^ 2 ≤ (yperp 0) ^ 2 + (yperp 1) ^ 2
  · -- Line stays outside the open ball `‖y‖ < x1Root`; integrand is `0` everywhere!
    have hzero_s : ∀ s : ℝ, G (line s) = 0 := fun s => by
      have hge : x1Root ≤ ‖line s‖ := by
        have hsq : x1Root ^ 2 ≤ ‖line s‖ ^ 2 := by rw [hline_norm_sq]; linarith [sq_nonneg s]
        nlinarith [x1Root_pos, norm_nonneg (line s)]
      have hp0 : partialGradURad i (line s) = 0 := by
        unfold partialGradURad; simp [not_lt.2 hge]
      have hg0 : gradURad (line s) i = 0 := by
        rcases eq_or_lt_of_le hge with hEq | hlt
        · simp [gradURad, ← hEq, uRadSlope_at_x1Root]
        · rw [gradURad_eq_zero_of_gt hlt]; rfl
      simp [G, hp0, hg0]
    simp_rw [hzero_s]; exact integral_zero _ _
  · -- `0 < ρ² < x1Root²`: let `a = √(x1Root² - ρ²) > 0` and apply 1D FTC on `[-a, a]`!
    push Not at hcase
    set a : ℝ := Real.sqrt (x1Root ^ 2 - ((yperp 0) ^ 2 + (yperp 1) ^ 2))
    have ha_pos : 0 < a := Real.sqrt_pos.2 (by linarith)
    have ha_sq : a ^ 2 = x1Root ^ 2 - ((yperp 0) ^ 2 + (yperp 1) ^ 2) := Real.sq_sqrt (by linarith)
    have hline_add : ∀ s h : ℝ, line (s + h) = line s + h • stdBasis i := fun s h => by
      ext j
      simp only [line, toVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
      change Fin.insertNth (α := fun _ => ℝ) i (s + h) yperp j =
        Fin.insertNth (α := fun _ => ℝ) i s yperp j + h * (if j = i then 1 else 0)
      refine i.succAboveCases ?_ ?_ j
      · simp
      · intro k; simp
    have hline_coord : ∀ s : ℝ, line s i = s := fun s => by
      change Fin.insertNth (α := fun _ => ℝ) i s yperp i = s; simp
    have hline_norm_at : ∀ s : ℝ, |s| = a → ‖line s‖ = x1Root := fun s hs => by
      have hsq : ‖line s‖ ^ 2 = x1Root ^ 2 := by
        rw [hline_norm_sq, ← sq_abs s, hs, ha_sq]; ring
      nlinarith [x1Root_pos, norm_nonneg (line s)]
    have hline_lt_iff : ∀ s : ℝ, s ∈ Ioo (-a) a → ‖line s‖ < x1Root := fun s ⟨h1, h2⟩ => by
      have hs2 : s ^ 2 < a ^ 2 := by nlinarith
      have hsq : ‖line s‖ ^ 2 < x1Root ^ 2 := by rw [hline_norm_sq]; linarith
      nlinarith [x1Root_pos, norm_nonneg (line s)]
    have hline_gt_of_abs : ∀ s : ℝ, a < |s| → x1Root < ‖line s‖ := fun s hs => by
      have hs2 : a ^ 2 < s ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      have hsq : x1Root ^ 2 < ‖line s‖ ^ 2 := by rw [hline_norm_sq]; linarith
      nlinarith [x1Root_pos, norm_nonneg (line s)]
    -- Rewrite `∫ s : ℝ, G (line s)` as `∫ s in (-a)..a, G (line s)`:
    have hae_ind : (fun s : ℝ => G (line s)) =ᵐ[volume]
        (Ioc (-a) a).indicator (fun s : ℝ => G (line s)) := by
      have hnot_mem : ∀ s : ℝ, s ≠ -a → s ∉ Ioc (-a) a → G (line s) = 0 := fun s hne hs => by
        have habs : a < |s| := by
          simp only [mem_Ioc, not_and, not_le] at hs
          by_cases h1 : -a < s
          · have h2 := hs h1; rw [abs_of_pos (by linarith)]; exact h2
          · push Not at h1
            have hlt : s < -a := lt_of_le_of_ne h1 hne
            rw [abs_of_neg (by linarith)]; linarith
        have hgt := hline_gt_of_abs s habs
        have hp0 : partialGradURad i (line s) = 0 := by unfold partialGradURad; simp [not_lt.2 hgt.le]
        have hg0 : gradURad (line s) i = 0 := by rw [gradURad_eq_zero_of_gt hgt]; rfl
        simp [G, hp0, hg0]
      have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ -a := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with s hne
      by_cases hs : s ∈ Ioc (-a) a
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, hnot_mem s hne hs]
    rw [integral_congr_ae hae_ind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    -- Apply 1D FTC `integral_eq_sub_of_hasDerivAt_of_le` to `F s = w (line s) * (gradURad (line s) i : ℂ)`!
    let F : ℝ → ℂ := fun s => w (line s) * (gradURad (line s) i : ℂ)
    have hF_cont : Continuous F :=
      (hw_cont.comp (htoVec_cont.comp (continuous_id.prodMk continuous_const))).mul
        (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuous_gradURad.comp (htoVec_cont.comp (continuous_id.prodMk continuous_const)))))
    have hF_deriv : ∀ s ∈ Ioo (-a) a, HasDerivAt F (G (line s)) s := fun s hs => by
      have hw_d : HasDerivAt (fun t : ℝ => w (line t)) (dw (line s)) s := by
        have h0 : HasDerivAt (fun h : ℝ => w (line s + h • stdBasis i)) (dw (line s)) (s - s) := by
          simpa only [sub_self] using hdw (line s)
        have hsh := HasDerivAt.scomp s (h := fun t : ℝ => t - s) h0 ((hasDerivAt_id' s).sub_const s)
        refine (hsh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
        change w (line t) = w (line s + (t - s) • stdBasis i)
        have : s + (t - s) = t := by ring
        rw [← hline_add, this]
      have hr_pos : 0 < ‖line s‖ := hline_pos s
      have hr_lt : ‖line s‖ < x1Root := hline_lt_iff s hs
      have hr_d : HasDerivAt (fun t : ℝ => ‖line t‖) (s / ‖line s‖) s := by
        have hsq : HasDerivAt (fun t : ℝ => ‖line t‖ ^ 2) (2 * s) s := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ((yperp 0) ^ 2 + (yperp 1) ^ 2)) (2 * s) s := by
            simpa using (hasDerivAt_pow 2 s).add_const ((yperp 0) ^ 2 + (yperp 1) ^ 2)
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => hline_norm_sq t)
        have hrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_pos.ne')).comp s hsq
        refine (hrt.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · change ‖line t‖ = Real.sqrt (‖line t‖ ^ 2)
          exact (Real.sqrt_sq (norm_nonneg (line t))).symm
        · rw [Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne']
      have hslope_d : HasDerivAt (fun t : ℝ => uRadSlope ‖line t‖) (uRadSlopeDeriv ‖line s‖ * (s / ‖line s‖)) s :=
        ((hasDerivAt_uRadSlope_formula hr_pos hr_lt).comp s hr_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      have hgrad_d : HasDerivAt (fun t : ℝ => gradURad (line t) i) (partialGradURad i (line s)) s := by
        have hprod := hslope_d.mul (hasDerivAt_id' s)
        refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · simp [gradURad, hline_coord t]
        · simp only [partialGradURad, hr_pos, hr_lt, and_self, ↓reduceIte, hline_coord s]
          ring
      have hgradC_d : HasDerivAt (fun t : ℝ => (gradURad (line t) i : ℂ)) (partialGradURad i (line s) : ℂ) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hgrad_d
      refine (hw_d.mul hgradC_d).congr_deriv ?_
      dsimp only [G]; ring
    have hG_int : IntervalIntegrable (fun s : ℝ => G (line s)) volume (-a) a := by
      -- Agree on `(-a, a)` with a continuous function on `[-a, a]`!
      let Gcont : ℝ → ℂ := fun s =>
        w (line s) * ((uRadSlope ‖line s‖ + uRadSlopeDeriv ‖line s‖ * s ^ 2 / ‖line s‖ : ℝ) : ℂ) +
        dw (line s) * (gradURad (line s) i : ℂ)
      have hline_cont : Continuous line := htoVec_cont.comp (continuous_id.prodMk continuous_const)
      have hGcont_c : ContinuousOn Gcont (Icc (-a) a) := by
        have hslope_c : ContinuousOn (fun s : ℝ => uRadSlope ‖line s‖) (Icc (-a) a) := by
          have hsub : ∀ s ∈ Icc (-a) a, uRadSlope ‖line s‖ =
              (Real.sin ‖line s‖ - ‖line s‖ * Real.cos ‖line s‖) / (‖line s‖ ^ 3 * Real.cos x1Root) := fun s hs => by
            have hle : ‖line s‖ ≤ x1Root := by
              have hs2 : s ^ 2 ≤ a ^ 2 := by nlinarith [hs.1, hs.2]
              have hsq : ‖line s‖ ^ 2 ≤ x1Root ^ 2 := by rw [hline_norm_sq]; linarith
              nlinarith [x1Root_pos, norm_nonneg (line s)]
            unfold uRadSlope
            simp only [abs_of_nonneg (norm_nonneg _), hle, ↓reduceIte, (hline_pos s).ne']
          refine ContinuousOn.congr ?_ hsub
          exact (((Real.continuous_sin.comp hline_cont.norm).sub
            (hline_cont.norm.mul (Real.continuous_cos.comp hline_cont.norm))).div
            ((hline_cont.norm.pow 3).mul continuous_const)
            (fun s => mul_ne_zero (pow_ne_zero 3 (hline_pos s).ne') x1Root_cos_neg.ne)).continuousOn
        have hsd_c : Continuous (fun s : ℝ => uRadSlopeDeriv ‖line s‖) := by
          unfold uRadSlopeDeriv
          exact (((hline_cont.norm.pow 2).mul (Real.continuous_sin.comp hline_cont.norm)).add
            ((continuous_const.mul hline_cont.norm).mul (Real.continuous_cos.comp hline_cont.norm))
            |>.sub (continuous_const.mul (Real.continuous_sin.comp hline_cont.norm))).div
            ((hline_cont.norm.pow 4).mul continuous_const)
            (fun s => mul_ne_zero (pow_ne_zero 4 (hline_pos s).ne') x1Root_cos_neg.ne)
        have hpart_c : ContinuousOn (fun s : ℝ => uRadSlope ‖line s‖ + uRadSlopeDeriv ‖line s‖ * s ^ 2 / ‖line s‖)
            (Icc (-a) a) :=
          hslope_c.add ((hsd_c.mul (continuous_pow 2)).div hline_cont.norm (fun s => (hline_pos s).ne')).continuousOn
        exact ((hw_cont.comp hline_cont).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hpart_c)).add
          ((hdw_cont.comp hline_cont).mul (Complex.continuous_ofReal.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_gradURad.comp hline_cont)))).continuousOn
      have hGcont_int : IntervalIntegrable Gcont volume (-a) a :=
        hGcont_c.intervalIntegrable_of_Icc (by linarith)
      refine hGcont_int.congr_ae ?_
      have hne_end : ∀ᵐ s : ℝ ∂volume, s ≠ -a ∧ s ≠ a := by
        have h1 : ∀ᵐ s : ℝ ∂volume, s ≠ -a := by rw [ae_iff]; simp
        have h2 : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp
        exact h1.and h2
      filter_upwards [ae_restrict_of_ae hne_end, ae_restrict_mem measurableSet_uIoc] with s ⟨h1, h2⟩ hmem
      rw [Set.uIoc_of_le (by linarith : -a ≤ a)] at hmem
      have hs_ioo : s ∈ Ioo (-a) a := ⟨hmem.1, lt_of_le_of_ne hmem.2 h2⟩
      simp only [Gcont, G, partialGradURad, hline_pos s, hline_lt_iff s hs_ioo, and_self, ↓reduceIte,
        hline_coord s]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont.continuousOn hF_deriv hG_int]
    have hFa : F a = 0 := by
      simp [F, gradURad, hline_norm_at a (abs_of_pos ha_pos), uRadSlope_at_x1Root]
    have hFna : F (-a) = 0 := by
      simp [F, gradURad, hline_norm_at (-a) (by rw [abs_neg, abs_of_pos ha_pos]), uRadSlope_at_x1Root]
    rw [hFa, hFna, sub_self]

/-- Componentwise integration-by-parts identity for `uRad` against `e(y) φ₀(y - x)`. -/
private lemma uRad_fourier_lap_comp {t : ℝ} (ht : 0 < t) (x k : Vec3) (i : Fin 3) :
    let e : Vec3 → ℂ := fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))
    let p0 : Vec3 → ℂ := fun y => (coherentPhi0 t (y - x) : ℂ)
    let dp0 : Vec3 → ℂ := fun y => (fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) : ℂ)
    let d2p0 : Vec3 → ℂ := fun y =>
      (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ)
    Integrable (fun y : Vec3 => e y * (p0 y * (partialGradURad i y : ℂ) +
        2 * dp0 y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 y)) volume ∧
    ∫ y : Vec3, e y * (p0 y * (partialGradURad i y : ℂ) +
        2 * dp0 y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 y)
      = -(((k i) ^ 2 : ℝ) : ℂ) * ∫ y : Vec3, e y * ((uRad y : ℂ) * p0 y) := by
  intro e p0 dp0 d2p0
  have he_diff : ∀ y : Vec3, HasFDerivAt e
      ((e y) • ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) y := fun y => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y (innerSL ℝ k).hasFDerivAt).const_mul (-Complex.I)
    refine h1.cexp.congr_fderiv ?_
    ext v; simp [e]
  have he_cont : Continuous e := by unfold e; fun_prop
  have hp0_cont : Continuous p0 := Complex.continuous_ofReal.comp
    ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const))
  have hp0_diff : ∀ y : Vec3, HasFDerivAt p0
      (Complex.ofRealCLM.comp (innerSL ℝ (gradCoherentPhi0 t (y - x)))) y := fun y => by
    have hsub : HasFDerivAt (fun z : Vec3 => z - x) (ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).sub_const x
    have h0 := (hasFDerivAt_coherentPhi0 ht (y - x)).comp y hsub
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp y h0
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv (by ext v; simp)
  have hdp0_eq : ∀ y, dp0 y = (gradCoherentPhi0 t (y - x) i : ℂ) := fun y => by
    simp [dp0, (hasFDerivAt_coherentPhi0 ht (y - x)).fderiv, inner_stdBasis_right]
  have hdp0_diff : ∀ y, HasFDerivAt dp0
      (Complex.ofRealCLM.comp
        ((-(1 / (2 * t ^ 2)) * coherentPhi0 t (y - x)) • innerSL ℝ (stdBasis i) +
          ((y - x) i / (4 * t ^ 4) * coherentPhi0 t (y - x)) • innerSL ℝ (y - x))) y := fun y => by
    have hsub : HasFDerivAt (fun z : Vec3 => z - x) (ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).sub_const x
    have h0 := (hasFDerivAt_partial_coherentPhi0 ht i (y - x)).comp y hsub
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp y h0
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv (by ext v; simp)
  have hdp0_cont : Continuous dp0 :=
    continuous_iff_continuousAt.2 fun y => (hdp0_diff y).continuousAt
  have hd2p0_eq : ∀ y, d2p0 y =
      (((-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)) * coherentPhi0 t (y - x) : ℝ) : ℂ) := fun y => by
    simp only [d2p0, (hasFDerivAt_partial_coherentPhi0 ht i (y - x)).fderiv,
      add_apply, smul_apply, innerSL_apply_apply, inner_stdBasis_right, stdBasis_apply,
      ↓reduceIte, smul_eq_mul]
    congr 1; ring
  have hd2p0_cont : Continuous d2p0 := by
    have hrew : d2p0 = fun y =>
        (((-(1 / (2 * t ^ 2)) + ((y - x) i) ^ 2 / (4 * t ^ 4)) * coherentPhi0 t (y - x) : ℝ) : ℂ) :=
      funext hd2p0_eq
    rw [hrew]
    exact Complex.continuous_ofReal.comp
      ((continuous_const.add ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_id.sub continuous_const)).pow 2).div_const _)).mul
        ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)))
  let w : Vec3 → ℂ := fun y => e y * p0 y
  let dw : Vec3 → ℂ := fun y => (-Complex.I * (k i : ℂ)) * w y + e y * dp0 y
  have hw_cont : Continuous w := he_cont.mul hp0_cont
  have hdw_cont : Continuous dw := (continuous_const.mul hw_cont).add (he_cont.mul hdp0_cont)
  have hdw : ∀ y : Vec3, HasDerivAt (fun s : ℝ => w (y + s • stdBasis i)) (dw y) 0 := fun y => by
    have hline : HasDerivAt (fun s : ℝ => y + s • stdBasis i) (stdBasis i) (0 : ℝ) := by
      have h := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis i))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv (by simp)
    have hw_fd : HasFDerivAt w
        (e y • (Complex.ofRealCLM.comp (innerSL ℝ (gradCoherentPhi0 t (y - x)))) +
          p0 y • (e y • (-Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k)))))
        (y + (0 : ℝ) • stdBasis i) := by
      rw [zero_smul, add_zero]
      exact (he_diff y).mul (hp0_diff y)
    have hcomp := hw_fd.comp_hasDerivAt (0 : ℝ) hline
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp only [w, dw, hdp0_eq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, inner_stdBasis_right, smul_eq_mul]
    ring
  have hibp_grad := integral_gradURad_ibp i hw_cont hdw_cont hdw
  let v : Vec3 → ℂ := fun y => (-Complex.I * (k i : ℂ)) * w y - e y * dp0 y
  have hv_fd : ∀ y : Vec3, HasFDerivAt v
      ((-Complex.I * (k i : ℂ)) •
          (e y • (Complex.ofRealCLM.comp (innerSL ℝ (gradCoherentPhi0 t (y - x)))) +
           p0 y • (e y • (-Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))))) -
       (e y • (Complex.ofRealCLM.comp
           ((-(1 / (2 * t ^ 2)) * coherentPhi0 t (y - x)) • innerSL ℝ (stdBasis i) +
             ((y - x) i / (4 * t ^ 4) * coherentPhi0 t (y - x)) • innerSL ℝ (y - x))) +
        dp0 y • (e y • (-Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k)))))) y := fun y => by
    have h1 := ((he_diff y).mul (hp0_diff y)).const_mul (-Complex.I * (k i : ℂ))
    have h2 := (he_diff y).mul (hdp0_diff y)
    refine (h1.sub h2).congr_fderiv ?_
    ext z; simp
  have hv_dir : ∀ y : Vec3, fderiv ℝ v y (stdBasis i) =
      -(((k i) ^ 2 : ℝ) : ℂ) * w y - e y * d2p0 y := fun y => by
    rw [(hv_fd y).fderiv, hd2p0_eq y, hdp0_eq y]
    simp only [w, p0, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, inner_stdBasis_right, stdBasis_apply,
      ↓reduceIte, smul_eq_mul]
    push_cast
    linear_combination (k i : ℂ) ^ 2 * e y * (coherentPhi0 t (y - x) : ℂ) * Complex.I_sq
  have huC_fd : ∀ y : Vec3, HasFDerivAt (fun z : Vec3 => (uRad z : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ (gradURad y))) y := fun y =>
    Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_uRad y)
  have huC_dir : ∀ y : Vec3, fderiv ℝ (fun z : Vec3 => (uRad z : ℂ)) y (stdBasis i) =
      (gradURad y i : ℂ) := fun y => by
    rw [(huC_fd y).fderiv]; simp [inner_stdBasis_right]
  have hv_cont : Continuous v := (continuous_const.mul hw_cont).sub (he_cont.mul hdp0_cont)
  have hdv_cont : Continuous (fun y : Vec3 => fderiv ℝ v y (stdBasis i)) := by
    simp_rw [hv_dir]
    exact (continuous_const.mul hw_cont).sub (he_cont.mul hd2p0_cont)
  have hcs_u : HasCompactSupport (fun y : Vec3 => (uRad y : ℂ)) :=
    hasCompactSupport_uRad.comp_left Complex.ofReal_zero
  have hcs_gu : HasCompactSupport (fun y : Vec3 => (gradURad y i : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) x1Root) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hy (by simp [gradURad_eq_zero_of_gt hgt])
  have hibp_u := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := v) (g := fun y => (uRad y : ℂ)) (v := stdBasis i)
    ((hdv_cont.mul (Complex.continuous_ofReal.comp contDiff_uRad.continuous)).integrable_of_hasCompactSupport
      hcs_u.mul_left)
    (by
      simp_rw [huC_dir]
      exact (hv_cont.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_gradURad))).integrable_of_hasCompactSupport
        hcs_gu.mul_left)
    ((hv_cont.mul (Complex.continuous_ofReal.comp contDiff_uRad.continuous)).integrable_of_hasCompactSupport
      hcs_u.mul_left)
    (fun y _ => (hv_fd y).differentiableAt) (fun y _ => (huC_fd y).differentiableAt)
  simp_rw [huC_dir, hv_dir] at hibp_u
  have hint1 : Integrable (fun y : Vec3 => e y * (p0 y * (partialGradURad i y : ℂ))) volume := by
    have hM := (isCompact_closedBall (0 : Vec3) x1Root).exists_bound_of_continuousOn hw_cont.continuousOn
    rcases hM with ⟨C, hC⟩
    have hdom : Integrable (fun y : Vec3 => (Metric.closedBall (0 : Vec3) x1Root).indicator
        (fun _ => max C 0 * ((1 + x1Root ^ 2) / (2 * |Real.cos x1Root|))) y) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hdom.mono'
      (he_cont.aestronglyMeasurable.mul (hp0_cont.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_partialGradURad i)).aestronglyMeasurable))
      (Eventually.of_forall fun y => ?_)
    have hrew : e y * (p0 y * (partialGradURad i y : ℂ)) = w y * (partialGradURad i y : ℂ) := by
      dsimp only [w]; ring
    rw [hrew]
    by_cases hy : y ∈ Metric.closedBall (0 : Vec3) x1Root
    · simp only [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hC y hy).trans (le_max_left _ _)) (abs_partialGradURad_le i y)
        (abs_nonneg _) (le_max_right _ _)
    · simp only [Set.indicator_of_notMem hy]
      have hgt : x1Root < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have h0 : partialGradURad i y = 0 := by unfold partialGradURad; simp [not_lt.2 hgt.le]
      simp [h0]
  have hint2 : Integrable (fun y : Vec3 => e y * (2 * dp0 y * (gradURad y i : ℂ))) volume :=
    (he_cont.mul ((continuous_const.mul hdp0_cont).mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_gradURad)))).integrable_of_hasCompactSupport
      (hcs_gu.mul_left.mul_left)
  have hint3 : Integrable (fun y : Vec3 => e y * ((uRad y : ℂ) * d2p0 y)) volume :=
    (he_cont.mul ((Complex.continuous_ofReal.comp contDiff_uRad.continuous).mul
      hd2p0_cont)).integrable_of_hasCompactSupport (hcs_u.mul_right.mul_left)
  have hint_total : Integrable (fun y : Vec3 => e y * (p0 y * (partialGradURad i y : ℂ) +
      2 * dp0 y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 y)) volume :=
    ((hint1.add hint2).add hint3).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
  refine ⟨hint_total, ?_⟩
  have hint_w_u : Integrable (fun y : Vec3 => w y * (uRad y : ℂ)) volume :=
    (hw_cont.mul (Complex.continuous_ofReal.comp contDiff_uRad.continuous)).integrable_of_hasCompactSupport
      hcs_u.mul_left
  have hint_dw_gu : Integrable (fun y : Vec3 => dw y * (gradURad y i : ℂ)) volume :=
    (hdw_cont.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_gradURad))).integrable_of_hasCompactSupport
      hcs_gu.mul_left
  have hLHS_split : ∫ y : Vec3, e y * (p0 y * (partialGradURad i y : ℂ) +
        2 * dp0 y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 y)
      = (∫ y : Vec3, w y * (partialGradURad i y : ℂ)) +
        (∫ y : Vec3, 2 * e y * dp0 y * (gradURad y i : ℂ)) +
        (∫ y : Vec3, e y * d2p0 y * (uRad y : ℂ)) := by
    have hint12 : Integrable (fun y : Vec3 => e y * (p0 y * (partialGradURad i y : ℂ)) +
        e y * (2 * dp0 y * (gradURad y i : ℂ))) volume := hint1.add hint2
    have hrew : (fun y : Vec3 => e y * (p0 y * (partialGradURad i y : ℂ) +
          2 * dp0 y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 y))
        = fun y => (e y * (p0 y * (partialGradURad i y : ℂ)) +
          e y * (2 * dp0 y * (gradURad y i : ℂ))) + e y * ((uRad y : ℂ) * d2p0 y) := by
      funext y; ring
    rw [hrew, integral_add hint12 hint3, integral_add hint1 hint2]
    congr 1
    · congr 1
      · refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only [w]; ring)
      · refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    · refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hcomb_v : -(∫ y : Vec3, dw y * (gradURad y i : ℂ)) +
        ∫ y : Vec3, 2 * e y * dp0 y * (gradURad y i : ℂ)
      = -(∫ y : Vec3, v y * (gradURad y i : ℂ)) := by
    have hint2' : Integrable (fun y : Vec3 => 2 * e y * dp0 y * (gradURad y i : ℂ)) volume :=
      hint2.congr (Eventually.of_forall fun y => by ring)
    have hint_neg : Integrable (fun y : Vec3 => -(dw y * (gradURad y i : ℂ))) volume :=
      hint_dw_gu.neg
    rw [← integral_neg, ← integral_add hint_neg hint2', ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [dw, v]; ring
  have hv_rhs : -(∫ y : Vec3, (-(((k i) ^ 2 : ℝ) : ℂ) * w y - e y * d2p0 y) * (uRad y : ℂ))
      = (((k i) ^ 2 : ℝ) : ℂ) * (∫ y : Vec3, w y * (uRad y : ℂ)) +
        ∫ y : Vec3, e y * d2p0 y * (uRad y : ℂ) := by
    have hint3' : Integrable (fun y : Vec3 => e y * d2p0 y * (uRad y : ℂ)) volume :=
      hint3.congr (Eventually.of_forall fun y => by ring)
    have hrew : (fun y : Vec3 => (-(((k i) ^ 2 : ℝ) : ℂ) * w y - e y * d2p0 y) * (uRad y : ℂ))
        = fun y => (-(((k i) ^ 2 : ℝ) : ℂ)) * (w y * (uRad y : ℂ)) -
          (e y * d2p0 y * (uRad y : ℂ)) := by funext y; ring
    rw [hrew, integral_sub (hint_w_u.const_mul _) hint3', integral_const_mul]; ring
  rw [hLHS_split, hibp_grad, hcomb_v, hibp_u, hv_rhs]
  have hrhs_eq : ∫ y : Vec3, e y * ((uRad y : ℂ) * p0 y) = ∫ y : Vec3, w y * (uRad y : ℂ) :=
    integral_congr_ae (Eventually.of_forall fun y => by dsimp only [w]; ring)
  rw [hrhs_eq]; ring

/-- Weak-Laplacian Fourier identity for `uRad` (`CoherentProfile.fourier_lap`). -/
private lemma uRad_fourier_lap {t : ℝ} (ht : 0 < t) (x k : Vec3) :
    let h_x : Vec3 → ℝ := fun y => (uRad y - uRad x) * coherentPhi0 t (y - x)
    let g_x : Vec3 → ℝ := fun y => h_x y -
      (lapURad y * coherentPhi0 t (y - x) + 2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
        (uRad y - uRad x) * lapCoherentPhi0 t (y - x))
    (((1 + ‖k‖ ^ 2 : ℝ) : ℂ)) * physFourierInt (fun y => (h_x y : ℂ)) k
      = physFourierInt (fun y => (g_x y : ℂ)) k := by
  dsimp only
  let e : Vec3 → ℂ := fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))
  let p0 : Vec3 → ℂ := fun y => (coherentPhi0 t (y - x) : ℂ)
  let dp0 : Fin 3 → Vec3 → ℂ := fun i y => (fderiv ℝ (coherentPhi0 t) (y - x) (stdBasis i) : ℂ)
  let d2p0 : Fin 3 → Vec3 → ℂ := fun i y =>
    (fderiv ℝ (fun w => fderiv ℝ (coherentPhi0 t) w (stdBasis i)) (y - x) (stdBasis i) : ℂ)
  have he_cont : Continuous e := by unfold e; fun_prop
  have hdp0_eq : ∀ i y, dp0 i y = (gradCoherentPhi0 t (y - x) i : ℂ) := fun i y => by
    simp [dp0, (hasFDerivAt_coherentPhi0 ht (y - x)).fderiv, inner_stdBasis_right]
  have hcomp := fun i => uRad_fourier_lap_comp ht x k i
  have hae_sph : ∀ᵐ y : Vec3 ∂volume, y ≠ 0 ∧ ‖y‖ ≠ x1Root := by
    have h1 : ∀ᵐ y : Vec3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have h2 : ∀ᵐ y : Vec3 ∂volume, y ∉ Metric.sphere (0 : Vec3) x1Root := by
      rw [ae_iff]
      have hs : {a : Vec3 | ¬ a ∉ Metric.sphere (0 : Vec3) x1Root} = Metric.sphere (0 : Vec3) x1Root := by
        ext a; simp
      rw [hs]
      exact Measure.addHaar_sphere volume (0 : Vec3) x1Root
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, by simpa [Metric.mem_sphere, dist_zero_right] using hy2⟩
  have hae_eq : (fun y : Vec3 => e y * ((lapURad y * coherentPhi0 t (y - x) +
          2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
          uRad y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ))
      =ᵐ[volume] fun y => ∑ i : Fin 3, e y * (p0 y * (partialGradURad i y : ℂ) +
          2 * dp0 i y * (gradURad y i : ℂ) + (uRad y : ℂ) * d2p0 i y) := by
    filter_upwards [hae_sph] with y ⟨hy0, hyx1⟩
    have hlap_eq : ∑ i : Fin 3, partialGradURad i y = lapURad y := by
      rcases lt_or_gt_of_ne hyx1 with hlt | hgt
      · exact sum_partialGradURad_eq_lapURad (norm_pos_iff.2 hy0) hlt
      · have h1 : ∀ i : Fin 3, partialGradURad i y = 0 := fun i => by
          unfold partialGradURad; simp [not_lt.2 hgt.le]
        have h2 : lapURad y = 0 := by unfold lapURad; simp [not_le.2 hgt]
        simp [h1, h2]
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      hlap_eq, ← Finset.mul_sum]
    have hd2_sum : ∑ i : Fin 3, d2p0 i y = (lapCoherentPhi0 t (y - x) : ℂ) := by
      simp only [d2p0, ← Complex.ofReal_sum, laplacian_coherentPhi0 ht (y - x)]
    have hinner_eq : ∑ i : Fin 3, 2 * dp0 i y * (gradURad y i : ℂ) =
        ((2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ : ℝ) : ℂ) := by
      simp_rw [hdp0_eq]
      rw [PiLp.inner_apply, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hd2_sum, hinner_eq]; dsimp only [p0]; push_cast; ring
  have hsum_u : ∫ y : Vec3, e y * ((lapURad y * coherentPhi0 t (y - x) +
          2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
          uRad y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ)
      = -((‖k‖ ^ 2 : ℝ) : ℂ) * ∫ y : Vec3, e y * ((uRad y * coherentPhi0 t (y - x) : ℝ) : ℂ) := by
    rw [integral_congr_ae hae_eq, integral_finsetSum _ fun i _ => (hcomp i).1]
    simp_rw [fun i => (hcomp i).2, ← Finset.sum_mul, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, ← norm_sq_vec]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only [p0]; push_cast; ring)
  have h_lu_int : Integrable (fun y : Vec3 => e y * ((lapURad y * coherentPhi0 t (y - x) +
        2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
        uRad y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ)) volume :=
    (integrable_finsetSum _ fun i _ => (hcomp i).1).congr hae_eq.symm
  have hlap_phi := physFourierInt_lapCoherentPhi0_shift ht x k
  have he_mul : ∀ {f : Vec3 → ℂ}, Integrable f volume →
      Integrable (fun y : Vec3 => e y * f y) volume := fun {f} hf => by
    refine hf.norm.mono' (he_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have he_n : ‖e y‖ = 1 := by
      unfold e
      rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he_n, one_mul]
  have h_p0_int : Integrable p0 volume := (integrable_coherentPhi0_complex ht).comp_sub_right x
  have h_lp0_int : Integrable (fun y : Vec3 => (lapCoherentPhi0 t (y - x) : ℂ)) volume := by
    have h0 : Integrable (coherentPhi0 t) volume :=
      ((integrable_rexp_neg_mul_sq_norm_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).const_mul
        ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
          dsimp only; unfold coherentPhi0; congr 2; ring)
    have h2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * coherentPhi0 t z) volume :=
      ((integral_norm_sq_mul_rexp_vec3 (by positivity : 0 < 1 / (4 * t ^ 2))).1.const_mul
        ((2 * π * t ^ 2) ^ (-(3 : ℝ) / 4))).congr (Eventually.of_forall fun z => by
          dsimp only; unfold coherentPhi0
          have : -(1 / (4 * t ^ 2)) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * t ^ 2) := by ring
          rw [this]; ring)
    have hreal : Integrable (lapCoherentPhi0 t) volume :=
      ((h2.const_mul (1 / (4 * t ^ 4))).sub (h0.const_mul (3 / (2 * t ^ 2)))).congr
        (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; unfold lapCoherentPhi0; ring)
    exact (Complex.ofRealCLM.integrable_comp hreal).comp_sub_right x
  have h_up0_int : Integrable (fun y : Vec3 => ((uRad y * coherentPhi0 t (y - x) : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (contDiff_uRad.continuous.mul
      ((continuous_coherentPhi0 t).comp (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport
      ((hasCompactSupport_uRad.mul_right).comp_left Complex.ofReal_zero)
  have h_hx : physFourierInt (fun y => (((uRad y - uRad x) * coherentPhi0 t (y - x) : ℝ) : ℂ)) k
      = (∫ y : Vec3, e y * ((uRad y * coherentPhi0 t (y - x) : ℝ) : ℂ)) -
        (uRad x : ℂ) * physFourierInt p0 k := by
    unfold physFourierInt
    rw [← integral_const_mul, ← integral_sub (he_mul h_up0_int) ((he_mul h_p0_int).const_mul (uRad x : ℂ))]
    refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only [e, p0]; push_cast; ring)
  have h_gx : physFourierInt (fun y => (((uRad y - uRad x) * coherentPhi0 t (y - x) -
          (lapURad y * coherentPhi0 t (y - x) + 2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
            (uRad y - uRad x) * lapCoherentPhi0 t (y - x)) : ℝ) : ℂ)) k
      = ((∫ y : Vec3, e y * ((uRad y * coherentPhi0 t (y - x) : ℝ) : ℂ)) -
          (uRad x : ℂ) * physFourierInt p0 k) -
        ((∫ y : Vec3, e y * ((lapURad y * coherentPhi0 t (y - x) +
            2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
            uRad y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ)) -
          (uRad x : ℂ) * physFourierInt (fun y => (lapCoherentPhi0 t (y - x) : ℂ)) k) := by
    unfold physFourierInt
    have hd1 : Integrable (fun y : Vec3 => e y * ((uRad y * coherentPhi0 t (y - x) : ℝ) : ℂ) -
        (uRad x : ℂ) * (e y * p0 y)) volume :=
      (he_mul h_up0_int).sub ((he_mul h_p0_int).const_mul (uRad x : ℂ))
    have hd2 : Integrable (fun y : Vec3 => e y * ((lapURad y * coherentPhi0 t (y - x) +
          2 * ⟪gradURad y, gradCoherentPhi0 t (y - x)⟫_ℝ +
          uRad y * lapCoherentPhi0 t (y - x) : ℝ) : ℂ) -
        (uRad x : ℂ) * (e y * (lapCoherentPhi0 t (y - x) : ℂ))) volume :=
      h_lu_int.sub ((he_mul h_lp0_int).const_mul (uRad x : ℂ))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (he_mul h_up0_int) ((he_mul h_p0_int).const_mul (uRad x : ℂ)),
      ← integral_sub h_lu_int ((he_mul h_lp0_int).const_mul (uRad x : ℂ)),
      ← integral_sub hd1 hd2]
    refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only [e, p0]; push_cast; ring)
  rw [h_hx, h_gx, hsum_u, hlap_phi]
  push_cast; ring

/-- **Constructor 2 (`C^{1,1}` Nash minimizer `uRad`)**:
`uRad` is a `CoherentProfile` with support radius `x1Root`, gradient bound
`x1Root / (2 |cos x₁|)`, and weak Laplacian `lapURad` bounded by `1 / |cos x₁|`. -/
def coherentProfile_uRad :
    CoherentProfile uRad x1Root (x1Root / (2 * |Real.cos x1Root|)) (1 / |Real.cos x1Root|) where
  R_nonneg := x1Root_pos.le
  L₁_nonneg := by have := x1Root_pos; have := abs_pos.2 x1Root_cos_neg.ne; positivity
  L₂_nonneg := by have := abs_pos.2 x1Root_cos_neg.ne; positivity
  nonneg := uRad_nonneg
  continuous := contDiff_uRad.continuous
  support_ball := fun _ hx => uRad_eq_zero_of_norm_gt hx
  lipschitz := fun x y => by
    have hfd_bd : ∀ z : Vec3, ‖fderiv ℝ uRad z‖ ≤ x1Root / (2 * |Real.cos x1Root|) := fun z => by
      rw [(hasFDerivAt_uRad z).fderiv, innerSL_apply_norm]
      by_cases hz : x1Root < ‖z‖
      · rw [gradURad_eq_zero_of_gt hz, norm_zero]
        have := x1Root_pos; have := abs_pos.2 x1Root_cos_neg.ne; positivity
      · push Not at hz
        rw [gradURad, norm_smul, Real.norm_eq_abs]
        calc |uRadSlope ‖z‖| * ‖z‖
            ≤ (1 / (2 * |Real.cos x1Root|)) * x1Root :=
              mul_le_mul (abs_uRadSlope_le ‖z‖ (norm_nonneg z)) hz (norm_nonneg z) (by positivity)
          _ = x1Root / (2 * |Real.cos x1Root|) := by ring
    have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := uRad)
      (fun z _ => (hasFDerivAt_uRad z).differentiableAt) (fun z _ => hfd_bd z) convex_univ
      (Set.mem_univ x) (Set.mem_univ y)
    simpa [Real.norm_eq_abs] using hconv
  grad := gradURad
  grad_meas := continuous_gradURad.aestronglyMeasurable
  grad_bound := fun y => by
    by_cases hy : x1Root < ‖y‖
    · rw [gradURad_eq_zero_of_gt hy, norm_zero]
      have := x1Root_pos; have := abs_pos.2 x1Root_cos_neg.ne; positivity
    · push Not at hy
      rw [gradURad, norm_smul, Real.norm_eq_abs]
      calc |uRadSlope ‖y‖| * ‖y‖
          ≤ (1 / (2 * |Real.cos x1Root|)) * x1Root :=
            mul_le_mul (abs_uRadSlope_le ‖y‖ (norm_nonneg y)) hy (norm_nonneg y) (by positivity)
        _ = x1Root / (2 * |Real.cos x1Root|) := by ring
  grad_support := fun _ hy => gradURad_eq_zero_of_gt hy
  lap := lapURad
  lap_meas := (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    (measurable_const.sub contDiff_uRad.continuous.measurable) measurable_const).aestronglyMeasurable
  lap_bound := fun y => by
    have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
    unfold lapURad
    split_ifs with hy
    · unfold uRad uRad1D
      simp only [abs_of_nonneg (norm_nonneg y), hy, ↓reduceIte, sub_sub_cancel, abs_div]
      have hsinc : |Real.sinc ‖y‖| ≤ 1 := by
        by_cases h0 : ‖y‖ = 0
        · simp [h0]
        · rw [Real.sinc_of_ne_zero h0, abs_div]
          exact (div_le_one (abs_pos.2 h0)).2 Real.abs_sin_le_abs
      exact div_le_div_of_nonneg_right hsinc habs_pos.le
    · rw [abs_zero]; positivity
  lap_support := fun y hy => by unfold lapURad; simp [not_le.2 hy]
  fourier_lap := fun ht x k => uRad_fourier_lap ht x k

/-- Explicit `CoherentProfile` parameters `(R_*, L_{1,*}, L_{2,*})` for the normalized
`C^{1,1}` minimizer `uStar` of Proposition B.1 (`rem:upper-rate`). -/
def uStarProfileR : ℝ := uStarScale⁻¹ * x1Root

def uStarProfileL1 : ℝ :=
  (Real.sqrt (10 * π / 3 * x1Root ^ 3))⁻¹ *
    ((uStarScale⁻¹) ^ (-(5 : ℝ) / 2) * (x1Root / (2 * |Real.cos x1Root|)))

def uStarProfileL2 : ℝ :=
  (Real.sqrt (10 * π / 3 * x1Root ^ 3))⁻¹ *
    ((uStarScale⁻¹) ^ (-(7 : ℝ) / 2) * (1 / |Real.cos x1Root|))

/-- **Constructor 3 (`uStar`)**: the normalized `C^{1,1}` minimizer `uStar` of `F[1]`
is a `CoherentProfile`. -/
def coherentProfile_uStar :
    CoherentProfile uStar uStarProfileR uStarProfileL1 uStarProfileL2 :=
  coherentProfile_congr
    (coherentProfile_const_mul
      (coherentProfile_rescale coherentProfile_uRad (inv_pos.2 uStarScale_pos))
      (inv_nonneg.2 (Real.sqrt_nonneg _)))
    fun x => by
      unfold uStar
      have hs := uStarScale_pos
      have hrp : (uStarScale⁻¹) ^ (-(3 : ℝ) / 2) = uStarScale ^ ((3 : ℝ) / 2) := by
        rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; norm_num
      rw [hrp, inv_inv, div_eq_mul_inv]; ring

/-- Explicit absolute constant for the `O(R^{-1/2})` coherent-state upper bound rate
applied directly to the normalized `C^{1,1}` minimizer `uStar` (Remark 4.5). -/
def uStarRateConst : ℝ :=
  coherentConst + 2 * coherentRescaleConst uStar uStarProfileR uStarProfileL1 uStarProfileL2

private lemma integral_uStar_pos : 0 < ∫ x : Vec3, uStar x := by
  rw [integral_uStar_L1]
  have hx := x1Root_pos
  have hpi := pi_pos
  unfold F1Closed
  positivity

/-- **Remark 4.5 (`rem:upper-rate`, on `ℝ³`)**:
applying Proposition 4.3(a) directly to the rescaled `C^{1,1}` minimizer
`φ_R(x) = R^{-3/2} uStar(x / R)` gives the quantitative `O(R^{-1/2})` rate for all `R ≥ 1`. -/
theorem paperI_remark_4_5_upper_rate_a {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale coherentProfile_uStar (by linarith : 0 < R)
    opTrace b (opSqrt (bandProjR3.comp (((coherentMulOp PR).comp (coherentMulOp PR)).comp bandProjR3)))
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) *
          (1 + uStarRateConst / Real.sqrt R)) :=
  paperI_remark_4_4_rate_a coherentProfile_uStar integral_uStar_pos hR b

/-- **Remark 4.5 (`rem:upper-rate`, on `𝕋_L`, `L → ∞`)**:
applying Proposition 4.3(b) directly to `φ_R(x) = R^{-3/2} uStar(x / R)` gives the quantitative
`O(R^{-1/2})` rate for the torus `limsup` for all `R ≥ 1`. -/
theorem paperI_remark_4_5_upper_rate_b {R : ℝ} (hR : 1 ≤ R)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let PR := coherentProfile_rescale coherentProfile_uStar (by linarith : 0 < R)
    Filter.limsup (fun L : ℕ =>
      let TLφ := (torusModeEval L).comp (coherentMulOp PR)
      let bL := (EuclideanSpace.basisFun (torusBallModes L × Fin 3) ℂ).toHilbertBasis
      opTrace bL (opSqrt (TLφ.comp TLφ.adjoint))) atTop
      ≤ ENNReal.ofReal ((π / 3) * (∫ x : Vec3, R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)) *
          (1 + uStarRateConst / Real.sqrt R)) :=
  paperI_remark_4_4_rate_b coherentProfile_uStar integral_uStar_pos hR b

end Remarks4_4_and_4_5

end PauliFierzUV.PaperI
