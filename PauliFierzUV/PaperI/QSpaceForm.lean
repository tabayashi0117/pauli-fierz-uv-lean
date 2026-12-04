import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Fock.Basic
import PauliFierzUV.Foundations.Fock.CreationAnnihilation
import PauliFierzUV.Foundations.Fock.PhotonSpace
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.Foundations.Gaussian.SmoothField
import PauliFierzUV.Foundations.MinimalCoupling
import PauliFierzUV.Foundations.Operators.HilbertTensor
import PauliFierzUV.Foundations.Operators.QuadraticForm
import PauliFierzUV.PaperI.ErrorKernel
import PauliFierzUV.PaperI.PeriodizationSobolev

/-!
# Paper I, Section 8.2 (`lem:Qform`): Band Model in the Wiener–Itô–Segal Representation

Paper I is arXiv:2610.34122. This module formalizes Lemma 8.1 (`lem:Qform`) and its standalone
configuration-wise kinetic and local-potential Fubini representation (step (iv)):

1. **Sharp-band coupling data and Fock factorization (Step (i))**:
   - `bandCouplingData : CouplingData 3` for the sharp momentum ball `|k| < π` with continuum
     form factor `(2π)^{-3/2} 1_{|k| < π}(k)`, matching `ErrorKernel.derivFormFactor 0` verbatim.
   - Orthogonal split `TransversePhotonSpace 3 ≃ₗᵢ[ℂ] WithLp 2 (BallTransverse × OuterTransverse)`
     and Fock factorization `fockBandSplitEquiv`, splitting `H_f = dΓ(ω_{<π}) ⊗ 1 + 1 ⊗ dΓ(ω_{≥π})`
     while `A_π(x)` acts solely on the first factor.
2. **Transverse isometric embedding `ι` and `Γ(ι)` (Step (ii))**:
   - Isometric inclusion `ballInclField : BallTransverse →ₗᵢ[ℂ] BallFieldSpace` into
     `L²({|k| < π}; ℂ³)`, with `secondQuantIsometry ballInclField` intertwining `dΓ(ω_{<π})`
     and `A_{π, i}(x) ↔ fieldOp (ballFormVec x i)`.
3. **Continuous real-valued Gaussian field version `A_q` (Step (iii))**:
   - Reflection conjugation `ballFieldConj` on `BallFieldSpace`, arbitrary `J`-real Hilbert basis
     `b` (with canonical existence via `PeriodizationSobolev.exists_real_hilbertBasis`), and
     continuous real-valued Gaussian field version `bandContField b n_e hn q ∈ C(closedCenteredCube n_e, Vec3)`
     constructed via `PeriodizationSobolev.sobolevEmbed` and `SmoothField.banachFieldVersion`.
4. **Standalone step (iv) Fubini representation**:
   - Exact configuration-wise kinetic identity for `(c/2) ‖(p ± e A_π) Ψ‖²`, and combined
     kinetic + bounded measurable potential identity for both box-supported functionals
     `W : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ` (`n_e ≤ n'_e`) and pointwise bounded Borel
     local potentials `V : Vec3 → Vec3 → ℝ`.
5. **Paper I, Lemma 8.1 (`lem:Qform`)**:
   - Lower bound on `MinimalCoupling.fullForm` (and with bounded potentials) by `inf σ(h^∞_{n_e})`
     on the smooth localized tensor core `C_c¹(𝒞_e) ⊗_alg ℱ_fin`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set ContinuousMap
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap ContDiff

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators

/-! ### Section 1: Sharp-Band `CouplingData`, Ball/Outer Split, and Fock Factorization (Step (i)) -/

section BandSplit

/-- Sharp ball momentum cutoff form factor `(2π)^{-3/2} 1_{|k| < π}(k)` on `ℝ³`. -/
def bandFormFactor (k : Vec3) : ℂ :=
  if ‖k‖ < Real.pi then (((Real.sqrt (2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ) else 0

/-- Helper: `L²` membership of `k ↦ ‖k‖⁻¹ * 1_{|k| < π}(k)` on `ℝ³`, using
`ErrorKernel.lintegral_inv_norm_sq_ball_le`. -/
private lemma memLp_inv_norm_indicator_ball :
    MemLp (fun k : Vec3 => if ‖k‖ < Real.pi then (‖k‖⁻¹ : ℝ) else 0) 2
      (volume : Measure Vec3) := by
  have hmeas_ball : MeasurableSet (Metric.ball (0 : Vec3) Real.pi) :=
    Metric.isOpen_ball.measurableSet
  have hfun : (fun k : Vec3 => if ‖k‖ < Real.pi then (‖k‖⁻¹ : ℝ) else 0) =
      Set.indicator (Metric.ball (0 : Vec3) Real.pi) (fun k : Vec3 => ‖k‖⁻¹) := by
    ext k
    by_cases hk : ‖k‖ < Real.pi
    · simp [hk]
    · simp [hk]
  rw [hfun]
  have hmeas : AEStronglyMeasurable
      (Set.indicator (Metric.ball (0 : Vec3) Real.pi) (fun k : Vec3 => ‖k‖⁻¹)) volume :=
    ((continuous_norm.measurable.inv).aestronglyMeasurable).indicator hmeas_ball
  rw [MemLp, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas,
    eLpNorm'_eq_lintegral_enorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlint : ∫⁻ k : Vec3,
        ‖Set.indicator (Metric.ball (0 : Vec3) Real.pi) (fun k : Vec3 => ‖k‖⁻¹) k‖ₑ ^ (2 : ℝ)
        ∂volume =
      ∫⁻ k in Metric.ball (0 : Vec3) Real.pi, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := by
    rw [← lintegral_indicator hmeas_ball]
    refine lintegral_congr fun k => ?_
    by_cases hk : k ∈ Metric.ball (0 : Vec3) Real.pi
    · simp only [Set.indicator_of_mem hk]
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg k)), inv_pow]
    · simp [Set.indicator_of_notMem hk]
  rw [hlint]
  exact ((lintegral_inv_norm_sq_ball_le Real.pi_pos).trans_lt ENNReal.ofReal_lt_top).ne

/-- Sharp-band 3D Pauli–Fierz coupling data (`|k| < π`, `formFactor = (2π)^{-3/2} 1_{|k| < π}`). -/
def bandCouplingData : CouplingData 3 where
  formFactor := bandFormFactor
  meas := by
    have hball : MeasurableSet {k : Vec3 | ‖k‖ < Real.pi} :=
      measurableSet_lt continuous_norm.measurable measurable_const
    have heq : bandFormFactor =
        Set.indicator {k : Vec3 | ‖k‖ < Real.pi}
          (fun _ => (((Real.sqrt (2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ)) := by
      ext k; by_cases hk : ‖k‖ < Real.pi <;> simp [bandFormFactor, hk]
    rw [heq]
    exact aestronglyMeasurable_const.indicator hball
  sqrtOmega_memLp := by
    have hball : MeasurableSet (Metric.ball (0 : Vec3) Real.pi) :=
      Metric.isOpen_ball.measurableSet
    have hfin : volume (Metric.ball (0 : Vec3) Real.pi) ≠ ⊤ :=
      measure_ball_lt_top.ne
    let C : ℝ := Real.sqrt Real.pi * (Real.sqrt (2 * Real.pi) ^ 3)⁻¹
    have hdom : MemLp (Set.indicator (Metric.ball (0 : Vec3) Real.pi) (fun _ : Vec3 => C)) 2
        (volume : Measure Vec3) :=
      memLp_indicator_const 2 hball.nullMeasurableSet C (Or.inr hfin)
    have hmeas : AEStronglyMeasurable
        (fun k : Vec3 => (Real.sqrt ‖k‖ : ℂ) * bandFormFactor k) volume := by
      have hball' : MeasurableSet {k : Vec3 | ‖k‖ < Real.pi} :=
        measurableSet_lt continuous_norm.measurable measurable_const
      have h1 : Measurable (fun k : Vec3 => (Real.sqrt ‖k‖ : ℂ)) := by fun_prop
      have heq : bandFormFactor =
          Set.indicator {k : Vec3 | ‖k‖ < Real.pi}
            (fun _ => (((Real.sqrt (2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ)) := by
        ext k; by_cases hk : ‖k‖ < Real.pi <;> simp [bandFormFactor, hk]
      rw [heq]
      exact h1.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hball')
    refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
    by_cases hk : ‖k‖ < Real.pi
    · have hm : k ∈ Metric.ball (0 : Vec3) Real.pi := by rwa [Metric.mem_ball, dist_zero_right]
      simp only [bandFormFactor, hk, ↓reduceIte, Set.indicator_of_mem hm, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3))]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk.le) (by positivity)
    · simp [bandFormFactor, hk]
  invSqrtOmega_memLp := by
    have hpi := Real.pi_pos
    let C : ℝ := Real.sqrt Real.pi * (Real.sqrt (2 * Real.pi) ^ 3)⁻¹
    have hdom : MemLp (fun k : Vec3 => C * (if ‖k‖ < Real.pi then (‖k‖⁻¹ : ℝ) else 0)) 2
        (volume : Measure Vec3) :=
      memLp_inv_norm_indicator_ball.const_mul C
    have hmeas : AEStronglyMeasurable
        (fun k : Vec3 => ((Real.sqrt ‖k‖)⁻¹ : ℂ) * bandFormFactor k) volume := by
      have hball' : MeasurableSet {k : Vec3 | ‖k‖ < Real.pi} :=
        measurableSet_lt continuous_norm.measurable measurable_const
      have h1 : Measurable (fun k : Vec3 => ((Real.sqrt ‖k‖)⁻¹ : ℂ)) := by fun_prop
      have heq : bandFormFactor =
          Set.indicator {k : Vec3 | ‖k‖ < Real.pi}
            (fun _ => (((Real.sqrt (2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ)) := by
        ext k; by_cases hk : ‖k‖ < Real.pi <;> simp [bandFormFactor, hk]
      rw [heq]
      exact h1.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hball')
    refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
    by_cases hk : ‖k‖ < Real.pi
    · by_cases hk0 : k = 0
      · subst hk0; simp [bandFormFactor]
      · have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk0
        simp only [bandFormFactor, hk, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3))]
        have hsqrt_le : (Real.sqrt ‖k‖)⁻¹ ≤ Real.sqrt Real.pi * ‖k‖⁻¹ := by
          have hsq : Real.sqrt ‖k‖ * Real.sqrt ‖k‖ = ‖k‖ := Real.mul_self_sqrt hkn.le
          have hspos : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hkn
          have hle : Real.sqrt ‖k‖ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt hk.le
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hspos hkn, one_mul]
          calc ‖k‖ = Real.sqrt ‖k‖ * Real.sqrt ‖k‖ := hsq.symm
            _ ≤ Real.sqrt Real.pi * Real.sqrt ‖k‖ :=
                mul_le_mul_of_nonneg_right hle hspos.le
        dsimp only [C]
        calc (Real.sqrt ‖k‖)⁻¹ * (Real.sqrt (2 * Real.pi) ^ 3)⁻¹
            ≤ (Real.sqrt Real.pi * ‖k‖⁻¹) * (Real.sqrt (2 * Real.pi) ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
          _ = Real.sqrt Real.pi * (Real.sqrt (2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹ := by ring
    · simp [bandFormFactor, hk]
  invOmega_memLp := by
    let C : ℝ := (Real.sqrt (2 * Real.pi) ^ 3)⁻¹
    have hdom : MemLp (fun k : Vec3 => C * (if ‖k‖ < Real.pi then (‖k‖⁻¹ : ℝ) else 0)) 2
        (volume : Measure Vec3) :=
      memLp_inv_norm_indicator_ball.const_mul C
    have hmeas : AEStronglyMeasurable
        (fun k : Vec3 => (‖k‖⁻¹ : ℂ) * bandFormFactor k) volume := by
      have hball' : MeasurableSet {k : Vec3 | ‖k‖ < Real.pi} :=
        measurableSet_lt continuous_norm.measurable measurable_const
      have h1 : Measurable (fun k : Vec3 => (‖k‖⁻¹ : ℂ)) := by fun_prop
      have heq : bandFormFactor =
          Set.indicator {k : Vec3 | ‖k‖ < Real.pi}
            (fun _ => (((Real.sqrt (2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ)) := by
        ext k; by_cases hk : ‖k‖ < Real.pi <;> simp [bandFormFactor, hk]
      rw [heq]
      exact h1.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hball')
    refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
    by_cases hk : ‖k‖ < Real.pi
    · simp only [bandFormFactor, hk, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k),
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3))]
      dsimp only [C]; rw [mul_comm]
    · simp [bandFormFactor, hk]
  conj_neg := Eventually.of_forall fun k => by
    unfold bandFormFactor
    rw [norm_neg]
    split_ifs <;> simp

/-- First-derivative sharp-band coupling data with form factor `(-i k_r) bandFormFactor k`, used
to establish `ContDiff ℝ 2` of `x ↦ couplingVec bandCouplingData x μ` cleanly. -/
def bandCouplingDataDeriv1 (r : Fin 3) : CouplingData 3 where
  formFactor k := (-Complex.I * (k r : ℂ)) * bandFormFactor k
  meas :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))).aestronglyMeasurable).mul
      bandCouplingData.meas
  sqrtOmega_memLp := by
    refine (bandCouplingData.sqrtOmega_memLp.norm.const_mul Real.pi).mono' ?_ ?_
    · have h1 : Measurable (fun k : Vec3 => (Real.sqrt ‖k‖ : ℂ)) := by fun_prop
      have h2 : Continuous (fun k : Vec3 => -Complex.I * (k r : ℂ)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul bandCouplingData.meas)
    · refine Eventually.of_forall fun k => ?_
      by_cases hk : ‖k‖ < Real.pi
      · have hkr : |k r| ≤ Real.pi :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r : |k r| ≤ ‖k‖).trans hk.le
        change ‖(Real.sqrt ‖k‖ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖(Real.sqrt ‖k‖ : ℂ) * bandFormFactor k‖
        rw [show (Real.sqrt ‖k‖ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k) =
            (-Complex.I * (k r : ℂ)) * ((Real.sqrt ‖k‖ : ℂ) * bandFormFactor k) by ring,
          norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hkr (norm_nonneg _)
      · change ‖(Real.sqrt ‖k‖ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖(Real.sqrt ‖k‖ : ℂ) * bandFormFactor k‖
        simp [bandFormFactor, hk]
  invSqrtOmega_memLp := by
    refine (bandCouplingData.invSqrtOmega_memLp.norm.const_mul Real.pi).mono' ?_ ?_
    · have h1 : Measurable (fun k : Vec3 => ((Real.sqrt ‖k‖)⁻¹ : ℂ)) := by fun_prop
      have h2 : Continuous (fun k : Vec3 => -Complex.I * (k r : ℂ)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul bandCouplingData.meas)
    · refine Eventually.of_forall fun k => ?_
      by_cases hk : ‖k‖ < Real.pi
      · have hkr : |k r| ≤ Real.pi :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r : |k r| ≤ ‖k‖).trans hk.le
        change ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * bandFormFactor k‖
        rw [show ((Real.sqrt ‖k‖)⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k) =
            (-Complex.I * (k r : ℂ)) * (((Real.sqrt ‖k‖)⁻¹ : ℂ) * bandFormFactor k) by ring,
          norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hkr (norm_nonneg _)
      · change ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * bandFormFactor k‖
        simp [bandFormFactor, hk]
  invOmega_memLp := by
    refine (bandCouplingData.invOmega_memLp.norm.const_mul Real.pi).mono' ?_ ?_
    · have h1 : Measurable (fun k : Vec3 => (‖k‖⁻¹ : ℂ)) := by fun_prop
      have h2 : Continuous (fun k : Vec3 => -Complex.I * (k r : ℂ)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul bandCouplingData.meas)
    · refine Eventually.of_forall fun k => ?_
      by_cases hk : ‖k‖ < Real.pi
      · have hkr : |k r| ≤ Real.pi :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r : |k r| ≤ ‖k‖).trans hk.le
        change ‖(‖k‖⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖(‖k‖⁻¹ : ℂ) * bandFormFactor k‖
        rw [show (‖k‖⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k) =
            (-Complex.I * (k r : ℂ)) * ((‖k‖⁻¹ : ℂ) * bandFormFactor k) by ring,
          norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hkr (norm_nonneg _)
      · change ‖(‖k‖⁻¹ : ℂ) * ((-Complex.I * (k r : ℂ)) * bandFormFactor k)‖ ≤
          Real.pi * ‖(‖k‖⁻¹ : ℂ) * bandFormFactor k‖
        simp [bandFormFactor, hk]
  conj_neg := by
    filter_upwards [bandCouplingData.conj_neg] with k hk
    change starRingEnd ℂ ((-Complex.I * (k r : ℂ)) * bandFormFactor k) =
      (-Complex.I * (((-k) r : ℝ) : ℂ)) * bandFormFactor (-k)
    have hk' : starRingEnd ℂ (bandFormFactor k) = bandFormFactor (-k) := hk
    rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hk']
    simp only [PiLp.neg_apply, Complex.ofReal_neg]
    ring

/-- Exact componentwise agreement of `transverseProj k (stdBasis i)` with `ErrorKernel.Pperp k j i`
for every `k ≠ 0`. -/
lemma transverseProj_stdBasis_eq_Pperp {k : Vec3} (hk : k ≠ 0) (i j : Fin 3) :
    transverseProj k (stdBasis i) j = Pperp k j i := by
  unfold transverseProj Pperp
  simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
  have h1 : (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) := by
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have hin : ⟪k, stdBasis i⟫_ℝ = k i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, stdBasis_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, hin]
  ring

/-- Exact a.e. equality between `couplingVec bandCouplingData x i` and
`ErrorKernel.derivFormFactor 0 x k i j`. -/
theorem couplingVec_band_coeFn_ae (x : Vec3) (i : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, ∀ j : Fin 3,
      (couplingVec bandCouplingData x i).toLp k j = derivFormFactor 0 x k i j := by
  have hzero : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
  filter_upwards [couplingVec_coeFn_ae bandCouplingData x i, hzero] with k hk hk0 j
  rw [hk]
  unfold couplingVecFun derivFormFactor kPow
  change ((((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) •
      (bandFormFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) •
        vecToComplex 3 (transverseProj k (stdBasis i))) j = _
  unfold bandFormFactor
  by_cases hlt : ‖k‖ < Real.pi
  · have hnot : ¬ (k = 0 ∨ Real.pi ≤ ‖k‖) := by push Not; exact ⟨hk0, hlt⟩
    simp only [hlt, hnot, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one, vecToComplex_apply]
    rw [transverseProj_stdBasis_eq_Pperp hk0 i j, ← neg_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    ring
  · have hcond : k = 0 ∨ Real.pi ≤ ‖k‖ := Or.inr (not_lt.mp hlt)
    simp [hlt, hcond]

/-- `couplingVec bandCouplingData x i` vanishes a.e. on `π ≤ ‖k‖`. -/
lemma couplingVec_band_ae_zero_outer (x : Vec3) (i : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (couplingVec bandCouplingData x i).toLp k = 0 := by
  filter_upwards [couplingVec_coeFn_ae bandCouplingData x i] with k hk hge
  rw [hk]
  change (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) •
      (bandFormFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) •
        vecToComplex 3 (transverseProj k (stdBasis i)) = 0
  unfold bandFormFactor
  simp [not_lt.mpr hge]

/-- Exact equality `couplingVec (bandCouplingDataDeriv1 r) x i = (-i) • couplingVecK bandCouplingData x r i`. -/
lemma couplingVec_bandDeriv1_eq (r : Fin 3) (x : Vec3) (i : Fin 3) :
    couplingVec (bandCouplingDataDeriv1 r) x i =
      (-Complex.I) • couplingVecK bandCouplingData x r i := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [couplingVec_coeFn_ae (bandCouplingDataDeriv1 r) x i,
    Lp.coeFn_smul (-Complex.I) (couplingVecK bandCouplingData x r i).toLp,
    couplingVecK_coeFn_ae bandCouplingData x r i] with k h1 h2 h3
  rw [TransversePhotonSpace.toLp_smul, h2, Pi.smul_apply, h1, h3]
  unfold couplingVecKFun couplingVecFun bandCouplingDataDeriv1
  dsimp only
  simp only [smul_smul]
  refine congrArg (· • vecToComplex 3 (transverseProj k (stdBasis i))) ?_
  change (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) *
      ((-Complex.I * (k r : ℂ)) * bandFormFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) =
    -Complex.I * ((k r : ℂ) * ((((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) *
      (bandFormFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))))))
  ring

/-! #### Ball and Outer Subspaces of `L²(ℝ³; ℂ³)` and `TransversePhotonSpace 3` -/

/-- Closed subspace `L²({|k| < π}; ℂ³)` realized inside `L²(ℝ³; ℂ³)`. -/
def ballFieldSubmodule : Submodule ℂ (Lp Vec3C 2 (volume : Measure Vec3)) where
  carrier := {f | ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → f k = 0}
  zero_mem' := by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (0 : Lp Vec3C 2 volume) k = 0
    filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k hk _
    exact hk
  add_mem' := fun {f g} hf hg => by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (f + g : Lp Vec3C 2 volume) k = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with k hadd hf' hg' hge
    simp only [Pi.add_apply] at hadd
    rw [hadd, hf' hge, hg' hge, add_zero]
  smul_mem' := fun c {f} hf => by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (c • f : Lp Vec3C 2 volume) k = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with k hsm hf' hge
    simp only [Pi.smul_apply] at hsm
    rw [hsm, hf' hge, smul_zero]

/-- Helper: closedness of the subspace of `L²` functions vanishing a.e. on a measurable set `S`. -/
private lemma isClosed_vanish_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Set Vec3) :
    IsClosed {f : Lp E 2 (volume : Measure Vec3) | ∀ᵐ k : Vec3 ∂volume, k ∈ S → f k = 0} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu htend
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [hφ_ae, ae_all_iff.mpr fun n => hu (φ n)] with k hk hzero hkS
  have h0 : (fun n => (u (φ n) : Vec3 → E) k) = fun _ => (0 : E) := funext fun n => hzero n hkS
  rw [h0] at hk
  exact tendsto_nhds_unique hk tendsto_const_nhds

lemma isClosed_ballFieldSubmodule :
    IsClosed (ballFieldSubmodule : Set (Lp Vec3C 2 (volume : Measure Vec3))) :=
  isClosed_vanish_ae {k : Vec3 | Real.pi ≤ ‖k‖}

/-- The band-limited one-photon field space `ℌ = L²({|k| < π}; ℂ³)` of Paper I §5.1. -/
abbrev BallFieldSpace : Type := ballFieldSubmodule

instance : CompleteSpace BallFieldSpace :=
  isClosed_ballFieldSubmodule.completeSpace_coe

/-- Closed subspace of transverse modes supported on the ball `|k| < π`. -/
def ballTransverseSubmodule : Submodule ℂ (TransversePhotonSpace 3) where
  carrier := {f | ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → f.toLp k = 0}
  zero_mem' := ballFieldSubmodule.zero_mem
  add_mem' := fun hf hg => ballFieldSubmodule.add_mem hf hg
  smul_mem' := fun c _ hf => ballFieldSubmodule.smul_mem c hf

/-- Closed subspace of transverse modes supported on the outer region `π ≤ |k|`. -/
def outerTransverseSubmodule : Submodule ℂ (TransversePhotonSpace 3) where
  carrier := {f | ∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → f.toLp k = 0}
  zero_mem' := by
    change ∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → (0 : TransversePhotonSpace 3).toLp k = 0
    filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k hk _
    exact hk
  add_mem' := fun {f g} hf hg => by
    change ∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → (f + g : TransversePhotonSpace 3).toLp k = 0
    filter_upwards [Lp.coeFn_add f.toLp g.toLp, hf, hg] with k hadd hf' hg' hlt
    change (f.toLp + g.toLp : Lp Vec3C 2 volume) k = 0
    simp only [Pi.add_apply] at hadd
    rw [hadd, hf' hlt, hg' hlt, add_zero]
  smul_mem' := fun c {f} hf => by
    change ∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → (c • f : TransversePhotonSpace 3).toLp k = 0
    filter_upwards [Lp.coeFn_smul c f.toLp, hf] with k hsm hf' hlt
    change (c • f.toLp : Lp Vec3C 2 volume) k = 0
    simp only [Pi.smul_apply] at hsm
    rw [hsm, hf' hlt, smul_zero]

lemma isClosed_ballTransverseSubmodule :
    IsClosed (ballTransverseSubmodule : Set (TransversePhotonSpace 3)) :=
  isClosed_ballFieldSubmodule.preimage (TransversePhotonSpace.incl 3).continuous

lemma isClosed_outerTransverseSubmodule :
    IsClosed (outerTransverseSubmodule : Set (TransversePhotonSpace 3)) :=
  (isClosed_vanish_ae {k : Vec3 | ‖k‖ < Real.pi}).preimage (TransversePhotonSpace.incl 3).continuous

/-- Transverse ball one-photon space `ℌ_{<π}`. -/
abbrev BallTransverse : Type := ballTransverseSubmodule

/-- Transverse outer one-photon space `ℌ_{≥π}`. -/
abbrev OuterTransverse : Type := outerTransverseSubmodule

instance : CompleteSpace BallTransverse :=
  isClosed_ballTransverseSubmodule.completeSpace_coe

instance : CompleteSpace OuterTransverse :=
  isClosed_outerTransverseSubmodule.completeSpace_coe

/-- Indicator restriction of a transverse photon vector to any measurable set `S ⊆ ℝ³`. -/
private lemma memLp_indicator_transverse {S : Set Vec3} (hS : MeasurableSet S)
    (f : TransversePhotonSpace 3) :
    MemLp (S.indicator (f.toLp : Vec3 → Vec3C)) 2 (volume : Measure Vec3) :=
  (Lp.memLp f.toLp).indicator hS.nullMeasurableSet

private def restrictTransverse {S : Set Vec3} (hS : MeasurableSet S)
    (f : TransversePhotonSpace 3) : TransversePhotonSpace 3 :=
  TransversePhotonSpace.mk ((memLp_indicator_transverse hS f).toLp _) (by
    filter_upwards [(memLp_indicator_transverse hS f).coeFn_toLp, f.ae_transverse] with k h1 h2
    rw [h1]
    by_cases hk : k ∈ S
    · simp only [Set.indicator_of_mem hk]; exact h2
    · simp [Set.indicator_of_notMem hk])

private lemma restrictTransverse_coeFn_ae {S : Set Vec3} (hS : MeasurableSet S)
    (f : TransversePhotonSpace 3) :
    ((restrictTransverse hS f).toLp : Vec3 → Vec3C) =ᵐ[volume]
      S.indicator (f.toLp : Vec3 → Vec3C) :=
  (memLp_indicator_transverse hS f).coeFn_toLp

private lemma measurableSet_ballPi : MeasurableSet {k : Vec3 | ‖k‖ < Real.pi} :=
  measurableSet_lt continuous_norm.measurable measurable_const

private lemma measurableSet_outerPi : MeasurableSet {k : Vec3 | Real.pi ≤ ‖k‖} :=
  measurableSet_le measurable_const continuous_norm.measurable

private def projBallTransverse (f : TransversePhotonSpace 3) : BallTransverse :=
  ⟨restrictTransverse measurableSet_ballPi f, by
    filter_upwards [restrictTransverse_coeFn_ae measurableSet_ballPi f] with k hk hge
    rw [hk, Set.indicator_of_notMem (show k ∉ {k : Vec3 | ‖k‖ < Real.pi} by
      simp [not_lt.mpr hge])]⟩

private def projOuterTransverse (f : TransversePhotonSpace 3) : OuterTransverse :=
  ⟨restrictTransverse measurableSet_outerPi f, by
    filter_upwards [restrictTransverse_coeFn_ae measurableSet_outerPi f] with k hk hlt
    rw [hk, Set.indicator_of_notMem (show k ∉ {k : Vec3 | Real.pi ≤ ‖k‖} by
      simp [not_le.mpr hlt])]⟩

private lemma projBallTransverse_coeFn_ae (f : TransversePhotonSpace 3) :
    ((projBallTransverse f).1.toLp : Vec3 → Vec3C) =ᵐ[volume]
      {k : Vec3 | ‖k‖ < Real.pi}.indicator (f.toLp : Vec3 → Vec3C) :=
  restrictTransverse_coeFn_ae measurableSet_ballPi f

private lemma projOuterTransverse_coeFn_ae (f : TransversePhotonSpace 3) :
    ((projOuterTransverse f).1.toLp : Vec3 → Vec3C) =ᵐ[volume]
      {k : Vec3 | Real.pi ≤ ‖k‖}.indicator (f.toLp : Vec3 → Vec3C) :=
  restrictTransverse_coeFn_ae measurableSet_outerPi f

private lemma inner_ball_outer_eq_zero (f : BallTransverse) (g : OuterTransverse) :
    ⟪(f : TransversePhotonSpace 3), (g : TransversePhotonSpace 3)⟫_ℂ = 0 := by
  rw [← TransversePhotonSpace.inner_toLp, L2.inner_def (𝕜 := ℂ)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [f.2, g.2] with k hf hg
  by_cases hlt : ‖k‖ < Real.pi
  · rw [hg hlt, inner_zero_right]; rfl
  · rw [hf (not_lt.mp hlt), inner_zero_left]; rfl

/-- Exact orthogonal unitary splitting
`TransversePhotonSpace 3 ≃ₗᵢ[ℂ] WithLp 2 (BallTransverse × OuterTransverse)`. -/
def transverseSplitEquiv :
    TransversePhotonSpace 3 ≃ₗᵢ[ℂ] WithLp 2 (BallTransverse × OuterTransverse) where
  toFun f := WithLp.toLp 2 (projBallTransverse f, projOuterTransverse f)
  invFun p := p.ofLp.1.1 + p.ofLp.2.1
  map_add' f g := by
    apply (WithLp.equiv 2 (BallTransverse × OuterTransverse)).injective
    ext1
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projBallTransverse_coeFn_ae (f + g),
        Lp.coeFn_add (projBallTransverse f).1.toLp (projBallTransverse g).1.toLp,
        projBallTransverse_coeFn_ae f, projBallTransverse_coeFn_ae g,
        Lp.coeFn_add f.toLp g.toLp] with k h1 h2 h3 h4 h5
      change ((projBallTransverse (f + g)).1.toLp : Vec3 → Vec3C) k =
        ((projBallTransverse f).1.toLp + (projBallTransverse g).1.toLp : Lp Vec3C 2 volume) k
      simp only [Pi.add_apply] at h2 h5
      rw [h1, h2, h3, h4]
      by_cases hk : ‖k‖ < Real.pi
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hk)]
        exact h5
      · simp [Set.indicator_of_notMem, hk]
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projOuterTransverse_coeFn_ae (f + g),
        Lp.coeFn_add (projOuterTransverse f).1.toLp (projOuterTransverse g).1.toLp,
        projOuterTransverse_coeFn_ae f, projOuterTransverse_coeFn_ae g,
        Lp.coeFn_add f.toLp g.toLp] with k h1 h2 h3 h4 h5
      change ((projOuterTransverse (f + g)).1.toLp : Vec3 → Vec3C) k =
        ((projOuterTransverse f).1.toLp + (projOuterTransverse g).1.toLp : Lp Vec3C 2 volume) k
      simp only [Pi.add_apply] at h2 h5
      rw [h1, h2, h3, h4]
      by_cases hk : Real.pi ≤ ‖k‖
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hk)]
        exact h5
      · simp [Set.indicator_of_notMem, hk]
  map_smul' c f := by
    apply (WithLp.equiv 2 (BallTransverse × OuterTransverse)).injective
    ext1
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projBallTransverse_coeFn_ae (c • f),
        Lp.coeFn_smul c (projBallTransverse f).1.toLp,
        projBallTransverse_coeFn_ae f, Lp.coeFn_smul c f.toLp] with k h1 h2 h3 h4
      change ((projBallTransverse (c • f)).1.toLp : Vec3 → Vec3C) k =
        (c • (projBallTransverse f).1.toLp : Lp Vec3C 2 volume) k
      simp only [Pi.smul_apply] at h2 h4
      rw [h1, h2, h3]
      by_cases hk : ‖k‖ < Real.pi
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hk)]
        exact h4
      · simp [Set.indicator_of_notMem, hk]
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projOuterTransverse_coeFn_ae (c • f),
        Lp.coeFn_smul c (projOuterTransverse f).1.toLp,
        projOuterTransverse_coeFn_ae f, Lp.coeFn_smul c f.toLp] with k h1 h2 h3 h4
      change ((projOuterTransverse (c • f)).1.toLp : Vec3 → Vec3C) k =
        (c • (projOuterTransverse f).1.toLp : Lp Vec3C 2 volume) k
      simp only [Pi.smul_apply] at h2 h4
      rw [h1, h2, h3]
      by_cases hk : Real.pi ≤ ‖k‖
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hk),
          Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hk)]
        exact h4
      · simp [Set.indicator_of_notMem, hk]
  left_inv f := by
    change (projBallTransverse f).1 + (projOuterTransverse f).1 = f
    apply TransversePhotonSpace.ext_ae
    filter_upwards [Lp.coeFn_add (projBallTransverse f).1.toLp (projOuterTransverse f).1.toLp,
      projBallTransverse_coeFn_ae f, projOuterTransverse_coeFn_ae f] with k hadd h1 h2
    change ((projBallTransverse f).1.toLp + (projOuterTransverse f).1.toLp : Lp Vec3C 2 volume) k = _
    simp only [Pi.add_apply] at hadd
    rw [hadd, h1, h2]
    by_cases hlt : ‖k‖ < Real.pi
    · have hnot : ¬ Real.pi ≤ ‖k‖ := not_le.mpr hlt
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hlt, hnot]
    · have hge : Real.pi ≤ ‖k‖ := not_lt.mp hlt
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hlt, hge]
  right_inv p := by
    apply (WithLp.equiv 2 (BallTransverse × OuterTransverse)).injective
    ext1
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projBallTransverse_coeFn_ae (p.ofLp.1.1 + p.ofLp.2.1),
        Lp.coeFn_add p.ofLp.1.1.toLp p.ofLp.2.1.toLp, p.ofLp.1.2, p.ofLp.2.2] with k h1 hadd hp1 hp2
      change ((projBallTransverse (p.ofLp.1.1 + p.ofLp.2.1)).1.toLp : Vec3 → Vec3C) k = _
      simp only [Pi.add_apply] at hadd
      rw [h1]
      by_cases hlt : ‖k‖ < Real.pi
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ < Real.pi} from hlt)]
        change (p.ofLp.1.1.toLp + p.ofLp.2.1.toLp : Lp Vec3C 2 volume) k = _
        rw [hadd, hp2 hlt, add_zero]; rfl
      · rw [Set.indicator_of_notMem (show k ∉ {k : Vec3 | ‖k‖ < Real.pi} from hlt)]
        exact (hp1 (not_lt.mp hlt)).symm
    · apply Subtype.ext; apply TransversePhotonSpace.ext_ae
      filter_upwards [projOuterTransverse_coeFn_ae (p.ofLp.1.1 + p.ofLp.2.1),
        Lp.coeFn_add p.ofLp.1.1.toLp p.ofLp.2.1.toLp, p.ofLp.1.2, p.ofLp.2.2] with k h1 hadd hp1 hp2
      change ((projOuterTransverse (p.ofLp.1.1 + p.ofLp.2.1)).1.toLp : Vec3 → Vec3C) k = _
      simp only [Pi.add_apply] at hadd
      rw [h1]
      by_cases hge : Real.pi ≤ ‖k‖
      · rw [Set.indicator_of_mem (show k ∈ {k : Vec3 | Real.pi ≤ ‖k‖} from hge)]
        change (p.ofLp.1.1.toLp + p.ofLp.2.1.toLp : Lp Vec3C 2 volume) k = _
        rw [hadd, hp1 hge, zero_add]; rfl
      · rw [Set.indicator_of_notMem (show k ∉ {k : Vec3 | Real.pi ≤ ‖k‖} from hge)]
        exact (hp2 (not_le.mp hge)).symm
  norm_map' f := by
    change ‖WithLp.toLp 2 (projBallTransverse f, projOuterTransverse f)‖ = ‖f‖
    have hsum : (projBallTransverse f).1 + (projOuterTransverse f).1 = f := by
      apply TransversePhotonSpace.ext_ae
      filter_upwards [Lp.coeFn_add (projBallTransverse f).1.toLp (projOuterTransverse f).1.toLp,
        projBallTransverse_coeFn_ae f, projOuterTransverse_coeFn_ae f] with k hadd h1 h2
      change ((projBallTransverse f).1.toLp + (projOuterTransverse f).1.toLp : Lp Vec3C 2 volume) k = _
      simp only [Pi.add_apply] at hadd
      rw [hadd, h1, h2]
      by_cases hlt : ‖k‖ < Real.pi
      · have hnot : ¬ Real.pi ≤ ‖k‖ := not_le.mpr hlt
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hlt, hnot]
      · have hge : Real.pi ≤ ‖k‖ := not_lt.mp hlt
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hlt, hge]
    have hsq : ‖WithLp.toLp 2 (projBallTransverse f, projOuterTransverse f)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have horth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (projBallTransverse f).1 (projOuterTransverse f).1
        (inner_ball_outer_eq_zero (projBallTransverse f) (projOuterTransverse f))
      rw [hsum] at horth
      simpa [sq] using horth.symm
    nlinarith [norm_nonneg (WithLp.toLp 2 (projBallTransverse f, projOuterTransverse f)),
      norm_nonneg f]

lemma transverseSplitEquiv_symm_apply (p : WithLp 2 (BallTransverse × OuterTransverse)) :
    transverseSplitEquiv.symm p = p.ofLp.1.1 + p.ofLp.2.1 := rfl

lemma transverseSplitEquiv_ball (f : BallTransverse) :
    transverseSplitEquiv (f : TransversePhotonSpace 3) = WithLp.toLp 2 (f, (0 : OuterTransverse)) := by
  apply transverseSplitEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, transverseSplitEquiv_symm_apply]
  exact (add_zero (f : TransversePhotonSpace 3)).symm

lemma transverseSplitEquiv_outer (g : OuterTransverse) :
    transverseSplitEquiv (g : TransversePhotonSpace 3) = WithLp.toLp 2 ((0 : BallTransverse), g) := by
  apply transverseSplitEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, transverseSplitEquiv_symm_apply]
  exact (zero_add (g : TransversePhotonSpace 3)).symm

/-- Canonical Fock-space factorization of the 3D transverse photon Fock space into ball (`|k| < π`)
and outer (`|k| ≥ π`) modes (`sec8_proof.tex`, Step (i)). -/
def fockBandSplitEquiv :
    FockSpace (TransversePhotonSpace 3) ≃ₗᵢ[ℂ]
      HilbertTensor (FockSpace BallTransverse) (FockSpace OuterTransverse) :=
  (secondQuantUnitary transverseSplitEquiv).trans fockProdEquiv

/-! #### One-Particle Frequency Operators on `BallFieldSpace`, `BallTransverse`, `OuterTransverse` -/

/-- Bounded frequency multiplication `f ↦ ‖k‖ f` on `BallFieldSpace` (`‖k‖ ≤ π` a.e.). -/
def bandFreqOp : SelfAdjointOperator BallFieldSpace :=
  multOpSubspace (volume : Measure Vec3) Vec3C
    ballFieldSubmodule isClosed_ballFieldSubmodule
    (fun φ _ _ f hf => by
      change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (hf.toLp _) k = 0
      filter_upwards [hf.coeFn_toLp, f.2] with k hk hf0 hge
      rw [hk, hf0 hge, smul_zero])
    (fun m' f hf => by
      change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (hf.toLp _) k = 0
      filter_upwards [hf.coeFn_toLp, f.2] with k hk hf0 hge
      rw [hk, hf0 hge, smul_zero])
    continuous_norm.measurable

lemma bandFreqOp_mem_domain (f : BallFieldSpace) :
    f ∈ bandFreqOp.toPMap.domain := by
  change MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (f.1 : Vec3 → Vec3C) k) 2 volume
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (f.1 : Vec3 → Vec3C) k) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.1)
  refine ((Lp.memLp f.1).norm.const_mul Real.pi).mono' hmeas ?_
  filter_upwards [f.2] with k hf0
  by_cases hlt : ‖k‖ < Real.pi
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
  · rw [hf0 (not_lt.mp hlt), smul_zero, norm_zero, mul_zero]

lemma bandFreqOp_coeFn_ae (f : bandFreqOp.toPMap.domain) :
    ((bandFreqOp.toPMap f).1 : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((‖k‖ : ℝ) : ℂ) • (f.1.1 : Vec3 → Vec3C) k :=
  f.2.coeFn_toLp

lemma bandFreqOp_isSemiboundedBelow_zero :
    bandFreqOp.toPMap.IsSemiboundedBelow 0 := by
  refine ⟨bandFreqOp.isSymmetric, fun f => ?_⟩
  exact (multOp_isSemiboundedBelow (volume : Measure Vec3) Vec3C
    continuous_norm.measurable (Eventually.of_forall fun k => norm_nonneg k)).2 ⟨f.1.1, f.2⟩

private lemma norm_bandFreqOp_le (f : BallFieldSpace) :
    ‖bandFreqOp.toPMap ⟨f, bandFreqOp_mem_domain f⟩‖ ≤ Real.pi * ‖f‖ := by
  change ‖(bandFreqOp.toPMap ⟨f, bandFreqOp_mem_domain f⟩).1‖ ≤ Real.pi * ‖f.1‖
  have hsq : ‖(bandFreqOp.toPMap ⟨f, bandFreqOp_mem_domain f⟩).1‖ ^ 2 ≤ (Real.pi * ‖f.1‖) ^ 2 := by
    rw [DirectIntegral.norm_sq_eq_integral, mul_pow, DirectIntegral.norm_sq_eq_integral,
      ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Lp.memLp f.1).norm.integrable_sq.const_mul (Real.pi ^ 2)) ?_
    filter_upwards [bandFreqOp_coeFn_ae ⟨f, bandFreqOp_mem_domain f⟩, f.2] with k hk hf0
    rw [hk]
    by_cases hlt : ‖k‖ < Real.pi
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg k) hlt.le 2) (sq_nonneg _)
    · rw [hf0 (not_lt.mp hlt), smul_zero, norm_zero]; simp
  have hnn : 0 ≤ Real.pi * ‖f.1‖ := mul_nonneg Real.pi_pos.le (norm_nonneg f.1)
  nlinarith [norm_nonneg (bandFreqOp.toPMap ⟨f, bandFreqOp_mem_domain f⟩).1, hnn]

/-- Bounded frequency multiplication `f ↦ ‖k‖ f` as a continuous linear map on `BallFieldSpace`. -/
def bandFreqCLM : BallFieldSpace →L[ℂ] BallFieldSpace :=
  LinearMap.mkContinuous
    { toFun := fun f => bandFreqOp.toPMap ⟨f, bandFreqOp_mem_domain f⟩
      map_add' := fun f g => by
        exact bandFreqOp.toPMap.map_add ⟨f, bandFreqOp_mem_domain f⟩ ⟨g, bandFreqOp_mem_domain g⟩
      map_smul' := fun c f => by
        exact bandFreqOp.toPMap.map_smul c ⟨f, bandFreqOp_mem_domain f⟩ }
    Real.pi
    norm_bandFreqOp_le

lemma bandFreqCLM_isSelfAdjoint : IsSelfAdjoint bandFreqCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact bandFreqOp.isSymmetric ⟨f, bandFreqOp_mem_domain f⟩ ⟨g, bandFreqOp_mem_domain g⟩

lemma bandFreqOp_eq_ofCLM :
    bandFreqOp = SelfAdjointOperator.ofCLM bandFreqCLM bandFreqCLM_isSelfAdjoint := by
  ext1
  refine LinearPMap.ext ?_ ?_
  · change bandFreqOp.toPMap.domain = ⊤
    rw [eq_top_iff]; intro f _; exact bandFreqOp_mem_domain f
  · intro f hf1 _; exact congrArg bandFreqOp.toPMap (Subtype.ext rfl)

/-- Bounded frequency multiplication `f ↦ ‖k‖ f` on `BallTransverse`. -/
def ballTransverseFreqCLM : BallTransverse →L[ℂ] BallTransverse :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨TransversePhotonSpace.mk (bandFreqCLM ⟨f.1.toLp, f.2⟩).1 (by
          filter_upwards [bandFreqOp_coeFn_ae ⟨⟨f.1.toLp, f.2⟩, bandFreqOp_mem_domain _⟩,
            f.1.ae_transverse] with k hk htr
          change ∑ μ : Fin 3, (k μ : ℂ) * ((bandFreqOp.toPMap ⟨⟨f.1.toLp, f.2⟩,
            bandFreqOp_mem_domain _⟩).1 : Vec3 → Vec3C) k μ = 0
          rw [hk]
          have hpull : ∑ μ : Fin 3, (k μ : ℂ) * (((‖k‖ : ℝ) : ℂ) • f.1.toLp k) μ =
              ((‖k‖ : ℝ) : ℂ) * ∑ μ : Fin 3, (k μ : ℂ) * f.1.toLp k μ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
          rw [hpull, htr, mul_zero]), (bandFreqCLM ⟨f.1.toLp, f.2⟩).2⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; apply TransversePhotonSpace.ext
        change (bandFreqCLM (⟨f₁.1.toLp, f₁.2⟩ + ⟨f₂.1.toLp, f₂.2⟩)).1 =
          (bandFreqCLM ⟨f₁.1.toLp, f₁.2⟩ + bandFreqCLM ⟨f₂.1.toLp, f₂.2⟩).1
        exact congrArg Subtype.val (bandFreqCLM.map_add ⟨f₁.1.toLp, f₁.2⟩ ⟨f₂.1.toLp, f₂.2⟩)
      map_smul' := fun c f => by
        apply Subtype.ext; apply TransversePhotonSpace.ext
        change (bandFreqCLM (c • ⟨f.1.toLp, f.2⟩)).1 = (c • bandFreqCLM ⟨f.1.toLp, f.2⟩).1
        exact congrArg Subtype.val (bandFreqCLM.map_smul c ⟨f.1.toLp, f.2⟩) }
    Real.pi
    fun f => norm_bandFreqOp_le ⟨f.1.toLp, f.2⟩

lemma ballTransverseFreqCLM_isSelfAdjoint : IsSelfAdjoint ballTransverseFreqCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact bandFreqCLM_isSelfAdjoint.isSymmetric ⟨f.1.toLp, f.2⟩ ⟨g.1.toLp, g.2⟩

/-- Self-adjoint frequency operator `ω_{<π}` on `BallTransverse`. -/
def ballTransverseFreqOp : SelfAdjointOperator BallTransverse :=
  SelfAdjointOperator.ofCLM ballTransverseFreqCLM ballTransverseFreqCLM_isSelfAdjoint

lemma ballTransverseFreqOp_isSemiboundedBelow_zero :
    ballTransverseFreqOp.toPMap.IsSemiboundedBelow 0 := by
  refine ⟨ballTransverseFreqOp.isSymmetric, fun f => ?_⟩
  exact bandFreqOp_isSemiboundedBelow_zero.2 ⟨⟨f.1.1.toLp, f.1.2⟩, bandFreqOp_mem_domain _⟩

/-- Auxiliary closed subspace of `L²(ℝ³; ℂ³)` corresponding to `OuterTransverse`. -/
private def outerLpSubmodule : Submodule ℂ (Lp Vec3C 2 (volume : Measure Vec3)) where
  carrier := {f | (∀ᵐ k : Vec3 ∂volume, ∑ μ : Fin 3, (k μ : ℂ) * f k μ = 0) ∧
      (∀ᵐ k : Vec3 ∂volume, ‖k‖ < Real.pi → f k = 0)}
  zero_mem' := ⟨(transverseSubmodule 3).zero_mem, by
    filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with k hk _; exact hk⟩
  add_mem' := fun {f g} hf hg => ⟨(transverseSubmodule 3).add_mem hf.1 hg.1, by
    filter_upwards [Lp.coeFn_add f g, hf.2, hg.2] with k hadd h1 h2 hlt
    simp only [Pi.add_apply] at hadd; rw [hadd, h1 hlt, h2 hlt, add_zero]⟩
  smul_mem' := fun c {f} hf => ⟨(transverseSubmodule 3).smul_mem c hf.1, by
    filter_upwards [Lp.coeFn_smul c f, hf.2] with k hsm h1 hlt
    simp only [Pi.smul_apply] at hsm; rw [hsm, h1 hlt, smul_zero]⟩

private lemma isClosed_outerLpSubmodule :
    IsClosed (outerLpSubmodule : Set (Lp Vec3C 2 (volume : Measure Vec3))) :=
  (isClosed_transverseSubmodule 3).inter (isClosed_vanish_ae {k : Vec3 | ‖k‖ < Real.pi})

private instance : CompleteSpace outerLpSubmodule :=
  isClosed_outerLpSubmodule.completeSpace_coe

private def outerLpEquiv : outerLpSubmodule ≃ₗᵢ[ℂ] OuterTransverse where
  toFun f := ⟨TransversePhotonSpace.mk f.1 f.2.1, f.2.2⟩
  invFun f := ⟨f.1.toLp, f.1.ae_transverse, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

private def outerLpFreqOp : SelfAdjointOperator outerLpSubmodule :=
  multOpSubspace (volume : Measure Vec3) Vec3C outerLpSubmodule isClosed_outerLpSubmodule
    (fun φ _ _ f hf => by
      refine ⟨?_, ?_⟩
      · filter_upwards [hf.coeFn_toLp, f.2.1] with k hk htr
        rw [hk]
        have hpull : ∑ μ : Fin 3, (k μ : ℂ) * (φ k • f.1 k) μ =
            φ k * ∑ μ : Fin 3, (k μ : ℂ) * f.1 k μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, htr, mul_zero]
      · filter_upwards [hf.coeFn_toLp, f.2.2] with k hk h0 hlt
        rw [hk, h0 hlt, smul_zero])
    (fun m' f hf => by
      refine ⟨?_, ?_⟩
      · filter_upwards [hf.coeFn_toLp, f.2.1] with k hk htr
        rw [hk]
        have hpull : ∑ μ : Fin 3, (k μ : ℂ) * ((m' k : ℂ) • f.1 k) μ =
            (m' k : ℂ) * ∑ μ : Fin 3, (k μ : ℂ) * f.1 k μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, htr, mul_zero]
      · filter_upwards [hf.coeFn_toLp, f.2.2] with k hk h0 hlt
        rw [hk, h0 hlt, smul_zero])
    continuous_norm.measurable

/-- Unbounded self-adjoint frequency operator `ω_{≥π}` on `OuterTransverse`. -/
def outerTransverseFreqOp : SelfAdjointOperator OuterTransverse :=
  SelfAdjointOperator.conjUnitary outerLpEquiv outerLpFreqOp

lemma outerTransverseFreqOp_mem_domain_iff (g : OuterTransverse) :
    g ∈ outerTransverseFreqOp.toPMap.domain ↔
      MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (g.1.toLp : Vec3 → Vec3C) k) 2 volume := by
  unfold outerTransverseFreqOp
  change g ∈ Submodule.map outerLpEquiv.toLinearMap outerLpFreqOp.toPMap.domain ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, hfg⟩
    have heq : f.1 = g.1.toLp := congrArg (fun x : OuterTransverse => x.1.toLp) hfg
    change MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (f.1 : Vec3 → Vec3C) k) 2 volume at hf
    rwa [← heq]
  · intro hg
    exact ⟨outerLpEquiv.symm g, hg, rfl⟩

lemma outerTransverseFreqOp_coeFn_ae (g : outerTransverseFreqOp.toPMap.domain) :
    ((outerTransverseFreqOp.toPMap g).1.toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((‖k‖ : ℝ) : ℂ) • (g.1.1.toLp : Vec3 → Vec3C) k := by
  have hg : MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (g.1.1.toLp : Vec3 → Vec3C) k) 2 volume :=
    (outerTransverseFreqOp_mem_domain_iff g.1).mp g.2
  have hval : outerTransverseFreqOp.toPMap g =
      outerLpEquiv (outerLpFreqOp.toPMap ⟨outerLpEquiv.symm g.1, hg⟩) := by
    have harg : g = ⟨outerLpEquiv (outerLpEquiv.symm g.1),
        conjUnitary_mem outerLpEquiv outerLpFreqOp.toPMap hg⟩ := Subtype.ext rfl
    exact (congrArg outerTransverseFreqOp.toPMap harg).trans
      (conjUnitary_apply outerLpEquiv outerLpFreqOp.toPMap ⟨outerLpEquiv.symm g.1, hg⟩)
  rw [hval]
  exact hg.coeFn_toLp

lemma outerTransverseFreqOp_isSemiboundedBelow_zero :
    outerTransverseFreqOp.toPMap.IsSemiboundedBelow 0 := by
  refine ⟨outerTransverseFreqOp.isSymmetric, fun g => ?_⟩
  rw [zero_mul]
  have h1 : ⟪(g : OuterTransverse), outerTransverseFreqOp.toPMap g⟫_ℂ =
      ⟪g.1.1.toLp, (outerTransverseFreqOp.toPMap g).1.toLp⟫_ℂ := rfl
  rw [h1, L2.inner_def (𝕜 := ℂ), ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (L2.integrable_inner g.1.1.toLp (outerTransverseFreqOp.toPMap g).1.toLp)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [outerTransverseFreqOp_coeFn_ae g] with k hk
  change 0 ≤ (⟪g.1.1.toLp k, (outerTransverseFreqOp.toPMap g).1.toLp k⟫_ℂ).re
  rw [hk, inner_smul_right, Complex.re_ofReal_mul]
  have hsq : (⟪g.1.1.toLp k, g.1.1.toLp k⟫_ℂ).re = ‖g.1.1.toLp k‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hsq]
  exact mul_nonneg (norm_nonneg k) (sq_nonneg _)

/-- Direct sum compatibility of `photonEnergyOp 3` with `transverseSplitEquiv`. -/
lemma transverseSplitEquiv_photonEnergyOp_mem_iff (f : TransversePhotonSpace 3) :
    f ∈ (photonEnergyOp 3).toPMap.domain ↔
      (transverseSplitEquiv f).ofLp.2 ∈ outerTransverseFreqOp.toPMap.domain := by
  unfold photonEnergyOp
  rw [transverseMultOp_mem_domain_iff, outerTransverseFreqOp_mem_domain_iff]
  have hball : MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • ((transverseSplitEquiv f).ofLp.1.1.toLp : Vec3 → Vec3C) k) 2 volume :=
    bandFreqOp_mem_domain ⟨(transverseSplitEquiv f).ofLp.1.1.toLp, (transverseSplitEquiv f).ofLp.1.2⟩
  have hsum : (f.toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => (transverseSplitEquiv f).ofLp.1.1.toLp k + (transverseSplitEquiv f).ofLp.2.1.toLp k := by
    have hEq : f = (transverseSplitEquiv f).ofLp.1.1 + (transverseSplitEquiv f).ofLp.2.1 :=
      (transverseSplitEquiv.symm_apply_apply f).symm
    conv_lhs => rw [hEq]
    exact Lp.coeFn_add _ _
  constructor
  · intro hf
    have hsub := hf.sub hball
    refine hsub.ae_eq ?_
    filter_upwards [hsum] with k hk
    rw [Pi.sub_apply, hk, smul_add, add_sub_cancel_left]
  · intro hout
    have hadd := hball.add hout
    refine hadd.ae_eq ?_
    filter_upwards [hsum] with k hk
    rw [Pi.add_apply, hk, smul_add]

lemma transverseSplitEquiv_photonEnergyOp_apply (f : (photonEnergyOp 3).toPMap.domain) :
    transverseSplitEquiv ((photonEnergyOp 3).toPMap f) =
      WithLp.toLp 2
        (ballTransverseFreqOp.toPMap ⟨(transverseSplitEquiv f.1).ofLp.1, Submodule.mem_top⟩,
         outerTransverseFreqOp.toPMap
           ⟨(transverseSplitEquiv f.1).ofLp.2,
            (transverseSplitEquiv_photonEnergyOp_mem_iff f.1).mp f.2⟩) := by
  apply transverseSplitEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, transverseSplitEquiv_symm_apply]
  apply TransversePhotonSpace.ext_ae
  have hsum : (f.1.toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => (transverseSplitEquiv f.1).ofLp.1.1.toLp k + (transverseSplitEquiv f.1).ofLp.2.1.toLp k := by
    have hEq : f.1 = (transverseSplitEquiv f.1).ofLp.1.1 + (transverseSplitEquiv f.1).ofLp.2.1 :=
      (transverseSplitEquiv.symm_apply_apply f.1).symm
    conv_lhs => rw [hEq]
    exact Lp.coeFn_add _ _
  have h1_ae : (((photonEnergyOp 3).toPMap f).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((‖k‖ : ℝ) : ℂ) • (f.1.toLp : Vec3 → Vec3C) k :=
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable f
  filter_upwards [h1_ae,
    Lp.coeFn_add (ballTransverseFreqOp.toPMap ⟨(transverseSplitEquiv f.1).ofLp.1, Submodule.mem_top⟩).1.toLp
      (outerTransverseFreqOp.toPMap ⟨(transverseSplitEquiv f.1).ofLp.2,
        (transverseSplitEquiv_photonEnergyOp_mem_iff f.1).mp f.2⟩).1.toLp,
    bandFreqOp_coeFn_ae ⟨⟨(transverseSplitEquiv f.1).ofLp.1.1.toLp, (transverseSplitEquiv f.1).ofLp.1.2⟩,
      bandFreqOp_mem_domain _⟩,
    outerTransverseFreqOp_coeFn_ae ⟨(transverseSplitEquiv f.1).ofLp.2,
      (transverseSplitEquiv_photonEnergyOp_mem_iff f.1).mp f.2⟩,
    hsum] with k h1 hadd hball hout hs
  rw [h1, hs, smul_add]
  change _ = ((ballTransverseFreqOp.toPMap ⟨(transverseSplitEquiv f.1).ofLp.1, Submodule.mem_top⟩).1.toLp +
    (outerTransverseFreqOp.toPMap _).1.toLp : Lp Vec3C 2 volume) k
  simp only [Pi.add_apply] at hadd
  rw [hadd, hout]
  exact congrArg (· + _) hball.symm

/-! #### Polymorphic `fockProdEquiv` Intertwining of `fieldOp` and `dGamma` -/

section FockProdIntertwining

variable {ℌ₁ ℌ₂ : Type*}
  [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
  [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]

/-- Helper: two Fock vectors with identical inner products against all coherent states `expVec u`
are equal. -/
private lemma fock_eq_of_inner_expVec_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {x y : FockSpace ℌ} (h : ∀ u : ℌ, ⟪expVec u, x⟫_ℂ = ⟪expVec u, y⟫_ℂ) :
    x = y := by
  have horth : x - y ∈ (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun z _ => ⟪z, x - y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, rfl⟩
      rw [inner_sub_right, h u, sub_self]
    · exact inner_zero_left _
    · intro a b _ _ iha ihb; rw [inner_add_left, iha, ihb, add_zero]
    · intro c a _ iha; rw [inner_smul_left, iha, mul_zero]
  have htop : (Submodule.span ℂ (Set.range (expVec (ℌ := ℌ)))).topologicalClosure = ⊤ :=
    dense_span_expVec ℌ
  have hmem_cl : x - y ∈ closure ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) :
      Submodule ℂ (FockSpace ℌ)) : Set (FockSpace ℌ)) := by
    rw [← Submodule.topologicalClosure_coe, htop]; trivial
  have hself : ⟪x - y, x - y⟫_ℂ = 0 := by
    have hcont : Continuous (fun z : FockSpace ℌ => ⟪z, x - y⟫_ℂ) :=
      continuous_id.inner continuous_const
    have hclosed : IsClosed {z : FockSpace ℌ | ⟪z, x - y⟫_ℂ = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : ((Submodule.span ℂ (Set.range (expVec (ℌ := ℌ))) :
        Submodule ℂ (FockSpace ℌ)) : Set (FockSpace ℌ)) ⊆ {z | ⟪z, x - y⟫_ℂ = 0} :=
      fun z hz => (Submodule.mem_orthogonal _ _).mp horth z hz
    exact closure_minimal hsub hclosed hmem_cl
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

omit [CompleteSpace ℌ₁] [CompleteSpace ℌ₂] in
/-- Density of `span { tmulHilbert (expVec u₁) (expVec u₂) }` in
`HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)`. -/
private lemma eq_of_inner_tmul_expVec_eq {X Y : HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)}
    (h : ∀ (u₁ : ℌ₁) (u₂ : ℌ₂),
      ⟪tmulHilbert (expVec u₁) (expVec u₂), X⟫_ℂ =
        ⟪tmulHilbert (expVec u₁) (expVec u₂), Y⟫_ℂ) :
    X = Y := by
  apply (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm.injective
  refine fock_eq_of_inner_expVec_eq fun u => ?_
  have hu : u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2) := rfl
  rw [hu]
  have h1 := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map
    (expVec (WithLp.toLp 2 (u.ofLp.1, u.ofLp.2))) (fockProdEquiv.symm X)
  have h2 := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map
    (expVec (WithLp.toLp 2 (u.ofLp.1, u.ofLp.2))) (fockProdEquiv.symm Y)
  rw [fockProdEquiv_expVec, LinearIsometryEquiv.apply_symm_apply] at h1 h2
  rw [← h1, ← h2, h u.ofLp.1 u.ofLp.2]

private lemma create_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f g : ℌ} (hfg : f = g) {ψ₁ ψ₂ : FockSpace ℌ} (hψ : ψ₁ = ψ₂)
    (h1 : ψ₁ ∈ (create f).domain) (h2 : ψ₂ ∈ (create g).domain) :
    create f ⟨ψ₁, h1⟩ = create g ⟨ψ₂, h2⟩ := by
  subst hfg; subst hψ; rfl

private lemma fieldOp_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f g : ℌ} (hfg : f = g) {ψ₁ ψ₂ : FockSpace ℌ} (hψ : ψ₁ = ψ₂)
    (h1 : ψ₁ ∈ createDomain f) (h2 : ψ₂ ∈ createDomain g) :
    fieldOp f ⟨ψ₁, h1⟩ = fieldOp g ⟨ψ₂, h2⟩ := by
  subst hfg; subst hψ; rfl

private lemma inner_expVec_create_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f u : ℌ) (ψ : (create f).domain) :
    ⟪expVec u, create f ψ⟫_ℂ =
      ⟪annihilate f ⟨expVec u, expVec_mem_createDomain f u⟩, ψ.1⟫_ℂ := by
  have h := inner_create_eq_inner_annihilate f ψ ⟨expVec u, expVec_mem_createDomain f u⟩
  rw [← inner_conj_symm, h, inner_conj_symm]; rfl

omit [CompleteSpace ℌ₁] [CompleteSpace ℌ₂] in
/-- `fockProdEquiv` intertwines `create (f, 0)` with `create f ⊗ 1`. -/
theorem fockProdEquiv_create_left (f : ℌ₁) (F : createDomain f) (G : FockSpace ℌ₂)
    (hFG : (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm (tmulHilbert F.1 G) ∈
      createDomain (WithLp.toLp 2 (f, (0 : ℌ₂)))) :
    fockProdEquiv
      (create (WithLp.toLp 2 (f, (0 : ℌ₂)))
        ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩) =
      tmulHilbert (create f F) G := by
  refine eq_of_inner_tmul_expVec_eq fun u₁ u₂ => ?_
  let f0 : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (f, (0 : ℌ₂))
  let u : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (u₁, u₂)
  have hinner_f0 : ⟪f0, u⟫_ℂ = ⟪f, u₁⟫_ℂ := by
    simp [f0, u, WithLp.prod_inner_apply]
  have hL : ⟪tmulHilbert (expVec u₁) (expVec u₂),
        fockProdEquiv (create f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩)⟫_ℂ =
      ⟪expVec u, create f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩⟫_ℂ := by
    rw [← fockProdEquiv_expVec u₁ u₂]
    exact (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map _ _
  have hL2 : ⟪expVec u, create f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩⟫_ℂ =
      ⟪annihilate f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩,
        fockProdEquiv.symm (tmulHilbert F.1 G)⟫_ℂ :=
    inner_expVec_create_eq f0 u ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩
  have hprod : ⟪expVec u, fockProdEquiv.symm (tmulHilbert F.1 G)⟫_ℂ =
      ⟪expVec u₁, F.1⟫_ℂ * ⟪expVec u₂, G⟫_ℂ := by
    have h := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map (expVec u)
      (fockProdEquiv.symm (tmulHilbert F.1 G))
    rw [fockProdEquiv_expVec, LinearIsometryEquiv.apply_symm_apply, inner_tmulHilbert] at h
    exact h.symm
  have hR1 : ⟪expVec u₁, create f F⟫_ℂ =
      ⟪annihilate f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩, F.1⟫_ℂ :=
    inner_expVec_create_eq f u₁ F
  calc ⟪tmulHilbert (expVec u₁) (expVec u₂),
          fockProdEquiv (create f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩)⟫_ℂ
      = ⟪annihilate f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩,
          fockProdEquiv.symm (tmulHilbert F.1 G)⟫_ℂ := hL.trans hL2
    _ = starRingEnd ℂ ⟪f, u₁⟫_ℂ * (⟪expVec u₁, F.1⟫_ℂ * ⟪expVec u₂, G⟫_ℂ) := by
          rw [annihilate_expVec f0 u, inner_smul_left, hinner_f0, hprod]
    _ = ⟪annihilate f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩, F.1⟫_ℂ * ⟪expVec u₂, G⟫_ℂ := by
          rw [annihilate_expVec f u₁, inner_smul_left, mul_assoc]
    _ = ⟪tmulHilbert (expVec u₁) (expVec u₂), tmulHilbert (create f F) G⟫_ℂ := by
          rw [inner_tmulHilbert, hR1]

omit [CompleteSpace ℌ₁] [CompleteSpace ℌ₂] in
/-- `fockProdEquiv` intertwines `create (0, g)` with `1 ⊗ create g`. -/
theorem fockProdEquiv_create_right (g : ℌ₂) (F : FockSpace ℌ₁) (G : createDomain g)
    (hFG : (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm (tmulHilbert F G.1) ∈
      createDomain (WithLp.toLp 2 ((0 : ℌ₁), g))) :
    fockProdEquiv
      (create (WithLp.toLp 2 ((0 : ℌ₁), g))
        ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩) =
      tmulHilbert F (create g G) := by
  refine eq_of_inner_tmul_expVec_eq fun u₁ u₂ => ?_
  let g0 : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 ((0 : ℌ₁), g)
  let u : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (u₁, u₂)
  have hinner_g0 : ⟪g0, u⟫_ℂ = ⟪g, u₂⟫_ℂ := by
    simp [g0, u, WithLp.prod_inner_apply]
  have hL : ⟪tmulHilbert (expVec u₁) (expVec u₂),
        fockProdEquiv (create g0 ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩)⟫_ℂ =
      ⟪expVec u, create g0 ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩⟫_ℂ := by
    rw [← fockProdEquiv_expVec u₁ u₂]
    exact (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map _ _
  have hL2 : ⟪expVec u, create g0 ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩⟫_ℂ =
      ⟪annihilate g0 ⟨expVec u, expVec_mem_createDomain g0 u⟩,
        fockProdEquiv.symm (tmulHilbert F G.1)⟫_ℂ :=
    inner_expVec_create_eq g0 u ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩
  have hprod : ⟪expVec u, fockProdEquiv.symm (tmulHilbert F G.1)⟫_ℂ =
      ⟪expVec u₁, F⟫_ℂ * ⟪expVec u₂, G.1⟫_ℂ := by
    have h := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map (expVec u)
      (fockProdEquiv.symm (tmulHilbert F G.1))
    rw [fockProdEquiv_expVec, LinearIsometryEquiv.apply_symm_apply, inner_tmulHilbert] at h
    exact h.symm
  have hR2 : ⟪expVec u₂, create g G⟫_ℂ =
      ⟪annihilate g ⟨expVec u₂, expVec_mem_createDomain g u₂⟩, G.1⟫_ℂ :=
    inner_expVec_create_eq g u₂ G
  calc ⟪tmulHilbert (expVec u₁) (expVec u₂),
          fockProdEquiv (create g0 ⟨fockProdEquiv.symm (tmulHilbert F G.1), hFG⟩)⟫_ℂ
      = ⟪annihilate g0 ⟨expVec u, expVec_mem_createDomain g0 u⟩,
          fockProdEquiv.symm (tmulHilbert F G.1)⟫_ℂ := hL.trans hL2
    _ = starRingEnd ℂ ⟪g, u₂⟫_ℂ * (⟪expVec u₁, F⟫_ℂ * ⟪expVec u₂, G.1⟫_ℂ) := by
          rw [annihilate_expVec g0 u, inner_smul_left, hinner_g0, hprod]
    _ = ⟪expVec u₁, F⟫_ℂ * ⟪annihilate g ⟨expVec u₂, expVec_mem_createDomain g u₂⟩, G.1⟫_ℂ := by
          rw [annihilate_expVec g u₂, inner_smul_left]; ring
    _ = ⟪tmulHilbert (expVec u₁) (expVec u₂), tmulHilbert F (create g G)⟫_ℂ := by
          rw [inner_tmulHilbert, hR2]

omit [CompleteSpace ℌ₁] [CompleteSpace ℌ₂] in
/-- `fockProdEquiv` intertwines `annihilate (f, 0)` with `annihilate f ⊗ 1`. -/
theorem fockProdEquiv_annihilate_left (f : ℌ₁) (F : createDomain f) (G : FockSpace ℌ₂)
    (hFG : (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm (tmulHilbert F.1 G) ∈
      createDomain (WithLp.toLp 2 (f, (0 : ℌ₂)))) :
    fockProdEquiv
      (annihilate (WithLp.toLp 2 (f, (0 : ℌ₂)))
        ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩) =
      tmulHilbert (annihilate f F) G := by
  refine eq_of_inner_tmul_expVec_eq fun u₁ u₂ => ?_
  let f0 : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (f, (0 : ℌ₂))
  let u : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (u₁, u₂)
  have hL : ⟪tmulHilbert (expVec u₁) (expVec u₂),
        fockProdEquiv (annihilate f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩)⟫_ℂ =
      ⟪expVec u, annihilate f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩⟫_ℂ := by
    rw [← fockProdEquiv_expVec u₁ u₂]
    exact (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map _ _
  have hadj : ⟪expVec u, annihilate f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩⟫_ℂ =
      ⟪create f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩,
        fockProdEquiv.symm (tmulHilbert F.1 G)⟫_ℂ :=
    (inner_create_eq_inner_annihilate f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩
      ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩).symm
  have hcr_exp : fockProdEquiv (create f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩) =
      tmulHilbert (create f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩) (expVec u₂) := by
    have hsymm : fockProdEquiv.symm (tmulHilbert (expVec u₁) (expVec u₂)) = expVec u := by
      rw [← fockProdEquiv_expVec u₁ u₂, LinearIsometryEquiv.symm_apply_apply]
    have h := fockProdEquiv_create_left f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩ (expVec u₂)
      (hsymm.symm ▸ expVec_mem_createDomain f0 u)
    exact (congrArg fockProdEquiv (create_eq_of_eq rfl hsymm.symm _ _)).trans h
  have hstep := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map
    (create f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩)
    (fockProdEquiv.symm (tmulHilbert F.1 G))
  rw [hcr_exp, LinearIsometryEquiv.apply_symm_apply, inner_tmulHilbert] at hstep
  have hadj1 : ⟪create f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩, F.1⟫_ℂ =
      ⟪expVec u₁, annihilate f F⟫_ℂ :=
    inner_create_eq_inner_annihilate f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩ F
  calc ⟪tmulHilbert (expVec u₁) (expVec u₂),
          fockProdEquiv (annihilate f0 ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩)⟫_ℂ
      = ⟪create f0 ⟨expVec u, expVec_mem_createDomain f0 u⟩,
          fockProdEquiv.symm (tmulHilbert F.1 G)⟫_ℂ := hL.trans hadj
    _ = ⟪create f ⟨expVec u₁, expVec_mem_createDomain f u₁⟩, F.1⟫_ℂ * ⟪expVec u₂, G⟫_ℂ := hstep.symm
    _ = ⟪expVec u₁, annihilate f F⟫_ℂ * ⟪expVec u₂, G⟫_ℂ := by rw [hadj1]
    _ = ⟪tmulHilbert (expVec u₁) (expVec u₂), tmulHilbert (annihilate f F) G⟫_ℂ :=
          (inner_tmulHilbert _ _ _ _).symm

omit [CompleteSpace ℌ₁] [CompleteSpace ℌ₂] in
/-- `fockProdEquiv` sends `(a*(f, 0) + a(f, 0)) (F ⊗̂ G)` to `(a*(f) + a(f)) F ⊗̂ G`. -/
theorem fockProdEquiv_fieldOp_left (f : ℌ₁) (F : createDomain f) (G : FockSpace ℌ₂)
    (hFG : (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm (tmulHilbert F.1 G) ∈
      createDomain (WithLp.toLp 2 (f, (0 : ℌ₂)))) :
    fockProdEquiv
      (fieldOp (WithLp.toLp 2 (f, (0 : ℌ₂)))
        ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩) =
      tmulHilbert (fieldOp f F) G := by
  change fockProdEquiv
      (create (WithLp.toLp 2 (f, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩ +
       annihilate (WithLp.toLp 2 (f, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG⟩) =
    tmulHilbert (create f F + annihilate f F) G
  rw [map_add, fockProdEquiv_create_left f F G hFG, fockProdEquiv_annihilate_left f F G hFG]
  simp [tmulHilbert, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]

/-- Helper: additivity of `create` in the 1-particle argument on `expVec`. -/
private lemma create_add_expVec {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (f g u : ℌ) :
    create (f + g) ⟨expVec u, expVec_mem_createDomain (f + g) u⟩ =
      create f ⟨expVec u, expVec_mem_createDomain f u⟩ +
      create g ⟨expVec u, expVec_mem_createDomain g u⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_add, Pi.add_apply]
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = 0 + 0; simp
  | succ k =>
    change createSector k (f + g) (expVec u k) =
      createSector k f (expVec u k) + createSector k g (expVec u k)
    rw [createSector_add, _root_.add_apply]

/-- `fockProdEquiv` splits `dGamma T` as `dGamma T₁ ⊗ 1 + 1 ⊗ dGamma T₂` whenever `T` is a
self-adjoint direct sum `T₁ ⊕ T₂` on `WithLp 2 (ℌ₁ × ℌ₂)`: every pure tensor
`F ⊗̂ G` with `F ∈ D(dGamma T₁)` and `G ∈ D(dGamma T₂)` lies in `D(dGamma T)` and satisfies
`fockProdEquiv (dGamma T (fockProdEquiv.symm (F ⊗̂ G))) = dGamma T₁ F ⊗̂ G + F ⊗̂ dGamma T₂ G`. -/
theorem fockProdEquiv_dGamma_mem_and_apply
    (T₁ : SelfAdjointOperator ℌ₁) (T₂ : SelfAdjointOperator ℌ₂)
    (T : SelfAdjointOperator (WithLp 2 (ℌ₁ × ℌ₂)))
    (hdom : ∀ u : WithLp 2 (ℌ₁ × ℌ₂),
      u ∈ T.toPMap.domain ↔ u.ofLp.1 ∈ T₁.toPMap.domain ∧ u.ofLp.2 ∈ T₂.toPMap.domain)
    (happly : ∀ u : T.toPMap.domain,
      T.toPMap u = WithLp.toLp 2
        (T₁.toPMap ⟨u.1.ofLp.1, ((hdom u.1).mp u.2).1⟩,
         T₂.toPMap ⟨u.1.ofLp.2, ((hdom u.1).mp u.2).2⟩))
    (F : (dGamma T₁).toPMap.domain) (G : (dGamma T₂).toPMap.domain) :
    ∃ hFG : (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).symm (tmulHilbert F.1 G.1) ∈
        (dGamma T).toPMap.domain,
      fockProdEquiv
        ((dGamma T).toPMap ⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hFG⟩) =
        tmulHilbert ((dGamma T₁).toPMap F) G.1 + tmulHilbert F.1 ((dGamma T₂).toPMap G) := by
  let ψ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) := fockProdEquiv.symm (tmulHilbert F.1 G.1)
  let η : FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) :=
    fockProdEquiv.symm (tmulHilbert ((dGamma T₁).toPMap F) G.1 +
      tmulHilbert F.1 ((dGamma T₂).toPMap G))
  -- First compute `fockProdEquiv (dGamma T (expVec u))` for `u ∈ D(T)`.
  have hexp : ∀ u : T.toPMap.domain,
      fockProdEquiv ((dGamma T).toPMap ⟨expVec u.1, expVec_mem_dGamma T u⟩) =
        tmulHilbert ((dGamma T₁).toPMap ⟨expVec u.1.ofLp.1, expVec_mem_dGamma T₁ ⟨u.1.ofLp.1, ((hdom u.1).mp u.2).1⟩⟩)
          (expVec u.1.ofLp.2) +
        tmulHilbert (expVec u.1.ofLp.1)
          ((dGamma T₂).toPMap ⟨expVec u.1.ofLp.2, expVec_mem_dGamma T₂ ⟨u.1.ofLp.2, ((hdom u.1).mp u.2).2⟩⟩) := by
    intro u
    have hu1 : u.1.ofLp.1 ∈ T₁.toPMap.domain := ((hdom u.1).mp u.2).1
    have hu2 : u.1.ofLp.2 ∈ T₂.toPMap.domain := ((hdom u.1).mp u.2).2
    rw [dGamma_expVec T u, dGamma_expVec T₁ ⟨u.1.ofLp.1, hu1⟩, dGamma_expVec T₂ ⟨u.1.ofLp.2, hu2⟩, happly u]
    have hsplit_vec : WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, T₂.toPMap ⟨u.1.ofLp.2, hu2⟩) =
        WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, (0 : ℌ₂)) +
        WithLp.toLp 2 ((0 : ℌ₁), T₂.toPMap ⟨u.1.ofLp.2, hu2⟩) := by
      apply (WithLp.equiv 2 (ℌ₁ × ℌ₂)).injective; ext <;> simp
    have harg : create (WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, T₂.toPMap ⟨u.1.ofLp.2, hu2⟩))
        ⟨expVec u.1, expVec_mem_createDomain _ _⟩ =
        create (WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, (0 : ℌ₂)))
          ⟨expVec u.1, expVec_mem_createDomain _ _⟩ +
        create (WithLp.toLp 2 ((0 : ℌ₁), T₂.toPMap ⟨u.1.ofLp.2, hu2⟩))
          ⟨expVec u.1, expVec_mem_createDomain _ _⟩ :=
      (create_eq_of_eq hsplit_vec rfl _ _).trans
        (create_add_expVec
          (WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, (0 : ℌ₂)))
          (WithLp.toLp 2 ((0 : ℌ₁), T₂.toPMap ⟨u.1.ofLp.2, hu2⟩)) u.1)
    rw [harg, map_add]
    have hsymm : fockProdEquiv.symm (tmulHilbert (expVec u.1.ofLp.1) (expVec u.1.ofLp.2)) = expVec u.1 := by
      have hu : u.1 = WithLp.toLp 2 (u.1.ofLp.1, u.1.ofLp.2) := rfl
      conv_rhs => rw [hu]
      rw [← fockProdEquiv_expVec u.1.ofLp.1 u.1.ofLp.2, LinearIsometryEquiv.symm_apply_apply]
    have hL : fockProdEquiv
        (create (WithLp.toLp 2 (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩, (0 : ℌ₂)))
          ⟨expVec u.1, expVec_mem_createDomain _ _⟩) =
        tmulHilbert (create (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩)
          ⟨expVec u.1.ofLp.1, expVec_mem_createDomain _ _⟩) (expVec u.1.ofLp.2) :=
      (congrArg fockProdEquiv (create_eq_of_eq rfl hsymm.symm _ _)).trans
        (fockProdEquiv_create_left (T₁.toPMap ⟨u.1.ofLp.1, hu1⟩)
          ⟨expVec u.1.ofLp.1, expVec_mem_createDomain _ _⟩ (expVec u.1.ofLp.2)
          (hsymm.symm ▸ expVec_mem_createDomain _ _))
    have hR : fockProdEquiv
        (create (WithLp.toLp 2 ((0 : ℌ₁), T₂.toPMap ⟨u.1.ofLp.2, hu2⟩))
          ⟨expVec u.1, expVec_mem_createDomain _ _⟩) =
        tmulHilbert (expVec u.1.ofLp.1) (create (T₂.toPMap ⟨u.1.ofLp.2, hu2⟩)
          ⟨expVec u.1.ofLp.2, expVec_mem_createDomain _ _⟩) :=
      (congrArg fockProdEquiv (create_eq_of_eq rfl hsymm.symm _ _)).trans
        (fockProdEquiv_create_right (T₂.toPMap ⟨u.1.ofLp.2, hu2⟩)
          (expVec u.1.ofLp.1) ⟨expVec u.1.ofLp.2, expVec_mem_createDomain _ _⟩
          (hsymm.symm ▸ expVec_mem_createDomain _ _))
    exact congrArg₂ (· + ·) hL hR
  -- Inner-product identity on the exponential core `E` of `dGamma T`.
  let E : Submodule ℂ (FockSpace (WithLp 2 (ℌ₁ × ℌ₂))) :=
    Submodule.span ℂ {w | ∃ u : T.toPMap.domain, w = expVec u.1}
  have hE_core : (dGamma T).toPMap.HasCore E := dGamma_hasCore_expVec T
  have hinner_E : ∀ w : E,
      ⟪(dGamma T).toPMap ⟨w.1, hE_core.1 w.2⟩, ψ⟫_ℂ = ⟪w.1, η⟫_ℂ := by
    intro w
    refine Submodule.span_induction
      (p := fun x hx => ⟪(dGamma T).toPMap ⟨x, hE_core.1 hx⟩, ψ⟫_ℂ = ⟪x, η⟫_ℂ)
      ?_ ?_ ?_ ?_ w.2
    · rintro _ ⟨u, rfl⟩
      have h1 := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map
        ((dGamma T).toPMap ⟨expVec u.1, expVec_mem_dGamma T u⟩) ψ
      have h2 := (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).inner_map_map (expVec u.1) η
      dsimp only [ψ, η] at h1 h2 ⊢
      rw [hexp u, LinearIsometryEquiv.apply_symm_apply, inner_add_left,
        inner_tmulHilbert, inner_tmulHilbert,
        (dGamma T₁).isSymmetric ⟨expVec u.1.ofLp.1, _⟩ F,
        (dGamma T₂).isSymmetric ⟨expVec u.1.ofLp.2, _⟩ G] at h1
      have hu : u.1 = WithLp.toLp 2 (u.1.ofLp.1, u.1.ofLp.2) := rfl
      rw [LinearIsometryEquiv.apply_symm_apply] at h2
      have hfexp : fockProdEquiv (expVec u.1) = tmulHilbert (expVec u.1.ofLp.1) (expVec u.1.ofLp.2) := by
        conv_lhs => rw [hu]
        exact fockProdEquiv_expVec u.1.ofLp.1 u.1.ofLp.2
      rw [hfexp, inner_add_right, inner_tmulHilbert, inner_tmulHilbert] at h2
      rw [← h1, h2]
    · simp only [inner_zero_left]
      have h0 : (dGamma T).toPMap ⟨0, hE_core.1 E.zero_mem⟩ = 0 := (dGamma T).toPMap.map_zero
      rw [h0, inner_zero_left]
    · intro x y hx hy ihx ihy
      have hadd : (dGamma T).toPMap ⟨x + y, hE_core.1 (E.add_mem hx hy)⟩ =
          (dGamma T).toPMap ⟨x, hE_core.1 hx⟩ + (dGamma T).toPMap ⟨y, hE_core.1 hy⟩ :=
        (dGamma T).toPMap.map_add ⟨x, hE_core.1 hx⟩ ⟨y, hE_core.1 hy⟩
      rw [hadd, inner_add_left, inner_add_left, ihx, ihy]
    · intro c x hx ihx
      have hsm : (dGamma T).toPMap ⟨c • x, hE_core.1 (E.smul_mem c hx)⟩ =
          c • (dGamma T).toPMap ⟨x, hE_core.1 hx⟩ :=
        (dGamma T).toPMap.map_smul c ⟨x, hE_core.1 hx⟩
      rw [hsm, inner_smul_left, inner_smul_left, ihx]
  -- Extend from core `E` to all of `D(dGamma T)` by graph closure.
  have hinner_all : ∀ x : (dGamma T).toPMap.domain,
      ⟪η, x.1⟫_ℂ = ⟪ψ, (dGamma T).toPMap x⟫_ℂ := by
    intro x
    have hcl_graph : ((dGamma T).toPMap.domRestrict E).graph.topologicalClosure =
        (dGamma T).toPMap.graph := by
      have hle : (dGamma T).toPMap.domRestrict E ≤ (dGamma T).toPMap :=
        ⟨fun _ hx => hx.2, fun _ _ h => congrArg (dGamma T).toPMap (Subtype.ext h)⟩
      have hclos : ((dGamma T).toPMap.domRestrict E).IsClosable :=
        LinearPMap.isClosable_iff_exists_closed_extension.mpr
          ⟨(dGamma T).toPMap, (dGamma T).isClosed, hle⟩
      have hgr := hclos.graph_closure_eq_closure_graph
      rw [hE_core.2] at hgr
      exact hgr
    have hmem_cl : (x.1, (dGamma T).toPMap x) ∈
        closure (((dGamma T).toPMap.domRestrict E).graph :
          Set (FockSpace (WithLp 2 (ℌ₁ × ℌ₂)) × FockSpace (WithLp 2 (ℌ₁ × ℌ₂)))) := by
      rw [← Submodule.topologicalClosure_coe, hcl_graph, SetLike.mem_coe,
        LinearPMap.mem_graph_iff]
      exact ⟨x, rfl, rfl⟩
    rw [mem_closure_iff_seq_limit] at hmem_cl
    obtain ⟨u, hu_mem, hu_tend⟩ := hmem_cl
    have hfst : Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
      (continuous_fst.tendsto _).comp hu_tend
    have hsnd : Tendsto (fun n => (u n).2) atTop (𝓝 ((dGamma T).toPMap x)) :=
      (continuous_snd.tendsto _).comp hu_tend
    have hL : Tendsto (fun n => ⟪(u n).2, ψ⟫_ℂ) atTop (𝓝 ⟪(dGamma T).toPMap x, ψ⟫_ℂ) :=
      (continuous_id.inner continuous_const).tendsto _ |>.comp hsnd
    have hR : Tendsto (fun n => ⟪(u n).1, η⟫_ℂ) atTop (𝓝 ⟪x.1, η⟫_ℂ) :=
      (continuous_id.inner continuous_const).tendsto _ |>.comp hfst
    have heq_n : ∀ n, ⟪(u n).2, ψ⟫_ℂ = ⟪(u n).1, η⟫_ℂ := fun n => by
      have hmem := hu_mem n
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hmem
      obtain ⟨y, hy1, hy2⟩ := hmem
      have hE_n : (u n).1 ∈ E := hy1 ▸ y.2.1
      have hval : (u n).2 = (dGamma T).toPMap ⟨(u n).1, hE_core.1 hE_n⟩ := by
        rw [← hy2]
        exact congrArg (dGamma T).toPMap (Subtype.ext hy1)
      rw [hval]
      exact hinner_E ⟨(u n).1, hE_n⟩
    have hlim : ⟪(dGamma T).toPMap x, ψ⟫_ℂ = ⟪x.1, η⟫_ℂ :=
      tendsto_nhds_unique (hL.congr heq_n) hR
    rw [← inner_conj_symm, ← hlim, inner_conj_symm]
  -- By self-adjointness `(dGamma T)† = dGamma T`, `ψ ∈ D(dGamma T)` and `dGamma T ψ = η`.
  have hψ_adj : ψ ∈ (dGamma T).toPMap†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists ψ ⟨η, hinner_all⟩
  have hψ_adj_val : (dGamma T).toPMap† ⟨ψ, hψ_adj⟩ = η :=
    LinearPMap.adjoint_apply_eq (dGamma T).dense_domain ⟨ψ, hψ_adj⟩ hinner_all
  have hsa : (dGamma T).toPMap† = (dGamma T).toPMap := (dGamma T).isSelfAdjoint
  have hψ_dom : ψ ∈ (dGamma T).toPMap.domain := hsa ▸ hψ_adj
  have hψ_eq : (dGamma T).toPMap ⟨ψ, hψ_dom⟩ = η := by
    have h1 : (dGamma T).toPMap† ⟨ψ, hψ_adj⟩ = (dGamma T).toPMap ⟨ψ, hψ_dom⟩ := by
      generalize hA : (dGamma T).toPMap† = A at hψ_adj hsa
      subst hsa; rfl
    exact h1.symm.trans hψ_adj_val
  refine ⟨hψ_dom, ?_⟩
  change fockProdEquiv ((dGamma T).toPMap ⟨ψ, hψ_dom⟩) = _
  rw [hψ_eq]
  exact (fockProdEquiv (ℌ₁ := ℌ₁) (ℌ₂ := ℌ₂)).apply_symm_apply _

end FockProdIntertwining

/-- Specialization of `fockProdEquiv_dGamma_mem_and_apply` to `Hf 3` and `fockBandSplitEquiv`:
`H_f = dΓ(ω_{<π}) ⊗ 1 + 1 ⊗ dΓ(ω_{≥π})` on pure tensors `F ⊗̂ G`. -/
theorem fockBandSplitEquiv_Hf_mem_and_apply
    (F : (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : (dGamma outerTransverseFreqOp).toPMap.domain) :
    ∃ hFG : fockBandSplitEquiv.symm (tmulHilbert F.1 G.1) ∈ (Hf 3).toPMap.domain,
      fockBandSplitEquiv
        ((Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G.1), hFG⟩) =
        tmulHilbert ((dGamma ballTransverseFreqOp).toPMap F) G.1 +
        tmulHilbert F.1 ((dGamma outerTransverseFreqOp).toPMap G) := by
  let T : SelfAdjointOperator (WithLp 2 (BallTransverse × OuterTransverse)) :=
    SelfAdjointOperator.conjUnitary transverseSplitEquiv (photonEnergyOp 3)
  have hdom : ∀ u : WithLp 2 (BallTransverse × OuterTransverse),
      u ∈ T.toPMap.domain ↔
        u.ofLp.1 ∈ ballTransverseFreqOp.toPMap.domain ∧
        u.ofLp.2 ∈ outerTransverseFreqOp.toPMap.domain := by
    intro u
    change u ∈ Submodule.map transverseSplitEquiv.toLinearMap (photonEnergyOp 3).toPMap.domain ↔ _
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, hfu⟩
      have hfu' : transverseSplitEquiv f = u := hfu
      rw [← hfu']
      exact ⟨trivial, (transverseSplitEquiv_photonEnergyOp_mem_iff f).mp hf⟩
    · rintro ⟨_, hu2⟩
      refine ⟨transverseSplitEquiv.symm u, ?_, transverseSplitEquiv.apply_symm_apply u⟩
      rw [transverseSplitEquiv_photonEnergyOp_mem_iff, transverseSplitEquiv.apply_symm_apply]
      exact hu2
  have happly : ∀ u : T.toPMap.domain,
      T.toPMap u = WithLp.toLp 2
        (ballTransverseFreqOp.toPMap ⟨u.1.ofLp.1, ((hdom u.1).mp u.2).1⟩,
         outerTransverseFreqOp.toPMap ⟨u.1.ofLp.2, ((hdom u.1).mp u.2).2⟩) := by
    intro u
    have hsymm_mem : transverseSplitEquiv.symm u.1 ∈ (photonEnergyOp 3).toPMap.domain := by
      rw [transverseSplitEquiv_photonEnergyOp_mem_iff, transverseSplitEquiv.apply_symm_apply]
      exact ((hdom u.1).mp u.2).2
    have hT : T.toPMap u =
        transverseSplitEquiv ((photonEnergyOp 3).toPMap ⟨transverseSplitEquiv.symm u.1, hsymm_mem⟩) := by
      have hca := conjUnitary_apply transverseSplitEquiv (photonEnergyOp 3).toPMap
        ⟨transverseSplitEquiv.symm u.1, hsymm_mem⟩
      have harg : (⟨transverseSplitEquiv (transverseSplitEquiv.symm u.1),
          conjUnitary_mem transverseSplitEquiv (photonEnergyOp 3).toPMap hsymm_mem⟩ : T.toPMap.domain) = u :=
        Subtype.ext (transverseSplitEquiv.apply_symm_apply u.1)
      exact (congrArg T.toPMap harg.symm).trans hca
    rw [hT, transverseSplitEquiv_photonEnergyOp_apply]
    simp only [transverseSplitEquiv.apply_symm_apply]
  obtain ⟨hFG_T, hval_T⟩ := fockProdEquiv_dGamma_mem_and_apply
    ballTransverseFreqOp outerTransverseFreqOp T hdom happly F G
  have hdG : dGamma T = SelfAdjointOperator.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3) :=
    (dGamma_conjUnitary transverseSplitEquiv (photonEnergyOp 3)).symm
  have hmem_conj : fockProdEquiv.symm (tmulHilbert F.1 G.1) ∈
      (SelfAdjointOperator.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3)).toPMap.domain :=
    hdG ▸ hFG_T
  rcases Submodule.mem_map.mp hmem_conj with ⟨w, hw, hweq⟩
  have hw_eq : w = fockBandSplitEquiv.symm (tmulHilbert F.1 G.1) := by
    have h1 : (secondQuantUnitary transverseSplitEquiv) w = fockProdEquiv.symm (tmulHilbert F.1 G.1) := hweq
    calc w = (secondQuantUnitary transverseSplitEquiv).symm
              ((secondQuantUnitary transverseSplitEquiv) w) :=
            (LinearIsometryEquiv.symm_apply_apply _ w).symm
      _ = (secondQuantUnitary transverseSplitEquiv).symm (fockProdEquiv.symm (tmulHilbert F.1 G.1)) := by
            rw [h1]
      _ = fockBandSplitEquiv.symm (tmulHilbert F.1 G.1) := rfl
  have hFG : fockBandSplitEquiv.symm (tmulHilbert F.1 G.1) ∈ (Hf 3).toPMap.domain := hw_eq ▸ hw
  refine ⟨hFG, ?_⟩
  change fockProdEquiv (secondQuantUnitary transverseSplitEquiv
      ((Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G.1), hFG⟩)) = _
  have hconj := conjUnitary_apply (secondQuantUnitary transverseSplitEquiv) (Hf 3).toPMap
    ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G.1), hFG⟩
  have hU_eq : (secondQuantUnitary transverseSplitEquiv)
      (fockBandSplitEquiv.symm (tmulHilbert F.1 G.1)) = fockProdEquiv.symm (tmulHilbert F.1 G.1) := by
    change (secondQuantUnitary transverseSplitEquiv)
      ((secondQuantUnitary transverseSplitEquiv).symm (fockProdEquiv.symm (tmulHilbert F.1 G.1))) = _
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hconj_val : (SelfAdjointOperator.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3)).toPMap
      ⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hmem_conj⟩ =
      secondQuantUnitary transverseSplitEquiv
        ((Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G.1), hFG⟩) := by
    change (LinearPMap.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3).toPMap)
        ⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hmem_conj⟩ = _
    have harg : (⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hmem_conj⟩ :
        (LinearPMap.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3).toPMap).domain) =
        ⟨secondQuantUnitary transverseSplitEquiv (fockBandSplitEquiv.symm (tmulHilbert F.1 G.1)),
          conjUnitary_mem _ _ hFG⟩ := Subtype.ext hU_eq.symm
    rw [harg]
    exact hconj
  rw [← hconj_val]
  have hdG_val : (SelfAdjointOperator.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3)).toPMap
      ⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hmem_conj⟩ =
      (dGamma T).toPMap ⟨fockProdEquiv.symm (tmulHilbert F.1 G.1), hFG_T⟩ := by
    generalize hA : SelfAdjointOperator.conjUnitary (secondQuantUnitary transverseSplitEquiv) (Hf 3) = A at hmem_conj hdG
    subst hdG; rfl
  rw [hdG_val]
  exact hval_T

/-- The ball transverse coupling vector `ballCouplingVec x i : BallTransverse`. -/
def ballCouplingVec (x : Vec3) (i : Fin 3) : BallTransverse :=
  ⟨couplingVec bandCouplingData x i, couplingVec_band_ae_zero_outer x i⟩

/-- Specialization of `fockProdEquiv_fieldOp_left` to `fockBandSplitEquiv` and
`couplingVec bandCouplingData x i`: the band-limited vector potential acts solely on the
`BallTransverse` Fock factor. -/
theorem fockBandSplitEquiv_fieldOp_band (x : Vec3) (i : Fin 3)
    (F : createDomain (ballCouplingVec x i)) (G : FockSpace OuterTransverse)
    (hFG : fockBandSplitEquiv.symm (tmulHilbert F.1 G) ∈
      createDomain (couplingVec bandCouplingData x i)) :
    fockBandSplitEquiv
      (fieldOp (couplingVec bandCouplingData x i)
        ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G), hFG⟩) =
      tmulHilbert (fieldOp (ballCouplingVec x i) F) G := by
  have h1 := secondQuantUnitary_fieldOp transverseSplitEquiv (couplingVec bandCouplingData x i)
    ⟨fockBandSplitEquiv.symm (tmulHilbert F.1 G), hFG⟩
  have htr : transverseSplitEquiv (couplingVec bandCouplingData x i) =
      WithLp.toLp 2 (ballCouplingVec x i, (0 : OuterTransverse)) :=
    transverseSplitEquiv_ball (ballCouplingVec x i)
  have hU_eq : secondQuantUnitary transverseSplitEquiv
      (fockBandSplitEquiv.symm (tmulHilbert F.1 G)) =
      fockProdEquiv.symm (tmulHilbert F.1 G) := by
    change (secondQuantUnitary transverseSplitEquiv)
      ((secondQuantUnitary transverseSplitEquiv).symm (fockProdEquiv.symm (tmulHilbert F.1 G))) = _
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hFG' : fockProdEquiv.symm (tmulHilbert F.1 G) ∈
      createDomain (WithLp.toLp 2 (ballCouplingVec x i, (0 : OuterTransverse))) := by
    rw [← htr, ← hU_eq]
    exact secondQuantUnitary_mem_createDomain transverseSplitEquiv _ hFG
  have hfeq : fieldOp (transverseSplitEquiv (couplingVec bandCouplingData x i))
      ⟨secondQuantUnitary transverseSplitEquiv (fockBandSplitEquiv.symm (tmulHilbert F.1 G)),
        secondQuantUnitary_mem_createDomain transverseSplitEquiv _ hFG⟩ =
      fieldOp (WithLp.toLp 2 (ballCouplingVec x i, (0 : OuterTransverse)))
        ⟨fockProdEquiv.symm (tmulHilbert F.1 G), hFG'⟩ :=
    fieldOp_eq_of_eq htr hU_eq _ _
  exact (congrArg fockProdEquiv (h1.trans hfeq)).trans
    (fockProdEquiv_fieldOp_left (ballCouplingVec x i) F G hFG')

end BandSplit

/-! ### Section 2: Isometric Embedding `ι : BallTransverse →ₗᵢ[ℂ] BallFieldSpace` and `Γ(ι)` (Step (ii)) -/

section IsometryIntertwining

section GeneralIsometry

variable {ℌ₁ ℌ₂ : Type*}
  [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
  [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

lemma createSector_comp_mapIsometry (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    (SymHilbert.map (n + 1) U.toContinuousLinearMap).comp (createSector n f) =
      (createSector n (U f)).comp (SymHilbert.map n U.toContinuousLinearMap) := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, createSector_symTprod, map_smul,
    SymHilbert.map_symTprod]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

lemma annihilateSector_comp_mapIsometry (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    (SymHilbert.map n U.toContinuousLinearMap).comp (annihilateSector n f) =
      (annihilateSector n (U f)).comp (SymHilbert.map (n + 1) U.toContinuousLinearMap) := by
  refine ext_symPow fun g => ?_
  simp only [ContinuousLinearMap.comp_apply, annihilateSector_symPow, map_smul,
    SymHilbert.map_symPow]
  change ((Real.sqrt (n + 1 : ℝ) : ℂ) * ⟪f, g⟫_ℂ) • SymHilbert.symPow n (U g) =
    ((Real.sqrt (n + 1 : ℝ) : ℂ) * ⟪U f, U g⟫_ℂ) • SymHilbert.symPow n (U g)
  rw [U.inner_map_map]

lemma secondQuantIsometry_mem_createDomain (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) {ψ : FockSpace ℌ₁}
    (hψ : ψ ∈ createDomain f) :
    secondQuantIsometry U ψ ∈ createDomain (U f) := by
  rw [mem_createDomain_iff_summable] at hψ ⊢
  refine hψ.congr fun n => ?_
  rw [secondQuantIsometry_apply]
  have h := congrArg (fun T => T (ψ (n + 1))) (annihilateSector_comp_mapIsometry n U f)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h]
  exact congrArg (· ^ 2) ((SymHilbert.mapIsometry n U).norm_map (annihilateSector n f (ψ (n + 1)))).symm

theorem secondQuantIsometry_create (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantIsometry U (create f ψ) =
      create (U f) ⟨secondQuantIsometry U ψ.1, secondQuantIsometry_mem_createDomain U f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [secondQuantIsometry_apply]
  cases n with
  | zero =>
    change SymHilbert.map 0 U.toContinuousLinearMap 0 = 0
    exact map_zero _
  | succ k =>
    change SymHilbert.map (k + 1) U.toContinuousLinearMap (createSector k f (ψ.1 k)) =
      createSector k (U f) (secondQuantIsometry U ψ.1 k)
    rw [secondQuantIsometry_apply]
    exact congrArg (fun T => T (ψ.1 k)) (createSector_comp_mapIsometry k U f)

theorem secondQuantIsometry_annihilate (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantIsometry U (annihilate f ψ) =
      annihilate (U f) ⟨secondQuantIsometry U ψ.1, secondQuantIsometry_mem_createDomain U f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [secondQuantIsometry_apply]
  change SymHilbert.map n U.toContinuousLinearMap (annihilateSector n f (ψ.1 (n + 1))) =
    annihilateSector n (U f) (secondQuantIsometry U ψ.1 (n + 1))
  rw [secondQuantIsometry_apply]
  exact congrArg (fun T => T (ψ.1 (n + 1))) (annihilateSector_comp_mapIsometry n U f)

theorem secondQuantIsometry_fieldOp (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantIsometry U (fieldOp f ψ) =
      fieldOp (U f) ⟨secondQuantIsometry U ψ.1, secondQuantIsometry_mem_createDomain U f ψ.2⟩ := by
  change secondQuantIsometry U (create f ψ + annihilate f ψ) =
    create (U f) ⟨secondQuantIsometry U ψ.1, secondQuantIsometry_mem_createDomain U f ψ.2⟩ +
    annihilate (U f) ⟨secondQuantIsometry U ψ.1, secondQuantIsometry_mem_createDomain U f ψ.2⟩
  rw [map_add, secondQuantIsometry_create, secondQuantIsometry_annihilate]

lemma dGammaSectorBounded_comp_mapIsometry (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂)
    (B₁ : ℌ₁ →L[ℂ] ℌ₁) (B₂ : ℌ₂ →L[ℂ] ℌ₂)
    (hcomm : B₂.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp B₁) :
    (SymHilbert.map n U.toContinuousLinearMap).comp (dGammaSectorBounded n B₁) =
      (dGammaSectorBounded n B₂).comp (SymHilbert.map n U.toContinuousLinearMap) := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, dGammaSectorBounded_symTprod, map_sum,
    SymHilbert.map_symTprod]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    exact (congrArg (fun T => T (x i)) hcomm).symm
  · simp [Function.update_of_ne hij]

private lemma dGammaSector_ofCLM_apply {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B)
    (x : (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).toPMap.domain) :
    (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).toPMap x = dGammaSectorBounded n B x.1 := by
  have h := dGammaSector_ofCLM n B hB
  generalize hS : dGammaSector n (SelfAdjointOperator.ofCLM B hB) = S at x h
  subst h; rfl

theorem secondQuantIsometry_dGamma_ofCLM [CompleteSpace ℌ₁] [CompleteSpace ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂)
    (B₁ : ℌ₁ →L[ℂ] ℌ₁) (hB₁ : IsSelfAdjoint B₁)
    (B₂ : ℌ₂ →L[ℂ] ℌ₂) (hB₂ : IsSelfAdjoint B₂)
    (hcomm : B₂.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp B₁)
    (ψ : (dGamma (SelfAdjointOperator.ofCLM B₁ hB₁)).toPMap.domain) :
    ∃ hUψ : secondQuantIsometry U ψ.1 ∈ (dGamma (SelfAdjointOperator.ofCLM B₂ hB₂)).toPMap.domain,
      (dGamma (SelfAdjointOperator.ofCLM B₂ hB₂)).toPMap ⟨secondQuantIsometry U ψ.1, hUψ⟩ =
        secondQuantIsometry U ((dGamma (SelfAdjointOperator.ofCLM B₁ hB₁)).toPMap ψ) := by
  have hdom_mem : secondQuantIsometry U ψ.1 ∈ (dGamma (SelfAdjointOperator.ofCLM B₂ hB₂)).toPMap.domain := by
    refine ⟨fun n => by rw [dGammaSector_ofCLM n B₂ hB₂]; trivial, ?_⟩
    have hψ_sum := ψ.2.2
    refine hψ_sum.congr fun n => ?_
    rw [dGammaSector_ofCLM_apply n B₁ hB₁ ⟨ψ.1 n, ψ.2.1 n⟩,
      dGammaSector_ofCLM_apply n B₂ hB₂ ⟨secondQuantIsometry U ψ.1 n, _⟩]
    dsimp only
    rw [secondQuantIsometry_apply]
    have hc := congrArg (fun T => T (ψ.1 n)) (dGammaSectorBounded_comp_mapIsometry n U B₁ B₂ hcomm)
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← hc]
    exact congrArg (· ^ 2) ((SymHilbert.mapIsometry n U).norm_map (dGammaSectorBounded n B₁ (ψ.1 n))).symm
  refine ⟨hdom_mem, ?_⟩
  refine lp.ext (funext fun n => ?_)
  rw [dGamma_apply,
    dGammaSector_ofCLM_apply n B₂ hB₂ ⟨secondQuantIsometry U ψ.1 n, hdom_mem.1 n⟩]
  dsimp only
  rw [secondQuantIsometry_apply, secondQuantIsometry_apply, dGamma_apply,
    dGammaSector_ofCLM_apply n B₁ hB₁ ⟨ψ.1 n, ψ.2.1 n⟩]
  exact (congrArg (fun T => T (ψ.1 n)) (dGammaSectorBounded_comp_mapIsometry n U B₁ B₂ hcomm)).symm

end GeneralIsometry

/-- Canonical isometric embedding `ι : BallTransverse →ₗᵢ[ℂ] BallFieldSpace` mapping transverse
ball modes into `L²({|k| < π}; ℂ³)` (`sec8_proof.tex`, Step (ii)). -/
def ballInclField : BallTransverse →ₗᵢ[ℂ] BallFieldSpace where
  toFun f := ⟨f.1.toLp, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The continuum band form vector `f^i_x = ι(ballCouplingVec x i) ∈ BallFieldSpace`. -/
def ballFormVec (x : Vec3) (i : Fin 3) : BallFieldSpace :=
  ballInclField (ballCouplingVec x i)

lemma ballFormVec_coeFn_ae (x : Vec3) (i : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, ∀ j : Fin 3,
      ((ballFormVec x i).1 : Vec3 → Vec3C) k j = derivFormFactor 0 x k i j :=
  couplingVec_band_coeFn_ae x i

lemma bandFreqCLM_comp_ballInclField :
    bandFreqCLM.comp ballInclField.toContinuousLinearMap =
      ballInclField.toContinuousLinearMap.comp ballTransverseFreqCLM := by
  ext1 f; rfl

/-- Step (ii) intertwining of `dΓ(ω_{<π})`: `Γ(ι)` intertwines `dΓ(ballTransverseFreqOp)` with
`dΓ(bandFreqOp)`. -/
theorem secondQuantIsometry_ballInclField_dGamma
    (F : (dGamma ballTransverseFreqOp).toPMap.domain) :
    ∃ hιF : secondQuantIsometry ballInclField F.1 ∈ (dGamma bandFreqOp).toPMap.domain,
      (dGamma bandFreqOp).toPMap ⟨secondQuantIsometry ballInclField F.1, hιF⟩ =
        secondQuantIsometry ballInclField ((dGamma ballTransverseFreqOp).toPMap F) := by
  rw [bandFreqOp_eq_ofCLM]
  exact secondQuantIsometry_dGamma_ofCLM ballInclField
    ballTransverseFreqCLM ballTransverseFreqCLM_isSelfAdjoint
    bandFreqCLM bandFreqCLM_isSelfAdjoint
    bandFreqCLM_comp_ballInclField F

/-- Step (ii) intertwining of the field operator: `Γ(ι) (fieldOp (ballCouplingVec x i) F) =
fieldOp (ballFormVec x i) (Γ(ι) F)`. -/
theorem secondQuantIsometry_ballInclField_fieldOp (x : Vec3) (i : Fin 3)
    (F : createDomain (ballCouplingVec x i)) :
    secondQuantIsometry ballInclField (fieldOp (ballCouplingVec x i) F) =
      fieldOp (ballFormVec x i)
        ⟨secondQuantIsometry ballInclField F.1,
          secondQuantIsometry_mem_createDomain ballInclField (ballCouplingVec x i) F.2⟩ :=
  secondQuantIsometry_fieldOp ballInclField (ballCouplingVec x i) F

end IsometryIntertwining

/-! ### Section 3: Reflection Conjugation, WIS Unitary, and Continuous Band Field `A_q` (Step (iii)) -/

section ContinuousBandField

/-! #### Reflection conjugation on `BallFieldSpace` -/

private def negVec3Equiv : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun k := -k
  invFun k := -k
  left_inv k := neg_neg k
  right_inv k := neg_neg k
  map_add' x y := neg_add x y
  map_smul' c x := (smul_neg c x).symm
  norm_map' x := norm_neg x

private lemma measurePreserving_negVec3 :
    MeasurePreserving (fun k : Vec3 => -k) (volume : Measure Vec3) volume :=
  negVec3Equiv.measurePreserving

private def lpNeg3 :
    Lp Vec3C 2 (volume : Measure Vec3) →ₗᵢ[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun k : Vec3 => -k) measurePreserving_negVec3

private lemma lpNeg3_coeFn_ae (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    (lpNeg3 f : Vec3 → Vec3C) =ᵐ[volume] fun k => f (-k) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_negVec3

private lemma lpNeg3_invol (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    lpNeg3 (lpNeg3 f) = f := by
  apply Lp.ext
  have h1 := lpNeg3_coeFn_ae (lpNeg3 f)
  have h2 := measurePreserving_negVec3.quasiMeasurePreserving.ae_eq_comp (lpNeg3_coeFn_ae f)
  filter_upwards [h1, h2] with k hk1 hk2
  simpa only [Function.comp_apply, neg_neg] using hk1.trans hk2

private def lpConj3 :
    Lp Vec3C 2 (volume : Measure Vec3) ≃ₗᵢ⋆[ℂ] Lp Vec3C 2 (volume : Measure Vec3) := by
  let L : Vec3C →SL[starRingEnd ℂ] Vec3C := (vecCConj 3).toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : ∀ f : Lp Vec3C 2 (volume : Measure Vec3), ‖L.compLp f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine (eLpNorm_congr_ae (L.coeFn_compLp f)).trans ?_
    refine eLpNorm_congr_norm_ae
      (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f)
      (Eventually.of_forall fun k => (vecCConj 3).norm_map (f k))
  refine
    { toFun := L.compLp
      invFun := L.compLp
      map_add' := fun f g => (L.compLpₗ 2 (volume : Measure Vec3)).map_add f g
      map_smul' := fun c f => map_smulₛₗ (L.compLpₗ 2 (volume : Measure Vec3)) c f
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with k h1 h2
        rw [h1, h2]
        exact (vecCConj 3).left_inv (f k)
      right_inv := fun f => by
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with k h1 h2
        rw [h1, h2]
        exact (vecCConj 3).left_inv (f k)
      norm_map' := hnorm }

private lemma lpConj3_coeFn_ae (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    (lpConj3 f : Vec3 → Vec3C) =ᵐ[volume] fun k => vecCConj 3 (f k) := by
  let L : Vec3C →SL[starRingEnd ℂ] Vec3C := (vecCConj 3).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.coeFn_compLp f

private lemma lpConj3_invol (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    lpConj3 (lpConj3 f) = f := by
  apply Lp.ext
  filter_upwards [lpConj3_coeFn_ae (lpConj3 f), lpConj3_coeFn_ae f] with k h1 h2
  rw [h1, h2]
  exact (vecCConj 3).left_inv (f k)

private lemma lpConj3_lpNeg3_comm (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    lpConj3 (lpNeg3 f) = lpNeg3 (lpConj3 f) := by
  apply Lp.ext
  have h1 := lpConj3_coeFn_ae (lpNeg3 f)
  have h2 := lpNeg3_coeFn_ae f
  have h3 := lpNeg3_coeFn_ae (lpConj3 f)
  have h4 := measurePreserving_negVec3.quasiMeasurePreserving.ae_eq_comp (lpConj3_coeFn_ae f)
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  simp only [Function.comp_apply] at hk4
  rw [hk1, hk2, hk3, hk4]

private lemma lpReflection_mem_ballField (f : BallFieldSpace) :
    lpConj3 (lpNeg3 f.1) ∈ ballFieldSubmodule := by
  change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (lpConj3 (lpNeg3 f.1) : Vec3 → Vec3C) k = 0
  have hneg : ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖-k‖ → f.1 (-k) = 0 :=
    measurePreserving_negVec3.quasiMeasurePreserving.ae f.2
  filter_upwards [lpConj3_coeFn_ae (lpNeg3 f.1), lpNeg3_coeFn_ae f.1, hneg] with k h1 h2 h3 hk
  rw [h1, h2, h3 (by rwa [norm_neg]), map_zero]

private def ballFieldConjEquiv : BallFieldSpace ≃ₗᵢ⋆[ℂ] BallFieldSpace where
  toFun f := ⟨lpConj3 (lpNeg3 f.1), lpReflection_mem_ballField f⟩
  invFun f := ⟨lpConj3 (lpNeg3 f.1), lpReflection_mem_ballField f⟩
  map_add' f g := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c f := Subtype.ext (by simp only [Submodule.coe_smul, map_smul, map_smulₛₗ])
  left_inv f := Subtype.ext (by
    change lpConj3 (lpNeg3 (lpConj3 (lpNeg3 f.1))) = f.1
    rw [← lpConj3_lpNeg3_comm, lpConj3_invol, lpNeg3_invol])
  right_inv f := Subtype.ext (by
    change lpConj3 (lpNeg3 (lpConj3 (lpNeg3 f.1))) = f.1
    rw [← lpConj3_lpNeg3_comm, lpConj3_invol, lpNeg3_invol])
  norm_map' f := by
    change ‖lpConj3 (lpNeg3 f.1)‖ = ‖f.1‖
    rw [lpConj3.norm_map, lpNeg3.norm_map]

/-- Reflection conjugation `(J f)(k) = conj(f(-k))` on `BallFieldSpace = L²({|k| < π}; ℂ³)`. -/
def ballFieldConj : Conjugation BallFieldSpace where
  toEquiv := ballFieldConjEquiv
  involutive f := Subtype.ext (by
    change lpConj3 (lpNeg3 (lpConj3 (lpNeg3 f.1))) = f.1
    rw [← lpConj3_lpNeg3_comm, lpConj3_invol, lpNeg3_invol])

lemma ballFieldConj_coeFn_ae (f : BallFieldSpace) :
    ((ballFieldConj.toEquiv f).1 : Vec3 → Vec3C) =ᵐ[volume] fun k => vecCConj 3 (f.1 (-k)) := by
  filter_upwards [lpConj3_coeFn_ae (lpNeg3 f.1), lpNeg3_coeFn_ae f.1] with k h1 h2
  exact h1.trans (congrArg (vecCConj 3) h2)

/-- Reality of the continuum band form vector `ballFormVec x i` under `ballFieldConj`. -/
theorem ballFormVec_isReal (x : Vec3) (i : Fin 3) :
    ballFieldConj.IsReal (ballFormVec x i) := by
  change ballFieldConj.toEquiv (ballFormVec x i) = ballFormVec x i
  apply Subtype.ext
  apply Lp.ext
  have hrc := reflectionConj_couplingVec bandCouplingData x i
  have hrc_lp : (((reflectionConj 3).toEquiv (couplingVec bandCouplingData x i)).toLp : Vec3 → Vec3C) =
      ((couplingVec bandCouplingData x i).toLp : Vec3 → Vec3C) :=
    congrArg (fun g : TransversePhotonSpace 3 => (g.toLp : Vec3 → Vec3C)) hrc
  filter_upwards [ballFieldConj_coeFn_ae (ballFormVec x i),
    reflectionConj_coeFn_ae (couplingVec bandCouplingData x i)] with k h1 h2
  rw [h1]
  change vecCConj 3 ((couplingVec bandCouplingData x i).toLp (-k)) =
    (couplingVec bandCouplingData x i).toLp k
  rw [← h2, hrc_lp]

/-- Existence of a `ballFieldConj`-real Hilbert basis of `BallFieldSpace`. -/
theorem exists_ballField_real_hilbertBasis :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ BallFieldSpace),
      ∀ m : ι, ballFieldConj.IsReal (b m) :=
  exists_real_hilbertBasis ballFieldConj

/-! #### `C²` regularity and derivatives of band mode projections -/

private lemma couplingVec_bandDeriv1_ae_zero_outer (r : Fin 3) (x : Vec3) (i : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ → (couplingVec (bandCouplingDataDeriv1 r) x i).toLp k = 0 := by
  filter_upwards [couplingVec_coeFn_ae (bandCouplingDataDeriv1 r) x i] with k hk hge
  rw [hk]
  unfold couplingVecFun bandCouplingDataDeriv1 bandFormFactor
  simp [not_lt.mpr hge]

private lemma couplingVecK_bandDeriv1_ae_zero_outer (r : Fin 3) (x : Vec3) (i : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ →
      ((-Complex.I) • couplingVecK (bandCouplingDataDeriv1 r) x r i).toLp k = 0 := by
  filter_upwards [Lp.coeFn_smul (-Complex.I) (couplingVecK (bandCouplingDataDeriv1 r) x r i).toLp,
    couplingVecK_coeFn_ae (bandCouplingDataDeriv1 r) x r i] with k h1 h2 hge
  rw [TransversePhotonSpace.toLp_smul, h1, Pi.smul_apply, h2]
  unfold couplingVecKFun couplingVecFun bandCouplingDataDeriv1 bandFormFactor
  simp [not_lt.mpr hge]

/-- First coordinate derivative vector `∂_r ballFormVec x i ∈ BallFieldSpace`. -/
def ballFormVecDeriv1 (r : Fin 3) (x : Vec3) (i : Fin 3) : BallFieldSpace :=
  ⟨(couplingVec (bandCouplingDataDeriv1 r) x i).toLp,
    couplingVec_bandDeriv1_ae_zero_outer r x i⟩

/-- Second pure coordinate derivative vector `∂_r² ballFormVec x i ∈ BallFieldSpace`. -/
def ballFormVecDeriv2 (r : Fin 3) (x : Vec3) (i : Fin 3) : BallFieldSpace :=
  ⟨((-Complex.I) • couplingVecK (bandCouplingDataDeriv1 r) x r i).toLp,
    couplingVecK_bandDeriv1_ae_zero_outer r x i⟩

lemma norm_ballFormVec_eq_zero (x : Vec3) (i : Fin 3) :
    ‖ballFormVec x i‖ = ‖couplingVec bandCouplingData 0 i‖ := by
  change ‖(couplingVec bandCouplingData x i).toLp‖ = ‖couplingVec bandCouplingData 0 i‖
  rw [TransversePhotonSpace.norm_toLp, norm_couplingVec_eq_zero]

lemma norm_ballFormVecDeriv1_eq_zero (r : Fin 3) (x : Vec3) (i : Fin 3) :
    ‖ballFormVecDeriv1 r x i‖ = ‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖ := by
  change ‖(couplingVec (bandCouplingDataDeriv1 r) x i).toLp‖ =
    ‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖
  rw [TransversePhotonSpace.norm_toLp, norm_couplingVec_eq_zero]

lemma norm_ballFormVecDeriv2_eq_zero (r : Fin 3) (x : Vec3) (i : Fin 3) :
    ‖ballFormVecDeriv2 r x i‖ = ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖ := by
  change ‖((-Complex.I) • couplingVecK (bandCouplingDataDeriv1 r) x r i).toLp‖ =
    ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖
  rw [TransversePhotonSpace.norm_toLp, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ← (phaseShiftUnitary x).norm_map, phaseShiftUnitary_couplingVecK, sub_self]

private def ballInnerCLM (w : BallFieldSpace) : TransversePhotonSpace 3 →L[ℝ] ℂ :=
  ((innerSL ℂ w.1).comp (TransversePhotonSpace.incl (d := 3)).toContinuousLinearMap).restrictScalars ℝ

private lemma ballInnerCLM_apply (w : BallFieldSpace) (f : TransversePhotonSpace 3) :
    ballInnerCLM w f = ⟪w.1, f.toLp⟫_ℂ := rfl

private lemma hasFDerivAt_ballInner_couplingVec (data : CouplingData 3) (w : BallFieldSpace)
    (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => ballInnerCLM w (couplingVec data y i))
      ((ballInnerCLM w).comp (couplingVecDerivCLM data x i)) x :=
  (ballInnerCLM w).hasFDerivAt.comp x (hasFDerivAt_couplingVec data x i)

private lemma fderiv_ballInner_couplingVec_apply (data : CouplingData 3) (w : BallFieldSpace)
    (i : Fin 3) (x h : Vec3) :
    fderiv ℝ (fun y : Vec3 => ballInnerCLM w (couplingVec data y i)) x h =
      ∑ r : Fin 3, ((h r : ℝ) : ℂ) *
        ballInnerCLM w ((-Complex.I) • couplingVecK data x r i) := by
  rw [(hasFDerivAt_ballInner_couplingVec data w i x).fderiv, ContinuousLinearMap.comp_apply,
    couplingVecDerivCLM_apply]
  change (innerSL ℂ w.1) ((TransversePhotonSpace.incl (d := 3))
    (∑ r : Fin 3, ((h r : ℝ) : ℂ) • ((-Complex.I) • couplingVecK data x r i))) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]; rfl

private lemma contDiff_one_ballInner_couplingVec (data : CouplingData 3) (w : BallFieldSpace)
    (i : Fin 3) :
    ContDiff ℝ 1 (fun y : Vec3 => ballInnerCLM w (couplingVec data y i)) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := by norm_num
  rw [h1, contDiff_succ_iff_fderiv_apply]
  refine ⟨fun x => (hasFDerivAt_ballInner_couplingVec data w i x).differentiableAt,
    fun h => absurd h (by decide), fun h => ?_⟩
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
  have heq : (fun x : Vec3 => fderiv ℝ (fun y : Vec3 => ballInnerCLM w (couplingVec data y i)) x h) =
      fun x => ∑ r : Fin 3, ((h r : ℝ) : ℂ) *
        ballInnerCLM w ((-Complex.I) • couplingVecK data x r i) :=
    funext fun x => fderiv_ballInner_couplingVec_apply data w i x h
  rw [heq]
  refine continuous_finsetSum Finset.univ fun r _ => ?_
  exact continuous_const.mul ((ballInnerCLM w).continuous.comp
    ((continuous_couplingVecK data r i).const_smul (-Complex.I)))

/-- Smoothness (`ContDiff ℝ 2`) of `x ↦ ⟪w, ballFormVec x i⟫_ℂ` for every `w : BallFieldSpace`. -/
theorem contDiff_two_inner_ballFormVec (w : BallFieldSpace) (i : Fin 3) :
    ContDiff ℝ 2 (fun x : Vec3 => ⟪w, ballFormVec x i⟫_ℂ) := by
  have hfun : (fun x : Vec3 => ⟪w, ballFormVec x i⟫_ℂ) =
      fun x => ballInnerCLM w (couplingVec bandCouplingData x i) := rfl
  rw [hfun]
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_fderiv_apply]
  refine ⟨fun x => (hasFDerivAt_ballInner_couplingVec bandCouplingData w i x).differentiableAt,
    fun h => absurd h (by decide), fun h => ?_⟩
  have heq : (fun x : Vec3 => fderiv ℝ (fun y : Vec3 => ballInnerCLM w (couplingVec bandCouplingData y i)) x h) =
      fun x => ∑ r : Fin 3, ((h r : ℝ) : ℂ) *
        ballInnerCLM w (couplingVec (bandCouplingDataDeriv1 r) x i) := funext fun x => by
    rw [fderiv_ballInner_couplingVec_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [couplingVec_bandDeriv1_eq r x i]
  rw [heq]
  refine ContDiff.sum fun r _ => ?_
  exact contDiff_const.mul (contDiff_one_ballInner_couplingVec (bandCouplingDataDeriv1 r) w i)

lemma coordDeriv_inner_ballFormVec (w : BallFieldSpace) (r i : Fin 3) (x : Vec3) :
    coordDeriv r (fun y : Vec3 => ⟪w, ballFormVec y i⟫_ℂ) x = ⟪w, ballFormVecDeriv1 r x i⟫_ℂ := by
  have hu1 : ContDiff ℝ 1 (fun y : Vec3 => ⟪w, ballFormVec y i⟫_ℂ) :=
    (contDiff_two_inner_ballFormVec w i).of_le (by norm_num)
  rw [coordDeriv_eq_fderiv hu1 r x]
  change fderiv ℝ (fun y : Vec3 => ballInnerCLM w (couplingVec bandCouplingData y i)) x (stdBasis r) = _
  rw [fderiv_ballInner_couplingVec_apply]
  have hterm : ∀ s : Fin 3, ((stdBasis r s : ℝ) : ℂ) *
      ballInnerCLM w ((-Complex.I) • couplingVecK bandCouplingData x s i) =
      if s = r then ballInnerCLM w ((-Complex.I) • couplingVecK bandCouplingData x r i) else 0 := fun s => by
    by_cases hs : s = r
    · subst hs; simp [stdBasis]
    · simp [stdBasis, hs]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← couplingVec_bandDeriv1_eq r x i]
  rfl

lemma coordDeriv2_inner_ballFormVec (w : BallFieldSpace) (r i : Fin 3) (x : Vec3) :
    coordDeriv2 r (fun y : Vec3 => ⟪w, ballFormVec y i⟫_ℂ) x = ⟪w, ballFormVecDeriv2 r x i⟫_ℂ := by
  have heq : coordDeriv r (fun y : Vec3 => ⟪w, ballFormVec y i⟫_ℂ) =
      fun y => ballInnerCLM w (couplingVec (bandCouplingDataDeriv1 r) y i) :=
    funext fun y => coordDeriv_inner_ballFormVec w r i y
  unfold coordDeriv2
  change coordDeriv r (coordDeriv r (fun y : Vec3 => ⟪w, ballFormVec y i⟫_ℂ)) x = _
  rw [heq, coordDeriv_eq_fderiv (contDiff_one_ballInner_couplingVec (bandCouplingDataDeriv1 r) w i) r x,
    fderiv_ballInner_couplingVec_apply]
  have hterm : ∀ s : Fin 3, ((stdBasis r s : ℝ) : ℂ) *
      ballInnerCLM w ((-Complex.I) • couplingVecK (bandCouplingDataDeriv1 r) x s i) =
      if s = r then ballInnerCLM w ((-Complex.I) • couplingVecK (bandCouplingDataDeriv1 r) x r i) else 0 := fun s => by
    by_cases hs : s = r
    · subst hs; simp [stdBasis]
    · simp [stdBasis, hs]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-! #### Mode Sobolev coefficients and square-summability -/

/-- Mode vector field `u_m(x) = (⟪b_m, ballFormVec x i⟫_ℂ)_{i=0}^2 ∈ ℂ³` associated to a Hilbert
basis `b : HilbertBasis ι ℂ BallFieldSpace`. -/
def bandModeField {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace) (m : ι) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i : Fin 3 => ⟪b m, ballFormVec x i⟫_ℂ

private lemma memℓp_sobolevIdx_of_summable (f : (Fin 3 → ℤ) → Fin 3 → ℂ)
    (hf : ∀ i : Fin 3, Summable fun n : Fin 3 → ℤ => ‖f n i‖ ^ 2) :
    Memℓp (E := fun _ : SobolevIdx => ℂ) (fun p : SobolevIdx => f p.1 p.2) 2 := by
  refine memℓp_gen ?_
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp_rw [hr, Real.rpow_two]
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (c := ∑ i : Fin 3, ∑' n : Fin 3 → ℤ, ‖f n i‖ ^ 2) fun s => ?_
  have hle : ∑ p ∈ s, ‖f p.1 p.2‖ ^ 2 ≤
      ∑ i : Fin 3, ∑ n ∈ s.image Prod.fst, ‖f n i‖ ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => sq_nonneg _)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
  exact hle.trans (Finset.sum_le_sum fun i _ => (hf i).sum_le_tsum _ fun _ _ => sq_nonneg _)

private lemma memℓp_bandModeSobolev {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (m : ι) :
    Memℓp (E := fun _ : SobolevIdx => ℂ) (fun p : SobolevIdx =>
      fourier3DCoeff (n_e + 2)
        (oneSubLapCutoff (n_e + 2) (fun x => ⟪b m, ballFormVec x p.2⟫_ℂ)) p.1) 2 :=
  memℓp_sobolevIdx_of_summable
    (fun n i => fourier3DCoeff (n_e + 2)
      (oneSubLapCutoff (n_e + 2) (fun x => ⟪b m, ballFormVec x i⟫_ℂ)) n)
    fun i => (hasSum_sq_fourier3DCoeff (by linarith : 0 < n_e + 2)
      (continuous_oneSubLapCutoff (n_e + 2) (contDiff_two_inner_ballFormVec (b m) i))).summable

/-- Weighted Fourier coefficient vector `bandModeSobolev b n_e hn m ∈ SobolevL2` of mode `m`
on the padded cube `[-W/2, W/2]³` (`W = n_e + 2`). -/
def bandModeSobolev {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (m : ι) : SobolevL2 :=
  ⟨fun p : SobolevIdx =>
    fourier3DCoeff (n_e + 2)
      (oneSubLapCutoff (n_e + 2) (fun x => ⟪b m, ballFormVec x p.2⟫_ℂ)) p.1,
    memℓp_bandModeSobolev b n_e hn m⟩

lemma bandModeSobolev_apply {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (m : ι) (n : Fin 3 → ℤ) (i : Fin 3) :
    bandModeSobolev b n_e hn m (n, i) =
      fourier3DCoeff (n_e + 2)
        (oneSubLapCutoff (n_e + 2) (fun x => ⟪b m, ballFormVec x i⟫_ℂ)) n := rfl

lemma sobolevEmbed_bandModeSobolev {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (m : ι) (x : closedCenteredCube n_e) :
    sobolevEmbed n_e hn (bandModeSobolev b n_e hn m) x = bandModeField b m x.1 := by
  have hcomp : ∀ i : Fin 3, (fun y : Vec3 => bandModeField b m y i) =
      fun y : Vec3 => ⟪b m, ballFormVec y i⟫_ℂ := fun _ => funext fun _ => rfl
  refine sobolevEmbed_apply_of_contDiff hn (u := bandModeField b m)
    (fun i => by rw [hcomp i]; exact contDiff_two_inner_ballFormVec (b m) i)
    (bandModeSobolev b n_e hn m)
    (fun n i => by rw [hcomp i]; exact bandModeSobolev_apply b n_e hn m n i) x

lemma norm_sq_bandModeSobolev {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (m : ι) :
    ‖bandModeSobolev b n_e hn m‖ ^ 2 =
      ((n_e + 2)⁻¹ ^ 3) * ∑ i : Fin 3, ∫ x in closedCenteredCube (n_e + 2),
        ‖oneSubLapCutoff (n_e + 2) (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2 := by
  have hW : 0 < n_e + 2 := by linarith
  rw [sobolevL2_norm_sq_eq]
  have hs_all := sobolevL2_summable_norm_sq (bandModeSobolev b n_e hn m)
  have hs_sw : Summable fun q : Fin 3 × (Fin 3 → ℤ) => ‖bandModeSobolev b n_e hn m (q.2, q.1)‖ ^ 2 :=
    (Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).summable_iff.2 hs_all
  have h1 : ∑' p : SobolevIdx, ‖bandModeSobolev b n_e hn m p‖ ^ 2 =
      ∑' q : Fin 3 × (Fin 3 → ℤ), ‖bandModeSobolev b n_e hn m (q.2, q.1)‖ ^ 2 :=
    ((Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).tsum_eq fun p : SobolevIdx =>
      ‖bandModeSobolev b n_e hn m p‖ ^ 2).symm
  rw [h1, hs_sw.tsum_prod' fun i => hs_all.comp_injective (fun _ _ h => (Prod.mk.inj h).1),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [bandModeSobolev_apply]
  exact tsum_sq_fourier3DCoeff hW
    (continuous_oneSubLapCutoff (n_e + 2) (contDiff_two_inner_ballFormVec (b m) i))

private lemma bessel_finset_sum_le {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (b : HilbertBasis ι ℂ ℌ) (s : Finset ι) (v : ℌ) :
    ∑ m ∈ s, ‖⟪b m, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, b.repr.norm_map] at h
  exact (h.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq h.tsum_eq

/-- Square-summability of the Sobolev mode coefficients `m ↦ ‖bandModeSobolev b n_e hn m‖²`
over any index type `ι`. -/
theorem summable_norm_sq_bandModeSobolev {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) :
    Summable fun m : ι => ‖bandModeSobolev b n_e hn m‖ ^ 2 := by
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_cutoff3DDeriv2_bound
  set W : ℝ := n_e + 2
  have hW : 0 < W := by dsimp only [W]; linarith
  let C0 : ℝ := 2 * (1 + 3 * M2) ^ 2 + 2 * 3 * (2 * 128 ^ 2 + 2)
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  -- Pointwise bound on `‖oneSubLapCutoff W u_{m,i} x‖²` in terms of `‖⟪b m, ...⟫‖²`.
  have hpt : ∀ (m : ι) (i : Fin 3) (x : Vec3),
      ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2 ≤
        C0 * (‖⟪b m, ballFormVec x i⟫_ℂ‖ ^ 2 +
          ∑ r : Fin 3, (‖⟪b m, ballFormVecDeriv1 r x i⟫_ℂ‖ ^ 2 +
            ‖⟪b m, ballFormVecDeriv2 r x i⟫_ℂ‖ ^ 2)) := by
    intro m i x
    unfold oneSubLapCutoff
    set u0 : ℂ := ⟪b m, ballFormVec x i⟫_ℂ
    set d1 : Fin 3 → ℂ := fun r => ⟪b m, ballFormVecDeriv1 r x i⟫_ℂ
    set d2 : Fin 3 → ℂ := fun r => ⟪b m, ballFormVecDeriv2 r x i⟫_ℂ
    have hrew : (cutoff3D W x : ℂ) * u0 -
        ∑ r : Fin 3, ((cutoff3DDeriv2 W r x : ℂ) * u0 +
          2 * (cutoff3DDeriv W r x : ℂ) * coordDeriv r (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x +
          (cutoff3D W x : ℂ) * coordDeriv2 r (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x) =
        ((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0 -
        ∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r) := by
      simp_rw [coordDeriv_inner_ballFormVec, coordDeriv2_inner_ballFormVec]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sub_mul, d1, d2]
      abel
    rw [hrew]
    have hA : ‖((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0‖ ≤
        (1 + 3 * M2) * ‖u0‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖(cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)‖
          ≤ ‖(cutoff3D W x : ℂ)‖ + ‖∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + ∑ r : Fin 3, ‖(cutoff3DDeriv2 W r x : ℂ)‖ :=
            add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoff3D_le_one W x)
              (norm_sum_le _ _)
        _ ≤ 1 + ∑ _r : Fin 3, M2 := add_le_add le_rfl (Finset.sum_le_sum fun r _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hM2 W r x)
        _ = 1 + 3 * M2 := by simp
    have hB : ‖∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r)‖ ^ 2 ≤
        3 * ∑ r : Fin 3, (2 * 128 ^ 2 * ‖d1 r‖ ^ 2 + 2 * ‖d2 r‖ ^ 2) := by
      have htr : ‖∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r)‖ ≤
          ∑ r : Fin 3, (128 * ‖d1 r‖ + ‖d2 r‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          have hd := abs_cutoff3DDeriv_le W r x
          nlinarith [norm_nonneg (d1 r)]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hc := abs_cutoff3D_le_one W x
          nlinarith [norm_nonneg (d2 r)]
      have hsq1 : (∑ r : Fin 3, (128 * ‖d1 r‖ + ‖d2 r‖)) ^ 2 ≤
          3 * ∑ r : Fin 3, (128 * ‖d1 r‖ + ‖d2 r‖) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun _ => (1 : ℝ)) (fun r => 128 * ‖d1 r‖ + ‖d2 r‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs
        simpa [Nat.cast_ofNat] using hcs
      have hsq2 : ∑ r : Fin 3, (128 * ‖d1 r‖ + ‖d2 r‖) ^ 2 ≤
          ∑ r : Fin 3, (2 * 128 ^ 2 * ‖d1 r‖ ^ 2 + 2 * ‖d2 r‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (128 * ‖d1 r‖ - ‖d2 r‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans (hsq1.trans (by linarith))
    have hsub_sq : ‖((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0 -
        ∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r)‖ ^ 2 ≤
        2 * ‖((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0‖ ^ 2 +
        2 * ‖∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r)‖ ^ 2 := by
      have hle := norm_sub_le
        (((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0)
        (∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [sq_nonneg (‖((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0‖ -
        ‖∑ r : Fin 3, (2 * (cutoff3DDeriv W r x : ℂ) * d1 r + (cutoff3D W x : ℂ) * d2 r)‖)]
    have hA_sq : ‖((cutoff3D W x : ℂ) - ∑ r : Fin 3, (cutoff3DDeriv2 W r x : ℂ)) * u0‖ ^ 2 ≤
        (1 + 3 * M2) ^ 2 * ‖u0‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hB_simp : 2 * (3 * ∑ r : Fin 3, (2 * 128 ^ 2 * ‖d1 r‖ ^ 2 + 2 * ‖d2 r‖ ^ 2)) ≤
        C0 * ∑ r : Fin 3, (‖d1 r‖ ^ 2 + ‖d2 r‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      dsimp only [C0]
      nlinarith [sq_nonneg (‖d1 r‖), sq_nonneg (‖d2 r‖), sq_nonneg (1 + 3 * M2)]
    have hA_simp : 2 * ((1 + 3 * M2) ^ 2 * ‖u0‖ ^ 2) ≤ C0 * ‖u0‖ ^ 2 := by
      dsimp only [C0]
      nlinarith [sq_nonneg ‖u0‖]
    linarith [mul_add C0 (‖u0‖ ^ 2) (∑ r : Fin 3, (‖d1 r‖ ^ 2 + ‖d2 r‖ ^ 2))]
  -- Uniform finite-sum bound via Bessel's inequality and translation invariance of coupling norms.
  let M : ℝ := ∑ i : Fin 3,
      (‖couplingVec bandCouplingData 0 i‖ ^ 2 +
        ∑ r : Fin 3, (‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖ ^ 2 +
          ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖ ^ 2))
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := (W⁻¹ ^ 3) * (C0 * (volume.real (closedCenteredCube W) * M))) fun s => ?_
  simp_rw [norm_sq_bandModeSobolev]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm]
  have hterm_i : ∀ i : Fin 3,
      ∑ m ∈ s, ∫ x in closedCenteredCube W,
        ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2 ≤
      C0 * (volume.real (closedCenteredCube W) *
        (‖couplingVec bandCouplingData 0 i‖ ^ 2 +
          ∑ r : Fin 3, (‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖ ^ 2 +
            ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖ ^ 2))) := by
    intro i
    have hint_m : ∀ m ∈ s, IntegrableOn
        (fun x => ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2)
        (closedCenteredCube W) volume := fun m _ =>
      ((continuous_oneSubLapCutoff W (contDiff_two_inner_ballFormVec (b m) i)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
    rw [← integral_finsetSum s hint_m]
    let Mi : ℝ := ‖couplingVec bandCouplingData 0 i‖ ^ 2 +
      ∑ r : Fin 3, (‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖ ^ 2 +
        ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖ ^ 2)
    have hpt_sum : ∀ x : Vec3,
        ∑ m ∈ s, ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2 ≤ C0 * Mi := fun x => by
      calc ∑ m ∈ s, ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2
          ≤ ∑ m ∈ s, C0 * (‖⟪b m, ballFormVec x i⟫_ℂ‖ ^ 2 +
              ∑ r : Fin 3, (‖⟪b m, ballFormVecDeriv1 r x i⟫_ℂ‖ ^ 2 +
                ‖⟪b m, ballFormVecDeriv2 r x i⟫_ℂ‖ ^ 2)) :=
            Finset.sum_le_sum fun m _ => hpt m i x
        _ = C0 * ((∑ m ∈ s, ‖⟪b m, ballFormVec x i⟫_ℂ‖ ^ 2) +
              ∑ r : Fin 3, ((∑ m ∈ s, ‖⟪b m, ballFormVecDeriv1 r x i⟫_ℂ‖ ^ 2) +
                (∑ m ∈ s, ‖⟪b m, ballFormVecDeriv2 r x i⟫_ℂ‖ ^ 2))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 2
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib
        _ ≤ C0 * (‖ballFormVec x i‖ ^ 2 +
              ∑ r : Fin 3, (‖ballFormVecDeriv1 r x i‖ ^ 2 + ‖ballFormVecDeriv2 r x i‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (bessel_finset_sum_le b s _)
              (Finset.sum_le_sum fun r _ => add_le_add (bessel_finset_sum_le b s _)
                (bessel_finset_sum_le b s _))) hC0_nn
        _ = C0 * Mi := by
            simp only [norm_ballFormVec_eq_zero, norm_ballFormVecDeriv1_eq_zero,
              norm_ballFormVecDeriv2_eq_zero, Mi]
    have hint_lhs : IntegrableOn
        (fun x => ∑ m ∈ s, ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2)
        (closedCenteredCube W) volume :=
      integrable_finsetSum s hint_m
    have hint_rhs : IntegrableOn (fun _ : Vec3 => C0 * Mi) (closedCenteredCube W) volume :=
      integrableOn_const (isCompact_closedCenteredCube W).measure_lt_top.ne
    calc ∫ x in closedCenteredCube W,
          ∑ m ∈ s, ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2
        ≤ ∫ _x in closedCenteredCube W, (C0 * Mi) :=
          integral_mono hint_lhs hint_rhs hpt_sum
      _ = C0 * (volume.real (closedCenteredCube W) * Mi) := by
          rw [setIntegral_const, smul_eq_mul]; ring
  calc ∑ i : Fin 3, ∑ m ∈ s, ∫ x in closedCenteredCube W,
        ‖oneSubLapCutoff W (fun y => ⟪b m, ballFormVec y i⟫_ℂ) x‖ ^ 2
      ≤ ∑ i : Fin 3, C0 * (volume.real (closedCenteredCube W) *
          (‖couplingVec bandCouplingData 0 i‖ ^ 2 +
            ∑ r : Fin 3, (‖couplingVec (bandCouplingDataDeriv1 r) 0 i‖ ^ 2 +
              ‖couplingVecK (bandCouplingDataDeriv1 r) 0 r i‖ ^ 2))) :=
        Finset.sum_le_sum fun i _ => hterm_i i
    _ = C0 * (volume.real (closedCenteredCube W) * M) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-! #### Continuous complex and real-valued Gaussian field versions `bandContField` -/

/-- Complex continuous Gaussian field version `A_q ∈ Lp C(closedCenteredCube n_e, Vec3C) 2 (qMeasure ι)`
via `sobolevEmbed` and `banachFieldVersion`. -/
def bandContFieldC {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) :
    Lp C(closedCenteredCube n_e, Vec3C) 2 (qMeasure ι) :=
  banachFieldVersion (sobolevEmbed n_e hn) (bandModeSobolev b n_e hn)
    (summable_norm_sq_bandModeSobolev b n_e hn)

/-- Pointwise coordinate evaluation functional `f ↦ f x i` on `C(closedCenteredCube n_e, Vec3C)`. -/
def evalCoordCLM (n_e : ℝ) (x : closedCenteredCube n_e) (i : Fin 3) :
    C(closedCenteredCube n_e, Vec3C) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun f => by
      rw [one_mul]
      exact (PiLp.norm_apply_le (f x) i).trans (ContinuousMap.norm_coe_le_norm f x)

/-- Almost-everywhere agreement of `bandContFieldC` at any `x ∈ closedCenteredCube n_e` with the
Q-space Segal field `qField b (ballFormVec x.1 i)`. -/
theorem bandContFieldC_eval_ae {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (x : closedCenteredCube n_e) (i : Fin 3) :
    (fun q : QSpace ι =>
      ((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q x) i) =ᵐ[qMeasure ι]
      (qField b (ballFormVec x.1 i) : QSpace ι → ℂ) := by
  have h1 := banachFieldVersion_functional_ae (sobolevEmbed n_e hn)
    (summable_norm_sq_bandModeSobolev b n_e hn) (evalCoordCLM n_e x i)
  have hrepr : (⟨fun m : ι => evalCoordCLM n_e x i (sobolevEmbed n_e hn (bandModeSobolev b n_e hn m)),
      memℓp_functional_comp (summable_norm_sq_bandModeSobolev b n_e hn)
        ((evalCoordCLM n_e x i).comp (sobolevEmbed n_e hn))⟩ : lp (fun _ : ι => ℂ) 2) =
      b.repr (ballFormVec x.1 i) := by
    ext m
    change (sobolevEmbed n_e hn (bandModeSobolev b n_e hn m) x) i = (b.repr (ballFormVec x.1 i)) m
    rw [sobolevEmbed_bandModeSobolev, b.repr_apply_apply]
    rfl
  rw [hrepr] at h1
  exact h1

/-- Simultaneous real-valuedness of `bandContFieldC` on the entire closed cube
`closedCenteredCube n_e` for `qMeasure ι`-almost every `q`. -/
theorem bandContFieldC_im_zero_ae {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e) :
    ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (x : closedCenteredCube n_e) (i : Fin 3),
      (((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q x) i).im = 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (closedCenteredCube n_e)
  have : Countable D := hD_count.to_subtype
  have hD_ae : ∀ (d : D) (i : Fin 3), ∀ᵐ q : QSpace ι ∂qMeasure ι,
      (((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q d.1) i).im = 0 := by
    intro d i
    filter_upwards [bandContFieldC_eval_ae b n_e hn d.1 i,
      qField_real_im_zero hb (ballFormVec_isReal d.1.1 i)] with q h1 h2
    rw [h1]; exact h2
  have hall_D : ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (d : D) (i : Fin 3),
      (((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q d.1) i).im = 0 := by
    rw [ae_all_iff]
    intro d
    rw [ae_all_iff]
    exact hD_ae d
  filter_upwards [hall_D] with q hq x i
  let g : closedCenteredCube n_e → ℝ := fun y =>
    (((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q y) i).im
  have hg_cont : Continuous g :=
    Complex.continuous_im.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i).comp
      ((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q).continuous)
  have hcl : IsClosed {y : closedCenteredCube n_e | g y = 0} :=
    isClosed_eq hg_cont continuous_const
  have hsub : D ⊆ {y : closedCenteredCube n_e | g y = 0} := fun y hy => hq ⟨y, hy⟩ i
  have huniv : {y : closedCenteredCube n_e | g y = 0} = Set.univ :=
    Set.eq_univ_of_subset (hcl.closure_subset_iff.mpr hsub) hD_dense.closure_eq
  have hmem : x ∈ {y : closedCenteredCube n_e | g y = 0} := by rw [huniv]; trivial
  exact hmem

/-- Continuous `ℝ`-linear map extracting the real part `C(Q, ℂ³) →L[ℝ] C(Q, ℝ³)`. -/
def bandContFieldRealCLM (n_e : ℝ) :
    C(closedCenteredCube n_e, Vec3C) →L[ℝ] C(closedCenteredCube n_e, Vec3) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun x => WithLp.toLp 2 fun i : Fin 3 => (f x i).re,
          (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
            (continuous_pi fun i => Complex.continuous_re.comp
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i).comp f.continuous))⟩
      map_add' := fun _ _ => by ext x i; simp
      map_smul' := fun c f => by
        ext x i
        change ((((c : ℝ) : ℂ) * f x i)).re = c * (f x i).re
        exact Complex.re_ofReal_mul c (f x i) }
    1
    fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      have hpt : ‖(WithLp.toLp 2 fun i : Fin 3 => (f x i).re : Vec3)‖ ≤ ‖f x‖ := by
        have hsq : ‖(WithLp.toLp 2 fun i : Fin 3 => (f x i).re : Vec3)‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f x i)) 2
        nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin 3 => (f x i).re : Vec3), norm_nonneg (f x)]
      exact hpt.trans (ContinuousMap.norm_coe_le_norm f x)

/-- **Step (iii) continuous real-valued Gaussian vector potential version**
`bandContField b n_e hn ∈ Lp C(closedCenteredCube n_e, Vec3) 2 (qMeasure ι)` (Paper I §8.2, step (iii)). -/
def bandContField {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) :
    Lp C(closedCenteredCube n_e, Vec3) 2 (qMeasure ι) :=
  (bandContFieldRealCLM n_e).compLp (bandContFieldC b n_e hn)

/-- Simultaneous a.e. equality `(bandContField q x i : ℂ) = bandContFieldC q x i` for all
`x ∈ closedCenteredCube n_e` and `i : Fin 3`. -/
theorem bandContField_ofReal_eq_bandContFieldC_ae {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) :
    ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (x : closedCenteredCube n_e) (i : Fin 3),
      (((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q x i : ℝ) : ℂ) =
        ((bandContFieldC b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3C)) q x) i := by
  filter_upwards [(bandContFieldRealCLM n_e).coeFn_compLp (bandContFieldC b n_e hn),
    bandContFieldC_im_zero_ae b hb n_e hn] with q hcomp him x i
  change ((((bandContFieldRealCLM n_e).compLp (bandContFieldC b n_e hn) :
    QSpace ι → C(closedCenteredCube n_e, Vec3)) q x i : ℝ) : ℂ) = _
  rw [hcomp]
  exact Complex.ext rfl (by simp [him x i])

/-- Pointwise a.e. identification of the real continuous vector potential `A_q(x)_i` with the
Q-space Segal field `qField b (ballFormVec x.1 i)` for every `x ∈ closedCenteredCube n_e`. -/
theorem bandContField_eval_ae {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e)
    (x : closedCenteredCube n_e) (i : Fin 3) :
    (fun q : QSpace ι =>
      (((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q x i : ℝ) : ℂ)) =ᵐ[qMeasure ι]
      (qField b (ballFormVec x.1 i) : QSpace ι → ℂ) := by
  filter_upwards [bandContField_ofReal_eq_bandContFieldC_ae b hb n_e hn,
    bandContFieldC_eval_ae b n_e hn x i] with q h1 h2
  rw [h1 x i, h2]

/-- Restriction compatibility between nested cubes `0 < n_e ≤ n'_e`: for a.e. `q`,
`bandContField b n'_e hn' q` restricted to `closedCenteredCube n_e` equals `bandContField b n_e hn q`
simultaneously at every `x ∈ closedCenteredCube n_e`. -/
theorem bandContField_restrict_ae {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e n'_e : ℝ}
    (hn : 0 < n_e) (hle : n_e ≤ n'_e) :
    ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ x : closedCenteredCube n_e,
      (bandContField b n'_e (lt_of_lt_of_le hn hle) : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q
          ⟨x.1, closedCenteredCube_mono hle x.2⟩ =
        (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q x := by
  have hn' : 0 < n'_e := lt_of_lt_of_le hn hle
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (closedCenteredCube n_e)
  have : Countable D := hD_count.to_subtype
  have hD_ae : ∀ d : D, ∀ᵐ q : QSpace ι ∂qMeasure ι,
      (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q
          ⟨d.1.1, closedCenteredCube_mono hle d.1.2⟩ =
        (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q d.1 := by
    intro d
    have hcomp : ∀ i : Fin 3, ∀ᵐ q : QSpace ι ∂qMeasure ι,
        (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q
            ⟨d.1.1, closedCenteredCube_mono hle d.1.2⟩ i =
          (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q d.1 i := by
      intro i
      filter_upwards [bandContField_eval_ae b hb n'_e hn' ⟨d.1.1, closedCenteredCube_mono hle d.1.2⟩ i,
        bandContField_eval_ae b hb n_e hn d.1 i] with q h1 h2
      exact Complex.ofReal_injective (h1.trans h2.symm)
    filter_upwards [ae_all_iff.mpr hcomp] with q hq
    ext i; exact hq i
  filter_upwards [ae_all_iff.mpr hD_ae] with q hq x
  let f1 : closedCenteredCube n_e → Vec3 := fun y =>
    (bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q
      ⟨y.1, closedCenteredCube_mono hle y.2⟩
  let f2 : closedCenteredCube n_e → Vec3 := fun y =>
    (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q y
  have hf1 : Continuous f1 :=
    ((bandContField b n'_e hn' : QSpace ι → C(closedCenteredCube n'_e, Vec3)) q).continuous.comp
      (continuous_subtype_val.subtype_mk fun y => closedCenteredCube_mono hle y.2)
  have hf2 : Continuous f2 :=
    ((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q).continuous
  have hcl : IsClosed {y : closedCenteredCube n_e | f1 y = f2 y} := isClosed_eq hf1 hf2
  have hsub : D ⊆ {y : closedCenteredCube n_e | f1 y = f2 y} := fun y hy => hq ⟨y, hy⟩
  have huniv : {y : closedCenteredCube n_e | f1 y = f2 y} = Set.univ :=
    Set.eq_univ_of_subset (hcl.closure_subset_iff.mpr hsub) hD_dense.closure_eq
  have hmem : x ∈ {y : closedCenteredCube n_e | f1 y = f2 y} := by rw [huniv]; trivial
  exact hmem

end ContinuousBandField

/-! ### Section 4: Step (iv) Standalone — Configuration-Wise Kinetic & Potential Identities -/

section StepFourFubini

/-! #### Domain inclusions `D(dΓ(ω_{<π})) ≤ createDomain` -/

lemma ballTransverseFreqOp_dGamma_domain_le_createDomain (x : Vec3) (i : Fin 3) :
    (dGamma ballTransverseFreqOp).toPMap.domain ≤ createDomain (ballCouplingVec x i) := by
  have hbdd : (dGamma ballTransverseFreqOp).toPMap.BddBelow :=
    dGamma_bddBelow_of_nonneg ballTransverseFreqOp ballTransverseFreqOp_isSemiboundedBelow_zero
  refine ((dGamma ballTransverseFreqOp).form_hasFormCore_domain hbdd).le_domain.trans ?_
  refine dGamma_form_domain_le_createDomain ballTransverseFreqOp
    ballTransverseFreqOp_isSemiboundedBelow_zero (ballCouplingVec x i)
    (C := ‖couplingVecInvSqrtOmega bandCouplingData x i‖) fun h => ?_
  have hdom_ph : h.1.1 ∈ (photonEnergyOp 3).toPMap.domain := by
    rw [transverseSplitEquiv_photonEnergyOp_mem_iff, transverseSplitEquiv_ball]
    exact outerTransverseFreqOp.toPMap.domain.zero_mem
  have hinner_eq : ⟪h.1, ballTransverseFreqOp.toPMap h⟫_ℂ =
      ⟪h.1.1, (photonEnergyOp 3).toPMap ⟨h.1.1, hdom_ph⟩⟫_ℂ := by
    change ⟪h.1.1.toLp, (ballTransverseFreqOp.toPMap h).1.toLp⟫_ℂ =
      ⟪h.1.1.toLp, ((photonEnergyOp 3).toPMap ⟨h.1.1, hdom_ph⟩).toLp⟫_ℂ
    refine congrArg (⟪h.1.1.toLp, ·⟫_ℂ) ?_
    apply Lp.ext
    filter_upwards [bandFreqOp_coeFn_ae ⟨⟨h.1.1.toLp, h.1.2⟩, bandFreqOp_mem_domain _⟩,
      transverseMultOp_coeFn_ae 3 continuous_norm.measurable ⟨h.1.1, hdom_ph⟩] with k h1 h2
    exact h1.trans h2.symm
  rw [hinner_eq]
  exact photonEnergyOp_inner_sq_le (couplingVec bandCouplingData x i)
    (couplingVecInvSqrtOmega bandCouplingData x i)
    (norm_couplingVec_le_sqrt_mul_invSqrtOmega bandCouplingData x i) ⟨h.1.1, hdom_ph⟩

lemma bandFreqOp_dGamma_domain_le_createDomain (x : Vec3) (i : Fin 3) :
    (dGamma bandFreqOp).toPMap.domain ≤ createDomain (ballFormVec x i) := by
  have hbdd : (dGamma bandFreqOp).toPMap.BddBelow :=
    dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero
  refine ((dGamma bandFreqOp).form_hasFormCore_domain hbdd).le_domain.trans ?_
  refine dGamma_form_domain_le_createDomain bandFreqOp
    bandFreqOp_isSemiboundedBelow_zero (ballFormVec x i)
    (C := ‖couplingVecInvSqrtOmega bandCouplingData x i‖) fun h => ?_
  have hdom_m : h.1.1 ∈ (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap.domain := by
    rw [multOp_mem_domain_iff]
    exact bandFreqOp_mem_domain h.1
  have hinner_eq : ⟪h.1, bandFreqOp.toPMap h⟫_ℂ =
      ⟪h.1.1, (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap ⟨h.1.1, hdom_m⟩⟫_ℂ := by
    change ⟪h.1.1, (bandFreqOp.toPMap h).1⟫_ℂ = _
    refine congrArg (⟪h.1.1, ·⟫_ℂ) ?_
    apply Lp.ext
    filter_upwards [bandFreqOp_coeFn_ae h,
      multOp_coeFn_ae (volume : Measure Vec3) Vec3C continuous_norm.measurable ⟨h.1.1, hdom_m⟩] with k h1 h2
    exact h1.trans h2.symm
  rw [hinner_eq]
  exact multOp_inner_sq_le (volume : Measure Vec3) Vec3C continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k)
    (couplingVec bandCouplingData x i).toLp
    (couplingVecInvSqrtOmega bandCouplingData x i).toLp
    (norm_couplingVec_le_sqrt_mul_invSqrtOmega bandCouplingData x i) ⟨h.1.1, hdom_m⟩

/-! #### Clamping retraction onto `closedCenteredCube n_e` and measurable extension `bandExtField` -/

/-- Continuous coordinatewise clamping retraction `ℝ³ → closedCenteredCube n_e`. -/
def clampCube (n_e : ℝ) (hn : 0 < n_e) (x : Vec3) : closedCenteredCube n_e :=
  ⟨WithLp.toLp 2 fun r : Fin 3 => max (-n_e / 2) (min (n_e / 2) (x r)), fun r => by
    change |max (-n_e / 2) (min (n_e / 2) (x r))| ≤ n_e / 2
    rw [abs_le]
    exact ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) (min_le_left _ _)⟩⟩

lemma continuous_clampCube (n_e : ℝ) (hn : 0 < n_e) : Continuous (clampCube n_e hn) :=
  Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun r => continuous_const.max
        (continuous_const.min (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))))
    _

lemma clampCube_of_mem {n_e : ℝ} (hn : 0 < n_e) {x : Vec3} (hx : x ∈ closedCenteredCube n_e) :
    clampCube n_e hn x = ⟨x, hx⟩ := by
  apply Subtype.ext
  ext r
  have hr := (mem_closedCenteredCube_iff.mp hx) r
  change max (-n_e / 2) (min (n_e / 2) (x r)) = x r
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Zero-extended continuous real vector potential `A_q(x) ∈ ℝ³` on all of `ℝ³`, equal to
`bandContField b n_e hn q ⟨x, hx⟩` for `x ∈ closedCenteredCube n_e` and `0` outside. -/
def bandExtField {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) (q : QSpace ι) (x : Vec3) : Vec3 :=
  Set.indicator (closedCenteredCube n_e)
    (fun y => (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q (clampCube n_e hn y))
    x

lemma bandExtField_of_mem {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    {n_e : ℝ} (hn : 0 < n_e) (q : QSpace ι) {x : Vec3} (hx : x ∈ closedCenteredCube n_e) :
    bandExtField b n_e hn q x =
      (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) q ⟨x, hx⟩ := by
  unfold bandExtField
  rw [Set.indicator_of_mem hx, clampCube_of_mem hn hx]

lemma bandExtField_of_notMem {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    {n_e : ℝ} (hn : 0 < n_e) (q : QSpace ι) {x : Vec3} (hx : x ∉ closedCenteredCube n_e) :
    bandExtField b n_e hn q x = 0 :=
  Set.indicator_of_notMem hx _

lemma aestronglyMeasurable_bandExtField {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (n_e : ℝ) (hn : 0 < n_e) :
    AEStronglyMeasurable (fun p : Vec3 × QSpace ι => bandExtField b n_e hn p.2 p.1)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  have h1 : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        ((bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) p.2,
          clampCube n_e hn p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    ((Lp.aestronglyMeasurable (bandContField b n_e hn)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).prodMk
      ((continuous_clampCube n_e hn).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  have heval : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) p.2
          (clampCube n_e hn p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    continuous_eval.comp_aestronglyMeasurable h1
  have hind : (fun p : Vec3 × QSpace ι => bandExtField b n_e hn p.2 p.1) =
      Set.indicator (closedCenteredCube n_e ×ˢ (Set.univ : Set (QSpace ι)))
        (fun p : Vec3 × QSpace ι =>
          (bandContField b n_e hn : QSpace ι → C(closedCenteredCube n_e, Vec3)) p.2
            (clampCube n_e hn p.1)) := by
    ext ⟨x, q⟩
    by_cases hx : x ∈ closedCenteredCube n_e
    · simp [bandExtField, Set.indicator_of_mem, hx]
    · simp [bandExtField, Set.indicator_of_notMem, hx]
  rw [hind]
  exact heval.indicator ((measurableSet_closedCenteredCube n_e).prod MeasurableSet.univ)

/-! #### Isometric Q-space realization `bandFockToQSpace` on the full photon Fock space -/

/-- Combined Step (i)–(iii) linear isometry
`FockSpace (TransversePhotonSpace 3) →ₗᵢ[ℂ] L²(QSpace ι; FockSpace OuterTransverse)`
mapping `F ⊗ G` to `q ↦ (U Γ(ι) F)(q) • G`. -/
def bandFockToQSpace {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) :
    FockSpace (TransversePhotonSpace 3) →ₗᵢ[ℂ]
      Lp (FockSpace OuterTransverse) 2 (qMeasure ι) :=
  ((hilbertTensorToLp (μ := qMeasure ι) (K := FockSpace OuterTransverse)).comp
    (HilbertTensor.mapIsometry
      ((wisEquiv ballFieldConj b hb).toLinearIsometry.comp (secondQuantIsometry ballInclField))
      LinearIsometry.id)).comp
    fockBandSplitEquiv.toLinearIsometry

lemma bandFockToQSpace_tmul {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (f : FockSpace BallTransverse) (g : FockSpace OuterTransverse) :
    bandFockToQSpace b hb (fockBandSplitEquiv.symm (tmulHilbert f g)) =
      prodState (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField f)) g := by
  change hilbertTensorToLp (HilbertTensor.mapIsometry _ LinearIsometry.id
    (fockBandSplitEquiv (fockBandSplitEquiv.symm (tmulHilbert f g)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertTensor.mapIsometry_tmulHilbert,
    hilbertTensorToLp_tmulHilbert]
  rfl

lemma bandFockToQSpace_norm_sq {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (v : FockSpace (TransversePhotonSpace 3)) :
    ‖v‖ ^ 2 = ∫ q : QSpace ι,
      ‖(bandFockToQSpace b hb v : QSpace ι → FockSpace OuterTransverse) q‖ ^ 2 ∂qMeasure ι := by
  rw [← (bandFockToQSpace b hb).norm_map v, DirectIntegral.norm_sq_eq_integral]

/-! #### Localized tensor core states `bandTensorState` and their Q-space fibers -/

private lemma lp_coeFn_finsetSum {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {α : Type*} (s : Finset α) (f : α → Lp E 2 μ) :
    ((∑ k ∈ s, f k : Lp E 2 μ) : X → E) =ᵐ[μ] fun x => ∑ k ∈ s, (f k : X → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2]

private lemma hasCompactSupport_of_support_subset_cube {n_e : ℝ} {φ : Vec3 → ℂ}
    (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) hsupp

private lemma memLp_of_contDiff_support_subset_cube {n_e : ℝ} {φ : Vec3 → ℂ}
    (hcd : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ closedCenteredCube n_e) :
    MemLp φ 2 (volume : Measure Vec3) :=
  hcd.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_support_subset_cube hsupp)

private lemma memLp_deriv_of_contDiff_support_subset_cube {n_e : ℝ} {φ : Vec3 → ℂ}
    (hcd : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ closedCenteredCube n_e) (μ : Fin 3) :
    MemLp (fun x : Vec3 => (-Complex.I) * fderiv ℝ φ x (stdBasis μ)) 2 (volume : Measure Vec3) :=
  (((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (((hasCompactSupport_of_support_subset_cube hsupp).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp))).const_mul _

private lemma fderiv_eq_zero_of_notMem_cube {n_e : ℝ} {φ : Vec3 → ℂ}
    (hsupp : Function.support φ ⊆ closedCenteredCube n_e) {x : Vec3}
    (hx : x ∉ closedCenteredCube n_e) :
    fderiv ℝ φ x = 0 := by
  have hopen : IsOpen (closedCenteredCube n_e)ᶜ := (isCompact_closedCenteredCube n_e).isClosed.isOpen_compl
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    by_contra hne
    exact hy (hsupp hne)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Localized algebraic tensor state
`Ψ = ∑_{k : Fin N} φ_k ⊗ (F_k ⊗ G_k) ∈ L²(ℝ³; FockSpace (TransversePhotonSpace 3))`
supported in `closedCenteredCube n_e` (Paper I §8.2, step (iv)). -/
def bandTensorState {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    Lp (FockSpace (TransversePhotonSpace 3)) 2 (volume : Measure Vec3) :=
  ∑ k : Fin N,
    lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
      (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))

/-- Pointwise Q-space fiber `Ψ_q(x) = ∑_k φ_k(x) (U Γ(ι) F_k)(q) G_k ∈ FockSpace OuterTransverse`
of `bandTensorState` (Paper I `sec8_proof.tex`, step (iv)). -/
def bandTensorFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (q : QSpace ι) (x : Vec3) : FockSpace OuterTransverse :=
  ∑ k : Fin N,
    (φ k x * (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) q) •
      (G k).1

/-- Pointwise configuration-wise covariant derivative `(p_μ - e A_{q, μ}(x)) Ψ_q(x)` of
`bandTensorFiber` with respect to the continuous real Gaussian field `A_q = bandExtField b n_e hn q`. -/
def bandTensorKinFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e)
    (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (q : QSpace ι) (x : Vec3) : FockSpace OuterTransverse :=
  ∑ k : Fin N,
    (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ) -
      (e : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x) *
      (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) q) •
      (G k).1

lemma bandTensorFiber_eq_zero_of_notMem {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (q : QSpace ι) {x : Vec3} (hx : x ∉ closedCenteredCube n_e) :
    bandTensorFiber b hb φ F G q x = 0 := by
  unfold bandTensorFiber
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : φ k x = 0 := by
    by_contra hne; exact hx (hφ_supp k hne)
  simp [h0]

lemma bandTensorKinFiber_eq_zero_of_notMem {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e : ℝ} (hn : 0 < n_e)
    (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (q : QSpace ι) {x : Vec3} (hx : x ∉ closedCenteredCube n_e) :
    bandTensorKinFiber b hb n_e hn e μ φ F G q x = 0 := by
  unfold bandTensorKinFiber
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : φ k x = 0 := by
    by_contra hne; exact hx (hφ_supp k hne)
  have hd0 : fderiv ℝ (φ k) x (stdBasis μ) = 0 := by
    rw [fderiv_eq_zero_of_notMem_cube (hφ_supp k) hx]; simp
  simp [h0, hd0]

/-- Every `bandTensorState` belongs to the full Pauli–Fierz form domain `fullFormDomain 3`. -/
theorem bandTensorState_mem_fullFormDomain {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    bandTensorState φ hφ_cd hφ_supp F G ∈ fullFormDomain 3 := by
  unfold bandTensorState
  refine Submodule.sum_mem _ fun k _ => ?_
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro μ
    exact (momOpVec_apply_lpSmulVec (hφ_cd k) (hasCompactSupport_of_support_subset_cube (hφ_supp k)) μ
      (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))).1
  · have hHf_dom : fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1) ∈ (Hf 3).toPMap.domain :=
      (fockBandSplitEquiv_Hf_mem_and_apply (F k) (G k)).1
    have hHf_form : fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1) ∈
        ((Hf 3).form (Hf_bddBelow 3)).domain :=
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hHf_dom
    exact (fullFieldMultOp_lpSmulVec bandCouplingData 0
      ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
      ⟨fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1), hHf_form⟩).1

private lemma aestronglyMeasurable_finsetSum {X E α : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset α) (f : α → X → E)
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) μ) :
    AEStronglyMeasurable (fun x => ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Joint `AEStronglyMeasurable` of `(x, q) ↦ bandTensorFiber b hb φ F G q x` on `volume × qMeasure ι`. -/
lemma aestronglyMeasurable_bandTensorFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    AEStronglyMeasurable (fun p : Vec3 × QSpace ι => bandTensorFiber b hb φ F G p.2 p.1)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  unfold bandTensorFiber
  refine aestronglyMeasurable_finsetSum (Finset.univ : Finset (Fin N)) _ fun k _ => ?_
  have h1 : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => φ k p.1)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    ((hφ_cd k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
      (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) p.2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (h1.mul h2).smul aestronglyMeasurable_const

/-- Joint `AEStronglyMeasurable` of `(x, q) ↦ bandTensorKinFiber ... q x` on `volume × qMeasure ι`. -/
lemma aestronglyMeasurable_bandTensorKinFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e)
    (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    AEStronglyMeasurable (fun p : Vec3 × QSpace ι => bandTensorKinFiber b hb n_e hn e μ φ F G p.2 p.1)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  unfold bandTensorKinFiber
  refine aestronglyMeasurable_finsetSum (Finset.univ : Finset (Fin N)) _ fun k _ => ?_
  have hd : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => (-Complex.I) * fderiv ℝ (φ k) p.1 (stdBasis μ))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (continuous_const.mul (((hφ_cd k).continuous_fderiv (by simp)).clm_apply
      continuous_const)).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hA : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
      ((bandExtField b n_e hn p.2 p.1 μ : ℝ) : ℂ))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_bandExtField b n_e hn)
  have hφ : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => φ k p.1)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    ((hφ_cd k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hu : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
      (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) p.2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((hd.sub ((aestronglyMeasurable_const.mul hA).mul hφ)).mul hu).smul aestronglyMeasurable_const

/-- Pointwise a.e. identification of `bandFockToQSpace (Ψ x)` with `q ↦ bandTensorFiber ... q x`. -/
lemma bandFockToQSpace_bandTensorState_coeFn_ae {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    ∀ᵐ x : Vec3 ∂volume,
      (bandFockToQSpace b hb
          ((bandTensorState φ hφ_cd hφ_supp F G : Vec3 → FockSpace (TransversePhotonSpace 3)) x) :
        QSpace ι → FockSpace OuterTransverse) =ᵐ[qMeasure ι]
        fun q => bandTensorFiber b hb φ F G q x := by
  have hterm_ae : ∀ k : Fin N, ∀ᵐ x : Vec3 ∂volume,
      (lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
          (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1)) :
        Vec3 → FockSpace (TransversePhotonSpace 3)) x =
      φ k x • fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1) := by
    intro k
    filter_upwards [lpSmulVec_coeFn_ae
        ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
        (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1)),
      (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  filter_upwards [lp_coeFn_finsetSum Finset.univ
      (fun k : Fin N => lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
        (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))),
    ae_all_iff.mpr hterm_ae] with x hsum hterms
  dsimp only [bandTensorState]
  rw [hsum]
  have hrew : ∑ k : Fin N, (lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
        (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1)) :
        Vec3 → FockSpace (TransversePhotonSpace 3)) x =
      ∑ k : Fin N, φ k x • fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1) :=
    Finset.sum_congr rfl fun k _ => hterms k
  rw [hrew, map_sum]
  have hmap : ∀ k : Fin N,
      bandFockToQSpace b hb (φ k x • fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1)) =
      φ k x • prodState (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1)) (G k).1 := fun k => by
    rw [map_smul, bandFockToQSpace_tmul]
  simp_rw [hmap]
  have hprod_ae : ∀ k : Fin N,
      ((φ k x • prodState (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1)) (G k).1 :
        Lp (FockSpace OuterTransverse) 2 (qMeasure ι)) : QSpace ι → FockSpace OuterTransverse) =ᵐ[qMeasure ι]
      fun q => (φ k x * (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) q) • (G k).1 := by
    intro k
    filter_upwards [Lp.coeFn_smul (φ k x)
        (prodState (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1)) (G k).1),
      prodState_coeFn (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1)) (G k).1]
      with q h1 h2
    simp only [Pi.smul_apply] at h1
    rw [h1, h2, smul_smul]
  filter_upwards [lp_coeFn_finsetSum Finset.univ
      (fun k : Fin N => φ k x • prodState (wisEquiv ballFieldConj b hb
        (secondQuantIsometry ballInclField (F k).1)) (G k).1),
    ae_all_iff.mpr hprod_ae] with q hqsum hqterms
  rw [hqsum]
  exact Finset.sum_congr rfl fun k _ => hqterms k

/-- Joint integrability of `(x, q) ↦ ‖bandTensorFiber b hb φ F G q x‖²` on `volume × qMeasure ι`. -/
theorem integrable_norm_sq_bandTensorFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    Integrable (fun p : Vec3 × QSpace ι => ‖bandTensorFiber b hb φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  have hmeas : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι => ‖bandTensorFiber b hb φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    ((aestronglyMeasurable_bandTensorFiber b hb φ hφ_cd F G).norm).pow 2
  rw [integrable_prod_iff hmeas]
  have hae := bandFockToQSpace_bandTensorState_coeFn_ae b hb φ hφ_cd hφ_supp F G
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with x hx
    refine (DirectIntegral.integrable_norm_sq (bandFockToQSpace b hb
      ((bandTensorState φ hφ_cd hφ_supp F G : Vec3 → FockSpace (TransversePhotonSpace 3)) x))).congr ?_
    filter_upwards [hx] with q hq; rw [hq]
  · refine (DirectIntegral.integrable_norm_sq (bandTensorState φ hφ_cd hφ_supp F G)).congr ?_
    filter_upwards [hae] with x hx
    rw [bandFockToQSpace_norm_sq b hb]
    refine integral_congr_ae ?_
    filter_upwards [hx] with q hq
    rw [hq, Real.norm_of_nonneg (sq_nonneg _)]

/-- **Exact Fubini norm identity**:
`‖Ψ‖² = ∫_q ∫_x ‖Ψ_q(x)‖² dx dμ(q)` for every localized tensor state `Ψ = bandTensorState`. -/
theorem norm_sq_bandTensorState_eq_integral {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 =
      ∫ q : QSpace ι, (∫ x : Vec3, ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  rw [DirectIntegral.norm_sq_eq_integral]
  have h1 : ∫ x : Vec3, ‖(bandTensorState φ hφ_cd hφ_supp F G : Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2 ∂volume =
      ∫ x : Vec3, (∫ q : QSpace ι, ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [bandFockToQSpace_bandTensorState_coeFn_ae b hb φ hφ_cd hφ_supp F G] with x hx
    rw [bandFockToQSpace_norm_sq b hb]
    exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq])
  rw [h1]
  exact integral_integral_swap (integrable_norm_sq_bandTensorFiber b hb φ hφ_cd hφ_supp F G)

private lemma linearIsometry_map_kin {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (L : E →ₗᵢ[ℂ] F)
    (a b c : ℂ) (x y : E) :
    L (a • x - b • (c • y)) = a • L x - b • (c • L y) := by
  rw [map_sub, map_smul, map_smul, map_smul]

private lemma qspace_kin_prod_ae {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a e_c φ_c : ℂ) (A_c : QSpace ι → ℂ) (g : H)
    (U1 U2 Q : Lp ℂ 2 (qMeasure ι))
    (hw : (U2 : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (Q : QSpace ι → ℂ) q * (U1 : QSpace ι → ℂ) q)
    (hA : ∀ᵐ q : QSpace ι ∂qMeasure ι, φ_c * (Q : QSpace ι → ℂ) q = A_c q * φ_c) :
    ((a • prodState U1 g - e_c • (φ_c • prodState U2 g) : Lp H 2 (qMeasure ι)) : QSpace ι → H) =ᵐ[qMeasure ι]
      fun q => ((a - e_c * A_c q * φ_c) * (U1 : QSpace ι → ℂ) q) • g := by
  filter_upwards [Lp.coeFn_sub (a • prodState U1 g) (e_c • (φ_c • prodState U2 g)),
    Lp.coeFn_smul a (prodState U1 g),
    Lp.coeFn_smul e_c (φ_c • prodState U2 g),
    Lp.coeFn_smul φ_c (prodState U2 g),
    prodState_coeFn U1 g, prodState_coeFn U2 g, hw, hA]
    with q hsub hsm1 hsm2 hsm3 hp1 hp2 hwq hAq
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsm1 hsm2 hsm3
  rw [hsub, hsm1, hsm2, hsm3, hp1, hp2, hwq, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have h1 : e_c * φ_c * ((Q : QSpace ι → ℂ) q * (U1 : QSpace ι → ℂ) q) =
      e_c * A_c q * φ_c * (U1 : QSpace ι → ℂ) q := by
    rw [mul_assoc e_c, ← mul_assoc φ_c, hAq]; ring
  rw [h1]; ring

private lemma qspace_kin_scalar_ae {ι : Type*}
    (a e_c φ_c : ℂ) (A_c : QSpace ι → ℂ)
    (U1 U2 Q : Lp ℂ 2 (qMeasure ι))
    (hw : (U2 : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (Q : QSpace ι → ℂ) q * (U1 : QSpace ι → ℂ) q)
    (hA : ∀ᵐ q : QSpace ι ∂qMeasure ι, φ_c * (Q : QSpace ι → ℂ) q = A_c q * φ_c) :
    ((a • U1 - e_c • (φ_c • U2) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => (a - e_c * A_c q * φ_c) * (U1 : QSpace ι → ℂ) q := by
  filter_upwards [Lp.coeFn_sub (a • U1) (e_c • (φ_c • U2)),
    Lp.coeFn_smul a U1, Lp.coeFn_smul e_c (φ_c • U2), Lp.coeFn_smul φ_c U2, hw, hA]
    with q hsub hsm1 hsm2 hsm3 hwq hAq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm1 hsm2 hsm3
  rw [hsub, hsm1, hsm2, hsm3, hwq]
  have h1 : e_c * (φ_c * ((Q : QSpace ι → ℂ) q * (U1 : QSpace ι → ℂ) q)) =
      e_c * A_c q * φ_c * (U1 : QSpace ι → ℂ) q := by
    rw [← mul_assoc φ_c, hAq]; ring
  rw [h1]; ring

/-- Pointwise a.e. identification of `bandFockToQSpace ((fullKinMap bandCouplingData e μ Ψ) x)` with
`q ↦ bandTensorKinFiber b hb n_e hn e μ φ F G q x`. -/
lemma bandFockToQSpace_fullKinMap_bandTensorState_coeFn_ae {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    ∀ᵐ x : Vec3 ∂volume,
      (bandFockToQSpace b hb
          ((fullKinMap bandCouplingData e μ
              ⟨bandTensorState φ hφ_cd hφ_supp F G,
                bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ :
            Vec3 → FockSpace (TransversePhotonSpace 3)) x) :
        QSpace ι → FockSpace OuterTransverse) =ᵐ[qMeasure ι]
        fun q => bandTensorKinFiber b hb n_e hn e μ φ F G q x := by
  let v : Fin N → FockSpace (TransversePhotonSpace 3) :=
    fun k => fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1)
  have hv_Hf : ∀ k : Fin N, v k ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := fun k =>
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
      (fockBandSplitEquiv_Hf_mem_and_apply (F k) (G k)).1
  have hterm_mem : ∀ k : Fin N,
      lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k) ∈
        fullFormDomain 3 := fun k =>
    ⟨(Submodule.mem_iInf _).mpr fun ν =>
        (momOpVec_apply_lpSmulVec (hφ_cd k) (hasCompactSupport_of_support_subset_cube (hφ_supp k)) ν (v k)).1,
      (fullFieldMultOp_lpSmulVec bandCouplingData 0
        ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
        ⟨v k, hv_Hf k⟩).1⟩
  -- Decompose `fullKinMap ... Ψ` as a finite sum over `k : Fin N`.
  have hkin_sum :
      fullKinMap bandCouplingData e μ
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ =
      ∑ k : Fin N, fullKinMap bandCouplingData e μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          hterm_mem k⟩ := by
    have hsub : (⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ : fullFormDomain 3) =
        ∑ k : Fin N,
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
            hterm_mem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hsub, map_sum]
  -- Evaluate each summand a.e. in `x : Vec3`.
  have hterm_kin_ae : ∀ k : Fin N, ∀ᵐ x : Vec3 ∂volume,
      (fullKinMap bandCouplingData e μ
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
            hterm_mem k⟩ : Vec3 → FockSpace (TransversePhotonSpace 3)) x =
      ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • v k -
        (e : ℂ) • (φ k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩) := by
    intro k
    obtain ⟨hdm, hmom⟩ :=
      momOpVec_apply_lpSmulVec (hφ_cd k) (hasCompactSupport_of_support_subset_cube (hφ_supp k)) μ (v k)
    obtain ⟨hdf, hfld⟩ :=
      fullFieldMultOp_lpSmulVec bandCouplingData μ
        ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
        ⟨v k, hv_Hf k⟩
    have hmom_eq : (momOpTensor 3 μ).toPMap
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          ((Submodule.mem_iInf _).mp (hterm_mem k).1) μ⟩ =
        lpSmulVec ((memLp_deriv_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k) μ).toLp
          (fun x => (-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ))) (v k) := by
      have harg : (⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          ((Submodule.mem_iInf _).mp (hterm_mem k).1) μ⟩ : (momOpTensor 3 μ).toPMap.domain) =
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k), hdm⟩ :=
        Subtype.ext rfl
      rw [harg]
      exact hmom
    have hfld_eq : fullFieldMultOp bandCouplingData μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          (hterm_mem k).2⟩ =
        fullFieldMultOp bandCouplingData μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          hdf⟩ :=
      congrArg (fullFieldMultOp bandCouplingData μ) (Subtype.ext rfl)
    rw [fullKinMap_apply, hmom_eq, hfld_eq]
    filter_upwards [Lp.coeFn_sub
        (lpSmulVec ((memLp_deriv_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k) μ).toLp
          (fun x => (-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ))) (v k))
        ((e : ℂ) • fullFieldMultOp bandCouplingData μ
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k), hdf⟩),
      Lp.coeFn_smul (e : ℂ) (fullFieldMultOp bandCouplingData μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k), hdf⟩),
      lpSmulVec_coeFn_ae ((memLp_deriv_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k) μ).toLp
        (fun x => (-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ))) (v k),
      (memLp_deriv_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k) μ).coeFn_toLp,
      hfld, (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).coeFn_toLp]
      with x hsub hsm hlp1 hd1 hfl1 hφ1
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsm
    rw [hsub, hsm, hlp1, hd1, hfl1, hφ1]
  -- Apply `bandFockToQSpace b hb` to each term at every `x` where the a.e. equations hold.
  have hterm_Q : ∀ (k : Fin N) (x : Vec3),
      (bandFockToQSpace b hb
          (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • v k -
            (e : ℂ) • (φ k x • fieldOp (couplingVec bandCouplingData x μ)
              ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩)) :
        QSpace ι → FockSpace OuterTransverse) =ᵐ[qMeasure ι]
      fun q =>
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ) -
          (e : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x) *
          (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1) : QSpace ι → ℂ) q) •
          (G k).1 := by
    intro k x
    have hF_cr : (F k).1 ∈ createDomain (ballCouplingVec x μ) :=
      ballTransverseFreqOp_dGamma_domain_le_createDomain x μ (F k).2
    have hfld_split :
        fockBandSplitEquiv (fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩) =
        tmulHilbert (fieldOp (ballCouplingVec x μ) ⟨(F k).1, hF_cr⟩) (G k).1 :=
      fockBandSplitEquiv_fieldOp_band x μ ⟨(F k).1, hF_cr⟩ (G k).1
        (Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k))
    have hfld_Q :
        bandFockToQSpace b hb (fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩) =
        prodState (wisEquiv ballFieldConj b hb
          (fieldOp (ballFormVec x μ)
            ⟨secondQuantIsometry ballInclField (F k).1,
              secondQuantIsometry_mem_createDomain ballInclField (ballCouplingVec x μ) hF_cr⟩))
          (G k).1 := by
      have hpre : fieldOp (couplingVec bandCouplingData x μ)
            ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩ =
          fockBandSplitEquiv.symm
            (tmulHilbert (fieldOp (ballCouplingVec x μ) ⟨(F k).1, hF_cr⟩) (G k).1) := by
        rw [← hfld_split, LinearIsometryEquiv.symm_apply_apply]
      rw [hpre, bandFockToQSpace_tmul]
      exact congrArg (fun z => prodState (wisEquiv ballFieldConj b hb z) (G k).1)
        (secondQuantIsometry_ballInclField_fieldOp x μ ⟨(F k).1, hF_cr⟩)
    have hlin : bandFockToQSpace b hb
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • v k -
          (e : ℂ) • (φ k x • fieldOp (couplingVec bandCouplingData x μ)
            ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩)) =
        ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) •
          prodState (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1)) (G k).1 -
        (e : ℂ) • (φ k x •
          prodState (wisEquiv ballFieldConj b hb
            (fieldOp (ballFormVec x μ)
              ⟨secondQuantIsometry ballInclField (F k).1,
                secondQuantIsometry_mem_createDomain ballInclField (ballCouplingVec x μ) hF_cr⟩))
            (G k).1) :=
      (linearIsometry_map_kin (bandFockToQSpace b hb) _ _ _ _ _).trans
        (congrArg₂ (fun u w => ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • u - (e : ℂ) • (φ k x • w))
          (bandFockToQSpace_tmul b hb (F k).1 (G k).1) hfld_Q)
    refine (Filter.EventuallyEq.of_eq
      (congrArg (fun z : Lp (FockSpace OuterTransverse) 2 (qMeasure ι) =>
        (z : QSpace ι → FockSpace OuterTransverse)) hlin)).trans ?_
    have hwis := wisEquiv_fieldOp_real_coeFn ballFieldConj b hb (ballFormVec_isReal x μ)
      ⟨secondQuantIsometry ballInclField (F k).1,
        secondQuantIsometry_mem_createDomain ballInclField (ballCouplingVec x μ) hF_cr⟩
    have hA_ae : ∀ᵐ q : QSpace ι ∂qMeasure ι,
        φ k x * (qField b (ballFormVec x μ) : QSpace ι → ℂ) q =
          ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x := by
      by_cases hx : x ∈ closedCenteredCube n_e
      · filter_upwards [bandContField_eval_ae b hb n_e hn ⟨x, hx⟩ μ] with q hq
        rw [bandExtField_of_mem b hn q hx, hq, mul_comm]
      · have hφ0 : φ k x = 0 := by by_contra hne; exact hx (hφ_supp k hne)
        filter_upwards with q
        rw [hφ0, mul_zero, zero_mul]
    exact qspace_kin_prod_ae ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) (e : ℂ) (φ k x)
      (fun q => ((bandExtField b n_e hn q x μ : ℝ) : ℂ)) (G k).1
      (wisEquiv ballFieldConj b hb (secondQuantIsometry ballInclField (F k).1))
      (wisEquiv ballFieldConj b hb
        (fieldOp (ballFormVec x μ)
          ⟨secondQuantIsometry ballInclField (F k).1,
            secondQuantIsometry_mem_createDomain ballInclField (ballCouplingVec x μ) hF_cr⟩))
      (qField b (ballFormVec x μ)) hwis hA_ae
  -- Assemble the finite sum over `k : Fin N`.
  rw [hkin_sum]
  filter_upwards [lp_coeFn_finsetSum Finset.univ
      (fun k : Fin N => fullKinMap bandCouplingData e μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          hterm_mem k⟩),
    ae_all_iff.mpr hterm_kin_ae] with x hxsum hxterms
  rw [hxsum]
  have hrew : ∑ k : Fin N,
      (fullKinMap bandCouplingData e μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (v k),
          hterm_mem k⟩ : Vec3 → FockSpace (TransversePhotonSpace 3)) x =
      ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • v k -
        (e : ℂ) • (φ k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩)) :=
    Finset.sum_congr rfl fun k _ => hxterms k
  rw [hrew, map_sum]
  filter_upwards [lp_coeFn_finsetSum Finset.univ (fun k : Fin N =>
      bandFockToQSpace b hb (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • v k -
        (e : ℂ) • (φ k x • fieldOp (couplingVec bandCouplingData x μ)
          ⟨v k, Hf_form_domain_le_createDomain_couplingVec bandCouplingData x μ (hv_Hf k)⟩))),
    ae_all_iff.mpr (fun k => hterm_Q k x)] with q hqsum hqterms
  rw [hqsum]
  unfold bandTensorKinFiber
  exact Finset.sum_congr rfl fun k _ => hqterms k

/-- Joint integrability of `(x, q) ↦ ‖bandTensorKinFiber ... q x‖²` on `volume × qMeasure ι`. -/
theorem integrable_norm_sq_bandTensorKinFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e)
    (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    Integrable (fun p : Vec3 × QSpace ι => ‖bandTensorKinFiber b hb n_e hn e μ φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  have hmeas : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι => ‖bandTensorKinFiber b hb n_e hn e μ φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    ((aestronglyMeasurable_bandTensorKinFiber b hb n_e hn e μ φ hφ_cd F G).norm).pow 2
  rw [integrable_prod_iff hmeas]
  have hae := bandFockToQSpace_fullKinMap_bandTensorState_coeFn_ae b hb n_e hn e μ φ hφ_cd hφ_supp F G
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with x hx
    refine (DirectIntegral.integrable_norm_sq (bandFockToQSpace b hb
      ((fullKinMap bandCouplingData e μ
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ :
        Vec3 → FockSpace (TransversePhotonSpace 3)) x))).congr ?_
    filter_upwards [hx] with q hq; rw [hq]
  · refine (DirectIntegral.integrable_norm_sq (fullKinMap bandCouplingData e μ
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩)).congr ?_
    filter_upwards [hae] with x hx
    rw [bandFockToQSpace_norm_sq b hb]
    refine integral_congr_ae ?_
    filter_upwards [hx] with q hq
    rw [hq, Real.norm_of_nonneg (sq_nonneg _)]

/-- **Step (iv) component kinetic identity**:
`‖(-i ∂_μ - e A_{π, μ}) Ψ‖² = ∫_q ∫_x ‖(-i ∂_μ - e A_{q, μ}(x)) Ψ_q(x)‖² dx dμ(q)`. -/
theorem norm_sq_fullKinMap_bandTensorState_eq_integral {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    ‖fullKinMap bandCouplingData e μ
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩‖ ^ 2 =
      ∫ q : QSpace ι,
        (∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  rw [DirectIntegral.norm_sq_eq_integral]
  have h1 : ∫ x : Vec3,
        ‖(fullKinMap bandCouplingData e μ
            ⟨bandTensorState φ hφ_cd hφ_supp F G,
              bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ :
          Vec3 → FockSpace (TransversePhotonSpace 3)) x‖ ^ 2 ∂volume =
      ∫ x : Vec3,
        (∫ q : QSpace ι, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [bandFockToQSpace_fullKinMap_bandTensorState_coeFn_ae b hb n_e hn e μ φ hφ_cd hφ_supp F G]
      with x hx
    rw [bandFockToQSpace_norm_sq b hb]
    exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq])
  rw [h1]
  exact integral_integral_swap (integrable_norm_sq_bandTensorKinFiber b hb n_e hn e μ φ hφ_cd hφ_supp F G)

/-- **Step (iv) standalone kinetic Fubini identity** (`-e` sign matching `fullKineticForm`):
`(c/2) ‖(p - e A_π) Ψ‖² = ∫_q (c/2) ∑_μ ∫_x ‖(p_μ - e A_{q, μ}(x)) Ψ_q(x)‖² dx dμ(q)`. -/
theorem paperI_lemma_8_1_step_iv_kinetic {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    (fullKineticForm bandCouplingData c e hc).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  rw [fullKineticForm_eval]
  have hint : ∀ μ : Fin 3, Integrable
      (fun q : QSpace ι => ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume)
      (qMeasure ι) := fun μ =>
    ((integrable_norm_sq_bandTensorKinFiber b hb n_e hn e μ φ hφ_cd hφ_supp F G).integral_norm_prod_right).congr
      (ae_of_all _ fun q => integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _)))
  rw [integral_const_mul, integral_finsetSum Finset.univ fun μ _ => hint μ]
  congr 1
  refine Finset.sum_congr rfl fun μ _ =>
    norm_sq_fullKinMap_bandTensorState_eq_integral b hb n_e hn e μ φ hφ_cd hφ_supp F G

/-- **Step (iv) standalone kinetic Fubini identity (`+e` sign convention `p + e A_π`)**. -/
theorem paperI_lemma_8_1_step_iv_kinetic_add {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    (fullKineticForm bandCouplingData c (-e) hc).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn (-e) μ φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι :=
  paperI_lemma_8_1_step_iv_kinetic b hb n_e hn hc (-e) φ hφ_cd hφ_supp F G

/-! #### Combined kinetic + bounded measurable potential identities (step (iv) with potentials) -/

/-- Joint integrability of `(x, q) ↦ V_ext x q * ‖Ψ_q(x)‖²` for any bounded measurable real weight
`V_ext : Vec3 → QSpace ι → ℝ`. -/
lemma integrable_weight_mul_norm_sq_bandTensorFiber {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (V_ext : Vec3 → QSpace ι → ℝ)
    (hV_meas : AEStronglyMeasurable (Function.uncurry V_ext) ((volume : Measure Vec3).prod (qMeasure ι)))
    {M : ℝ} (hV_bdd : ∀ x q, |V_ext x q| ≤ M) :
    Integrable (fun p : Vec3 × QSpace ι => V_ext p.1 p.2 * ‖bandTensorFiber b hb φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
  have hdom : Integrable (fun p : Vec3 × QSpace ι => M * ‖bandTensorFiber b hb φ F G p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (integrable_norm_sq_bandTensorFiber b hb φ hφ_cd hφ_supp F G).const_mul M
  refine hdom.mono' (hV_meas.mul (((aestronglyMeasurable_bandTensorFiber b hb φ hφ_cd F G).norm).pow 2)) ?_
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖bandTensorFiber b hb φ F G p.2 p.1‖)]
  exact mul_le_mul_of_nonneg_right (hV_bdd p.1 p.2) (sq_nonneg _)

/-- **Step (iv) general combined kinetic + bounded measurable potential identity**:
for any bounded `AEStronglyMeasurable` real weight `V_ext : Vec3 → QSpace ι → ℝ`,
`(c/2) ‖(p - e A_π) Ψ‖² + ∫_x ∫_q V_ext(x, q) ‖Ψ_q(x)‖² dμ(q) dx =
 ∫_q ((c/2) ‖(p - e A_q) Ψ_q‖² + ∫_x V_ext(x, q) ‖Ψ_q(x)‖² dx) dμ(q)`. -/
theorem paperI_lemma_8_1_step_iv_with_weight {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (V_ext : Vec3 → QSpace ι → ℝ)
    (hV_meas : AEStronglyMeasurable (Function.uncurry V_ext) ((volume : Measure Vec3).prod (qMeasure ι)))
    {M : ℝ} (hV_bdd : ∀ x q, |V_ext x q| ≤ M) :
    (fullKineticForm bandCouplingData c e hc).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι, V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume +
          ∫ x : Vec3, V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  have hint_kin : Integrable (fun q : QSpace ι =>
      (c / 2) * ∑ μ : Fin 3, ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume)
      (qMeasure ι) := by
    refine (integrable_finsetSum Finset.univ fun μ _ => ?_).const_mul (c / 2)
    exact ((integrable_norm_sq_bandTensorKinFiber b hb n_e hn e μ φ hφ_cd hφ_supp F G).integral_norm_prod_right).congr
      (ae_of_all _ fun q => integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _)))
  have hint_pot_prod : Integrable
      (Function.uncurry fun x q => V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    integrable_weight_mul_norm_sq_bandTensorFiber b hb φ hφ_cd hφ_supp F G V_ext hV_meas hV_bdd
  have hint_pot : Integrable (fun q : QSpace ι =>
      ∫ x : Vec3, V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂volume) (qMeasure ι) :=
    hint_pot_prod.integral_prod_right
  rw [integral_add hint_kin hint_pot,
    ← paperI_lemma_8_1_step_iv_kinetic b hb n_e hn hc e φ hφ_cd hφ_supp F G,
    integral_integral_swap hint_pot_prod]

/-- **Step (iv) combined kinetic + bounded box-supported field functional `W(x, A_q)`** on an
enlarged cube `closedCenteredCube n'_e` (`0 < n_e ≤ n'_e`, covering nonlocal Lipschitz core
potentials `t' F (1 - Ξ_0(τ_{-x} A_q))`). -/
theorem paperI_lemma_8_1_step_iv_box_potential {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c : ℝ} (hc : 0 < c) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (W : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (hW_meas : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        W p.1 ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
          QSpace ι → C(closedCenteredCube n'_e, Vec3)) p.2))
      ((volume : Measure Vec3).prod (qMeasure ι)))
    {M : ℝ} (hW_bdd : ∀ x a, |W x a| ≤ M) :
    (fullKineticForm bandCouplingData c e hc).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι,
          W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
            QSpace ι → C(closedCenteredCube n'_e, Vec3)) q) *
            ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume +
          ∫ x : Vec3,
            W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
              QSpace ι → C(closedCenteredCube n'_e, Vec3)) q) *
              ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι :=
  paperI_lemma_8_1_step_iv_with_weight b hb n_e hn hc e φ hφ_cd hφ_supp F G
    (fun x q => W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
      QSpace ι → C(closedCenteredCube n'_e, Vec3)) q))
    hW_meas (fun x _q => hW_bdd x _)

/-- **Step (iv) combined kinetic + bounded Borel local potential `V : Vec3 → Vec3 → ℝ`**
evaluated at `(x, A_q(x))` (standalone configuration-wise identity for local bounded potentials). -/
theorem paperI_lemma_8_1_step_iv_local_potential {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (V : Vec3 → Vec3 → ℝ)
    (hV_meas : Measurable (Function.uncurry V))
    {M : ℝ} (hV_bdd : ∀ x a, |V x a| ≤ M) :
    (fullKineticForm bandCouplingData c e hc).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι,
          V x (bandExtField b n_e hn q x) * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 ∂volume +
          ∫ x : Vec3,
            V x (bandExtField b n_e hn q x) * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  have hpair : AEMeasurable (fun p : Vec3 × QSpace ι => (p.1, bandExtField b n_e hn p.2 p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    measurable_fst.aemeasurable.prodMk (aestronglyMeasurable_bandExtField b n_e hn).aemeasurable
  have hcomp : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => V p.1 (bandExtField b n_e hn p.2 p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (hV_meas.comp_aemeasurable hpair).aestronglyMeasurable
  exact paperI_lemma_8_1_step_iv_with_weight b hb n_e hn hc e φ hφ_cd hφ_supp F G
    (fun x q => V x (bandExtField b n_e hn q x)) hcomp (fun x q => hV_bdd x _)

end StepFourFubini

/-! ### Section 5: `H_f` Split, Box Q-Space Form `h^∞_{n_e}`, and Paper I Lemma 8.1 (`lem:Qform`) -/

section LemmaQForm

/-! #### Continuity of `x ↦ fieldOp (ballFormVec x μ) Fb` on `D(dΓ(bandFreqOp))` -/

private lemma createSector_sub {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (f g : ℌ) :
    createSector n (f - g) = createSector n f - createSector n g := by
  rw [sub_eq_add_neg, createSector_add, ← neg_one_smul ℂ g, createSector_smul]
  simp [sub_eq_add_neg]

private lemma annihilateSector_sub {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (f g : ℌ) :
    annihilateSector n (f - g) = annihilateSector n f - annihilateSector n g := by
  rw [sub_eq_add_neg, annihilateSector_add, ← neg_one_smul ℂ g, annihilateSector_smul]
  simp [sub_eq_add_neg]

private lemma mem_createDomain_sub_first {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} {ψ : FockSpace ℌ}
    (hf : ψ ∈ createDomain f) (hg : ψ ∈ createDomain g) :
    ψ ∈ createDomain (f - g) := by
  rw [mem_createDomain_iff_summable] at hf hg ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((hf.add hg).mul_left 2)
  rw [annihilateSector_sub]
  change ‖annihilateSector n f (ψ (n + 1)) - annihilateSector n g (ψ (n + 1))‖ ^ 2 ≤ _
  have htr := norm_sub_le (annihilateSector n f (ψ (n + 1))) (annihilateSector n g (ψ (n + 1)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
  nlinarith [sq_nonneg (‖annihilateSector n f (ψ (n + 1))‖ - ‖annihilateSector n g (ψ (n + 1))‖)]

private lemma fieldOp_sub_first {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} {ψ : FockSpace ℌ}
    (hf : ψ ∈ createDomain f) (hg : ψ ∈ createDomain g) :
    fieldOp (f - g) ⟨ψ, mem_createDomain_sub_first hf hg⟩ =
      fieldOp f ⟨ψ, hf⟩ - fieldOp g ⟨ψ, hg⟩ := by
  have hcr : create (f - g) ⟨ψ, mem_createDomain_sub_first hf hg⟩ =
      create f ⟨ψ, hf⟩ - create g ⟨ψ, hg⟩ := by
    refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_sub, Pi.sub_apply]
    cases n with
    | zero =>
      change (0 : SymHilbert 0 ℌ) = 0 - 0; simp
    | succ k =>
      change createSector k (f - g) (ψ k) = createSector k f (ψ k) - createSector k g (ψ k)
      rw [createSector_sub]; rfl
  have han : annihilate (f - g) ⟨ψ, mem_createDomain_sub_first hf hg⟩ =
      annihilate f ⟨ψ, hf⟩ - annihilate g ⟨ψ, hg⟩ := by
    refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_sub, Pi.sub_apply]
    change annihilateSector n (f - g) (ψ (n + 1)) =
      annihilateSector n f (ψ (n + 1)) - annihilateSector n g (ψ (n + 1))
    rw [annihilateSector_sub]; rfl
  change create (f - g) ⟨ψ, mem_createDomain_sub_first hf hg⟩ +
      annihilate (f - g) ⟨ψ, mem_createDomain_sub_first hf hg⟩ =
    (create f ⟨ψ, hf⟩ + annihilate f ⟨ψ, hf⟩) - (create g ⟨ψ, hg⟩ + annihilate g ⟨ψ, hg⟩)
  rw [hcr, han]; abel

/-- Continuity of `x ↦ fieldOp (ballFormVec x μ) Fb` for every `Fb ∈ D(dΓ(bandFreqOp))`. -/
lemma continuous_fieldOp_ballFormVec (μ : Fin 3) (Fb : (dGamma bandFreqOp).toPMap.domain) :
    Continuous (fun x : Vec3 =>
      fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩) := by
  have hbdd : (dGamma bandFreqOp).toPMap.BddBelow :=
    dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero
  let qF : ℝ := ((dGamma bandFreqOp).form hbdd).eval
    ⟨Fb.1, ((dGamma bandFreqOp).form_hasFormCore_domain hbdd).le_domain Fb.2⟩
  have hqF_nn : 0 ≤ qF := by
    simpa [qF, zero_mul] using selfAdjoint_form_eval_ge (dGamma bandFreqOp)
      (dGamma_isSemiboundedBelow_zero bandFreqOp bandFreqOp_isSemiboundedBelow_zero) hbdd
      ⟨Fb.1, ((dGamma bandFreqOp).form_hasFormCore_domain hbdd).le_domain Fb.2⟩
  have hdiff_bound : ∀ x y : Vec3,
      ‖fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩ -
        fieldOp (ballFormVec y μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain y μ Fb.2⟩‖ ^ 2 ≤
      4 * ‖couplingVecInvSqrtOmega bandCouplingData x μ -
            couplingVecInvSqrtOmega bandCouplingData y μ‖ ^ 2 * qF +
        2 * ‖couplingVec bandCouplingData x μ - couplingVec bandCouplingData y μ‖ ^ 2 * ‖Fb.1‖ ^ 2 := by
    intro x y
    rw [← fieldOp_sub_first (bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2)
      (bandFreqOp_dGamma_domain_le_createDomain y μ Fb.2)]
    have hpt : ∀ᵐ k : Vec3 ∂volume,
        ‖((ballFormVec x μ - ballFormVec y μ).1 : Vec3 → Vec3C) k‖ ≤
          Real.sqrt ‖k‖ *
            ‖((couplingVecInvSqrtOmega bandCouplingData x μ -
                couplingVecInvSqrtOmega bandCouplingData y μ).toLp : Vec3 → Vec3C) k‖ := by
      have hne0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec3)
      filter_upwards [Lp.coeFn_sub (ballFormVec x μ).1 (ballFormVec y μ).1,
        Lp.coeFn_sub (couplingVecInvSqrtOmega bandCouplingData x μ).toLp
          (couplingVecInvSqrtOmega bandCouplingData y μ).toLp,
        couplingVec_coeFn_ae bandCouplingData x μ, couplingVec_coeFn_ae bandCouplingData y μ,
        couplingVecInvSqrtOmega_coeFn_ae bandCouplingData x μ,
        couplingVecInvSqrtOmega_coeFn_ae bandCouplingData y μ, hne0]
        with k hs1 hs2 hx hy hix hiy hk0
      change ‖((ballFormVec x μ).1 - (ballFormVec y μ).1 : Lp Vec3C 2 volume) k‖ ≤
        Real.sqrt ‖k‖ * ‖((couplingVecInvSqrtOmega bandCouplingData x μ).toLp -
          (couplingVecInvSqrtOmega bandCouplingData y μ).toLp : Lp Vec3C 2 volume) k‖
      simp only [Pi.sub_apply] at hs1 hs2
      rw [hs1, hs2, hix, hiy]
      change ‖(couplingVec bandCouplingData x μ).toLp k - (couplingVec bandCouplingData y μ).toLp k‖ ≤ _
      rw [hx, hy]
      have hfac : couplingVecFun bandCouplingData x μ k - couplingVecFun bandCouplingData y μ k =
          ((Real.sqrt ‖k‖ : ℝ) : ℂ) •
            (couplingVecInvSqrtOmegaFun bandCouplingData x μ k -
              couplingVecInvSqrtOmegaFun bandCouplingData y μ k) := by
        unfold couplingVecInvSqrtOmegaFun
        rw [smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk0)).ne', Complex.ofReal_one,
          one_smul, one_smul]
      rw [hfac, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hinner_bd : ∀ h : bandFreqOp.toPMap.domain,
        ‖⟪ballFormVec x μ - ballFormVec y μ, h.1⟫_ℂ‖ ^ 2 ≤
          ‖couplingVecInvSqrtOmega bandCouplingData x μ -
            couplingVecInvSqrtOmega bandCouplingData y μ‖ ^ 2 *
          (⟪h.1, bandFreqOp.toPMap h⟫_ℂ).re := by
      intro h
      have hdom_m : h.1.1 ∈ (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap.domain := by
        rw [multOp_mem_domain_iff]; exact bandFreqOp_mem_domain h.1
      have hinner_eq : ⟪h.1, bandFreqOp.toPMap h⟫_ℂ =
          ⟪h.1.1, (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap ⟨h.1.1, hdom_m⟩⟫_ℂ := by
        change ⟪h.1.1, (bandFreqOp.toPMap h).1⟫_ℂ = _
        refine congrArg (⟪h.1.1, ·⟫_ℂ) ?_
        apply Lp.ext
        filter_upwards [bandFreqOp_coeFn_ae h,
          multOp_coeFn_ae (volume : Measure Vec3) Vec3C continuous_norm.measurable ⟨h.1.1, hdom_m⟩]
          with k h1 h2
        exact h1.trans h2.symm
      rw [hinner_eq]
      have hmult := multOp_inner_sq_le (volume : Measure Vec3) Vec3C continuous_norm.measurable
        (Eventually.of_forall fun k => norm_nonneg k)
        (ballFormVec x μ - ballFormVec y μ).1
        (couplingVecInvSqrtOmega bandCouplingData x μ -
          couplingVecInvSqrtOmega bandCouplingData y μ).toLp hpt ⟨h.1.1, hdom_m⟩
      change ‖⟪(ballFormVec x μ - ballFormVec y μ).1, h.1.1⟫_ℂ‖ ^ 2 ≤ _
      simpa only [TransversePhotonSpace.norm_toLp] using hmult
    have hnb := norm_fieldOp_sq_le_dGamma_form bandFreqOp bandFreqOp_isSemiboundedBelow_zero
      (ballFormVec x μ - ballFormVec y μ) hinner_bd
      ⟨Fb.1, ((dGamma bandFreqOp).form_hasFormCore_domain hbdd).le_domain Fb.2⟩
    have hfn : ‖ballFormVec x μ - ballFormVec y μ‖ =
        ‖couplingVec bandCouplingData x μ - couplingVec bandCouplingData y μ‖ := by
      change ‖(couplingVec bandCouplingData x μ - couplingVec bandCouplingData y μ).toLp‖ = _
      exact TransversePhotonSpace.norm_toLp _
    have hfeq : fieldOp (ballFormVec x μ - ballFormVec y μ)
        ⟨Fb.1, mem_createDomain_sub_first (bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2)
          (bandFreqOp_dGamma_domain_le_createDomain y μ Fb.2)⟩ =
        fieldOp (ballFormVec x μ - ballFormVec y μ)
        ⟨Fb.1, dGamma_form_domain_le_createDomain bandFreqOp bandFreqOp_isSemiboundedBelow_zero
          (ballFormVec x μ - ballFormVec y μ) hinner_bd
          (((dGamma bandFreqOp).form_hasFormCore_domain hbdd).le_domain Fb.2)⟩ :=
      fieldOp_eq_of_eq rfl rfl _ _
    rw [hfeq]
    simpa only [hfn, qF] using hnb
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hrhs_tend : Tendsto (fun y : Vec3 =>
      4 * ‖couplingVecInvSqrtOmega bandCouplingData y μ -
            couplingVecInvSqrtOmega bandCouplingData x μ‖ ^ 2 * qF +
        2 * ‖couplingVec bandCouplingData y μ - couplingVec bandCouplingData x μ‖ ^ 2 * ‖Fb.1‖ ^ 2)
      (𝓝 x) (𝓝 0) := by
    have ht1 : Tendsto (fun y : Vec3 =>
        ‖couplingVecInvSqrtOmega bandCouplingData y μ -
          couplingVecInvSqrtOmega bandCouplingData x μ‖ ^ 2) (𝓝 x) (𝓝 0) := by
      have h : ContinuousAt (fun y : Vec3 =>
          ‖couplingVecInvSqrtOmega bandCouplingData y μ -
            couplingVecInvSqrtOmega bandCouplingData x μ‖ ^ 2) x :=
        (((continuous_couplingVecInvSqrtOmega bandCouplingData μ).continuousAt.sub
          continuousAt_const).norm).pow 2
      simpa using h.tendsto
    have ht2 : Tendsto (fun y : Vec3 =>
        ‖couplingVec bandCouplingData y μ - couplingVec bandCouplingData x μ‖ ^ 2) (𝓝 x) (𝓝 0) := by
      have h : ContinuousAt (fun y : Vec3 =>
          ‖couplingVec bandCouplingData y μ - couplingVec bandCouplingData x μ‖ ^ 2) x :=
        (((continuous_couplingVec bandCouplingData μ).continuousAt.sub
          continuousAt_const).norm).pow 2
      simpa using h.tendsto
    have hsum := (((tendsto_const_nhds (x := (4 : ℝ))).mul ht1).mul (tendsto_const_nhds (x := qF))).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul ht2).mul (tendsto_const_nhds (x := ‖Fb.1‖ ^ 2)))
    simpa using hsum
  have hev := (Metric.tendsto_nhds.mp hrhs_tend) (ε ^ 2) (by positivity)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have h1 := hdiff_bound y x
  have h2 := hδ_lt hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have hsq : ‖fieldOp (ballFormVec y μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain y μ Fb.2⟩ -
      fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩‖ ^ 2 < ε ^ 2 :=
    h1.trans_lt h2
  nlinarith [norm_nonneg (fieldOp (ballFormVec y μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain y μ Fb.2⟩ -
    fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩)]

/-! #### Concrete box Q-space form `bandBoxQSpaceForm` (`h^∞_{n_e}`) -/

open Classical in
/-- Pointwise field action `v ↦ Φ(ballFormVec x μ) v` (with default `0` outside the domain). -/
private def bandFieldPointwise (x : Vec3) (μ : Fin 3) (v : FockSpace BallFieldSpace) :
    FockSpace BallFieldSpace :=
  if h : v ∈ createDomain (ballFormVec x μ) then
    fieldOp (ballFormVec x μ) ⟨v, h⟩
  else 0

private lemma bandFieldPointwise_of_mem {x : Vec3} {μ : Fin 3} {v : FockSpace BallFieldSpace}
    (hv : v ∈ createDomain (ballFormVec x μ)) :
    bandFieldPointwise x μ v = fieldOp (ballFormVec x μ) ⟨v, hv⟩ := by
  unfold bandFieldPointwise
  split_ifs with h
  · rfl
  · exact (h hv).elim

private lemma bandFieldPointwise_zero (x : Vec3) (μ : Fin 3) :
    bandFieldPointwise x μ 0 = 0 := by
  rw [bandFieldPointwise_of_mem (createDomain (ballFormVec x μ)).zero_mem]
  exact (fieldOp (ballFormVec x μ)).map_zero

private lemma bandFieldPointwise_add {x : Vec3} {μ : Fin 3} {u v : FockSpace BallFieldSpace}
    (hu : u ∈ createDomain (ballFormVec x μ)) (hv : v ∈ createDomain (ballFormVec x μ)) :
    bandFieldPointwise x μ (u + v) = bandFieldPointwise x μ u + bandFieldPointwise x μ v := by
  rw [bandFieldPointwise_of_mem hu, bandFieldPointwise_of_mem hv,
    bandFieldPointwise_of_mem ((createDomain (ballFormVec x μ)).add_mem hu hv)]
  exact (fieldOp (ballFormVec x μ)).map_add ⟨u, hu⟩ ⟨v, hv⟩

private lemma bandFieldPointwise_smul {x : Vec3} {μ : Fin 3} (a : ℂ) {v : FockSpace BallFieldSpace}
    (hv : v ∈ createDomain (ballFormVec x μ)) :
    bandFieldPointwise x μ (a • v) = a • bandFieldPointwise x μ v := by
  rw [bandFieldPointwise_of_mem hv,
    bandFieldPointwise_of_mem ((createDomain (ballFormVec x μ)).smul_mem a hv)]
  exact (fieldOp (ballFormVec x μ)).map_smul a ⟨v, hv⟩

/-- Canonical box form domain in `L²(ℝ³; FockSpace BallFieldSpace)`:
functions supported in `closedCenteredCube n_e`, in `D(-i ∂_μ) ∩ D(I ⊗ dΓ(ω_{<π}))`, with
`x ↦ Φ(ballFormVec x μ) (Ψ x)` in `L²`. -/
def bandBoxDomain (n_e : ℝ) :
    Submodule ℂ (Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3)) where
  carrier := {Φ |
    (∀ μ : Fin 3, Φ ∈ (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.domain) ∧
    Φ ∈ (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain ∧
    (∀ᵐ x : Vec3 ∂volume, x ∉ closedCenteredCube n_e → (Φ : Vec3 → FockSpace BallFieldSpace) x = 0) ∧
    (∀ μ : Fin 3, MemLp (fun x : Vec3 =>
      bandFieldPointwise x μ ((Φ : Vec3 → FockSpace BallFieldSpace) x)) 2 (volume : Measure Vec3))}
  zero_mem' := by
    refine ⟨fun μ => (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.domain.zero_mem,
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain.zero_mem, ?_, fun μ => ?_⟩
    · filter_upwards [Lp.coeFn_zero (FockSpace BallFieldSpace) 2 (volume : Measure Vec3)] with x hx _
      exact hx
    · refine (MemLp.zero (p := 2) (μ := (volume : Measure Vec3))).ae_eq ?_
      filter_upwards [Lp.coeFn_zero (FockSpace BallFieldSpace) 2 (volume : Measure Vec3)] with x hx
      simp only [Pi.zero_apply] at hx
      change (0 : FockSpace BallFieldSpace) = bandFieldPointwise x μ _
      rw [hx, bandFieldPointwise_zero]
  add_mem' := fun {Φ Ψ} hΦ hΨ => by
    refine ⟨fun μ => (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.domain.add_mem (hΦ.1 μ) (hΨ.1 μ),
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain.add_mem hΦ.2.1 hΨ.2.1, ?_, fun μ => ?_⟩
    · filter_upwards [Lp.coeFn_add Φ Ψ, hΦ.2.2.1, hΨ.2.2.1] with x hadd h1 h2 hx
      simp only [Pi.add_apply] at hadd
      rw [hadd, h1 hx, h2 hx, add_zero]
    · refine ((hΦ.2.2.2 μ).add (hΨ.2.2.2 μ)).ae_eq ?_
      filter_upwards [Lp.coeFn_add Φ Ψ, hΦ.2.1.1, hΨ.2.1.1] with x hadd h1 h2
      simp only [Pi.add_apply] at hadd ⊢
      rw [hadd, bandFieldPointwise_add (bandFreqOp_dGamma_domain_le_createDomain x μ h1)
        (bandFreqOp_dGamma_domain_le_createDomain x μ h2)]
  smul_mem' := fun a {Φ} hΦ => by
    refine ⟨fun μ => (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.domain.smul_mem a (hΦ.1 μ),
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain.smul_mem a hΦ.2.1, ?_, fun μ => ?_⟩
    · filter_upwards [Lp.coeFn_smul a Φ, hΦ.2.2.1] with x hsm h1 hx
      simp only [Pi.smul_apply] at hsm
      rw [hsm, h1 hx, smul_zero]
    · refine ((hΦ.2.2.2 μ).const_smul a).ae_eq ?_
      filter_upwards [Lp.coeFn_smul a Φ, hΦ.2.1.1] with x hsm h1
      simp only [Pi.smul_apply] at hsm ⊢
      rw [hsm, bandFieldPointwise_smul a (bandFreqOp_dGamma_domain_le_createDomain x μ h1)]

private def bandBoxFieldFun (n_e : ℝ) (μ : Fin 3) (Φ : bandBoxDomain n_e) :
    Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3) :=
  (Φ.2.2.2.2 μ).toLp (fun x : Vec3 =>
    bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x))

private lemma bandBoxFieldFun_add (n_e : ℝ) (μ : Fin 3) (Φ Ψ : bandBoxDomain n_e) :
    bandBoxFieldFun n_e μ (Φ + Ψ) = bandBoxFieldFun n_e μ Φ + bandBoxFieldFun n_e μ Ψ := by
  apply Lp.ext
  filter_upwards [((Φ + Ψ).2.2.2.2 μ).coeFn_toLp,
    Lp.coeFn_add (bandBoxFieldFun n_e μ Φ) (bandBoxFieldFun n_e μ Ψ),
    (Φ.2.2.2.2 μ).coeFn_toLp, (Ψ.2.2.2.2 μ).coeFn_toLp,
    Lp.coeFn_add Φ.1 Ψ.1, Φ.2.2.1.1, Ψ.2.2.1.1] with x h12 hadd h1 h2 hΦΨ hd1 hd2
  have h12' : (bandBoxFieldFun n_e μ (Φ + Ψ) : Vec3 → FockSpace BallFieldSpace) x =
      bandFieldPointwise x μ (((Φ.1 + Ψ.1 : Lp (FockSpace BallFieldSpace) 2 volume) :
        Vec3 → FockSpace BallFieldSpace) x) := h12
  have hpt : bandFieldPointwise x μ (((Φ.1 + Ψ.1 : Lp (FockSpace BallFieldSpace) 2 volume) :
        Vec3 → FockSpace BallFieldSpace) x) =
      bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x) +
      bandFieldPointwise x μ ((Ψ.1 : Vec3 → FockSpace BallFieldSpace) x) :=
    (congrArg (bandFieldPointwise x μ) hΦΨ).trans
      (bandFieldPointwise_add (bandFreqOp_dGamma_domain_le_createDomain x μ hd1)
        (bandFreqOp_dGamma_domain_le_createDomain x μ hd2))
  have hrhs : ((bandBoxFieldFun n_e μ Φ + bandBoxFieldFun n_e μ Ψ :
        Lp (FockSpace BallFieldSpace) 2 volume) : Vec3 → FockSpace BallFieldSpace) x =
      bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x) +
      bandFieldPointwise x μ ((Ψ.1 : Vec3 → FockSpace BallFieldSpace) x) :=
    hadd.trans (congrArg₂ (· + ·) h1 h2)
  exact (h12'.trans hpt).trans hrhs.symm

private lemma bandBoxFieldFun_smul (n_e : ℝ) (μ : Fin 3) (a : ℂ) (Φ : bandBoxDomain n_e) :
    bandBoxFieldFun n_e μ (a • Φ) = a • bandBoxFieldFun n_e μ Φ := by
  apply Lp.ext
  filter_upwards [((a • Φ).2.2.2.2 μ).coeFn_toLp,
    Lp.coeFn_smul a (bandBoxFieldFun n_e μ Φ),
    (Φ.2.2.2.2 μ).coeFn_toLp, Lp.coeFn_smul a Φ.1, Φ.2.2.1.1] with x ha hsm h1 hΦ hd1
  have ha' : (bandBoxFieldFun n_e μ (a • Φ) : Vec3 → FockSpace BallFieldSpace) x =
      bandFieldPointwise x μ (((a • Φ.1 : Lp (FockSpace BallFieldSpace) 2 volume) :
        Vec3 → FockSpace BallFieldSpace) x) := ha
  have hpt : bandFieldPointwise x μ (((a • Φ.1 : Lp (FockSpace BallFieldSpace) 2 volume) :
        Vec3 → FockSpace BallFieldSpace) x) =
      a • bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x) :=
    (congrArg (bandFieldPointwise x μ) hΦ).trans
      (bandFieldPointwise_smul a (bandFreqOp_dGamma_domain_le_createDomain x μ hd1))
  have hrhs : ((a • bandBoxFieldFun n_e μ Φ :
        Lp (FockSpace BallFieldSpace) 2 volume) : Vec3 → FockSpace BallFieldSpace) x =
      a • bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x) :=
    hsm.trans (congrArg (a • ·) h1)
  exact (ha'.trans hpt).trans hrhs.symm

/-- Field multiplication linear map `Φ ↦ (x ↦ Φ(ballFormVec x μ) (Φ x))` on `bandBoxDomain n_e`. -/
def bandBoxFieldMap (n_e : ℝ) (μ : Fin 3) :
    bandBoxDomain n_e →ₗ[ℂ] Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3) where
  toFun := bandBoxFieldFun n_e μ
  map_add' := bandBoxFieldFun_add n_e μ
  map_smul' a Φ := bandBoxFieldFun_smul n_e μ a Φ

private lemma bandBoxFieldMap_coeFn_ae (n_e : ℝ) (μ : Fin 3) (Φ : bandBoxDomain n_e) :
    (bandBoxFieldMap n_e μ Φ : Vec3 → FockSpace BallFieldSpace) =ᵐ[volume]
      fun x => bandFieldPointwise x μ ((Φ.1 : Vec3 → FockSpace BallFieldSpace) x) :=
  (Φ.2.2.2.2 μ).coeFn_toLp

private lemma vec_sub_smul_add {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : ℂ) (x₁ x₂ y₁ y₂ : E) :
    (x₁ + x₂) - e • (y₁ + y₂) = (x₁ - e • y₁) + (x₂ - e • y₂) := by
  rw [smul_add]; abel

private lemma vec_sub_smul_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e a : ℂ) (x y : E) :
    a • x - e • (a • y) = a • (x - e • y) := by
  rw [smul_sub, smul_comm e a]

/-- Minimal-coupling kinetic map `Φ ↦ (-i ∂_μ - e A_μ) Φ` on `bandBoxDomain n_e`. -/
def bandBoxKinMap (n_e : ℝ) (e : ℝ) (μ : Fin 3) :
    bandBoxDomain n_e →ₗ[ℂ] Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3) where
  toFun Φ :=
    (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨Φ.1, Φ.2.1 μ⟩ -
      (e : ℂ) • bandBoxFieldMap n_e μ Φ
  map_add' Φ Ψ := by
    have h1 : (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨(Φ + Ψ).1, (Φ + Ψ).2.1 μ⟩ =
        (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨Φ.1, Φ.2.1 μ⟩ +
        (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨Ψ.1, Ψ.2.1 μ⟩ :=
      (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.map_add ⟨Φ.1, Φ.2.1 μ⟩ ⟨Ψ.1, Ψ.2.1 μ⟩
    have h2 : bandBoxFieldMap n_e μ (Φ + Ψ) =
        bandBoxFieldMap n_e μ Φ + bandBoxFieldMap n_e μ Ψ :=
      (bandBoxFieldMap n_e μ).map_add Φ Ψ
    exact (congrArg₂ (fun u v => u - (e : ℂ) • v) h1 h2).trans
      (vec_sub_smul_add (e : ℂ) _ _ _ _)
  map_smul' a Φ := by
    have h1 : (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨(a • Φ).1, (a • Φ).2.1 μ⟩ =
        a • (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨Φ.1, Φ.2.1 μ⟩ :=
      (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap.map_smul a ⟨Φ.1, Φ.2.1 μ⟩
    have h2 : bandBoxFieldMap n_e μ (a • Φ) = a • bandBoxFieldMap n_e μ Φ :=
      (bandBoxFieldMap n_e μ).map_smul a Φ
    exact (congrArg₂ (fun u v => u - (e : ℂ) • v) h1 h2).trans
      (vec_sub_smul_smul (e : ℂ) a _ _)

private lemma bandBoxKinMap_apply (n_e e : ℝ) (μ : Fin 3) (Φ : bandBoxDomain n_e) :
    bandBoxKinMap n_e e μ Φ =
      (momOpVec 3 (FockSpace BallFieldSpace) μ).toPMap ⟨Φ.1, Φ.2.1 μ⟩ -
        (e : ℂ) • bandBoxFieldMap n_e μ Φ :=
  rfl

private def sumKinPlusOpSesq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (D : Submodule ℂ H) (K : Fin 3 → D →ₗ[ℂ] H)
    (T : SelfAdjointOperator H) (hD : D ≤ T.toPMap.domain) (c κ : ℝ) :
    D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ where
  toFun Φ :=
    { toFun := fun Ψ =>
        ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin 3, ⟪K μ Φ, K μ Ψ⟫_ℂ) +
          ((κ ^ 2 : ℝ) : ℂ) * ⟪(Φ : H), T.toPMap ⟨Ψ.1, hD Ψ.2⟩⟫_ℂ
      map_add' := fun Ψ₁ Ψ₂ => by
        have h1 : T.toPMap ⟨(Ψ₁ + Ψ₂).1, hD (Ψ₁ + Ψ₂).2⟩ =
            T.toPMap ⟨Ψ₁.1, hD Ψ₁.2⟩ + T.toPMap ⟨Ψ₂.1, hD Ψ₂.2⟩ :=
          T.toPMap.map_add ⟨Ψ₁.1, hD Ψ₁.2⟩ ⟨Ψ₂.1, hD Ψ₂.2⟩
        simp only [map_add, inner_add_right, Finset.sum_add_distrib, h1]; ring
      map_smul' := fun a Ψ => by
        have h1 : T.toPMap ⟨(a • Ψ).1, hD (a • Ψ).2⟩ = a • T.toPMap ⟨Ψ.1, hD Ψ.2⟩ :=
          T.toPMap.map_smul a ⟨Ψ.1, hD Ψ.2⟩
        simp only [map_smul, inner_smul_right, ← Finset.mul_sum, h1, smul_eq_mul,
          RingHom.id_apply]; ring }
  map_add' Φ₁ Φ₂ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Submodule.coe_add, inner_add_left, Finset.sum_add_distrib]; ring
  map_smul' a Φ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      Submodule.coe_smul, inner_smul_left, ← Finset.mul_sum, smul_eq_mul]; ring

private def sumKinPlusOpForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (D : Submodule ℂ H) (K : Fin 3 → D →ₗ[ℂ] H)
    (T : SelfAdjointOperator H) (hD : D ≤ T.toPMap.domain) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (c κ : ℝ) (hc : 0 < c) : SemiboundedForm H where
  domain := D
  toSesq := sumKinPlusOpSesq D K T hD c κ
  isHermitian := fun Φ Ψ => by
    change starRingEnd ℂ
      (((c / 2 : ℝ) : ℂ) * (∑ μ : Fin 3, ⟪K μ Φ, K μ Ψ⟫_ℂ) +
        ((κ ^ 2 : ℝ) : ℂ) * ⟪(Φ : H), T.toPMap ⟨Ψ.1, hD Ψ.2⟩⟫_ℂ) = _
    simp only [map_add, map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm]
    congr 2
    exact T.isSymmetric ⟨Ψ.1, hD Ψ.2⟩ ⟨Φ.1, hD Φ.2⟩
  bddBelow := ⟨0, fun Φ => by
    rw [zero_mul]
    change 0 ≤ (((c / 2 : ℝ) : ℂ) * (∑ μ : Fin 3, ⟪K μ Φ, K μ Φ⟫_ℂ) +
      ((κ ^ 2 : ℝ) : ℂ) * ⟪(Φ : H), T.toPMap ⟨Φ.1, hD Φ.2⟩⟫_ℂ).re
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : 0 ≤ (c / 2) * ∑ μ : Fin 3, (⟪K μ Φ, K μ Φ⟫_ℂ).re := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => ?_)
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact sq_nonneg _
    have h2 : 0 ≤ κ ^ 2 * (⟪(Φ : H), T.toPMap ⟨Φ.1, hD Φ.2⟩⟫_ℂ).re := by
      refine mul_nonneg (sq_nonneg κ) ?_
      have hsb := hT0.2 ⟨Φ.1, hD Φ.2⟩
      rwa [zero_mul] at hsb
    exact add_nonneg h1 h2⟩

private lemma sumKinPlusOpForm_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (D : Submodule ℂ H) (K : Fin 3 → D →ₗ[ℂ] H)
    (T : SelfAdjointOperator H) (hD : D ≤ T.toPMap.domain) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (c κ : ℝ) (hc : 0 < c) (Φ : (sumKinPlusOpForm D K T hD hT0 c κ hc).domain) :
    (sumKinPlusOpForm D K T hD hT0 c κ hc).eval Φ =
      (c / 2) * (∑ μ : Fin 3, ‖K μ Φ‖ ^ 2) +
        κ ^ 2 * (⟪(Φ : H), T.toPMap ⟨Φ.1, hD Φ.2⟩⟫_ℂ).re := by
  change (((c / 2 : ℝ) : ℂ) * (∑ μ : Fin 3, ⟪K μ Φ, K μ Φ⟫_ℂ) +
    ((κ ^ 2 : ℝ) : ℂ) * ⟪(Φ : H), T.toPMap ⟨Φ.1, hD Φ.2⟩⟫_ℂ).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **Concrete Dirichlet box Q-space quadratic form `h^∞_{n_e}`** on `L²(ℝ³; FockSpace BallFieldSpace)`:
`(c/2) ∑_μ ‖(-i ∂_μ - e A_μ) Φ‖² + κ² ⟨Φ, (I ⊗ dΓ(ω_{<π})) Φ⟩` on `bandBoxDomain n_e`. -/
def bandBoxQSpaceForm (n_e c e κ : ℝ) (hc : 0 < c) (_hκ : 0 < κ) :
    SemiboundedForm (Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3)) :=
  sumKinPlusOpForm (bandBoxDomain n_e) (fun μ => bandBoxKinMap n_e e μ)
    (liftConstOp 3 (dGamma bandFreqOp)) (fun _ h => h.2.1)
    (liftConstOp_isSemiboundedBelow (d := 3)
      (dGamma_isSemiboundedBelow_zero bandFreqOp bandFreqOp_isSemiboundedBelow_zero))
    c κ hc

lemma bandBoxQSpaceForm_eval (n_e c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (Φ : bandBoxDomain n_e) :
    (bandBoxQSpaceForm n_e c e κ hc hκ).eval Φ =
      (c / 2) * (∑ μ : Fin 3, ‖bandBoxKinMap n_e e μ Φ‖ ^ 2) +
        κ ^ 2 * (⟪Φ.1, (liftConstOp 3 (dGamma bandFreqOp)).toPMap ⟨Φ.1, Φ.2.2.1⟩⟫_ℂ).re :=
  sumKinPlusOpForm_eval _ _ _ _ _ _ _ _ Φ

/-- General variational lower bound `q.formInf * ‖x‖² ≤ q.eval x` for any `SemiboundedForm`. -/
lemma semiboundedForm_formInf_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : SemiboundedForm H) (x : q.domain) :
    q.formInf * ‖(x : H)‖ ^ 2 ≤ q.eval x := by
  by_cases hx : (x : H) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    subst hx0
    simp [SemiboundedForm.eval_zero]
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx
    let u : q.domain := (((‖(x : H)‖⁻¹ : ℝ) : ℂ)) • x
    have hu1 : ‖(u : H)‖ = 1 := by
      change ‖(((‖(x : H)‖⁻¹ : ℝ) : ℂ)) • (x : H)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨m, hm⟩ := q.bddBelow
    have hbdd : BddBelow {r : ℝ | ∃ y : q.domain, ‖(y : H)‖ = 1 ∧ r = q.eval y} :=
      ⟨m, by rintro r ⟨y, hy1, rfl⟩; simpa [SemiboundedForm.eval, hy1] using hm y⟩
    have hle : q.formInf ≤ q.eval u := csInf_le hbdd ⟨u, hu1, rfl⟩
    have huev : q.eval u = ‖(x : H)‖⁻¹ ^ 2 * q.eval x := by
      dsimp only [u]
      rw [SemiboundedForm.eval_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [huev] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖(x : H)‖)
    have hcancel : ‖(x : H)‖⁻¹ ^ 2 * q.eval x * ‖(x : H)‖ ^ 2 = q.eval x := by
      field_simp [hpos.ne']
    rwa [hcancel] at hmul

/-! #### Scalar-fiber tensor core states on `L²(ℝ³; FockSpace BallFieldSpace)` -/

/-- Scalar-fiber localized tensor state `Φ = ∑_k φ_k ⊗ Fb_k ∈ L²(ℝ³; FockSpace BallFieldSpace)`. -/
def bandScalarTensorState {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain) :
    Lp (FockSpace BallFieldSpace) 2 (volume : Measure Vec3) :=
  ∑ k : Fin N,
    lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (Fb k).1

/-- Scalar Q-space fiber `ψ_q(x) = ∑_k φ_k(x) (U Fb_k)(q) ∈ ℂ` of `bandScalarTensorState`. -/
def bandScalarFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain)
    (q : QSpace ι) (x : Vec3) : ℂ :=
  ∑ k : Fin N, φ k x * (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) q

/-- Scalar configuration-wise covariant derivative `((-i ∂_μ - e A_{q, μ}(x)) ψ_q)(x) ∈ ℂ`. -/
def bandScalarKinFiber {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e)
    (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain)
    (q : QSpace ι) (x : Vec3) : ℂ :=
  ∑ k : Fin N,
    ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ) -
      (e : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x) *
      (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) q

private lemma lpSmulVec_mem_bandBoxDomain {n_e : ℝ}
    {φ : Vec3 → ℂ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : Function.support φ ⊆ closedCenteredCube n_e)
    (Fb : (dGamma bandFreqOp).toPMap.domain) :
    lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1 ∈
      bandBoxDomain n_e := by
  refine ⟨fun μ => (momOpVec_apply_lpSmulVec hφ_cd
      (hasCompactSupport_of_support_subset_cube hφ_supp) μ Fb.1).1,
    (liftConstOp_apply_lpSmulVec (dGamma bandFreqOp)
      ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb).1,
    ?_, fun μ => ?_⟩
  · filter_upwards [lpSmulVec_coeFn_ae
        ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1,
      (memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).coeFn_toLp] with x h1 h2 hx
    have h0 : φ x = 0 := by by_contra hne; exact hx (hφ_supp hne)
    rw [h1, h2, h0, zero_smul]
  · have hcont : Continuous (fun x : Vec3 =>
        φ x • fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩) :=
      hφ_cd.continuous.smul (continuous_fieldOp_ballFormVec μ Fb)
    have hcs : HasCompactSupport (fun x : Vec3 =>
        φ x • fieldOp (ballFormVec x μ) ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedCenteredCube n_e) fun x hx => ?_
      by_contra hnot
      have h0 : φ x = 0 := by by_contra hne; exact hnot (hφ_supp hne)
      exact hx (by simp [h0])
    refine (hcont.memLp_of_hasCompactSupport hcs).ae_eq ?_
    filter_upwards [lpSmulVec_coeFn_ae
        ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1,
      (memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).coeFn_toLp] with x h1 h2
    have hpt : (lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1 :
        Vec3 → FockSpace BallFieldSpace) x = φ x • Fb.1 :=
      h1.trans (congrArg (· • Fb.1) h2)
    have hmem := bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2
    exact ((congrArg (bandFieldPointwise x μ) hpt).trans
      ((bandFieldPointwise_smul (φ x) hmem).trans
        (congrArg (φ x • ·) (bandFieldPointwise_of_mem hmem)))).symm

/-- Every `bandScalarTensorState` belongs to `bandBoxDomain n_e`. -/
theorem bandScalarTensorState_mem_bandBoxDomain {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain) :
    bandScalarTensorState φ hφ_cd hφ_supp Fb ∈ bandBoxDomain n_e :=
  Submodule.sum_mem _ fun k _ => lpSmulVec_mem_bandBoxDomain (hφ_cd k) (hφ_supp k) (Fb k)

private lemma linearMap_apply_subtype_sum {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {D : Submodule ℂ E} (L : D →ₗ[ℂ] F)
    {N : ℕ} (f : Fin N → D) (h : (∑ k : Fin N, (f k : E)) ∈ D) :
    L ⟨∑ k : Fin N, (f k : E), h⟩ = ∑ k : Fin N, L (f k) := by
  have hsub : (⟨∑ k : Fin N, (f k : E), h⟩ : D) = ∑ k : Fin N, f k := by
    apply Subtype.ext
    exact (AddSubmonoidClass.coe_finsetSum (fun k => f k) Finset.univ).symm
  exact (congrArg L hsub).trans (map_sum L f Finset.univ)

private lemma lp_sub_smul_coeFn_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : ℂ) (f g : Lp H 2 (volume : Measure Vec3)) :
    ∀ᵐ x : Vec3 ∂volume,
      ((f - e • g : Lp H 2 (volume : Measure Vec3)) : Vec3 → H) x =
        (f : Vec3 → H) x - e • (g : Vec3 → H) x := by
  filter_upwards [Lp.coeFn_sub f (e • g), Lp.coeFn_smul e g] with x hsub hsm
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsm
  rw [hsub, hsm]

private lemma lp_eq_sub_smul_coeFn_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (e : ℂ) (w f g : Lp H 2 (volume : Measure Vec3)) (hw : w = f - e • g)
    {F G : Vec3 → H} (hf : ∀ᵐ x ∂volume, (f : Vec3 → H) x = F x)
    (hg : ∀ᵐ x ∂volume, (g : Vec3 → H) x = G x) :
    ∀ᵐ x : Vec3 ∂volume, (w : Vec3 → H) x = F x - e • G x := by
  subst hw
  filter_upwards [lp_sub_smul_coeFn_ae e f g, hf, hg] with x hsub hfx hgx
  rw [hsub, hfx, hgx]

private lemma momOpVec_apply_lpSmulVec_cube {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {n_e : ℝ} (μ : Fin 3)
    {φ : Vec3 → ℂ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : Function.support φ ⊆ closedCenteredCube n_e) (v : K)
    (hdom : lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) v ∈
      (momOpVec 3 K μ).toPMap.domain) :
    (momOpVec 3 K μ).toPMap
      ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) v, hdom⟩ =
      lpSmulVec ((memLp_deriv_of_contDiff_support_subset_cube hφ_cd hφ_supp μ).toLp
        (fun x => (-Complex.I) * fderiv ℝ φ x (stdBasis μ))) v := by
  obtain ⟨hdm, hmom⟩ := momOpVec_apply_lpSmulVec hφ_cd
    (hasCompactSupport_of_support_subset_cube hφ_supp) μ v
  have harg : (⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) v, hdom⟩ :
      (momOpVec 3 K μ).toPMap.domain) = ⟨_, hdm⟩ := Subtype.ext rfl
  exact (congrArg (momOpVec 3 K μ).toPMap harg).trans hmom

private lemma bandBoxFieldMap_lpSmulVec_coeFn_ae {n_e : ℝ} (μ : Fin 3)
    {φ : Vec3 → ℂ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : Function.support φ ⊆ closedCenteredCube n_e)
    (Fb : (dGamma bandFreqOp).toPMap.domain) :
    ∀ᵐ x : Vec3 ∂volume,
      (bandBoxFieldMap n_e μ
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1,
            lpSmulVec_mem_bandBoxDomain hφ_cd hφ_supp Fb⟩ : Vec3 → FockSpace BallFieldSpace) x =
      φ x • fieldOp (ballFormVec x μ)
        ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩ := by
  filter_upwards [bandBoxFieldMap_coeFn_ae n_e μ ⟨_, lpSmulVec_mem_bandBoxDomain hφ_cd hφ_supp Fb⟩,
    lpSmulVec_coeFn_ae ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1,
    (memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).coeFn_toLp] with x hfl hlp0 hφ0
  have hpt : (lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1 :
      Vec3 → FockSpace BallFieldSpace) x = φ x • Fb.1 :=
    hlp0.trans (congrArg (· • Fb.1) hφ0)
  have hmem := bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2
  exact hfl.trans ((congrArg (bandFieldPointwise x μ) hpt).trans
    ((bandFieldPointwise_smul (φ x) hmem).trans
      (congrArg (φ x • ·) (bandFieldPointwise_of_mem hmem))))

private lemma bandBoxKinMap_lpSmulVec_coeFn_ae {n_e : ℝ} (e : ℝ) (μ : Fin 3)
    {φ : Vec3 → ℂ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : Function.support φ ⊆ closedCenteredCube n_e)
    (Fb : (dGamma bandFreqOp).toPMap.domain) :
    ∀ᵐ x : Vec3 ∂volume,
      (bandBoxKinMap n_e e μ
          ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube hφ_cd hφ_supp).toLp φ) Fb.1,
            lpSmulVec_mem_bandBoxDomain hφ_cd hφ_supp Fb⟩ : Vec3 → FockSpace BallFieldSpace) x =
      ((-Complex.I) * fderiv ℝ φ x (stdBasis μ)) • Fb.1 -
        (e : ℂ) • (φ x • fieldOp (ballFormVec x μ)
          ⟨Fb.1, bandFreqOp_dGamma_domain_le_createDomain x μ Fb.2⟩) := by
  have hdom := lpSmulVec_mem_bandBoxDomain hφ_cd hφ_supp Fb
  have hdef : bandBoxKinMap n_e e μ ⟨_, hdom⟩ =
      lpSmulVec ((memLp_deriv_of_contDiff_support_subset_cube hφ_cd hφ_supp μ).toLp
        (fun x => (-Complex.I) * fderiv ℝ φ x (stdBasis μ))) Fb.1 -
      (e : ℂ) • bandBoxFieldMap n_e μ ⟨_, hdom⟩ :=
    (bandBoxKinMap_apply n_e e μ ⟨_, hdom⟩).trans
      (congrArg (· - (e : ℂ) • bandBoxFieldMap n_e μ ⟨_, hdom⟩)
        (momOpVec_apply_lpSmulVec_cube μ hφ_cd hφ_supp Fb.1 (hdom.1 μ)))
  refine lp_eq_sub_smul_coeFn_ae (e : ℂ) _ _ _ hdef ?_
    (bandBoxFieldMap_lpSmulVec_coeFn_ae μ hφ_cd hφ_supp Fb)
  filter_upwards [lpSmulVec_coeFn_ae ((memLp_deriv_of_contDiff_support_subset_cube hφ_cd hφ_supp μ).toLp
      (fun x => (-Complex.I) * fderiv ℝ φ x (stdBasis μ))) Fb.1,
    (memLp_deriv_of_contDiff_support_subset_cube hφ_cd hφ_supp μ).coeFn_toLp] with x h1 h2
  exact h1.trans (congrArg (· • Fb.1) h2)

private lemma wisEquiv_bandBoxKinMap_bandScalarTensorState_coeFn_ae {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain) :
    ∀ᵐ x : Vec3 ∂volume,
      (wisEquiv ballFieldConj b hb
        ((bandBoxKinMap n_e e μ
            ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
              bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ :
          Vec3 → FockSpace BallFieldSpace) x) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => bandScalarKinFiber b hb n_e hn e μ φ Fb q x := by
  have hkin_sum :
      bandBoxKinMap n_e e μ
        ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ =
      ∑ k : Fin N, bandBoxKinMap n_e e μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (Fb k).1,
          lpSmulVec_mem_bandBoxDomain (hφ_cd k) (hφ_supp k) (Fb k)⟩ :=
    linearMap_apply_subtype_sum (bandBoxKinMap n_e e μ)
      (fun k : Fin N =>
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (Fb k).1,
          lpSmulVec_mem_bandBoxDomain (hφ_cd k) (hφ_supp k) (Fb k)⟩)
      (bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb)
  have hcoe_sum := congrArg
    (fun z : Lp (FockSpace BallFieldSpace) 2 volume => (z : Vec3 → FockSpace BallFieldSpace)) hkin_sum
  filter_upwards [lp_coeFn_finsetSum Finset.univ (fun k : Fin N =>
      bandBoxKinMap n_e e μ
        ⟨lpSmulVec ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) (Fb k).1,
          lpSmulVec_mem_bandBoxDomain (hφ_cd k) (hφ_supp k) (Fb k)⟩),
    ae_all_iff.mpr (fun k => bandBoxKinMap_lpSmulVec_coeFn_ae e μ (hφ_cd k) (hφ_supp k) (Fb k))]
    with x hxsum hxterms
  have hvalx : (bandBoxKinMap n_e e μ
        ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ :
        Vec3 → FockSpace BallFieldSpace) x =
      ∑ k : Fin N, (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • (Fb k).1 -
        (e : ℂ) • (φ k x • fieldOp (ballFormVec x μ)
          ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)) :=
    (congrArg (fun f : Vec3 → FockSpace BallFieldSpace => f x) hcoe_sum).trans
      (hxsum.trans (Finset.sum_congr rfl fun k _ => hxterms k))
  have hmap_sum : wisEquiv ballFieldConj b hb
      ((bandBoxKinMap n_e e μ
          ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
            bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ :
        Vec3 → FockSpace BallFieldSpace) x) =
      ∑ k : Fin N, wisEquiv ballFieldConj b hb
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • (Fb k).1 -
          (e : ℂ) • (φ k x • fieldOp (ballFormVec x μ)
            ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)) :=
    (congrArg (wisEquiv ballFieldConj b hb) hvalx).trans (map_sum _ _ Finset.univ)
  refine (Filter.EventuallyEq.of_eq
    (congrArg (fun z : Lp ℂ 2 (qMeasure ι) => (z : QSpace ι → ℂ)) hmap_sum)).trans ?_
  have hterm_Q : ∀ k : Fin N,
      (wisEquiv ballFieldConj b hb
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • (Fb k).1 -
          (e : ℂ) • (φ k x • fieldOp (ballFormVec x μ)
            ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q =>
        ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ) -
          (e : ℂ) * ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x) *
          (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) q := by
    intro k
    have hlin : wisEquiv ballFieldConj b hb
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • (Fb k).1 -
          (e : ℂ) • (φ k x • fieldOp (ballFormVec x μ)
            ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)) =
        ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • wisEquiv ballFieldConj b hb (Fb k).1 -
          (e : ℂ) • (φ k x • wisEquiv ballFieldConj b hb
            (fieldOp (ballFormVec x μ)
              ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)) :=
      linearIsometry_map_kin (wisEquiv ballFieldConj b hb).toLinearIsometry _ _ _ _ _
    refine (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 (qMeasure ι) => (z : QSpace ι → ℂ)) hlin)).trans ?_
    have hA_ae : ∀ᵐ q : QSpace ι ∂qMeasure ι,
        φ k x * (qField b (ballFormVec x μ) : QSpace ι → ℂ) q =
          ((bandExtField b n_e hn q x μ : ℝ) : ℂ) * φ k x := by
      by_cases hx : x ∈ closedCenteredCube n_e
      · filter_upwards [bandContField_eval_ae b hb n_e hn ⟨x, hx⟩ μ] with q hq
        rw [bandExtField_of_mem b hn q hx, hq, mul_comm]
      · have hφ0 : φ k x = 0 := by by_contra hne; exact hx (hφ_supp k hne)
        filter_upwards with q; rw [hφ0, mul_zero, zero_mul]
    exact qspace_kin_scalar_ae ((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) (e : ℂ) (φ k x)
      (fun q => ((bandExtField b n_e hn q x μ : ℝ) : ℂ))
      (wisEquiv ballFieldConj b hb (Fb k).1)
      (wisEquiv ballFieldConj b hb
        (fieldOp (ballFormVec x μ) ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩))
      (qField b (ballFormVec x μ))
      (wisEquiv_fieldOp_real_coeFn ballFieldConj b hb (ballFormVec_isReal x μ)
        ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩)
      hA_ae
  filter_upwards [lp_coeFn_finsetSum Finset.univ (fun k : Fin N =>
      wisEquiv ballFieldConj b hb
        (((-Complex.I) * fderiv ℝ (φ k) x (stdBasis μ)) • (Fb k).1 -
          (e : ℂ) • (φ k x • fieldOp (ballFormVec x μ)
            ⟨(Fb k).1, bandFreqOp_dGamma_domain_le_createDomain x μ (Fb k).2⟩))),
    ae_all_iff.mpr hterm_Q] with q hqsum hqterms
  exact hqsum.trans (Finset.sum_congr rfl fun k _ => hqterms k)

private lemma bandBoxKinMap_norm_sq_eq_integral {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) (e : ℝ) (μ : Fin 3) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain) :
    Integrable (fun p : Vec3 × QSpace ι => ‖bandScalarKinFiber b hb n_e hn e μ φ Fb p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) ∧
    ‖bandBoxKinMap n_e e μ
        ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩‖ ^ 2 =
      ∫ q : QSpace ι, (∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
  have hwis_ae := wisEquiv_bandBoxKinMap_bandScalarTensorState_coeFn_ae b hb n_e hn e μ φ hφ_cd hφ_supp Fb
  have hmeas_kin : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι => ‖bandScalarKinFiber b hb n_e hn e μ φ Fb p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
    refine ((aestronglyMeasurable_finsetSum (Finset.univ : Finset (Fin N)) _ fun k _ => ?_).norm).pow 2
    have hd : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => (-Complex.I) * fderiv ℝ (φ k) p.1 (stdBasis μ))
        ((volume : Measure Vec3).prod (qMeasure ι)) :=
      (continuous_const.mul (((hφ_cd k).continuous_fderiv (by simp)).clm_apply
        continuous_const)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hA : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => ((bandExtField b n_e hn p.2 p.1 μ : ℝ) : ℂ))
        ((volume : Measure Vec3).prod (qMeasure ι)) :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).comp_aestronglyMeasurable
        (aestronglyMeasurable_bandExtField b n_e hn)
    have hφm : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => φ k p.1)
        ((volume : Measure Vec3).prod (qMeasure ι)) :=
      ((hφ_cd k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hu : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
        (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) p.2)
        ((volume : Measure Vec3).prod (qMeasure ι)) :=
      (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (hd.sub ((aestronglyMeasurable_const.mul hA).mul hφm)).mul hu
  have hint_prod : Integrable
      (fun p : Vec3 × QSpace ι => ‖bandScalarKinFiber b hb n_e hn e μ φ Fb p.2 p.1‖ ^ 2)
      ((volume : Measure Vec3).prod (qMeasure ι)) := by
    rw [integrable_prod_iff hmeas_kin]
    refine ⟨?_, ?_⟩
    · filter_upwards [hwis_ae] with x hx
      refine (DirectIntegral.integrable_norm_sq (wisEquiv ballFieldConj b hb
        ((bandBoxKinMap n_e e μ ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ :
          Vec3 → FockSpace BallFieldSpace) x))).congr ?_
      exact hx.mono fun q hq => congrArg (‖·‖ ^ 2) hq
    · refine (DirectIntegral.integrable_norm_sq (bandBoxKinMap n_e e μ
        ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩)).congr ?_
      filter_upwards [hwis_ae] with x hx
      rw [← (wisEquiv ballFieldConj b hb).norm_map, DirectIntegral.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      exact hx.mono fun q hq => (congrArg (‖·‖ ^ 2) hq).trans (Real.norm_of_nonneg (sq_nonneg _)).symm
  refine ⟨hint_prod, ?_⟩
  rw [DirectIntegral.norm_sq_eq_integral]
  have h1 : ∫ x : Vec3,
        ‖(bandBoxKinMap n_e e μ ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ :
          Vec3 → FockSpace BallFieldSpace) x‖ ^ 2 ∂volume =
      ∫ x : Vec3, (∫ q : QSpace ι, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂qMeasure ι) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hwis_ae] with x hx
    rw [← (wisEquiv ballFieldConj b hb).norm_map, DirectIntegral.norm_sq_eq_integral]
    exact integral_congr_ae (hx.mono fun q hq => congrArg (‖·‖ ^ 2) hq)
  exact h1.trans (integral_integral_swap hint_prod)

/-- Exact evaluation of `bandBoxQSpaceForm` on every `bandScalarTensorState`:
`h^∞_{n_e}[Φ] = ∫_q (c/2) ∑_μ ∫_x ‖(-i ∂_μ - e A_{q, μ}(x)) ψ_q(x)‖² dx dμ(q) + κ² Re ⟨Φ, (I ⊗ dΓ(ω_{<π})) Φ⟩`. -/
theorem bandBoxQSpaceForm_eval_bandScalarTensorState {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ) {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain) :
    (bandBoxQSpaceForm n_e c e κ hc hκ).eval
        ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
          bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩ =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
      κ ^ 2 * (⟪bandScalarTensorState φ hφ_cd hφ_supp Fb,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
            (bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb).2.1⟩⟫_ℂ).re := by
  have hev := bandBoxQSpaceForm_eval n_e c e κ hc hκ
    ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
      bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩
  have hcomp_kin := fun μ : Fin 3 =>
    bandBoxKinMap_norm_sq_eq_integral b hb n_e hn e μ φ hφ_cd hφ_supp Fb
  have hint_q : ∀ μ : Fin 3, Integrable
      (fun q : QSpace ι => ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂volume)
      (qMeasure ι) := fun μ =>
    ((hcomp_kin μ).1.integral_norm_prod_right).congr
      (ae_of_all _ fun q => integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _)))
  have hkin_eq : (c / 2) * (∑ μ : Fin 3,
        ‖bandBoxKinMap n_e e μ
          ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
            bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩‖ ^ 2) =
      ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
    have hsum : ∑ μ : Fin 3,
        ‖bandBoxKinMap n_e e μ
          ⟨bandScalarTensorState φ hφ_cd hφ_supp Fb,
            bandScalarTensorState_mem_bandBoxDomain φ hφ_cd hφ_supp Fb⟩‖ ^ 2 =
        ∫ q : QSpace ι, ∑ μ : Fin 3,
          ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ φ Fb q x‖ ^ 2 ∂volume ∂qMeasure ι :=
      (Finset.sum_congr rfl fun μ _ => (hcomp_kin μ).2).trans
        (integral_finsetSum Finset.univ fun μ _ => hint_q μ).symm
    exact (congrArg ((c / 2) * ·) hsum).trans (integral_const_mul (c / 2) _).symm
  exact hev.trans (congrArg (· + _) hkin_eq)

/-! #### `HfTensor` decomposition and nonnegativity of the outer photon energy -/

private lemma linearPMap_map_finsetSum {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ.[ℂ] H) {α : Type*} (s : Finset α) (f : α → T.domain) :
    T (∑ k ∈ s, f k) = ∑ k ∈ s, T (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, T.map_add, ih]

private lemma finset_orthonormal_expansion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {N : ℕ} (w : Fin N → H) :
    ∃ (m : ℕ) (e : Fin m → H) (c : Fin m → Fin N → ℂ),
      (∀ a b : Fin m, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0) ∧
      (∀ k : Fin N, w k = ∑ a : Fin m, c a k • e a) ∧
      (∀ j k : Fin N, ⟪w j, w k⟫_ℂ = ∑ a : Fin m, starRingEnd ℂ (c a j) * c a k) ∧
      (∀ x : Fin N → ℂ, ‖∑ k : Fin N, x k • w k‖ ^ 2 = ∑ a : Fin m, ‖∑ k : Fin N, x k * c a k‖ ^ 2) := by
  classical
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let onb := stdOrthonormalBasis ℂ S
  let m := Module.finrank ℂ S
  let e : Fin m → H := fun a => (onb a : H)
  let c : Fin m → Fin N → ℂ := fun a k => ⟪e a, w k⟫_ℂ
  have hortho : ∀ a b : Fin m, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0 := fun a b =>
    orthonormal_iff_ite.mp onb.orthonormal a b
  have hexp : ∀ k : Fin N, w k = ∑ a : Fin m, c a k • e a := fun k => by
    let wkS : S := ⟨w k, Submodule.subset_span ⟨k, rfl⟩⟩
    have h := congrArg (Subtype.val : S → H) (onb.sum_repr' wkS).symm
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h.trans (Finset.sum_congr rfl fun a _ => rfl)
  have hin : ∀ j k : Fin N, ⟪w j, w k⟫_ℂ = ∑ a : Fin m, starRingEnd ℂ (c a j) * c a k := fun j k => by
    conv_lhs => rw [hexp j, hexp k]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    have ht : ∀ b : Fin m, ⟪c a j • e a, c b k • e b⟫_ℂ =
        if b = a then starRingEnd ℂ (c a j) * c a k else 0 := fun b => by
      rw [inner_smul_left, inner_smul_right, hortho a b]
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, Ne.symm hba]
    simp_rw [ht]; simp
  have hpars : ∀ x : Fin N → ℂ,
      ‖∑ k : Fin N, x k • w k‖ ^ 2 = ∑ a : Fin m, ‖∑ k : Fin N, x k * c a k‖ ^ 2 := fun x => by
    have hsum : ∑ k : Fin N, x k • w k = ∑ a : Fin m, (∑ k : Fin N, x k * c a k) • e a := by
      conv_lhs => arg 2; ext k; rw [hexp k, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
    rw [hsum, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_inner]
    have ht1 : ∀ a : Fin m,
        ⟪(∑ k : Fin N, x k * c a k) • e a, ∑ b : Fin m, (∑ k : Fin N, x k * c b k) • e b⟫_ℂ =
        ((‖∑ k : Fin N, x k * c a k‖ ^ 2 : ℝ) : ℂ) := fun a => by
      rw [inner_sum]
      have ht2 : ∀ b : Fin m,
          ⟪(∑ k : Fin N, x k * c a k) • e a, (∑ k : Fin N, x k * c b k) • e b⟫_ℂ =
          if b = a then ((‖∑ k : Fin N, x k * c a k‖ ^ 2 : ℝ) : ℂ) else 0 := fun b => by
        rw [inner_smul_left, inner_smul_right, hortho a b]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, mul_one]
          rw [Complex.conj_mul', Complex.ofReal_pow]
        · simp [hba, Ne.symm hba]
      simp_rw [ht2]; simp
    simp_rw [ht1]
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_re _
  exact ⟨m, e, c, hortho, hexp, hin, hpars⟩

private lemma sum_triple_swap {N m : ℕ} (A : Fin N → Fin N → ℂ) (g : Fin m → Fin N → ℂ) :
    ∑ j : Fin N, ∑ k : Fin N, A j k * (∑ a : Fin m, starRingEnd ℂ (g a j) * g a k) =
      ∑ a : Fin m, ∑ j : Fin N, ∑ k : Fin N, (starRingEnd ℂ (g a j) * g a k) * A j k := by
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Every `bandTensorState` belongs to the operator domain `(HfTensor 3).toPMap.domain`. -/
lemma bandTensorState_mem_HfTensor_domain {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    bandTensorState φ hφ_cd hφ_supp F G ∈ (HfTensor 3).toPMap.domain := by
  unfold bandTensorState
  refine Submodule.sum_mem _ fun k _ => ?_
  exact (liftConstOp_apply_lpSmulVec (Hf 3)
    ((memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k))
    ⟨fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1),
      (fockBandSplitEquiv_Hf_mem_and_apply (F k) (G k)).1⟩).1

private lemma inner_sum_lpSmulVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (f g : Fin N → Lp ℂ 2 (volume : Measure Vec3)) (u v : Fin N → H) :
    ⟪∑ j : Fin N, lpSmulVec (f j) (u j), ∑ k : Fin N, lpSmulVec (g k) (v k)⟫_ℂ =
      ∑ j : Fin N, ∑ k : Fin N, ⟪f j, g k⟫_ℂ * ⟪u j, v k⟫_ℂ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ => inner_lpSmulVec (f j) (g k) (u j) (v k)

private lemma inner_Hf_fockBandSplit_tmul
    (F₁ F₂ : (dGamma ballTransverseFreqOp).toPMap.domain)
    (G₁ G₂ : (dGamma outerTransverseFreqOp).toPMap.domain) :
    ⟪fockBandSplitEquiv.symm (tmulHilbert F₁.1 G₁.1),
      (Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F₂.1 G₂.1),
        (fockBandSplitEquiv_Hf_mem_and_apply F₂ G₂).1⟩⟫_ℂ =
    ⟪secondQuantIsometry ballInclField F₁.1,
      (dGamma bandFreqOp).toPMap ⟨secondQuantIsometry ballInclField F₂.1,
        (secondQuantIsometry_ballInclField_dGamma F₂).1⟩⟫_ℂ * ⟪G₁.1, G₂.1⟫_ℂ +
    ⟪F₁.1, F₂.1⟫_ℂ * ⟪G₁.1, (dGamma outerTransverseFreqOp).toPMap G₂⟫_ℂ := by
  have h1 : fockBandSplitEquiv (fockBandSplitEquiv.symm (tmulHilbert F₁.1 G₁.1)) =
      tmulHilbert F₁.1 G₁.1 := fockBandSplitEquiv.apply_symm_apply _
  have h2 := (fockBandSplitEquiv_Hf_mem_and_apply F₂ G₂).2
  calc ⟪fockBandSplitEquiv.symm (tmulHilbert F₁.1 G₁.1),
        (Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F₂.1 G₂.1),
          (fockBandSplitEquiv_Hf_mem_and_apply F₂ G₂).1⟩⟫_ℂ
      = ⟪fockBandSplitEquiv (fockBandSplitEquiv.symm (tmulHilbert F₁.1 G₁.1)),
          fockBandSplitEquiv ((Hf 3).toPMap ⟨fockBandSplitEquiv.symm (tmulHilbert F₂.1 G₂.1),
            (fockBandSplitEquiv_Hf_mem_and_apply F₂ G₂).1⟩)⟫_ℂ :=
          (fockBandSplitEquiv.inner_map_map _ _).symm
    _ = ⟪tmulHilbert F₁.1 G₁.1,
          tmulHilbert ((dGamma ballTransverseFreqOp).toPMap F₂) G₂.1 +
            tmulHilbert F₂.1 ((dGamma outerTransverseFreqOp).toPMap G₂)⟫_ℂ := by
          rw [h1, h2]
    _ = ⟪F₁.1, (dGamma ballTransverseFreqOp).toPMap F₂⟫_ℂ * ⟪G₁.1, G₂.1⟫_ℂ +
          ⟪F₁.1, F₂.1⟫_ℂ * ⟪G₁.1, (dGamma outerTransverseFreqOp).toPMap G₂⟫_ℂ := by
          rw [inner_add_right, inner_tmulHilbert, inner_tmulHilbert]
    _ = _ := by
          congr 2
          rw [← (secondQuantIsometry ballInclField).inner_map_map,
            ← (secondQuantIsometry_ballInclField_dGamma F₂).2]

private lemma lp_inner_smul_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c₁ c₂ : ℂ) (f₁ f₂ : Lp ℂ 2 (volume : Measure Vec3)) (u₁ u₂ : H) :
    ⟪c₁ • f₁, c₂ • f₂⟫_ℂ * ⟪u₁, u₂⟫_ℂ = (starRingEnd ℂ c₁ * c₂) * (⟪f₁, f₂⟫_ℂ * ⟪u₁, u₂⟫_ℂ) := by
  rw [inner_smul_left, inner_smul_right]; ring

private lemma mul_add_assoc_eq {a b c d e x : ℂ} (h : x = b * c + d * e) :
    a * x = a * b * c + a * d * e := by
  rw [h]; ring

private lemma inner_self_re_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma liftConstOp_apply_sum_lpSmulVec {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : SelfAdjointOperator K) {N : ℕ}
    (f : Fin N → Lp ℂ 2 (volume : Measure Vec3)) (u : Fin N → T.toPMap.domain)
    (hdom : (∑ k : Fin N, lpSmulVec (f k) (u k).1) ∈ (liftConstOp 3 T).toPMap.domain) :
    (liftConstOp 3 T).toPMap ⟨∑ k : Fin N, lpSmulVec (f k) (u k).1, hdom⟩ =
      ∑ k : Fin N, lpSmulVec (f k) (T.toPMap (u k)) := by
  have hsub : (⟨∑ k : Fin N, lpSmulVec (f k) (u k).1, hdom⟩ : (liftConstOp 3 T).toPMap.domain) =
      ∑ k : Fin N, ⟨lpSmulVec (f k) (u k).1, (liftConstOp_apply_lpSmulVec T (f k) (u k)).1⟩ := by
    apply Subtype.ext
    exact (AddSubmonoidClass.coe_finsetSum
      (fun k : Fin N => (⟨lpSmulVec (f k) (u k).1, (liftConstOp_apply_lpSmulVec T (f k) (u k)).1⟩ :
        (liftConstOp 3 T).toPMap.domain)) Finset.univ).symm
  exact (congrArg (liftConstOp 3 T).toPMap hsub).trans
    ((linearPMap_map_finsetSum (liftConstOp 3 T).toPMap Finset.univ _).trans
      (Finset.sum_congr rfl fun k _ => (liftConstOp_apply_lpSmulVec T (f k) (u k)).2))

private lemma HfTensor_form_eval_lpSmulVec_sum {N : ℕ}
    (φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (hdom : (∑ k : Fin N, lpSmulVec (φLp k) (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))) ∈
      (HfTensor 3).toPMap.domain)
    (hfdom : (∑ k : Fin N, lpSmulVec (φLp k) (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))) ∈
      ((HfTensor 3).form (HfTensor_bddBelow 3)).domain) :
    ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨_, hfdom⟩ =
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ *
            ⟪secondQuantIsometry ballInclField (F j).1,
              (dGamma bandFreqOp).toPMap ⟨secondQuantIsometry ballInclField (F k).1,
                (secondQuantIsometry_ballInclField_dGamma (F k)).1⟩⟫_ℂ *
            ⟪(G j).1, (G k).1⟫_ℂ).re +
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re := by
  have hev := (HfTensor 3).form_eval_domain (HfTensor_bddBelow 3) ⟨_, hdom⟩
  have harg : (⟨_, hfdom⟩ : ((HfTensor 3).form (HfTensor_bddBelow 3)).domain) =
      ⟨_, ((HfTensor 3).form_hasFormCore_domain (HfTensor_bddBelow 3)).le_domain hdom⟩ :=
    Subtype.ext rfl
  rw [harg, hev]
  let v : Fin N → (Hf 3).toPMap.domain := fun k =>
    ⟨fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1),
      (fockBandSplitEquiv_Hf_mem_and_apply (F k) (G k)).1⟩
  have hact : (HfTensor 3).toPMap ⟨_, hdom⟩ = ∑ k : Fin N, lpSmulVec (φLp k) ((Hf 3).toPMap (v k)) :=
    liftConstOp_apply_sum_lpSmulVec (Hf 3) φLp v hdom
  rw [hact]
  have hsum_in : ⟪∑ j : Fin N, lpSmulVec (φLp j) (fockBandSplitEquiv.symm (tmulHilbert (F j).1 (G j).1)),
        ∑ k : Fin N, lpSmulVec (φLp k) ((Hf 3).toPMap (v k))⟫_ℂ =
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ *
            ⟪secondQuantIsometry ballInclField (F j).1,
              (dGamma bandFreqOp).toPMap ⟨secondQuantIsometry ballInclField (F k).1,
                (secondQuantIsometry_ballInclField_dGamma (F k)).1⟩⟫_ℂ *
            ⟪(G j).1, (G k).1⟫_ℂ) +
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ) := by
    rw [inner_sum_lpSmulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact mul_add_assoc_eq (inner_Hf_fockBandSplit_tmul (F j) (F k) (G j) (G k))
  exact (congrArg Complex.re hsum_in).trans (Complex.add_re _ _)

/-- Exact splitting of `((HfTensor 3).form _).eval Ψ` on `bandTensorState` into
the ball energy `dΓ(ω_{<π}) ⊗ 1` (pushed forward by `Γ(ι)`) plus the outer energy `1 ⊗ dΓ(ω_{≥π})`. -/
theorem HfTensor_form_eval_bandTensorState {n_e : ℝ} {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    let φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3) :=
      fun k => (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)
    ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩ =
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ *
            ⟪secondQuantIsometry ballInclField (F j).1,
              (dGamma bandFreqOp).toPMap ⟨secondQuantIsometry ballInclField (F k).1,
                (secondQuantIsometry_ballInclField_dGamma (F k)).1⟩⟫_ℂ *
            ⟪(G j).1, (G k).1⟫_ℂ).re +
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re :=
  HfTensor_form_eval_lpSmulVec_sum
    (fun k => (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)) F G
    (bandTensorState_mem_HfTensor_domain φ hφ_cd hφ_supp F G)
    (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2

/-- Nonnegativity of the outer photon energy `1 ⊗ dΓ(ω_{≥π})` on `bandTensorState`, proved via
finite-dimensional Gram–Schmidt orthonormalization on the `(x, F)` factor. -/
lemma bandOuterEnergy_nonneg {N : ℕ}
    (φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    0 ≤ (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re := by
  let w : Fin N → Lp (FockSpace BallTransverse) 2 (volume : Measure Vec3) :=
    fun k => lpSmulVec (φLp k) (F k).1
  obtain ⟨m, _, c, _, _, hw_in, _⟩ := finset_orthonormal_expansion w
  have hw_fac : ∀ j k : Fin N,
      ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ = ∑ a : Fin m, starRingEnd ℂ (c a j) * c a k := fun j k => by
    rw [← inner_lpSmulVec]; exact hw_in j k
  let η : Fin m → (dGamma outerTransverseFreqOp).toPMap.domain := fun a =>
    ∑ k : Fin N, c a k • G k
  have hrew : ∑ j : Fin N, ∑ k : Fin N,
        ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
          ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ =
      ∑ a : Fin m, ⟪(η a).1, (dGamma outerTransverseFreqOp).toPMap (η a)⟫_ℂ := by
    have h1 : ∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ =
        ∑ j : Fin N, ∑ k : Fin N,
          ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ *
            (∑ a : Fin m, starRingEnd ℂ (c a j) * c a k) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hw_fac j k, mul_comm]
    rw [h1, sum_triple_swap]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hη_coe : (η a).1 = ∑ j : Fin N, c a j • (G j).1 := by
      simp [η, AddSubmonoidClass.coe_finsetSum]
    have hη_op : (dGamma outerTransverseFreqOp).toPMap (η a) =
        ∑ k : Fin N, c a k • (dGamma outerTransverseFreqOp).toPMap (G k) := by
      dsimp only [η]
      rw [linearPMap_map_finsetSum]
      refine Finset.sum_congr rfl fun k _ => (dGamma outerTransverseFreqOp).toPMap.map_smul _ (G k)
    rw [hη_coe, hη_op, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
  rw [hrew, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  have hnn := (dGamma_isSemiboundedBelow_zero outerTransverseFreqOp
    outerTransverseFreqOp_isSemiboundedBelow_zero).2 (η a)
  rwa [zero_mul] at hnn

/-! #### Paper I Lemma 8.1 (`lem:Qform`): abstract-core and concrete-`formInf` versions -/

private lemma lpSmulVec_sum_norm_sq_decomp {N m : ℕ}
    (φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (φaLp : Fin m → Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (g : Fin m → Fin N → ℂ)
    (hG_in : ∀ j k : Fin N, ⟪(G j).1, (G k).1⟫_ℂ = ∑ a : Fin m, starRingEnd ℂ (g a j) * g a k)
    (hφaLp_eq : ∀ a k, φaLp a k = g a k • φLp k) :
    ‖∑ k : Fin N, lpSmulVec (φLp k) (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))‖ ^ 2 =
      ∑ a : Fin m, ‖∑ k : Fin N, lpSmulVec (φaLp a k) (secondQuantIsometry ballInclField (F k).1)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  have hlhs : ⟪∑ j : Fin N, lpSmulVec (φLp j) (fockBandSplitEquiv.symm (tmulHilbert (F j).1 (G j).1)),
        ∑ k : Fin N, lpSmulVec (φLp k) (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))⟫_ℂ =
      ∑ j : Fin N, ∑ k : Fin N,
        (⟪φLp j, φLp k⟫_ℂ * ⟪secondQuantIsometry ballInclField (F j).1, secondQuantIsometry ballInclField (F k).1⟫_ℂ) *
          (∑ a : Fin m, starRingEnd ℂ (g a j) * g a k) := by
    rw [inner_sum_lpSmulVec]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fockBandSplitEquiv.symm.inner_map_map, inner_tmulHilbert,
      ← (secondQuantIsometry ballInclField).inner_map_map, hG_in j k, ← mul_assoc]
  have hrhs : ∑ a : Fin m,
        ⟪∑ j : Fin N, lpSmulVec (φaLp a j) (secondQuantIsometry ballInclField (F j).1),
          ∑ k : Fin N, lpSmulVec (φaLp a k) (secondQuantIsometry ballInclField (F k).1)⟫_ℂ =
      ∑ a : Fin m, ∑ j : Fin N, ∑ k : Fin N,
        (starRingEnd ℂ (g a j) * g a k) *
          (⟪φLp j, φLp k⟫_ℂ * ⟪secondQuantIsometry ballInclField (F j).1, secondQuantIsometry ballInclField (F k).1⟫_ℂ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum_lpSmulVec]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hφaLp_eq a j, hφaLp_eq a k]
    exact lp_inner_smul_mul _ _ _ _ _ _
  have hinner : ⟪∑ j : Fin N, lpSmulVec (φLp j) (fockBandSplitEquiv.symm (tmulHilbert (F j).1 (G j).1)),
        ∑ k : Fin N, lpSmulVec (φLp k) (fockBandSplitEquiv.symm (tmulHilbert (F k).1 (G k).1))⟫_ℂ =
      ∑ a : Fin m,
        ⟪∑ j : Fin N, lpSmulVec (φaLp a j) (secondQuantIsometry ballInclField (F j).1),
          ∑ k : Fin N, lpSmulVec (φaLp a k) (secondQuantIsometry ballInclField (F k).1)⟫_ℂ :=
    hlhs.trans ((sum_triple_swap
      (fun j k => ⟪φLp j, φLp k⟫_ℂ *
        ⟪secondQuantIsometry ballInclField (F j).1, secondQuantIsometry ballInclField (F k).1⟫_ℂ) g).trans hrhs.symm)
  exact (congrArg Complex.re hinner).trans ((Complex.re_sum _ _).trans
    (Finset.sum_congr rfl fun a _ => inner_self_re_eq_norm_sq _))

private lemma lpSmulVec_sum_Qball_decomp {N m : ℕ}
    (φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (φaLp : Fin m → Fin N → Lp ℂ 2 (volume : Measure Vec3))
    (Fb : Fin N → (dGamma bandFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain)
    (g : Fin m → Fin N → ℂ)
    (hG_in : ∀ j k : Fin N, ⟪(G j).1, (G k).1⟫_ℂ = ∑ a : Fin m, starRingEnd ℂ (g a j) * g a k)
    (hφaLp_eq : ∀ a k, φaLp a k = g a k • φLp k)
    (hdom_a : ∀ a : Fin m, (∑ k : Fin N, lpSmulVec (φaLp a k) (Fb k).1) ∈
      (liftConstOp 3 (dGamma bandFreqOp)).toPMap.domain) :
    (∑ j : Fin N, ∑ k : Fin N,
        ⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ * ⟪(G j).1, (G k).1⟫_ℂ).re =
      ∑ a : Fin m, (⟪∑ j : Fin N, lpSmulVec (φaLp a j) (Fb j).1,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨∑ k : Fin N, lpSmulVec (φaLp a k) (Fb k).1, hdom_a a⟩⟫_ℂ).re := by
  rw [← Complex.re_sum]
  congr 1
  have hlhs : ∑ j : Fin N, ∑ k : Fin N,
        ⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ * ⟪(G j).1, (G k).1⟫_ℂ =
      ∑ j : Fin N, ∑ k : Fin N,
        (⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ) *
          (∑ a : Fin m, starRingEnd ℂ (g a j) * g a k) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hG_in j k]
  refine hlhs.trans ((sum_triple_swap
    (fun j k => ⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ) g).trans ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  have hact_a := liftConstOp_apply_sum_lpSmulVec (dGamma bandFreqOp) (φaLp a) Fb (hdom_a a)
  have hinner_a : ⟪∑ j : Fin N, lpSmulVec (φaLp a j) (Fb j).1,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨∑ k : Fin N, lpSmulVec (φaLp a k) (Fb k).1, hdom_a a⟩⟫_ℂ =
      ∑ j : Fin N, ∑ k : Fin N,
        (starRingEnd ℂ (g a j) * g a k) *
          (⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ) := by
    refine (congrArg (⟪∑ j : Fin N, lpSmulVec (φaLp a j) (Fb j).1, ·⟫_ℂ) hact_a).trans ?_
    refine (inner_sum_lpSmulVec (φaLp a) (φaLp a) (fun j => (Fb j).1)
      (fun k => (dGamma bandFreqOp).toPMap (Fb k))).trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    exact (congrArg (· * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ)
      (congrArg₂ (⟪·, ·⟫_ℂ) (hφaLp_eq a j) (hφaLp_eq a k))).trans
      (lp_inner_smul_mul _ _ _ _ _ _)
  exact hinner_a.symm

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — General Box-Bound Form with Bounded Potential `V_ext`**:
if `E_0 : ℝ` lower-bounds the scalar-fiber box quadratic form
`∫_q ((c/2) ‖(p - e A_q) ψ_q‖² + ∫_x V_ext(x, q) |ψ_q(x)|² dx) dμ(q) + κ² Re ⟨Φ, (I ⊗ dΓ(ω_{<π})) Φ⟩`
on every localized scalar-fiber tensor state `Φ = bandScalarTensorState ψ hψ_cd hψ_supp Fb`,
then for every full-Fock localized tensor state `Ψ = bandTensorState φ hφ_cd hφ_supp F G`,
`E_0 ‖Ψ‖² ≤ fullForm(Ψ) + ∫_x ∫_q V_ext(x, q) ‖Ψ_q(x)‖² dμ(q) dx`. -/
theorem paperI_lemma_8_1_qform_of_box_bound_with_weight {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ)
    (V_ext : Vec3 → QSpace ι → ℝ)
    (hV_meas : AEStronglyMeasurable (Function.uncurry V_ext) ((volume : Measure Vec3).prod (qMeasure ι)))
    {M : ℝ} (hV_bdd : ∀ x q, |V_ext x q| ≤ M)
    (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        κ ^ 2 * (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι, V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume := by
  -- Step 1: Orthonormalize `S_G = span {(G k).1} ≤ FockSpace OuterTransverse`.
  obtain ⟨m, _, g, _, _, hG_in, hparseval_S⟩ :=
    finset_orthonormal_expansion (fun k : Fin N => (G k).1)
  -- Step 2: Define the `m` scalar-fiber states `Φ_a = bandScalarTensorState (φ_a a) ... Fb`.
  let φ_a : Fin m → Fin N → (Vec3 → ℂ) := fun a k x => g a k * φ k x
  have hφa_cd : ∀ a k, ContDiff ℝ 1 (φ_a a k) := fun a k => contDiff_const.mul (hφ_cd k)
  have hφa_supp : ∀ a k, Function.support (φ_a a k) ⊆ closedCenteredCube n_e := fun a k x hx => by
    apply hφ_supp k
    intro h0; exact hx (by simp [φ_a, h0])
  let Fb : Fin N → (dGamma bandFreqOp).toPMap.domain := fun k =>
    ⟨secondQuantIsometry ballInclField (F k).1, (secondQuantIsometry_ballInclField_dGamma (F k)).1⟩
  let φLp : Fin N → Lp ℂ 2 (volume : Measure Vec3) :=
    fun k => (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).toLp (φ k)
  let φaLp : Fin m → Fin N → Lp ℂ 2 (volume : Measure Vec3) :=
    fun a k => (memLp_of_contDiff_support_subset_cube (hφa_cd a k) (hφa_supp a k)).toLp (φ_a a k)
  have hφaLp_eq : ∀ a k, φaLp a k = g a k • φLp k := fun a k => by
    apply Lp.ext
    filter_upwards [(memLp_of_contDiff_support_subset_cube (hφa_cd a k) (hφa_supp a k)).coeFn_toLp,
      Lp.coeFn_smul (g a k) (φLp k),
      (memLp_of_contDiff_support_subset_cube (hφ_cd k) (hφ_supp k)).coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, h2, h3]
  -- Step 3: Exact Parseval identities for fibers and kinetic fibers.
  have hfiber_sq : ∀ q x, ‖bandTensorFiber b hb φ F G q x‖ ^ 2 =
      ∑ a : Fin m, ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 := fun q x => by
    unfold bandTensorFiber bandScalarFiber
    rw [hparseval_S]
    refine Finset.sum_congr rfl fun a _ => congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only [φ_a, Fb]; ring
  have hkin_sq : ∀ μ q x, ‖bandTensorKinFiber b hb n_e hn e μ φ F G q x‖ ^ 2 =
      ∑ a : Fin m, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 := fun μ q x => by
    unfold bandTensorKinFiber bandScalarKinFiber
    rw [hparseval_S]
    refine Finset.sum_congr rfl fun a _ => congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun k _ => ?_)
    have hfd : fderiv ℝ (φ_a a k) x (stdBasis μ) = g a k * fderiv ℝ (φ k) x (stdBasis μ) := by
      have h1 := ((hasFDerivAt_const (g a k) x).mul
        ((hφ_cd k).differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ ((fun _ : Vec3 => g a k) * φ k) x (stdBasis μ) = _
      rw [h1]
      simp [smul_eq_mul]
    rw [hfd]; dsimp only [φ_a, Fb]; ring
  -- Step 4 & Step 5: Norm and ball field energy decompositions.
  have hnorm_eq : ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 =
      ∑ a : Fin m, ‖bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb‖ ^ 2 :=
    lpSmulVec_sum_norm_sq_decomp φLp φaLp F G g hG_in hφaLp_eq
  have hQball_eq :
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ * ⟪(G j).1, (G k).1⟫_ℂ).re =
      ∑ a : Fin m, (⟪bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
        (liftConstOp 3 (dGamma bandFreqOp)).toPMap
          ⟨bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
            (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1⟩⟫_ℂ).re :=
    lpSmulVec_sum_Qball_decomp φLp φaLp Fb G g hG_in hφaLp_eq
      (fun a => (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1)
  -- Step 6: Kinetic + potential decomposition across `a : Fin m` via Parseval + dominated integrability.
  have hkin_pot_eq :
      (fullKineticForm bandCouplingData c e hc).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ +
        ∫ x : Vec3, (∫ q : QSpace ι, V_ext x q * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume =
      ∑ a : Fin m, ∫ q : QSpace ι,
        ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 ∂volume +
          ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι := by
    rw [paperI_lemma_8_1_step_iv_with_weight b hb n_e hn hc e φ hφ_cd hφ_supp F G V_ext hV_meas hV_bdd]
    have hmeas_sc_f : ∀ a : Fin m, AEStronglyMeasurable
        (fun p : Vec3 × QSpace ι => ‖bandScalarFiber b hb (φ_a a) Fb p.2 p.1‖ ^ 2)
        ((volume : Measure Vec3).prod (qMeasure ι)) := fun a => by
      refine ((aestronglyMeasurable_finsetSum (Finset.univ : Finset (Fin N)) _ fun k _ => ?_).norm).pow 2
      have h1 : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => φ_a a k p.1)
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        ((hφa_cd a k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have h2 : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
          (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) p.2)
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact h1.mul h2
    have hmeas_sc_k : ∀ (a : Fin m) (μ : Fin 3), AEStronglyMeasurable
        (fun p : Vec3 × QSpace ι => ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb p.2 p.1‖ ^ 2)
        ((volume : Measure Vec3).prod (qMeasure ι)) := fun a μ => by
      refine ((aestronglyMeasurable_finsetSum (Finset.univ : Finset (Fin N)) _ fun k _ => ?_).norm).pow 2
      have hd : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => (-Complex.I) * fderiv ℝ (φ_a a k) p.1 (stdBasis μ))
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        (continuous_const.mul (((hφa_cd a k).continuous_fderiv (by simp)).clm_apply
          continuous_const)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hA : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => ((bandExtField b n_e hn p.2 p.1 μ : ℝ) : ℂ))
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).comp_aestronglyMeasurable
          (aestronglyMeasurable_bandExtField b n_e hn)
      have hφm : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => φ_a a k p.1)
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        ((hφa_cd a k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hu : AEStronglyMeasurable (fun p : Vec3 × QSpace ι =>
          (wisEquiv ballFieldConj b hb (Fb k).1 : QSpace ι → ℂ) p.2)
          ((volume : Measure Vec3).prod (qMeasure ι)) :=
        (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (hd.sub ((aestronglyMeasurable_const.mul hA).mul hφm)).mul hu
    have hint_k_prod : ∀ (a : Fin m) (μ : Fin 3), Integrable
        (fun p : Vec3 × QSpace ι => ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb p.2 p.1‖ ^ 2)
        ((volume : Measure Vec3).prod (qMeasure ι)) := fun a μ => by
      refine (integrable_norm_sq_bandTensorKinFiber b hb n_e hn e μ φ hφ_cd hφ_supp F G).mono'
        (hmeas_sc_k a μ) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hkin_sq μ p.2 p.1]
      exact Finset.single_le_sum (f := fun a' : Fin m => ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a') Fb p.2 p.1‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hint_f_prod : ∀ a : Fin m, Integrable
        (fun p : Vec3 × QSpace ι => V_ext p.1 p.2 * ‖bandScalarFiber b hb (φ_a a) Fb p.2 p.1‖ ^ 2)
        ((volume : Measure Vec3).prod (qMeasure ι)) := fun a => by
      refine ((integrable_norm_sq_bandTensorFiber b hb φ hφ_cd hφ_supp F G).const_mul M).mono'
        (hV_meas.mul (hmeas_sc_f a)) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖bandScalarFiber b hb (φ_a a) Fb p.2 p.1‖)]
      have hle : ‖bandScalarFiber b hb (φ_a a) Fb p.2 p.1‖ ^ 2 ≤ ‖bandTensorFiber b hb φ F G p.2 p.1‖ ^ 2 := by
        rw [hfiber_sq p.2 p.1]
        exact Finset.single_le_sum (f := fun a' : Fin m => ‖bandScalarFiber b hb (φ_a a') Fb p.2 p.1‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      exact mul_le_mul (hV_bdd p.1 p.2) hle (sq_nonneg _) ((abs_nonneg (V_ext p.1 p.2)).trans (hV_bdd p.1 p.2))
    have hint_q_a : ∀ a : Fin m, Integrable (fun q : QSpace ι =>
        (c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 ∂volume +
          ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 ∂volume) (qMeasure ι) := fun a =>
      ((integrable_finsetSum Finset.univ fun μ _ =>
        ((hint_k_prod a μ).integral_norm_prod_right).congr
          (ae_of_all _ fun q => integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _)))).const_mul (c / 2)).add
        (hint_f_prod a).integral_prod_right
    rw [← integral_finsetSum Finset.univ fun a _ => hint_q_a a]
    have hae_k : ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ (a : Fin m) (μ : Fin 3),
        Integrable (fun x : Vec3 => ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2) volume := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro μ
      exact (hint_k_prod a μ).prod_left_ae
    have hae_f : ∀ᵐ q : QSpace ι ∂qMeasure ι, ∀ a : Fin m,
        Integrable (fun x : Vec3 => V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2) volume := by
      rw [ae_all_iff]; intro a
      exact (hint_f_prod a).prod_left_ae
    refine integral_congr_ae ?_
    filter_upwards [hae_k, hae_f] with q hqk hqf
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← integral_finsetSum Finset.univ fun a _ => hqk a μ]
      exact integral_congr_ae (ae_of_all _ fun x => hkin_sq μ q x)
    · rw [← integral_finsetSum Finset.univ fun a _ => hqf a]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hfiber_sq q x, Finset.mul_sum]
  -- Step 7: Combine `fullForm_eval`, `HfTensor_form_eval_bandTensorState`, `bandOuterEnergy_nonneg`, and `hE₀`.
  have hff_split : (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ =
      (fullKineticForm bandCouplingData c e hc).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G⟩ +
        κ ^ 2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
          ⟨bandTensorState φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩ := by
    rw [fullForm_eval, fullKineticForm_eval]; rfl
  have hHf : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩ =
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(Fb j).1, (dGamma bandFreqOp).toPMap (Fb k)⟫_ℂ *
            ⟪(G j).1, (G k).1⟫_ℂ).re +
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re :=
    HfTensor_form_eval_bandTensorState φ hφ_cd hφ_supp F G
  have hκ_Hf : κ ^ 2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩ =
      κ ^ 2 * (∑ a : Fin m, (⟪bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
            (liftConstOp 3 (dGamma bandFreqOp)).toPMap
              ⟨bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
                (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1⟩⟫_ℂ).re) +
      κ ^ 2 * (∑ j : Fin N, ∑ k : Fin N,
          ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
            ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re := by
    exact (congrArg (κ ^ 2 * ·) hHf).trans
      ((mul_add _ _ _).trans (congrArg (· + _) (congrArg (κ ^ 2 * ·) hQball_eq)))
  have houter_nn : 0 ≤ κ ^ 2 * (∑ j : Fin N, ∑ k : Fin N,
      ⟪φLp j, φLp k⟫_ℂ * ⟪(F j).1, (F k).1⟫_ℂ *
        ⟪(G j).1, (dGamma outerTransverseFreqOp).toPMap (G k)⟫_ℂ).re :=
    mul_nonneg (sq_nonneg κ) (bandOuterEnergy_nonneg φLp F G)
  have hsum_le : ∑ a : Fin m, E₀ * ‖bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb‖ ^ 2 ≤
      ∑ a : Fin m,
        (∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
          κ ^ 2 * (⟪bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
            (liftConstOp 3 (dGamma bandFreqOp)).toPMap
              ⟨bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
                (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1⟩⟫_ℂ).re) :=
    Finset.sum_le_sum fun a _ => hE₀ (φ_a a) (hφa_cd a) (hφa_supp a) Fb
  have hsum_rhs : ∑ a : Fin m,
        (∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
          κ ^ 2 * (⟪bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
            (liftConstOp 3 (dGamma bandFreqOp)).toPMap
              ⟨bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
                (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1⟩⟫_ℂ).re) =
      (∑ a : Fin m, ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ (φ_a a) Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3, V_ext x q * ‖bandScalarFiber b hb (φ_a a) Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι) +
      κ ^ 2 * (∑ a : Fin m, (⟪bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
            (liftConstOp 3 (dGamma bandFreqOp)).toPMap
              ⟨bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb,
                (bandScalarTensorState_mem_bandBoxDomain (φ_a a) (hφa_cd a) (hφa_supp a) Fb).2.1⟩⟫_ℂ).re) :=
    (Finset.sum_add_distrib).trans (congrArg (_ + ·) (Finset.mul_sum _ _ _).symm)
  have hE_lhs : E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 =
      ∑ a : Fin m, E₀ * ‖bandScalarTensorState (φ_a a) (hφa_cd a) (hφa_supp a) Fb‖ ^ 2 :=
    (congrArg (E₀ * ·) hnorm_eq).trans (Finset.mul_sum _ _ _)
  linarith only [hff_split, hκ_Hf, hkin_pot_eq, houter_nn, hsum_le, hsum_rhs, hE_lhs]

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Box-Bound Form with Box-Supported Field Functional `W(x, A_q)`**
on an enlarged cube `closedCenteredCube n'_e` (`0 < n_e ≤ n'_e`). -/
theorem paperI_lemma_8_1_qform_of_box_bound_box_potential {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e n'_e : ℝ} (hn : 0 < n_e) (hle : n_e ≤ n'_e)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ)
    (W : Vec3 → C(closedCenteredCube n'_e, Vec3) → ℝ)
    (hW_meas : AEStronglyMeasurable
      (fun p : Vec3 × QSpace ι =>
        W p.1 ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
          QSpace ι → C(closedCenteredCube n'_e, Vec3)) p.2))
      ((volume : Measure Vec3).prod (qMeasure ι)))
    {M : ℝ} (hW_bdd : ∀ x a, |W x a| ≤ M)
    (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
                QSpace ι → C(closedCenteredCube n'_e, Vec3)) q) *
                ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        κ ^ 2 * (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι,
          W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
            QSpace ι → C(closedCenteredCube n'_e, Vec3)) q) *
            ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume :=
  paperI_lemma_8_1_qform_of_box_bound_with_weight b hb n_e hn hc hκ e
    (fun x q => W x ((bandContField b n'_e (lt_of_lt_of_le hn hle) :
      QSpace ι → C(closedCenteredCube n'_e, Vec3)) q))
    hW_meas (fun x _q => hW_bdd x _) E₀ hE₀ φ hφ_cd hφ_supp F G

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Box-Bound Form with Bounded Borel Local Potential `V(x, A_q(x))`**. -/
theorem paperI_lemma_8_1_qform_of_box_bound_local_potential {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ)
    (V : Vec3 → Vec3 → ℝ)
    (hV_meas : Measurable (Function.uncurry V))
    {M : ℝ} (hV_bdd : ∀ x a, |V x a| ≤ M)
    (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
              ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ ψ Fb q x‖ ^ 2 ∂volume +
            ∫ x : Vec3,
              V x (bandExtField b n_e hn q x) * ‖bandScalarFiber b hb ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        κ ^ 2 * (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ +
      ∫ x : Vec3, (∫ q : QSpace ι,
          V x (bandExtField b n_e hn q x) * ‖bandTensorFiber b hb φ F G q x‖ ^ 2 ∂qMeasure ι) ∂volume := by
  have hpair : AEMeasurable (fun p : Vec3 × QSpace ι => (p.1, bandExtField b n_e hn p.2 p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    measurable_fst.aemeasurable.prodMk (aestronglyMeasurable_bandExtField b n_e hn).aemeasurable
  have hcomp : AEStronglyMeasurable (fun p : Vec3 × QSpace ι => V p.1 (bandExtField b n_e hn p.2 p.1))
      ((volume : Measure Vec3).prod (qMeasure ι)) :=
    (hV_meas.comp_aemeasurable hpair).aestronglyMeasurable
  exact paperI_lemma_8_1_qform_of_box_bound_with_weight b hb n_e hn hc hκ e
    (fun x q => V x (bandExtField b n_e hn q x)) hcomp (fun x _q => hV_bdd x _) E₀ hE₀
    φ hφ_cd hφ_supp F G

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Abstract Box-Bound Form (`V_ext = 0`)**. -/
theorem paperI_lemma_8_1_qform_of_box_bound {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ)
    (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn e μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        κ ^ 2 * (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ := by
  have h := paperI_lemma_8_1_qform_of_box_bound_with_weight b hb n_e hn hc hκ e
    (fun _ _ => 0) aestronglyMeasurable_const (M := 0) (fun _ _ => by simp) E₀
    (fun ψ hψ_cd hψ_supp Fb => by simpa only [zero_mul, integral_zero, add_zero] using hE₀ ψ hψ_cd hψ_supp Fb)
    φ hφ_cd hφ_supp F G
  simpa only [zero_mul, integral_zero, add_zero] using h

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Abstract Box-Bound Form (`+e` sign `p + e A_π`, `κ = 1`)**. -/
theorem paperI_lemma_8_1_qform_of_box_bound_add {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ)
    (E₀ : ℝ)
    (hE₀ : ∀ {N' : ℕ} (ψ : Fin N' → (Vec3 → ℂ))
      (hψ_cd : ∀ k : Fin N', ContDiff ℝ 1 (ψ k))
      (hψ_supp : ∀ k : Fin N', Function.support (ψ k) ⊆ closedCenteredCube n_e)
      (Fb : Fin N' → (dGamma bandFreqOp).toPMap.domain),
      E₀ * ‖bandScalarTensorState ψ hψ_cd hψ_supp Fb‖ ^ 2 ≤
        ∫ q : QSpace ι,
          ((c / 2) * ∑ μ : Fin 3,
            ∫ x : Vec3, ‖bandScalarKinFiber b hb n_e hn (-e) μ ψ Fb q x‖ ^ 2 ∂volume) ∂qMeasure ι +
        (⟪bandScalarTensorState ψ hψ_cd hψ_supp Fb,
          (liftConstOp 3 (dGamma bandFreqOp)).toPMap
            ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
              (bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb).2.1⟩⟫_ℂ).re)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    E₀ * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c (-e) 1 hc one_pos).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ :=
  paperI_lemma_8_1_qform_of_box_bound b hb n_e hn hc one_pos (-e) E₀
    (fun ψ hψ_cd hψ_supp Fb => by simpa only [one_pow, one_mul] using hE₀ ψ hψ_cd hψ_supp Fb)
    φ hφ_cd hφ_supp F G

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Concrete `formInf` Lower Bound**:
for every localized tensor core state `Ψ = bandTensorState φ hφ_cd hφ_supp F G`,
`inf σ(h^∞_{n_e}) ‖Ψ‖² ≤ fullForm(Ψ)` (independent of any choice of `J`-real basis). -/
theorem paperI_lemma_8_1_qform (n_e : ℝ) (hn : 0 < n_e) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (e : ℝ)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    (bandBoxQSpaceForm n_e c e κ hc hκ).formInf * ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c e κ hc hκ).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ := by
  obtain ⟨ι, b, hb⟩ := exists_ballField_real_hilbertBasis
  refine paperI_lemma_8_1_qform_of_box_bound b hb n_e hn hc hκ e
    (bandBoxQSpaceForm n_e c e κ hc hκ).formInf (fun ψ hψ_cd hψ_supp Fb => ?_)
    φ hφ_cd hφ_supp F G
  rw [← bandBoxQSpaceForm_eval_bandScalarTensorState b hb n_e hn hc hκ e ψ hψ_cd hψ_supp Fb]
  exact semiboundedForm_formInf_mul_norm_sq_le (bandBoxQSpaceForm n_e c e κ hc hκ)
    ⟨bandScalarTensorState ψ hψ_cd hψ_supp Fb,
      bandScalarTensorState_mem_bandBoxDomain ψ hψ_cd hψ_supp Fb⟩

/-- **Paper I, Lemma 8.1 (`lem:Qform`) — Concrete `formInf` Lower Bound (`+e` sign `p + e A_π`, `κ = 1`)**. -/
theorem paperI_lemma_8_1_qform_add (n_e : ℝ) (hn : 0 < n_e) {c : ℝ} (hc : 0 < c) (e : ℝ)
    {N : ℕ}
    (φ : Fin N → (Vec3 → ℂ))
    (hφ_cd : ∀ k : Fin N, ContDiff ℝ 1 (φ k))
    (hφ_supp : ∀ k : Fin N, Function.support (φ k) ⊆ closedCenteredCube n_e)
    (F : Fin N → (dGamma ballTransverseFreqOp).toPMap.domain)
    (G : Fin N → (dGamma outerTransverseFreqOp).toPMap.domain) :
    (bandBoxQSpaceForm n_e c (-e) 1 hc one_pos).formInf *
        ‖bandTensorState φ hφ_cd hφ_supp F G‖ ^ 2 ≤
      (fullForm bandCouplingData c (-e) 1 hc one_pos).eval
        ⟨bandTensorState φ hφ_cd hφ_supp F G,
          ⟨bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G,
            (bandTensorState_mem_fullFormDomain φ hφ_cd hφ_supp F G).2⟩⟩ :=
  paperI_lemma_8_1_qform n_e hn hc one_pos (-e) φ hφ_cd hφ_supp F G

end LemmaQForm

end PauliFierzUV.PaperI

