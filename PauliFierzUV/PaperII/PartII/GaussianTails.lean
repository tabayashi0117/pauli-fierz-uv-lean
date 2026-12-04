import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PauliFierzUV.Foundations.Gaussian.QSpace
import PauliFierzUV.PaperII.PartII.SoftMinAgmon

/-!
# Paper II, Part II: Sub-Gaussian Quadratic Forms and Gaussian Tails (Lemma 7.4)

This file formalizes Steps 2 and 3 of Lemma 7.4 (`lem:tail`, Appendix B) of Paper II
(`arXiv:2610.34125`):

1. **1D Gaussian MGF identities** on `stdGauss1D = gaussianReal 0 1`:
   - `∫ exp(a x) dγ₁ = exp(a² / 2)` for all `a : ℝ`,
   - `∫ exp(c x²) dγ₁ = (√(1 - 2 c))⁻¹` for all `c < 1 / 2`.
2. **1D sub-Gaussian second moment**: if `∫ exp(t X) dμ ≤ exp(t² σ² / 2)` for all `t : ℝ`,
   then `X²` is integrable and `∫ X² dμ ≤ σ²`.
3. **Orthogonal invariance and Hubbard–Stratonovich identity** on `qMeasure (Fin M)`:
   - `qMeasure (Fin M)` has density `∏ i, gaussianPDF 0 1 (x i)` with respect to Lebesgue measure
     and is invariant under every orthogonal change of basis.
   - `exp(s ∑ m, x_m²) = ∫ exp(√(2 s) ∑ m, ξ_m x_m) dγ_M(ξ)` for all `s ≥ 0`.
   - `∫ exp(s ⟨ξ, Γ ξ⟩) dγ_M(ξ) = (√det(1 - 2 s Γ))⁻¹` for real symmetric `Γ` with
     `2 s λ_i(Γ) < 1`.
4. **Lemma 7.4 (`lem:tail`), Steps 2 & 3**:
   - Finite-rank quadratic form `W = ∑_{m : Fin M} X_m²` under sub-Gaussian linear MGF domination:
     `∫ exp(s W) dμ ≤ (√det(1 - 2 s Γ))⁻¹ ≤ exp(s tr Γ / (1 - 2 s N))`,
     `∫ W dμ ≤ tr Γ`, `μ.real {b² < W} ≤ exp(-(b² - 2 tr Γ) / (4 N))`, and
     `∫ (W - b²)₊ dμ ≤ 4 N exp(-(b² - 2 tr Γ) / (4 N))`.
   - Countable quadratic form `W = ∑' m : ℕ, X_m²` via monotone convergence in `ℝ≥0∞`, giving
     almost-sure finiteness, the exponential MGF bound, `∫ W dμ ≤ T`, and the exact Chernoff
     tail and excess-integral bounds.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Matrix
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Gaussian

/-! ### 1. 1D Standard Gaussian MGF Identities -/

/-- Real exponential MGF of the standard 1D Gaussian `stdGauss1D = gaussianReal 0 1`:
`∫ exp(a x) dγ₁ = exp(a² / 2)`. -/
theorem integral_exp_mul_stdGauss1D (a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x) ∂stdGauss1D = Real.exp (a ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) a
  simpa [mgf, stdGauss1D] using h

/-- `ENNReal` (`lintegral`) exponential MGF of `stdGauss1D`:
`∫⁻ ofReal (exp(a x)) dγ₁ = ofReal (exp(a² / 2))`. -/
theorem lintegral_exp_mul_stdGauss1D (a : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x)) ∂stdGauss1D =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_stdGauss1D]

/-- Integrability of `exp(c x²)` against `stdGauss1D` for `c < 1 / 2`. -/
lemma integrable_exp_mul_sq_stdGauss1D {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) stdGauss1D := by
  have hb : 0 < 1 / 2 - c := by linarith
  have hpdf_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2)) volume := by
    have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2)) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
      ext x
      rw [stdGauss1D_pdf, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  let g : ℝ → ℝ≥0 := fun x => Real.toNNReal (gaussianPDFReal 0 1 x)
  have hg_eq : gaussianPDF 0 1 = fun x => (g x : ℝ≥0∞) := by
    ext x; simp [g, gaussianPDF, ENNReal.ofReal]
  rw [stdGauss1D, gaussianReal_of_var_ne_zero _ one_ne_zero, hg_eq]
  rw [integrable_withDensity_iff_integrable_smul₀ (by fun_prop : AEMeasurable g volume)]
  refine hpdf_int.congr (ae_of_all _ fun x => ?_)
  simp [g, NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x)]

/-- Quadratic exponential MGF of `stdGauss1D`: for `c < 1 / 2`,
`∫ exp(c x²) dγ₁ = (√(1 - 2 c))⁻¹`. -/
theorem integral_exp_mul_sq_stdGauss1D {c : ℝ} (hc : c < 1 / 2) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂stdGauss1D = (Real.sqrt (1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 / 2 - c := by linarith
  have h1c : 0 < 1 - 2 * c := by linarith
  rw [integral_stdGauss1D_eq_integral_pdf]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    ext x
    rw [smul_eq_mul, stdGauss1D_pdf, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 - c)]
  have hrat : Real.pi / (1 / 2 - c) = (2 * Real.pi) / (1 - 2 * c) := by
    field_simp [hb.ne', h1c.ne']
  rw [hrat, Real.sqrt_div (by positivity), div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]

/-- `ENNReal` (`lintegral`) quadratic exponential MGF of `stdGauss1D`:
for `c < 1 / 2`, `∫⁻ ofReal (exp(c x²)) dγ₁ = ofReal ((√(1 - 2 c))⁻¹)`. -/
theorem lintegral_exp_mul_sq_stdGauss1D {c : ℝ} (hc : c < 1 / 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * x ^ 2)) ∂stdGauss1D =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * c))⁻¹) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_sq_stdGauss1D hc)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_sq_stdGauss1D hc]

/-! ### 2. 1D Sub-Gaussian Second Moment Bound -/

/-- Elementary inequality `1 + y² / 2 ≤ (exp y + exp (-y)) / 2` for all `y : ℝ`. -/
lemma one_add_sq_div_two_le_cosh (y : ℝ) :
    1 + y ^ 2 / 2 ≤ (Real.exp y + Real.exp (-y)) / 2 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ (Real.exp x + Real.exp (-x)) / 2 by
    rcases le_total 0 y with hy | hy
    · exact hnonneg y hy
    · have h := hnonneg (-y) (by linarith)
      simpa [neg_sq, add_comm] using h
  intro x hx
  -- Show `g(t) = (exp t + exp (-t)) / 2 - 1 - t² / 2` has `g(0) = 0`, `g'(0) = 0`, `g''(t) ≥ 0`.
  let g : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2 - 1 - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2 - t
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' ((Real.exp t + Real.exp (-t)) / 2 - 1) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (hasDerivAt_neg t).exp
      simpa using this
    have h3 := ((h1.sub h2).div_const 2).sub (hasDerivAt_id t)
    have heq : (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2 - s) = g' := rfl
    convert h3 using 1
    · ext s; simp [g']
    · ring
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun t => (hg'_deriv t).differentiableAt) fun t => ?_
    rw [(hg'_deriv t).deriv]
    -- AM-GM: `exp t + exp (-t) ≥ 2` since `(exp (t/2) - exp (-t/2))² ≥ 0`.
    have ham : 2 ≤ Real.exp t + Real.exp (-t) := by
      have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he12 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    linarith
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (hasDerivAt_neg t).exp
      simpa using this
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.div_const 2 using 1
      ring
    have h4 := (((h1.add h2).div_const 2).sub (hasDerivAt_const t (1 : ℝ))).sub h3
    convert h4 using 1
    dsimp [g']
    ring
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hg_deriv t).deriv]
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [← hg'0]
    exact hg'_mono (le_of_lt (by simpa [interior_Ici] using ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by
    rw [← hg0]
    exact hg_mono (Set.mem_Ici.2 le_rfl) hx hx
  dsimp [g] at hgx
  linarith

/-- **Sub-Gaussian second moment bound**: if `μ` is a probability measure and a measurable real
random variable `X` satisfies `∫⁻ ofReal (exp(t X)) dμ ≤ ofReal (exp(t² σ² / 2))` for all `t : ℝ`,
then `X²` is integrable and `∫ X² dμ ≤ σ²`. -/
theorem subgaussian_second_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {σ2 : ℝ}
    (hX_m : Measurable X)
    (hsubg : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * σ2 / 2))) :
    Integrable (fun ω => (X ω) ^ 2) μ ∧ ∫ ω, (X ω) ^ 2 ∂μ ≤ σ2 := by
  have hint_exp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ := fun t => by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp hX_m |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ω, ‖Real.exp (t * X ω)‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [hcongr]
    exact lt_of_le_of_lt (hsubg t) ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun ω => (X ω) ^ 2) μ := by
    have hdom : Integrable (fun ω => Real.exp (1 * X ω) + Real.exp ((-1) * X ω)) μ :=
      (hint_exp 1).add (hint_exp (-1))
    refine hdom.mono' (hX_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcosh := one_add_sq_div_two_le_cosh (X ω)
    simp only [one_mul, neg_mul]
    linarith
  refine ⟨hint_sq, ?_⟩
  -- For every `t > 0`, `1 + (t² / 2) ∫ X² dμ ≤ exp(t² σ² / 2)`.
  have hbound_t : ∀ t : ℝ, 0 < t →
      ∫ ω, (X ω) ^ 2 ∂μ ≤ (Real.exp (t ^ 2 * σ2 / 2) - 1) / (t ^ 2 / 2) := by
    intro t ht
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have h_int_subg : ∀ s : ℝ, ∫ ω, Real.exp (s * X ω) ∂μ ≤ Real.exp (s ^ 2 * σ2 / 2) := fun s => by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hint_exp s).aestronglyMeasurable]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsubg s)
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    have hlhs : 1 + t ^ 2 / 2 * ∫ ω, (X ω) ^ 2 ∂μ ≤
        ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 ∂μ := by
      have h1 : 1 + t ^ 2 / 2 * ∫ ω, (X ω) ^ 2 ∂μ =
          ∫ ω, (1 + (t * X ω) ^ 2 / 2) ∂μ := by
        have hrew : (fun ω => (1 : ℝ) + (t * X ω) ^ 2 / 2) =
            fun ω => (1 : ℝ) + (t ^ 2 / 2) * (X ω) ^ 2 := by ext ω; ring
        rw [hrew, integral_add (integrable_const _) (hint_sq.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      rw [h1]
      refine integral_mono
        ((integrable_const _).add ((hint_sq.const_mul (t ^ 2 / 2)).congr (ae_of_all _ fun ω => by ring)))
        (((hint_exp t).add (hint_exp (-t))).div_const 2) fun ω => ?_
      have hcosh := one_add_sq_div_two_le_cosh (t * X ω)
      simpa [neg_mul] using hcosh
    have hrhs : ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 ∂μ ≤
        Real.exp (t ^ 2 * σ2 / 2) := by
      rw [integral_div, integral_add (hint_exp t) (hint_exp (-t))]
      have hp := h_int_subg t
      have hm := h_int_subg (-t)
      rw [neg_sq] at hm
      linarith
    have hmul : (t ^ 2 / 2) * ∫ ω, (X ω) ^ 2 ∂μ ≤ Real.exp (t ^ 2 * σ2 / 2) - 1 := by linarith
    exact (le_div_iff₀' ht2).2 hmul
  -- Pass to the limit `t = √(2 / (n + 1)) ↓ 0`, so `u_n = t² / 2 = 1 / (n + 1) ↓ 0`.
  have htend : Tendsto (fun n : ℕ =>
      (Real.exp (((1 : ℝ) / ((n : ℝ) + 1)) * σ2) - 1) / ((1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 σ2) := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (u * σ2)) σ2 0 := by
      have h1 : HasDerivAt (fun u : ℝ => u * σ2) σ2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const σ2
      simpa using h1.exp
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hd)
    have hu_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'
    have hcomp := hslope.comp hu_tend
    refine hcomp.congr fun n => ?_
    simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
  set u : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hu_pos : 0 < u := by positivity
  set t : ℝ := Real.sqrt (2 * u)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : t ^ 2 / 2 = u := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hbt := hbound_t t ht_pos
  have harg : t ^ 2 * σ2 / 2 = u * σ2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  rwa [ht_sq, harg] at hbt

/-! ### 3. Density and Orthogonal Invariance of `qMeasure (Fin M)` -/

/-- `qMeasure (Fin M)` has density `x ↦ ∏ i, gaussianPDF 0 1 (x i)` with respect to Lebesgue
measure `volume` on `Fin M → ℝ`. -/
theorem qMeasure_fin_eq_withDensity (M : ℕ) :
    qMeasure (Fin M) =
      (volume : Measure (Fin M → ℝ)).withDensity (fun x => ∏ i : Fin M, gaussianPDF 0 1 (x i)) := by
  rw [qMeasure_eq_pi]
  apply Measure.pi_eq
  intro s hs
  have hmeas_dens : Measurable (fun x : Fin M → ℝ => ∏ i : Fin M, gaussianPDF 0 1 (x i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  -- Express as `ofReal` of a finite product of integrable 1D indicator functions
  have hfac : ∀ i : Fin M, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hprod_int : Integrable (fun x : Fin M → ℝ =>
      ∏ i : Fin M, (s i).indicator (gaussianPDFReal 0 1) (x i)) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin M => (volume : Measure ℝ)) hfac
  have hind_eq : ∫⁻ x in Set.univ.pi s, (∏ i : Fin M, gaussianPDF 0 1 (x i)) ∂volume =
      ∫⁻ x : Fin M → ℝ,
        ENNReal.ofReal (∏ i : Fin M, (s i).indicator (gaussianPDFReal 0 1) (x i)) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      have hprod_eq : ∏ i : Fin M, (s i).indicator (gaussianPDFReal 0 1) (x i) =
          ∏ i : Fin M, gaussianPDFReal 0 1 (x i) :=
        Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hx i trivial) _
      rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))]
      rfl
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      have hzero : ∏ i : Fin M, (s i).indicator (gaussianPDFReal 0 1) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hzero, ENNReal.ofReal_zero]
  rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _),
    integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hfac i)
    (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _)]
  rw [stdGauss1D, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ s i
  · simp [Set.indicator_of_mem ht, gaussianPDF]
  · simp [Set.indicator_of_notMem ht]

/-- Pointwise formula for the product Gaussian density in terms of `∑ i, (x i)²`. -/
lemma prod_gaussianPDF_eq (M : ℕ) (x : Fin M → ℝ) :
    (∏ i : Fin M, gaussianPDF 0 1 (x i)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ M * Real.exp (-(∑ i : Fin M, (x i) ^ 2) / 2)) := by
  have h1 : ∀ i : Fin M, gaussianPDF 0 1 (x i) = ENNReal.ofReal (gaussianPDFReal 0 1 (x i)) :=
    fun _ => rfl
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))]
  congr 1
  simp_rw [stdGauss1D_pdf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  have hneg : ∀ i : Fin M, -(x i ^ 2 / 2) = -(x i ^ 2) / 2 := fun i => by ring
  simp_rw [hneg, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Any orthonormal basis `b` of `EuclideanSpace ℝ (Fin M)` induces a measure-preserving
orthogonal change of variables on `(Fin M → ℝ, qMeasure (Fin M))`. -/
theorem measurePreserving_orthonormalBasis_qMeasure {M : ℕ}
    (b : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M))) :
    MeasurePreserving (fun ξ : Fin M → ℝ => (b.repr (WithLp.toLp 2 ξ)).ofLp)
      (qMeasure (Fin M)) (qMeasure (Fin M)) := by
  set T : (Fin M → ℝ) → (Fin M → ℝ) := fun ξ => (b.repr (WithLp.toLp 2 ξ)).ofLp
  have hT_vol : MeasurePreserving T volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin M)).comp b.measurePreserving_repr).comp
      (PiLp.volume_preserving_toLp (Fin M))
  have hT_norm : ∀ ξ : Fin M → ℝ, ∑ i : Fin M, (T ξ i) ^ 2 = ∑ i : Fin M, (ξ i) ^ 2 := fun ξ => by
    have h1 : ∑ i : Fin M, (T ξ i) ^ 2 = ‖b.repr (WithLp.toLp 2 ξ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [T, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ i : Fin M, (ξ i) ^ 2 = ‖WithLp.toLp 2 ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, b.repr.norm_map]
  set ρ : (Fin M → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin M, gaussianPDF 0 1 (x i)
  have hρ_meas : Measurable ρ :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have hρ_inv : ∀ ξ : Fin M → ℝ, ρ (T ξ) = ρ ξ := fun ξ => by
    dsimp only [ρ]
    rw [prod_gaussianPDF_eq, prod_gaussianPDF_eq, hT_norm]
  refine ⟨hT_vol.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hT_vol.measurable hA, qMeasure_fin_eq_withDensity M,
    withDensity_apply _ (hT_vol.measurable hA), withDensity_apply _ hA]
  change ∫⁻ ξ in T ⁻¹' A, ρ ξ ∂volume = ∫⁻ η in A, ρ η ∂volume
  calc
    ∫⁻ ξ in T ⁻¹' A, ρ ξ ∂volume
        = ∫⁻ ξ in T ⁻¹' A, ρ (T ξ) ∂volume :=
          setLIntegral_congr_fun (hT_vol.measurable hA) fun ξ _ => (hρ_inv ξ).symm
    _ = ∫⁻ ξ, (T ⁻¹' A).indicator (fun ξ => ρ (T ξ)) ξ ∂volume :=
          (lintegral_indicator (hT_vol.measurable hA) _).symm
    _ = ∫⁻ ξ, A.indicator ρ (T ξ) ∂volume := by
          refine lintegral_congr fun ξ => ?_
          by_cases h : T ξ ∈ A <;> simp [Set.indicator, h]
    _ = ∫⁻ η, A.indicator ρ η ∂volume :=
          hT_vol.lintegral_comp (hρ_meas.indicator hA)
    _ = ∫⁻ η in A, ρ η ∂volume := lintegral_indicator hA _

/-! ### 4. Hubbard–Stratonovich Identity and Gaussian Quadratic MGF -/

/-- **Hubbard–Stratonovich identity** (`appB_cited.tex:32`):
for `s ≥ 0` and `x : Fin M → ℝ`,
`exp(s ∑ m, x_m²) = ∫ exp(√(2 s) ∑ m, ξ_m x_m) dγ_M(ξ)` (and in `ℝ≥0∞`). -/
theorem hubbard_stratonovich_lintegral {M : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Fin M → ℝ) :
    ENNReal.ofReal (Real.exp (s * ∑ m : Fin M, (x m) ^ 2)) =
      ∫⁻ ξ : Fin M → ℝ,
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * x m))
        ∂(qMeasure (Fin M)) := by
  have hfac : ∀ ξ : Fin M → ℝ,
      Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * x m) =
        ∏ m : Fin M, Real.exp ((Real.sqrt (2 * s) * x m) * ξ m) := fun ξ => by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hint : Integrable (fun ξ : Fin M → ℝ =>
      Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * x m)) (qMeasure (Fin M)) := by
    have hprod := integrable_finset_prod_qMeasure (Finset.univ : Finset (Fin M))
      (fun m t => Real.exp ((Real.sqrt (2 * s) * x m) * t))
      (fun m _ => integrable_exp_mul_gaussianReal _)
    exact hprod.congr (ae_of_all _ fun ξ => (hfac ξ).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp_rw [hfac]
  rw [integral_finset_prod_qMeasure (Finset.univ : Finset (Fin M))
    (fun m t => Real.exp ((Real.sqrt (2 * s) * x m) * t))
    (fun m _ => integrable_exp_mul_gaussianReal _)]
  simp_rw [integral_exp_mul_stdGauss1D]
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Eigenvalue representation of the real symmetric quadratic form in the eigenbasis
`b = hΓ.eigenvectorBasis`. -/
lemma dotProduct_mulVec_eq_sum_eigenvalues {M : ℕ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.IsHermitian) (ξ : Fin M → ℝ) :
    ξ ⬝ᵥ (Γ *ᵥ ξ) =
      ∑ i : Fin M, hΓ.eigenvalues i * ((hΓ.eigenvectorBasis.repr (WithLp.toLp 2 ξ)).ofLp i) ^ 2 := by
  let b := hΓ.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 ξ
  have h1 : ξ ⬝ᵥ (Γ *ᵥ ξ) = ⟪x, Matrix.toEuclideanLin Γ x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, Matrix.toEuclideanLin, dotProduct_comm]
  rw [h1]
  have hx : x = ∑ i : Fin M, (b.repr x i) • b i := by
    simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' x).symm
  have hΓx : Matrix.toEuclideanLin Γ x =
      ∑ i : Fin M, (b.repr x i * hΓ.eigenvalues i) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have heig : Matrix.toEuclideanLin Γ (b i) = (hΓ.eigenvalues i) • b i := by
      ext j
      have hmv := congrFun (hΓ.mulVec_eigenvectorBasis i) j
      simpa [b, Matrix.toEuclideanLin] using hmv
    rw [heig, smul_smul]
  have hinner_eq : ⟪x, Matrix.toEuclideanLin Γ x⟫_ℝ =
      ⟪∑ i : Fin M, (b.repr x i) • b i,
        ∑ i : Fin M, (b.repr x i * hΓ.eigenvalues i) • b i⟫_ℝ := by
    rw [← hx, ← hΓx]
  rw [hinner_eq]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  have hterm : ∀ j : Fin M,
      ⟪(b.repr x i) • b i, (b.repr x j * hΓ.eigenvalues j) • b j⟫_ℝ =
        if j = i then hΓ.eigenvalues i * (b.repr x i) ^ 2 else 0 := fun j => by
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    by_cases hji : j = i
    · subst hji; simp; ring
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Determinant identity `det(1 - (2 s) • Γ) = ∏ i, (1 - 2 s λ_i(Γ))` for real symmetric `Γ`. -/
lemma det_one_sub_smul_eq_prod_eigenvalues {M : ℕ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.IsHermitian) (c : ℝ) :
    (1 - c • Γ).det = ∏ i : Fin M, (1 - c * hΓ.eigenvalues i) := by
  let U : Matrix (Fin M) (Fin M) ℝ := hΓ.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hΓ.eigenvectorUnitary.2
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hΓ.eigenvectorUnitary.2
  have hspec : Γ = U * Matrix.diagonal hΓ.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hΓ.spectral_theorem
  have hconj : 1 - c • Γ = U * Matrix.diagonal (fun i => 1 - c * hΓ.eigenvalues i) * star U := by
    have hdiag : (1 : Matrix (Fin M) (Fin M) ℝ) - c • Matrix.diagonal hΓ.eigenvalues =
        Matrix.diagonal (fun i => 1 - c * hΓ.eigenvalues i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      1 - c • Γ = U * 1 * star U - c • (U * Matrix.diagonal hΓ.eigenvalues * star U) := by
        rw [Matrix.mul_one, hU_mul, ← hspec]
      _ = U * (1 - c • Matrix.diagonal hΓ.eigenvalues) * star U := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => 1 - c * hΓ.eigenvalues i) * star U := by rw [hdiag]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

/-- **Multivariate Gaussian quadratic MGF** (`appB_cited.tex:34`):
for real symmetric `Γ` and `s : ℝ` with `∀ i, 2 * s * hΓ.eigenvalues i < 1`,
`∫⁻ ofReal (exp(s (ξ ⬝ᵥ Γ *ᵥ ξ))) dγ_M(ξ) = ofReal ((√det(1 - 2 s Γ))⁻¹)`. -/
theorem lintegral_exp_quad_qMeasure {M : ℕ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.IsHermitian) {s : ℝ} (hs_eig : ∀ i : Fin M, 2 * s * hΓ.eigenvalues i < 1) :
    ∫⁻ ξ : Fin M → ℝ, ENNReal.ofReal (Real.exp (s * (ξ ⬝ᵥ (Γ *ᵥ ξ)))) ∂(qMeasure (Fin M)) =
      ENNReal.ofReal ((Real.sqrt (1 - (2 * s) • Γ).det)⁻¹) := by
  let T : (Fin M → ℝ) → (Fin M → ℝ) := fun ξ => (hΓ.eigenvectorBasis.repr (WithLp.toLp 2 ξ)).ofLp
  have hT_mp : MeasurePreserving T (qMeasure (Fin M)) (qMeasure (Fin M)) :=
    measurePreserving_orthonormalBasis_qMeasure hΓ.eigenvectorBasis
  have hrew : ∀ ξ : Fin M → ℝ,
      ENNReal.ofReal (Real.exp (s * (ξ ⬝ᵥ (Γ *ᵥ ξ)))) =
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin M, hΓ.eigenvalues i * (T ξ i) ^ 2)) := fun ξ => by
    simp only [T, dotProduct_mulVec_eq_sum_eigenvalues hΓ ξ]
  have hmeas_g : Measurable (fun η : Fin M → ℝ =>
      ENNReal.ofReal (Real.exp (s * ∑ i : Fin M, hΓ.eigenvalues i * (η i) ^ 2))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    exact measurable_const.mul ((measurable_pi_apply i).pow_const 2)
  rw [lintegral_congr hrew, hT_mp.lintegral_comp hmeas_g]
  -- Factor as a product over `i : Fin M`
  have hprod_eq : ∀ η : Fin M → ℝ,
      Real.exp (s * ∑ i : Fin M, hΓ.eigenvalues i * (η i) ^ 2) =
        ∏ i : Fin M, Real.exp ((s * hΓ.eigenvalues i) * (η i) ^ 2) := fun η => by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1d_int : ∀ i : Fin M,
      Integrable (fun t : ℝ => Real.exp ((s * hΓ.eigenvalues i) * t ^ 2)) stdGauss1D := fun i =>
    integrable_exp_mul_sq_stdGauss1D (by linarith [hs_eig i])
  have hint_prod : Integrable (fun η : Fin M → ℝ =>
      Real.exp (s * ∑ i : Fin M, hΓ.eigenvalues i * (η i) ^ 2)) (qMeasure (Fin M)) := by
    exact (integrable_finset_prod_qMeasure Finset.univ
      (fun i t => Real.exp ((s * hΓ.eigenvalues i) * t ^ 2)) (fun i _ => h1d_int i)).congr
      (ae_of_all _ fun η => (hprod_eq η).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp_rw [hprod_eq]
  rw [integral_finset_prod_qMeasure Finset.univ
    (fun i t => Real.exp ((s * hΓ.eigenvalues i) * t ^ 2)) (fun i _ => h1d_int i)]
  have h1d_val : ∀ i : Fin M,
      ∫ t : ℝ, Real.exp ((s * hΓ.eigenvalues i) * t ^ 2) ∂stdGauss1D =
        (Real.sqrt (1 - 2 * s * hΓ.eigenvalues i))⁻¹ := fun i => by
    have h := integral_exp_mul_sq_stdGauss1D (c := s * hΓ.eigenvalues i) (by linarith [hs_eig i])
    simpa [mul_assoc] using h
  simp_rw [h1d_val]
  rw [Finset.prod_inv_distrib, det_one_sub_smul_eq_prod_eigenvalues hΓ (2 * s)]
  congr 1
  rw [Real.sqrt_prod Finset.univ fun i _ => by linarith [hs_eig i]]

/-! ### 5. Paper II, Lemma 7.4 (`lem:tail`), Step 2: Finite-Rank Quadratic Forms -/

/-- Elementary logarithmic bound (`appB_cited.tex:36`): for `0 ≤ u < 1`,
`(√(1 - u))⁻¹ ≤ exp(u / (2 (1 - u)))`. -/
lemma inv_sqrt_one_sub_le_exp_div {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u < 1) :
    (Real.sqrt (1 - u))⁻¹ ≤ Real.exp (u / (2 * (1 - u))) := by
  have h1u : 0 < 1 - u := by linarith
  have hsq : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.2 h1u
  rw [inv_le_iff_one_le_mul₀' hsq]
  -- Equivalently `1 ≤ (1 - u) * exp(u / (1 - u))`, i.e., `1 + u / (1 - u) ≤ exp(u / (1 - u))`.
  have h1 : 1 ≤ (1 - u) * Real.exp (u / (1 - u)) := by
    have hv := Real.add_one_le_exp (u / (1 - u))
    have hsum : u / (1 - u) + 1 = (1 - u)⁻¹ := by
      field_simp [h1u.ne']
      ring
    rw [hsum] at hv
    have hmul := mul_le_mul_of_nonneg_left hv h1u.le
    rwa [mul_inv_cancel₀ h1u.ne'] at hmul
  have hsqrt : Real.sqrt (1 - u) * Real.exp (u / (2 * (1 - u))) =
      Real.sqrt ((1 - u) * Real.exp (u / (1 - u))) := by
    rw [Real.sqrt_mul h1u.le, ← Real.sqrt_sq (Real.exp_pos (u / (2 * (1 - u)))).le,
      sq, ← Real.exp_add]
    congr 1; congr 1; congr 1
    field_simp [h1u.ne']
    ring
  rw [hsqrt]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 - u) * Real.exp (u / (1 - u))) := Real.sqrt_le_sqrt h1

/-- Upper bound on the eigenvalues of a real symmetric matrix from a quadratic-form bound. -/
lemma eigenvalues_le_of_quad_le {M : ℕ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.IsHermitian) {N : ℝ}
    (hN_bound : ∀ v : Fin M → ℝ, v ⬝ᵥ (Γ *ᵥ v) ≤ N * ∑ m : Fin M, (v m) ^ 2)
    (i : Fin M) : hΓ.eigenvalues i ≤ N := by
  let v : Fin M → ℝ := (hΓ.eigenvectorBasis i).ofLp
  have hv_norm : ∑ m : Fin M, (v m) ^ 2 = 1 := by
    have h1 : ‖hΓ.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hΓ.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, Real.norm_eq_abs, sq_abs] using h1
  have hv_eig : v ⬝ᵥ (Γ *ᵥ v) = hΓ.eigenvalues i := by
    have hmv : Γ *ᵥ v = (hΓ.eigenvalues i) • v := by
      simpa [v] using hΓ.mulVec_eigenvectorBasis i
    rw [hmv, dotProduct_smul, smul_eq_mul]
    have hvv : v ⬝ᵥ v = 1 := by
      simpa [dotProduct, sq] using hv_norm
    rw [hvv, mul_one]
  have hb := hN_bound v
  rw [hv_eig, hv_norm, mul_one] at hb
  exact hb

/-- **Paper II, Lemma 7.4 (`lem:tail`), Step 2 (determinant MGF bound)**:
for a probability measure `μ`, measurable real random variables `X : Fin M → Ω → ℝ`, and a real
symmetric covariance matrix `Γ` dominating the linear MGFs
`∫⁻ ofReal (exp(∑ m, ξ_m X_m)) dμ ≤ ofReal (exp((1/2) ξᵀ Γ ξ))`,
the quadratic form `W = ∑ m, X_m²` satisfies
`∫ exp(s W) dμ ≤ (√det(1 - 2 s Γ))⁻¹` for every `s ≥ 0` with `∀ i, 2 s λ_i(Γ) < 1`. -/
theorem lemma_tail_mgf_det {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} {X : Fin M → Ω → ℝ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.IsHermitian)
    (hX_m : ∀ m : Fin M, Measurable (X m))
    (hsubg : ∀ ξ : Fin M → ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * X m ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((1 / 2) * (ξ ⬝ᵥ (Γ *ᵥ ξ)))))
    {s : ℝ} (hs : 0 ≤ s) (hs_eig : ∀ i : Fin M, 2 * s * hΓ.eigenvalues i < 1) :
    let W : Ω → ℝ := fun ω => ∑ m : Fin M, (X m ω) ^ 2
    Integrable (fun ω => Real.exp (s * W ω)) μ ∧
      ∫ ω, Real.exp (s * W ω) ∂μ ≤ (Real.sqrt (1 - (2 * s) • Γ).det)⁻¹ := by
  intro W
  have hW_m : Measurable W := Finset.measurable_sum _ fun m _ => (hX_m m).pow_const 2
  have hjoint_m : Measurable (fun p : Ω × (Fin M → ℝ) =>
      ENNReal.ofReal (Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, p.2 m * X m p.1))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    refine measurable_const.mul (Finset.measurable_sum _ fun m _ => ?_)
    exact ((measurable_pi_apply m).comp measurable_snd).mul ((hX_m m).comp measurable_fst)
  -- Hubbard–Stratonovich + Tonelli + linear sub-Gaussian bound + Gaussian quadratic MGF
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂μ ≤
      ENNReal.ofReal ((Real.sqrt (1 - (2 * s) • Γ).det)⁻¹) := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂μ
          = ∫⁻ ω, ∫⁻ ξ : Fin M → ℝ,
              ENNReal.ofReal (Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * X m ω))
              ∂(qMeasure (Fin M)) ∂μ :=
            lintegral_congr fun ω => hubbard_stratonovich_lintegral hs (fun m => X m ω)
      _ = ∫⁻ ξ : Fin M → ℝ, ∫⁻ ω,
              ENNReal.ofReal (Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * X m ω))
              ∂μ ∂(qMeasure (Fin M)) :=
            lintegral_lintegral_swap hjoint_m.aemeasurable
      _ ≤ ∫⁻ ξ : Fin M → ℝ,
              ENNReal.ofReal (Real.exp (s * (ξ ⬝ᵥ (Γ *ᵥ ξ)))) ∂(qMeasure (Fin M)) := by
            refine lintegral_mono fun ξ => ?_
            have hlin : ∀ ω, Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * X m ω =
                ∑ m : Fin M, (Real.sqrt (2 * s) * ξ m) * X m ω := fun ω => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            have hquad : (1 / 2) * ((Real.sqrt (2 * s) • ξ) ⬝ᵥ (Γ *ᵥ (Real.sqrt (2 * s) • ξ))) =
                s * (ξ ⬝ᵥ (Γ *ᵥ ξ)) := by
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              have hsq : Real.sqrt (2 * s) * Real.sqrt (2 * s) = 2 * s :=
                Real.mul_self_sqrt (by positivity)
              calc
                (1 / 2) * (Real.sqrt (2 * s) * (Real.sqrt (2 * s) * (ξ ⬝ᵥ (Γ *ᵥ ξ))))
                    = (1 / 2) * ((Real.sqrt (2 * s) * Real.sqrt (2 * s)) * (ξ ⬝ᵥ (Γ *ᵥ ξ))) := by ring
                _ = (1 / 2) * ((2 * s) * (ξ ⬝ᵥ (Γ *ᵥ ξ))) := by rw [hsq]
                _ = s * (ξ ⬝ᵥ (Γ *ᵥ ξ)) := by ring
            have hsub := hsubg (Real.sqrt (2 * s) • ξ)
            rw [hquad] at hsub
            calc
              ∫⁻ ω, ENNReal.ofReal (Real.exp (Real.sqrt (2 * s) * ∑ m : Fin M, ξ m * X m ω)) ∂μ
                  = ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ m : Fin M, (Real.sqrt (2 * s) • ξ) m * X m ω)) ∂μ :=
                    lintegral_congr fun ω => by simp only [Pi.smul_apply, smul_eq_mul, hlin ω]
              _ ≤ ENNReal.ofReal (Real.exp (s * (ξ ⬝ᵥ (Γ *ᵥ ξ)))) := hsub
      _ = ENNReal.ofReal ((Real.sqrt (1 - (2 * s) • Γ).det)⁻¹) :=
            lintegral_exp_quad_qMeasure hΓ hs_eig
  have hint : Integrable (fun ω => Real.exp (s * W ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hW_m)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ω, ‖Real.exp (s * W ω)‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂μ :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [hcongr]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (inv_nonneg.2 (Real.sqrt_nonneg _))] at htoR

/-- **Determinant-to-trace MGF bound** (`appB_cited.tex:36`):
for real positive semidefinite `Γ` with operator norm bound `N > 0` and `0 ≤ s < 1 / (2 N)`,
`(√det(1 - 2 s Γ))⁻¹ ≤ exp(s tr Γ / (1 - 2 s N))`. -/
lemma inv_sqrt_det_le_exp_trace {M : ℕ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    (hΓ : Γ.PosSemidef) {N s : ℝ} (hN_bound : ∀ v : Fin M → ℝ, v ⬝ᵥ (Γ *ᵥ v) ≤ N * ∑ m, (v m) ^ 2)
    (hs0 : 0 ≤ s) (hsN : 2 * s * N < 1) :
    (Real.sqrt (1 - (2 * s) • Γ).det)⁻¹ ≤ Real.exp (s * Γ.trace / (1 - 2 * s * N)) := by
  have h1 : 0 < 1 - 2 * s * N := by linarith
  have heig_nn : ∀ i : Fin M, 0 ≤ hΓ.isHermitian.eigenvalues i := hΓ.eigenvalues_nonneg
  have heig_le : ∀ i : Fin M, hΓ.isHermitian.eigenvalues i ≤ N :=
    eigenvalues_le_of_quad_le hΓ.isHermitian hN_bound
  have hu_lt : ∀ i : Fin M, 2 * s * hΓ.isHermitian.eigenvalues i < 1 := fun i => by
    nlinarith [heig_le i]
  rw [det_one_sub_smul_eq_prod_eigenvalues hΓ.isHermitian (2 * s),
    Real.sqrt_prod Finset.univ (fun i _ => by linarith [hu_lt i]),
    ← Finset.prod_inv_distrib]
  calc
    ∏ i : Fin M, (Real.sqrt (1 - 2 * s * hΓ.isHermitian.eigenvalues i))⁻¹
        ≤ ∏ i : Fin M, Real.exp (s * hΓ.isHermitian.eigenvalues i / (1 - 2 * s * N)) := by
          gcongr with i _
          set u := 2 * s * hΓ.isHermitian.eigenvalues i
          have hu0 : 0 ≤ u := mul_nonneg (by positivity) (heig_nn i)
          have hstep1 : (Real.sqrt (1 - u))⁻¹ ≤ Real.exp (u / (2 * (1 - u))) :=
            inv_sqrt_one_sub_le_exp_div hu0 (hu_lt i)
          have hstep2 : u / (2 * (1 - u)) ≤ s * hΓ.isHermitian.eigenvalues i / (1 - 2 * s * N) := by
            have h1u : 1 - 2 * s * N ≤ 1 - u := by dsimp [u]; nlinarith [heig_le i]
            have hu_eq : u / (2 * (1 - u)) = s * hΓ.isHermitian.eigenvalues i / (1 - u) := by
              dsimp [u]; field_simp [(show 1 - u ≠ 0 by linarith [hu_lt i])]
            rw [hu_eq]
            exact div_le_div_of_nonneg_left (mul_nonneg hs0 (heig_nn i)) h1 h1u
          exact hstep1.trans (Real.exp_le_exp.2 hstep2)
    _ = Real.exp (∑ i : Fin M, s * hΓ.isHermitian.eigenvalues i / (1 - 2 * s * N)) :=
          (Real.exp_sum _ _).symm
    _ = Real.exp (s * Γ.trace / (1 - 2 * s * N)) := by
          congr 1
          have htr : Γ.trace = ∑ i : Fin M, hΓ.isHermitian.eigenvalues i := by
            simpa [RCLike.ofReal_real_eq_id] using hΓ.isHermitian.trace_eq_sum_eigenvalues
          rw [← Finset.sum_div, ← Finset.mul_sum, ← htr]

/-- **Paper II, Lemma 7.4 (`lem:tail`), Step 2 (complete finite-rank package)**:
given a probability measure `μ`, measurable `X : Fin M → Ω → ℝ`, and a positive semidefinite
covariance matrix `Γ` with operator norm `≤ N` (`N > 0`) dominating the linear MGFs:
1. `∫ W dμ ≤ tr Γ` (with `W = ∑ m, X_m²` integrable);
2. for every `0 ≤ s < 1 / (2 N)`, `∫ exp(s W) dμ ≤ exp(s tr Γ / (1 - 2 s N))`;
3. for every `b2 : ℝ`, `μ.real {b2 < W} ≤ exp(-(b2 - 2 tr Γ) / (4 N))`;
4. for every `b2 : ℝ`, `∫ (W - b2)₊ dμ ≤ 4 N exp(-(b2 - 2 tr Γ) / (4 N))`. -/
theorem lemma_tail_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} {X : Fin M → Ω → ℝ} {Γ : Matrix (Fin M) (Fin M) ℝ}
    {N : ℝ} (hΓ : Γ.PosSemidef) (hN : 0 < N)
    (hN_bound : ∀ v : Fin M → ℝ, v ⬝ᵥ (Γ *ᵥ v) ≤ N * ∑ m : Fin M, (v m) ^ 2)
    (hX_m : ∀ m : Fin M, Measurable (X m))
    (hsubg : ∀ ξ : Fin M → ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * X m ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((1 / 2) * (ξ ⬝ᵥ (Γ *ᵥ ξ))))) :
    let W : Ω → ℝ := fun ω => ∑ m : Fin M, (X m ω) ^ 2
    (Integrable W μ ∧ ∫ ω, W ω ∂μ ≤ Γ.trace) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun ω => Real.exp (s * W ω)) μ ∧
      ∫ ω, Real.exp (s * W ω) ∂μ ≤ Real.exp (s * Γ.trace / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {ω | b2 < W ω} ≤ Real.exp (-(b2 - 2 * Γ.trace) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun ω => max (W ω - b2) 0) μ ∧
      ∫ ω, max (W ω - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * Γ.trace) / (4 * N))) := by
  intro W
  have hW_m : Measurable W := Finset.measurable_sum _ fun m _ => (hX_m m).pow_const 2
  -- (1) Expectation bound `∫ W dμ ≤ tr Γ` coordinatewise via `subgaussian_second_moment_le`
  have hcoord : ∀ m : Fin M,
      Integrable (fun ω => (X m ω) ^ 2) μ ∧ ∫ ω, (X m ω) ^ 2 ∂μ ≤ Γ m m := fun m => by
    refine subgaussian_second_moment_le (hX_m m) fun t => ?_
    let ξ : Fin M → ℝ := Pi.single m t
    have hsum : ∀ ω, ∑ k : Fin M, ξ k * X k ω = t * X m ω := fun ω => by
      simp [ξ, Pi.single_apply]
    have hquad : (1 / 2) * (ξ ⬝ᵥ (Γ *ᵥ ξ)) = t ^ 2 * Γ m m / 2 := by
      have h1 : Γ *ᵥ ξ = fun i => Γ i m * t := by
        ext i; simp [Matrix.mulVec, dotProduct, ξ, Pi.single_apply]
      have h2 : ξ ⬝ᵥ (Γ *ᵥ ξ) = t * (Γ m m * t) := by
        rw [h1]; simp [dotProduct, ξ, Pi.single_apply]
      rw [h2]; ring
    simpa only [hsum, hquad] using hsubg ξ
  have hW_exp : Integrable W μ ∧ ∫ ω, W ω ∂μ ≤ Γ.trace := by
    refine ⟨integrable_finsetSum _ fun m _ => (hcoord m).1, ?_⟩
    rw [integral_finsetSum _ fun m _ => (hcoord m).1, Matrix.trace]
    exact Finset.sum_le_sum fun m _ => (hcoord m).2
  -- (2) Exponential MGF bound
  have hMGF : ∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun ω => Real.exp (s * W ω)) μ ∧
      ∫ ω, Real.exp (s * W ω) ∂μ ≤ Real.exp (s * Γ.trace / (1 - 2 * s * N)) := fun s hs0 hsN => by
    have heig : ∀ i : Fin M, 2 * s * hΓ.isHermitian.eigenvalues i < 1 := fun i => by
      nlinarith [eigenvalues_le_of_quad_le hΓ.isHermitian hN_bound i]
    obtain ⟨hint, hdet⟩ := lemma_tail_mgf_det hΓ.isHermitian hX_m hsubg hs0 heig
    exact ⟨hint, hdet.trans (inv_sqrt_det_le_exp_trace hΓ hN_bound hs0 hsN)⟩
  -- (3) Chernoff tail bound at `s = 1 / (4 N)`
  have htail : ∀ b2 : ℝ, μ.real {ω | b2 < W ω} ≤ Real.exp (-(b2 - 2 * Γ.trace) / (4 * N)) := by
    have hs_pos : 0 ≤ (1 : ℝ) / (4 * N) := by positivity
    have hs_lt : 2 * (1 / (4 * N)) * N < 1 := by
      have : 2 * (1 / (4 * N)) * N = 1 / 2 := by field_simp [hN.ne']; ring
      linarith
    obtain ⟨hint, hmgf⟩ := hMGF (1 / (4 * N)) hs_pos hs_lt
    have hrhs_eq : (1 / (4 * N)) * Γ.trace / (1 - 2 * (1 / (4 * N)) * N) = Γ.trace / (2 * N) := by
      field_simp [hN.ne']
      ring
    rw [hrhs_eq] at hmgf
    exact fun b2 => gaussian_quad_tail_of_mgf hN hW_m hint hmgf
  -- (4) Excess tail integral via `excess_tail_integral_le`
  have hexcess : ∀ b2 : ℝ, Integrable (fun ω => max (W ω - b2) 0) μ ∧
      ∫ ω, max (W ω - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * Γ.trace) / (4 * N)) :=
    fun b2 => excess_tail_integral_le hN hW_m fun t _ => htail t
  exact ⟨hW_exp, hMGF, htail, hexcess⟩

/-! ### 6. Paper II, Lemma 7.4 (`lem:tail`), Step 3: Countable Quadratic Forms -/

/-- **Paper II, Lemma 7.4 (`lem:tail`), Step 3 (countable quadratic forms)**:
for countably many measurable real random variables `X : ℕ → Ω → ℝ` whose finite-dimensional
projections `Fin M → Ω → ℝ` satisfy the sub-Gaussian linear MGF bound with covariance submatrices
`Γ_M` having `tr Γ_M ≤ T` and operator norm `≤ N` (`N > 0`), the monotone limit
`W_∞(ω) = ∑' m : ℕ, ENNReal.ofReal ((X m ω)²)` is almost surely finite, and its real value
`W(ω) = (W_∞ ω).toReal` satisfies:
1. `W_∞ < ⊤` `μ`-a.e.;
2. `∫ W dμ ≤ T` (with `W` integrable);
3. for every `0 ≤ s < 1 / (2 N)`, `∫ exp(s W) dμ ≤ exp(s T / (1 - 2 s N))`;
4. for every `b2 : ℝ`, `μ.real {b2 < W} ≤ exp(-(b2 - 2 T) / (4 N))`;
5. for every `b2 : ℝ`, `∫ (W - b2)₊ dμ ≤ 4 N exp(-(b2 - 2 T) / (4 N))`. -/
theorem lemma_tail_countable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Γ : ℕ → ℕ → ℝ} {T N : ℝ}
    (hN : 0 < N)
    (hΓ_psd : ∀ M : ℕ, (Matrix.of fun i j : Fin M => Γ i.1 j.1).PosSemidef)
    (hΓ_tr : ∀ M : ℕ, (Matrix.of fun i j : Fin M => Γ i.1 j.1).trace ≤ T)
    (hΓ_norm : ∀ M : ℕ, ∀ v : Fin M → ℝ,
      v ⬝ᵥ ((Matrix.of fun i j : Fin M => Γ i.1 j.1) *ᵥ v) ≤ N * ∑ m : Fin M, (v m) ^ 2)
    (hX_m : ∀ m : ℕ, Measurable (X m))
    (hsubg : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * X m.1 ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((1 / 2) *
          (ξ ⬝ᵥ ((Matrix.of fun i j : Fin M => Γ i.1 j.1) *ᵥ ξ))))) :
    let W_enn : Ω → ℝ≥0∞ := fun ω => ∑' m : ℕ, ENNReal.ofReal ((X m ω) ^ 2)
    let W : Ω → ℝ := fun ω => (W_enn ω).toReal
    (∀ᵐ ω ∂μ, W_enn ω ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ ω, W ω ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun ω => Real.exp (s * W ω)) μ ∧
      ∫ ω, Real.exp (s * W ω) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {ω | b2 < W ω} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun ω => max (W ω - b2) 0) μ ∧
      ∫ ω, max (W ω - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) := by
  intro W_enn W
  let W_fin : ℕ → Ω → ℝ := fun M ω => ∑ m : Fin M, (X m.1 ω) ^ 2
  have hW_fin_m : ∀ M, Measurable (W_fin M) := fun M =>
    Finset.measurable_sum _ fun m _ => (hX_m m.1).pow_const 2
  have hW_fin_nn : ∀ M ω, 0 ≤ W_fin M ω := fun M ω =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_fin_mono : ∀ ω, Monotone (fun M => ENNReal.ofReal (W_fin M ω)) := fun ω M₁ M₂ hle => by
    apply ENNReal.ofReal_le_ofReal
    dsimp only [W_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => (X k ω) ^ 2) M₁,
      Fin.sum_univ_eq_sum_range (fun k => (X k ω) ^ 2) M₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      fun _ _ _ => sq_nonneg _
  have hW_enn_eq : ∀ ω, W_enn ω = ⨆ M : ℕ, ENNReal.ofReal (W_fin M ω) := fun ω => by
    dsimp only [W_enn, W_fin]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun M => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => (X k ω) ^ 2) M,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hW_enn_m : Measurable W_enn := by
    have : W_enn = fun ω => ⨆ M : ℕ, ENNReal.ofReal (W_fin M ω) := funext hW_enn_eq
    rw [this]
    exact Measurable.iSup fun M => ENNReal.measurable_ofReal.comp (hW_fin_m M)
  have hW_m : Measurable W := hW_enn_m.ennreal_toReal
  -- Finite-rank package at every truncation `M`
  have hfin_pkg : ∀ M : ℕ,
      (Integrable (W_fin M) μ ∧ ∫ ω, W_fin M ω ∂μ ≤ T) ∧
      (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
        Integrable (fun ω => Real.exp (s * W_fin M ω)) μ ∧
        ∫ ω, Real.exp (s * W_fin M ω) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) := fun M => by
    let Γ_M : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j => Γ i.1 j.1
    have hpkg := lemma_tail_finite (hΓ_psd M) hN (hΓ_norm M) (fun m => hX_m m.1) (hsubg M)
    refine ⟨⟨hpkg.1.1, hpkg.1.2.trans (hΓ_tr M)⟩, fun s hs0 hsN => ?_⟩
    obtain ⟨hint, hmgf⟩ := hpkg.2.1 s hs0 hsN
    refine ⟨hint, hmgf.trans (Real.exp_le_exp.2 ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hΓ_tr M) hs0) (by linarith)
  -- (1) Monotone convergence gives `∫⁻ W_enn dμ ≤ ofReal T < ⊤`, hence `W_enn < ⊤` a.e.
  have hT_nn : 0 ≤ T := by
    have h0 := hΓ_tr 0
    simpa [Matrix.trace] using h0
  have hlint_W : ∫⁻ ω, W_enn ω ∂μ ≤ ENNReal.ofReal T := by
    have hrew : (fun ω => W_enn ω) = fun ω => ⨆ M : ℕ, ENNReal.ofReal (W_fin M ω) :=
      funext hW_enn_eq
    rw [hrew, lintegral_iSup (f := fun M ω => ENNReal.ofReal (W_fin M ω))
      (fun M => ENNReal.measurable_ofReal.comp (hW_fin_m M))
      (fun M₁ M₂ hle ω => hW_fin_mono ω hle)]
    refine iSup_le fun M => ?_
    obtain ⟨hint, hle⟩ := (hfin_pkg M).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => hW_fin_nn M ω)]
    exact ENNReal.ofReal_le_ofReal hle
  have hae_fin : ∀ᵐ ω ∂μ, W_enn ω ≠ ⊤ :=
    ae_lt_top hW_enn_m (lt_of_le_of_lt hlint_W ENNReal.ofReal_lt_top).ne |>.mono fun _ h => h.ne
  -- (2) Integrability and expectation bound for `W`
  have hW_exp : Integrable W μ ∧ ∫ ω, W ω ∂μ ≤ T := by
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ = ∫⁻ ω, W_enn ω ∂μ := by
      refine lintegral_congr_ae (hae_fin.mono fun ω hω => ?_)
      simp [W, ENNReal.ofReal_toReal hω]
    have hintW : Integrable W μ := by
      refine ⟨hW_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ ω, ‖W ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ :=
        lintegral_congr fun ω => Real.enorm_eq_ofReal ENNReal.toReal_nonneg
      rw [hcongr, hlint_eq]
      exact lt_of_le_of_lt hlint_W ENNReal.ofReal_lt_top
    refine ⟨hintW, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      hW_m.aestronglyMeasurable, hlint_eq]
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_W
    rwa [ENNReal.toReal_ofReal hT_nn] at htoR
  -- (3) Exponential MGF bound for `W` via monotone convergence in `ℝ≥0∞`
  have hMGF : ∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun ω => Real.exp (s * W ω)) μ ∧
      ∫ ω, Real.exp (s * W ω) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N)) := fun s hs0 hsN => by
    have hsup_ae : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (s * W ω)) =
        ⨆ M : ℕ, ENNReal.ofReal (Real.exp (s * W_fin M ω)) := by
      filter_upwards [hae_fin] with ω hω
      -- `W_fin M ω ↑ W ω` monotonically in `ℝ`
      have hW_le : ∀ M, W_fin M ω ≤ W ω := fun M => by
        have h1 : ENNReal.ofReal (W_fin M ω) ≤ W_enn ω := by
          rw [hW_enn_eq]; exact le_iSup (fun k => ENNReal.ofReal (W_fin k ω)) M
        have h2 := ENNReal.toReal_mono hω h1
        rwa [ENNReal.toReal_ofReal (hW_fin_nn M ω)] at h2
      refine le_antisymm ?_ (iSup_le fun M =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hW_le M) hs0)))
      -- Show `∀ ε > 0`, `ofReal (exp (s (W ω - ε))) ≤ ⨆ M, ofReal (exp (s W_fin M ω))`
      by_cases hs_zero : s = 0
      · subst hs_zero
        simp only [zero_mul, Real.exp_zero]
        exact le_iSup (fun _ : ℕ => ENNReal.ofReal 1) 0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        -- Use continuity of `u ↦ ofReal (exp (s * u))` and `Tendsto (W_fin · ω) atTop (𝓝 (W ω))`
        have htend_enn : Tendsto (fun M => ENNReal.ofReal (W_fin M ω)) atTop (𝓝 (W_enn ω)) := by
          rw [hW_enn_eq ω]
          exact tendsto_atTop_iSup (hW_fin_mono ω)
        have htend_W : Tendsto (fun M => W_fin M ω) atTop (𝓝 (W ω)) := by
          have h1 := (ENNReal.continuousAt_toReal hω).tendsto.comp htend_enn
          refine h1.congr fun M => ?_
          exact ENNReal.toReal_ofReal (hW_fin_nn M ω)
        have htend_exp : Tendsto (fun M => ENNReal.ofReal (Real.exp (s * W_fin M ω)))
            atTop (𝓝 (ENNReal.ofReal (Real.exp (s * W ω)))) :=
          ((ENNReal.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).tendsto (W ω)).comp htend_W
        exact le_of_tendsto htend_exp (Eventually.of_forall fun M =>
          le_iSup (fun k => ENNReal.ofReal (Real.exp (s * W_fin k ω))) M)
    have hlint_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (s * T / (1 - 2 * s * N))) := by
      rw [lintegral_congr_ae hsup_ae,
        lintegral_iSup (f := fun M ω => ENNReal.ofReal (Real.exp (s * W_fin M ω)))
          (fun M => ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul (hW_fin_m M))))
          (fun M₁ M₂ hle ω => by
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.2
            apply mul_le_mul_of_nonneg_left _ hs0
            have h1 := hW_fin_mono ω hle
            exact (ENNReal.ofReal_le_ofReal_iff (hW_fin_nn M₂ ω)).1 h1)]
      refine iSup_le fun M => ?_
      obtain ⟨hintM, hleM⟩ := (hfin_pkg M).2 s hs0 hsN
      rw [← ofReal_integral_eq_lintegral_ofReal hintM (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hleM
    have hint_exp : Integrable (fun ω => Real.exp (s * W ω)) μ := by
      refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hW_m)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ ω, ‖Real.exp (s * W ω)‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂μ :=
        lintegral_congr fun ω => Real.enorm_eq_ofReal (Real.exp_pos _).le
      rw [hcongr]
      exact lt_of_le_of_lt hlint_exp ENNReal.ofReal_lt_top
    refine ⟨hint_exp, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hint_exp.aestronglyMeasurable]
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_exp
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoR
  -- (4) & (5) Chernoff tail and excess tail integral
  have htail : ∀ b2 : ℝ, μ.real {ω | b2 < W ω} ≤ Real.exp (-(b2 - 2 * T) / (4 * N)) := by
    have hs_pos : 0 ≤ (1 : ℝ) / (4 * N) := by positivity
    have hs_lt : 2 * (1 / (4 * N)) * N < 1 := by
      have : 2 * (1 / (4 * N)) * N = 1 / 2 := by field_simp [hN.ne']; ring
      linarith
    obtain ⟨hint, hmgf⟩ := hMGF (1 / (4 * N)) hs_pos hs_lt
    have hrhs_eq : (1 / (4 * N)) * T / (1 - 2 * (1 / (4 * N)) * N) = T / (2 * N) := by
      field_simp [hN.ne']
      ring
    rw [hrhs_eq] at hmgf
    exact fun b2 => gaussian_quad_tail_of_mgf hN hW_m hint hmgf
  have hexcess : ∀ b2 : ℝ, Integrable (fun ω => max (W ω - b2) 0) μ ∧
      ∫ ω, max (W ω - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N)) :=
    fun b2 => excess_tail_integral_le hN hW_m fun t _ => htail t
  exact ⟨hae_fin, hW_exp, hMGF, htail, hexcess⟩

end PauliFierzUV.PaperII
