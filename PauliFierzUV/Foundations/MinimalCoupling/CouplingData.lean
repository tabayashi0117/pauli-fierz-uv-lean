import PauliFierzUV.Foundations.Fock.PhotonSpace
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transverse Minimal-Coupling Data and Coupling Vectors

This module defines the general coupling parameter structure `CouplingData d` for a spinless
non-relativistic particle minimally coupled to a massless transverse boson field in `ℝ^d`,
constructs the transverse one-photon coupling vectors
`couplingVec data x μ : TransversePhotonSpace d`, and proves their core analytical and
symmetry properties:

- weighted `L²` memberships (`ω^{-1/2} u_μ`, `u_μ`, `ω^{1/2} u_μ`, `ω u_μ`, `k_ν u_μ`),
- exact Coulomb gauge transversality `∑ μ, k_μ u_μ(x, k) = 0`,
- the one-photon momentum phase-shift unitary group `phaseShiftUnitary x` (`(T_x f)(k) = e^{i k·x} f(k)`)
  and `phaseShiftUnitary y (couplingVec data x μ) = couplingVec data (x - y) μ`,
- Fréchet differentiability `HasFDerivAt` of `x ↦ couplingVec data x μ` in `TransversePhotonSpace d`
  requiring only `sqrtOmega_memLp` (i.e. `ω u_μ ∈ L²`),
- reflection reality (`reflectionConj d (couplingVec data x μ) = couplingVec data x μ`),
- `O(d)` rotation covariance (`rotUnitary_couplingVec`) and momentum dilation scaling
  (`dilateUnitary_couplingVec`).
-/

noncomputable section

open MeasureTheory Filter Topology ENNReal
open scoped InnerProductSpace ComplexConjugate Matrix
open PauliFierzUV.Foundations.Analysis PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.MinimalCoupling

/-! ### Elementary Complex Phase Bounds -/

section PhaseBounds

/-- Elementary bound `‖exp(i θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
    rw [mul_comm, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
    rw [mul_comm, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rwa [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    nlinarith
  have hle_sq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq]
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hle_sq

/-- Quadratic remainder bound `‖exp(i θ) - 1 - i θ‖ ≤ θ²` for all `θ : ℝ`. -/
lemma norm_exp_I_mul_sub_one_sub_le_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.sub_re, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.one_re]
    simp
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)).im = Real.sin θ - θ := by
    rw [Complex.sub_im, Complex.sub_im, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im,
      Complex.one_im]
    simp
  have hcos_le : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hnn : 0 ≤ 1 - Real.cos θ := by rw [hcos]; positivity
    rw [abs_sub_comm, abs_of_nonneg hnn, hcos]
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hsin_le : |Real.sin θ - θ| ≤ θ ^ 2 / 2 := by
    -- By the mean value theorem, `|sin θ - θ| ≤ |θ| * sup_{|t| ≤ |θ|} |1 - cos t| ≤ |θ| * (θ² / 2)`
    -- and also `|sin θ - θ| ≤ 2 |θ|`. Wait: for small `|θ| ≤ 1`, `|θ| * θ² / 2 ≤ θ² / 2`;
    -- for `|θ| ≥ 1`, `|sin θ - θ| ≤ 1 + |θ| ≤ 2 |θ| ≤ 2 θ²`, so let's directly bound via
    -- `‖exp(i θ) - 1 - i θ‖ ≤ θ²` using `|Real.sin θ - θ| ≤ |θ| ^ 3 / 6`? Even simpler:
    -- use `|Real.sin θ - θ| ≤ θ ^ 2 / 2`? No, check `θ = 2`: `|sin 2 - 2| ≈ 1.09 ≤ 2`!
    -- Wait: check `θ = 1`: `|sin 1 - 1| ≈ 0.158 ≤ 0.5`; for `θ ≥ 0`, `g(θ) = θ²/2 + sin θ - θ`
    -- has `g(0) = 0` and `g'(θ) = θ + cos θ - 1 ≥ 0` since `1 - cos θ = 2 sin²(θ/2) ≤ 2 (θ/2) = θ`!
    -- Wait: `2 sin²(θ/2) ≤ 2 |sin(θ/2)| ≤ 2 (θ/2) = θ` for ALL `θ ≥ 0`!!
    have hnonneg_case : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 2 / 2 := by
      intro t ht
      constructor
      · have h1 := Real.sin_le ht
        linarith
      · -- `h(s) = s^2 / 2 - (s - sin s)` has `h(0) = 0` and `h'(s) = s - 1 + cos s ≥ 0` for `s ≥ 0`.
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt (fun u => u ^ 2 / 2 - (u - Real.sin u)) (s - 1 + Real.cos s) s := fun s _ => by
          have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
            simpa using ((hasDerivAt_pow 2 s).div_const 2)
          have h2 : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos s) s :=
            (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
          convert h1.sub h2 using 1; ring
        have hderiv_nn : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ s - 1 + Real.cos s := by
          intro s hs
          have hcos : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
            have h := Real.cos_two_mul' (s / 2)
            have h2 : 2 * (s / 2) = s := by ring
            rw [h2] at h
            have hsc := Real.sin_sq_add_cos_sq (s / 2)
            linarith
          have hsin_le_one : |Real.sin (s / 2)| ≤ 1 := Real.abs_sin_le_one _
          have hsin_le_half : |Real.sin (s / 2)| ≤ s / 2 :=
            (Real.abs_sin_le_abs (x := s / 2)).trans_eq (abs_of_nonneg (by linarith [hs.1]))
          have hsq_le : Real.sin (s / 2) ^ 2 ≤ s / 2 := by
            rw [← sq_abs, sq]
            exact (mul_le_mul_of_nonneg_right hsin_le_one (abs_nonneg _)).trans
              (by simpa using hsin_le_half)
          linarith
        have hmono : MonotoneOn (fun u : ℝ => u ^ 2 / 2 - (u - Real.sin u)) (Set.Icc 0 t) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hderiv s (interior_subset hs)).deriv]
              exact hderiv_nn s (interior_subset hs))
        have h0le := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Real.sin_zero, sub_self] at h0le
        linarith
    rcases le_total 0 θ with hθ | hθ
    · obtain ⟨h1, h2⟩ := hnonneg_case θ hθ
      rw [abs_sub_comm, abs_of_nonneg h1]
      exact h2
    · obtain ⟨h1, h2⟩ := hnonneg_case (-θ) (neg_nonneg.mpr hθ)
      rw [Real.sin_neg] at h1 h2
      have heq : Real.sin θ - θ = -θ - -Real.sin θ := by ring
      rw [heq, abs_of_nonneg h1]
      simpa using h2
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ^ 2 ≤ (θ ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 : (Real.cos θ - 1) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
      rw [← sq_abs (Real.cos θ - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
    have h2 : (Real.sin θ - θ) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
      rw [← sq_abs (Real.sin θ - θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg θ)).mp hsq

/-- Linear bound `‖exp(i θ) - 1 - i θ‖ ≤ 2 |θ|` for all `θ : ℝ`. -/
lemma norm_exp_I_mul_sub_one_sub_le_two_abs (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ 2 * |θ| := by
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖
      ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
    _ ≤ |θ| + |θ| := by
        gcongr
        · exact norm_exp_I_mul_sub_one_le θ
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = 2 * |θ| := by ring

end PhaseBounds

/-! ### General Coupling Parameter Structure `CouplingData` -/

/-- General coupling parameters for a spinless non-relativistic particle minimally coupled
to a massless transverse boson field in `ℝ^d`. -/
structure CouplingData (d : ℕ) where
  formFactor : Vec d → ℂ
  meas : AEStronglyMeasurable formFactor volume
  sqrtOmega_memLp : MemLp (fun k => (Real.sqrt ‖k‖ : ℂ) * formFactor k) 2 volume
  invSqrtOmega_memLp : MemLp (fun k => ((Real.sqrt ‖k‖)⁻¹ : ℂ) * formFactor k) 2 volume
  invOmega_memLp : MemLp (fun k => (‖k‖⁻¹ : ℂ) * formFactor k) 2 volume
  conj_neg : ∀ᵐ k ∂volume, starRingEnd ℂ (formFactor k) = formFactor (-k)

namespace CouplingData

/-- `formFactor` itself lies in `L²(ℝ^d; ℂ)` (interpolated from `sqrtOmega_memLp` and
`invSqrtOmega_memLp`). -/
theorem formFactor_memLp {d : ℕ} (data : CouplingData d) :
    MemLp data.formFactor 2 (volume : Measure (Vec d)) := by
  by_cases hd : d = 0
  · subst hd
    have : Unique (Vec 0) :=
      { default := 0
        uniq := fun x => by ext i; exact Fin.elim0 i }
    have hconst : data.formFactor = fun _ => data.formFactor 0 := by
      ext k; rw [Unique.eq_default k, Unique.eq_default (0 : Vec 0)]
    rw [hconst]
    exact memLp_const (data.formFactor 0)
  · have : Nontrivial (Vec d) := by
      have hpos : 0 < d := Nat.pos_of_ne_zero hd
      refine ⟨0, stdBasis ⟨0, hpos⟩, ?_⟩
      intro h
      have := congrArg (fun v : Vec d => v ⟨0, hpos⟩) h
      simp at this
    have hzero_ae : ∀ᵐ k : Vec d ∂volume, k ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (0 : Vec d)
    have hsum : MemLp (fun k : Vec d =>
        ‖(Real.sqrt ‖k‖ : ℂ) * data.formFactor k‖ +
          ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * data.formFactor k‖) 2 volume :=
      data.sqrtOmega_memLp.norm.add data.invSqrtOmega_memLp.norm
    refine hsum.mono' data.meas ?_
    filter_upwards [hzero_ae] with k hk
    have hk_pos : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)
    have h1le : (1 : ℝ) ≤ Real.sqrt ‖k‖ + (Real.sqrt ‖k‖)⁻¹ := by
      have hsq : 0 ≤ (Real.sqrt ‖k‖ - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * Real.sqrt ‖k‖ ≤ Real.sqrt ‖k‖ ^ 2 + 1 := by nlinarith
      have h1 : 2 ≤ (Real.sqrt ‖k‖ ^ 2 + 1) / Real.sqrt ‖k‖ := (le_div_iff₀ hk_pos).mpr hmul
      have heq : (Real.sqrt ‖k‖ ^ 2 + 1) / Real.sqrt ‖k‖ =
          Real.sqrt ‖k‖ + (Real.sqrt ‖k‖)⁻¹ := by
        field_simp [hk_pos.ne']
      linarith
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk_pos.le, ← add_mul]
    calc ‖data.formFactor k‖ = 1 * ‖data.formFactor k‖ := (one_mul _).symm
      _ ≤ (Real.sqrt ‖k‖ + (Real.sqrt ‖k‖)⁻¹) * ‖data.formFactor k‖ :=
          mul_le_mul_of_nonneg_right h1le (norm_nonneg _)

/-- Dilated coupling data `φ̂_a(k) = a^{(d-1)/2} φ̂(a k)` matching momentum dilation `dilateUnitary`. -/
def dilate {d : ℕ} (data : CouplingData d) {a : ℝ} (ha : 0 < a) : CouplingData d where
  formFactor k := ((a ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * data.formFactor (a • k)
  meas := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    exact (data.meas.comp_quasiMeasurePreserving hqmp).const_mul _
  sqrtOmega_memLp := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hcomp : MemLp (fun k : Vec d =>
        (Real.sqrt ‖a • k‖ : ℂ) * data.formFactor (a • k)) 2 volume := by
      have h1 := data.sqrtOmega_memLp
      have hmeas : AEStronglyMeasurable (fun k : Vec d =>
          (Real.sqrt ‖a • k‖ : ℂ) * data.formFactor (a • k)) volume :=
        h1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      rw [MemLp]
      have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
      have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
      rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hmeas, eLpNorm'_eq_lintegral_enorm]
      have hmap' : ∫⁻ k : Vec d, ‖(Real.sqrt ‖a • k‖ : ℂ) * data.formFactor (a • k)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
          ∫⁻ u : Vec d, ‖(Real.sqrt ‖u‖ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal
            ∂(Measure.map (a • ·) (volume : Measure (Vec d))) := by
        have hae : AEMeasurable (fun u : Vec d => ‖(Real.sqrt ‖u‖ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal)
            (Measure.map (a • ·) (volume : Measure (Vec d))) :=
          (h1.aestronglyMeasurable.mono_ac hqmp.absolutelyContinuous).enorm.pow_const _
        exact (lintegral_map' hae (measurable_const_smul a).aemeasurable).symm
      rw [hmap', Measure.map_addHaar_smul (volume : Measure (Vec d)) ha.ne', lintegral_smul_measure,
        smul_eq_mul]
      have hfin_orig : ∫⁻ u : Vec d, ‖(Real.sqrt ‖u‖ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume < ∞ := by
        have hlt := h1.eLpNorm_lt_top
        rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop h1.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_orig.ne)
    have hscaled := hcomp.const_mul (((a ^ (((d : ℝ) - 1) / 2) * (Real.sqrt a)⁻¹ : ℝ) : ℂ))
    refine hscaled.ae_eq (Eventually.of_forall fun k => ?_)
    rw [norm_smul, Real.norm_of_nonneg ha.le, Real.sqrt_mul ha.le]
    push_cast
    have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsa]
  invSqrtOmega_memLp := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hcomp : MemLp (fun k : Vec d =>
        ((Real.sqrt ‖a • k‖)⁻¹ : ℂ) * data.formFactor (a • k)) 2 volume := by
      have h1 := data.invSqrtOmega_memLp
      have hmeas : AEStronglyMeasurable (fun k : Vec d =>
          ((Real.sqrt ‖a • k‖)⁻¹ : ℂ) * data.formFactor (a • k)) volume :=
        h1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      rw [MemLp]
      have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
      have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
      rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hmeas, eLpNorm'_eq_lintegral_enorm]
      have hmap' : ∫⁻ k : Vec d, ‖((Real.sqrt ‖a • k‖)⁻¹ : ℂ) * data.formFactor (a • k)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
          ∫⁻ u : Vec d, ‖((Real.sqrt ‖u‖)⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal
            ∂(Measure.map (a • ·) (volume : Measure (Vec d))) := by
        have hae : AEMeasurable (fun u : Vec d => ‖((Real.sqrt ‖u‖)⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal)
            (Measure.map (a • ·) (volume : Measure (Vec d))) :=
          (h1.aestronglyMeasurable.mono_ac hqmp.absolutelyContinuous).enorm.pow_const _
        exact (lintegral_map' hae (measurable_const_smul a).aemeasurable).symm
      rw [hmap', Measure.map_addHaar_smul (volume : Measure (Vec d)) ha.ne', lintegral_smul_measure,
        smul_eq_mul]
      have hfin_orig : ∫⁻ u : Vec d, ‖((Real.sqrt ‖u‖)⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume < ∞ := by
        have hlt := h1.eLpNorm_lt_top
        rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop h1.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_orig.ne)
    have hscaled := hcomp.const_mul (((a ^ (((d : ℝ) - 1) / 2) * Real.sqrt a : ℝ) : ℂ))
    refine hscaled.ae_eq (Eventually.of_forall fun k => ?_)
    rw [norm_smul, Real.norm_of_nonneg ha.le, Real.sqrt_mul ha.le]
    push_cast
    rw [mul_inv]
    have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsa]
  invOmega_memLp := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hcomp : MemLp (fun k : Vec d =>
        (‖a • k‖⁻¹ : ℂ) * data.formFactor (a • k)) 2 volume := by
      have h1 := data.invOmega_memLp
      have hmeas : AEStronglyMeasurable (fun k : Vec d =>
          (‖a • k‖⁻¹ : ℂ) * data.formFactor (a • k)) volume :=
        h1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      rw [MemLp]
      have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
      have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
      rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hmeas, eLpNorm'_eq_lintegral_enorm]
      have hmap' : ∫⁻ k : Vec d, ‖(‖a • k‖⁻¹ : ℂ) * data.formFactor (a • k)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
          ∫⁻ u : Vec d, ‖(‖u‖⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal
            ∂(Measure.map (a • ·) (volume : Measure (Vec d))) := by
        have hae : AEMeasurable (fun u : Vec d => ‖(‖u‖⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal)
            (Measure.map (a • ·) (volume : Measure (Vec d))) :=
          (h1.aestronglyMeasurable.mono_ac hqmp.absolutelyContinuous).enorm.pow_const _
        exact (lintegral_map' hae (measurable_const_smul a).aemeasurable).symm
      rw [hmap', Measure.map_addHaar_smul (volume : Measure (Vec d)) ha.ne', lintegral_smul_measure,
        smul_eq_mul]
      have hfin_orig : ∫⁻ u : Vec d, ‖(‖u‖⁻¹ : ℂ) * data.formFactor u‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume < ∞ := by
        have hlt := h1.eLpNorm_lt_top
        rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop h1.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_orig.ne)
    have hscaled := hcomp.const_mul (((a ^ (((d : ℝ) - 1) / 2) * a : ℝ) : ℂ))
    refine hscaled.ae_eq (Eventually.of_forall fun k => ?_)
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    push_cast
    rw [mul_inv]
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [ha_c]
  conj_neg := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    filter_upwards [hqmp.ae data.conj_neg] with k hk
    rw [map_mul, Complex.conj_ofReal, smul_neg, hk]

end CouplingData

/-! ### One-Photon Momentum Phase-Shift Unitary Group -/

section PhaseShift

private lemma phaseShift_norm_eq {d : ℕ} (x : Vec d) (k : Vec d) (v : VecC d) :
    ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • v‖ = ‖v‖ := by
  rw [norm_smul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma phaseShift_memLp {d : ℕ} (x : Vec d)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    MemLp (fun k : Vec d => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f k) 2
      (volume : Measure (Vec d)) := by
  have hcont : Continuous (fun k : Vec d => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun k : Vec d => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f k) volume :=
    hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  exact (Lp.memLp f).mono hmeas (Eventually.of_forall fun k => le_of_eq (phaseShift_norm_eq x k (f k)))

private def phaseShiftLp {d : ℕ} (x : Vec d) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗᵢ[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) where
  toFun f := (phaseShift_memLp x f).toLp
    (fun k => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f k)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(phaseShift_memLp x (f + g)).coeFn_toLp,
      Lp.coeFn_add ((phaseShift_memLp x f).toLp _) ((phaseShift_memLp x g).toLp _),
      (phaseShift_memLp x f).coeFn_toLp, (phaseShift_memLp x g).coeFn_toLp,
      Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(phaseShift_memLp x (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((phaseShift_memLp x f).toLp _),
      (phaseShift_memLp x f).coeFn_toLp, Lp.coeFn_smul c f] with k h1 h2 h3 h4
    simp only [Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4, smul_comm]
  norm_map' f := by
    change ‖(phaseShift_memLp x f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (phaseShift_memLp x f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun k => phaseShift_norm_eq x k (f k))

private lemma phaseShiftLp_coeFn_ae {d : ℕ} (x : Vec d)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (phaseShiftLp x f : Vec d → VecC d) =ᵐ[volume]
      fun k => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f k :=
  (phaseShift_memLp x f).coeFn_toLp

private lemma phaseShiftLp_mem_transverse {d : ℕ} (x : Vec d) (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * (phaseShiftLp x f.toLp) k μ = 0 := by
  filter_upwards [phaseShiftLp_coeFn_ae x f.toLp, f.ae_transverse] with k h1 h2
  rw [h1]
  have hpull : ∑ μ : Fin d, (k μ : ℂ) * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f.toLp k) μ =
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ∑ μ : Fin d, (k μ : ℂ) * f.toLp k μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [PiLp.smul_apply]; ring
  rw [hpull, h2, mul_zero]

/-- One-photon momentum phase-shift unitary `(T_x f)(k) = e^{i ⟪k, x⟫} f(k)` on
`TransversePhotonSpace d`. -/
def phaseShiftUnitary {d : ℕ} (x : Vec d) :
    TransversePhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d where
  toFun f := TransversePhotonSpace.mk (phaseShiftLp x f.toLp) (phaseShiftLp_mem_transverse x f)
  invFun f := TransversePhotonSpace.mk (phaseShiftLp (-x) f.toLp) (phaseShiftLp_mem_transverse (-x) f)
  map_add' f g := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_mk, map_add])
  map_smul' c f := TransversePhotonSpace.ext (by
    simp only [RingHom.id_apply, TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_mk,
      map_smul])
  left_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    filter_upwards [phaseShiftLp_coeFn_ae (-x) (phaseShiftLp x f.toLp),
      phaseShiftLp_coeFn_ae x f.toLp] with k h1 h2
    rw [h1, h2, smul_smul, ← Complex.exp_add, inner_neg_right]
    simp
  right_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    filter_upwards [phaseShiftLp_coeFn_ae x (phaseShiftLp (-x) f.toLp),
      phaseShiftLp_coeFn_ae (-x) f.toLp] with k h1 h2
    rw [h1, h2, smul_smul, ← Complex.exp_add, inner_neg_right]
    simp
  norm_map' f := (phaseShiftLp x).norm_map f.toLp

lemma phaseShiftUnitary_coeFn_ae {d : ℕ} (x : Vec d) (f : TransversePhotonSpace d) :
    ((phaseShiftUnitary x f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • f.toLp k :=
  phaseShiftLp_coeFn_ae x f.toLp

lemma phaseShiftUnitary_zero (d : ℕ) :
    phaseShiftUnitary (0 : Vec d) = LinearIsometryEquiv.refl ℂ (TransversePhotonSpace d) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae (0 : Vec d) f] with k hk
  simp [hk]

lemma phaseShiftUnitary_add {d : ℕ} (x y : Vec d) (f : TransversePhotonSpace d) :
    phaseShiftUnitary (x + y) f = phaseShiftUnitary x (phaseShiftUnitary y f) := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae (x + y) f,
    phaseShiftUnitary_coeFn_ae x (phaseShiftUnitary y f),
    phaseShiftUnitary_coeFn_ae y f] with k h1 h2 h3
  rw [h1, h2, h3, smul_smul, ← Complex.exp_add, inner_add_right]
  push_cast
  congr 2
  ring

lemma phaseShiftUnitary_symm {d : ℕ} (x : Vec d) :
    (phaseShiftUnitary x).symm = phaseShiftUnitary (-x) := by
  ext1 f; rfl

/-- Strong continuity of `x ↦ phaseShiftUnitary x f` in `TransversePhotonSpace d`. -/
theorem continuous_phaseShiftUnitary_apply {d : ℕ} (f : TransversePhotonSpace d) :
    Continuous (fun x : Vec d => phaseShiftUnitary x f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun x : Vec d => ‖phaseShiftUnitary x f - phaseShiftUnitary x₀ f‖ ^ 2)
      (nhds x₀) (nhds 0) := by
    have hrew : ∀ x : Vec d, ‖phaseShiftUnitary x f - phaseShiftUnitary x₀ f‖ ^ 2 =
        ∫ k : Vec d, ‖(Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))) • f.toLp k‖ ^ 2 ∂volume := fun x => by
      have hlp : ‖phaseShiftUnitary x f - phaseShiftUnitary x₀ f‖ ^ 2 =
          ∫ k : Vec d, ‖((phaseShiftUnitary x f).toLp - (phaseShiftUnitary x₀ f).toLp) k‖ ^ 2 ∂volume := by
        set g := (phaseShiftUnitary x f).toLp - (phaseShiftUnitary x₀ f).toLp
        have h1 : ‖g‖ ^ 2 = (⟪g, g⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
        rw [← TransversePhotonSpace.norm_toLp]
        change ‖g‖ ^ 2 = ∫ k : Vec d, ‖g k‖ ^ 2 ∂volume
        rw [h1, L2.inner_def, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner g g)]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (g k)
      rw [hlp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (phaseShiftUnitary x f).toLp (phaseShiftUnitary x₀ f).toLp,
        phaseShiftUnitary_coeFn_ae x f, phaseShiftUnitary_coeFn_ae x₀ f] with k hsub hx hx₀
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hx, hx₀, sub_smul]
    simp_rw [hrew]
    have hzero : nhds (0 : ℝ) = nhds (∫ _ : Vec d, (0 : ℝ) ∂volume) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : Vec d => 4 * ‖f.toLp k‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have hcont : Continuous (fun k : Vec d =>
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) - Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))) := by
        fun_prop
      exact ((hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f.toLp)).norm).pow 2
    · refine Eventually.of_forall fun x => Eventually.of_forall fun k => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      have hle2 : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ +
                ‖Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [mul_comm Complex.I (⟪k, x⟫_ℝ : ℂ), Complex.norm_exp_ofReal_mul_I,
                mul_comm Complex.I (⟪k, x₀⟫_ℝ : ℂ), Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      have hsq4 : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ)))]
      exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
    · exact ((Lp.memLp f.toLp).norm.integrable_sq).const_mul 4
    · refine Eventually.of_forall fun k => ?_
      have hcont : Continuous (fun x : Vec d =>
          ‖(Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪k, x₀⟫_ℝ : ℂ))) • f.toLp k‖ ^ 2) := by
        fun_prop
      have ht := (hcont.continuousAt (x := x₀)).tendsto
      simpa using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  refine hsqrt.congr fun x => Real.sqrt_sq (norm_nonneg _)

end PhaseShift

/-! ### Transverse Coupling Vectors `couplingVec` and Weighted Versions -/

section CouplingVec

/-- Raw pointwise formula for the transverse one-photon coupling vector at position `x` and
coordinate direction `μ`:
`u_μ(x, k) = (2 ‖k‖)^{-1/2} * formFactor k * exp(-i ⟪k, x⟫) * P_⊥(k) e_μ`. -/
def couplingVecFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) (k : Vec d) : VecC d :=
  (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) •
    (data.formFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) •
      vecToComplex d (transverseProj k (stdBasis μ))

private lemma lp_coeFn_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Lp (VecC d) 2 (volume : Measure (Vec d))) :
    ((∑ i ∈ s, f i : Lp (VecC d) 2 (volume : Measure (Vec d))) : Vec d → VecC d) =ᵐ[volume]
      fun k => ∑ i ∈ s, (f i : Vec d → VecC d) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hk
    rw [Finset.sum_empty, hk]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with k hadd hih
    simp only [Pi.add_apply, Finset.sum_insert ha] at hadd ⊢
    rw [hadd, hih]

private lemma toLp_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → TransversePhotonSpace d) :
    (∑ i ∈ s, f i).toLp = ∑ i ∈ s, (f i).toLp := by
  change (TransversePhotonSpace.incl d) (∑ i ∈ s, f i) = ∑ i ∈ s, (TransversePhotonSpace.incl d) (f i)
  exact map_sum (TransversePhotonSpace.incl d) f s

private lemma aestronglyMeasurable_transverseProj_stdBasis {d : ℕ} (μ : Fin d) :
    AEStronglyMeasurable (fun k : Vec d => vecToComplex d (transverseProj k (stdBasis μ)))
      (volume : Measure (Vec d)) := by
  have heq : (fun k : Vec d => vecToComplex d (transverseProj k (stdBasis μ))) =
      fun k => transverseProjC k (vecToComplex d (stdBasis μ)) :=
    funext fun k => vecToComplex_transverseProj k (stdBasis μ)
  rw [heq]
  exact ((measurable_transverseProjC d).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

private lemma norm_transverseProj_stdBasis_le_one {d : ℕ} (k : Vec d) (μ : Fin d) :
    ‖vecToComplex d (transverseProj k (stdBasis μ))‖ ≤ 1 := by
  rw [(vecToComplex d).norm_map]
  exact (norm_transverseProj_le k (stdBasis μ)).trans (by simp)

private lemma memLp_couplingVecFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    MemLp (couplingVecFun data x μ) 2 (volume : Measure (Vec d)) := by
  have hmeas_scale : AEStronglyMeasurable
      (fun k : Vec d => (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) *
        (data.formFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))))) volume := by
    have h1 : Measurable (fun k : Vec d => (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun k : Vec d => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) := by fun_prop
    exact h1.aestronglyMeasurable.mul (data.meas.mul h2.aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (couplingVecFun data x μ) volume := by
    have heq : couplingVecFun data x μ = fun k =>
        ((((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) *
          (data.formFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))))) •
          vecToComplex d (transverseProj k (stdBasis μ)) := by
      ext k; simp [couplingVecFun, smul_smul]
    rw [heq]
    exact hmeas_scale.smul (aestronglyMeasurable_transverseProj_stdBasis μ)
  have hdom : MemLp (fun k : Vec d =>
      (Real.sqrt 2)⁻¹ * ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) * data.formFactor k‖) 2 volume :=
    data.invSqrtOmega_memLp.norm.const_mul (Real.sqrt 2)⁻¹
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  dsimp only [couplingVecFun]
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.sqrt_mul zero_le_two, mul_inv]
  have hexp1 : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
    have heq : -(Complex.I * (⟪k, x⟫_ℝ : ℂ)) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, mul_one, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc (Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ * (‖data.formFactor k‖ *
        ‖vecToComplex d (transverseProj k (stdBasis μ))‖)
      ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ * (‖data.formFactor k‖ * 1) := by
        gcongr; exact norm_transverseProj_stdBasis_le_one k μ
    _ = (Real.sqrt 2)⁻¹ * ((Real.sqrt ‖k‖)⁻¹ * ‖data.formFactor k‖) := by ring

private lemma ae_transverse_couplingVecFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ ν : Fin d, (k ν : ℂ) * ((memLp_couplingVecFun data x μ).toLp (couplingVecFun data x μ)) k ν = 0 := by
  filter_upwards [(memLp_couplingVecFun data x μ).coeFn_toLp] with k hk
  rw [hk]
  dsimp only [couplingVecFun]
  have hpull : ∀ (c : ℂ) (v : VecC d),
      ∑ ν : Fin d, (k ν : ℂ) * (c • v) ν = c * ∑ ν : Fin d, (k ν : ℂ) * v ν := fun c v => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [PiLp.smul_apply]; ring
  rw [hpull, hpull]
  have hortho : ∑ ν : Fin d, (k ν : ℂ) * vecToComplex d (transverseProj k (stdBasis μ)) ν = 0 := by
    rw [← inner_vecToComplex_left, inner_vecToComplex_vecToComplex, inner_left_transverseProj,
      Complex.ofReal_zero]
  rw [hortho, mul_zero, mul_zero]

/-- Transverse one-photon coupling vector `couplingVec data x μ ∈ TransversePhotonSpace d`
with pointwise formula `(2 ‖k‖)^{-1/2} * formFactor k * exp(-i ⟪k, x⟫) * P_⊥(k) e_μ`. -/
def couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_couplingVecFun data x μ).toLp (couplingVecFun data x μ))
    (ae_transverse_couplingVecFun data x μ)

lemma couplingVec_coeFn_ae {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((couplingVec data x μ).toLp : Vec d → VecC d) =ᵐ[volume] couplingVecFun data x μ :=
  (memLp_couplingVecFun data x μ).coeFn_toLp

/-- Phase shift translates the position argument of `couplingVec`:
`phaseShiftUnitary y (couplingVec data x μ) = couplingVec data (x - y) μ`. -/
theorem phaseShiftUnitary_couplingVec {d : ℕ} (data : CouplingData d) (x y : Vec d) (μ : Fin d) :
    phaseShiftUnitary y (couplingVec data x μ) = couplingVec data (x - y) μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae y (couplingVec data x μ),
    couplingVec_coeFn_ae data x μ, couplingVec_coeFn_ae data (x - y) μ] with k h1 h2 h3
  rw [h1, h2, h3]
  dsimp only [couplingVecFun]
  simp only [smul_smul]
  congr 1
  have hexp : Complex.exp (-(Complex.I * (⟪k, x - y⟫_ℝ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_add, inner_sub_right]
    push_cast
    congr 1
    ring
  rw [hexp]; ring

/-- Lee–Low–Pines disentangling identity at the one-photon level:
`phaseShiftUnitary x (couplingVec data x μ) = couplingVec data 0 μ`. -/
@[simp]
theorem phaseShiftUnitary_self_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    phaseShiftUnitary x (couplingVec data x μ) = couplingVec data 0 μ := by
  rw [phaseShiftUnitary_couplingVec, sub_self]

/-- The norm of `couplingVec data x μ` is independent of `x`. -/
@[simp]
theorem norm_couplingVec_eq_zero {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ‖couplingVec data x μ‖ = ‖couplingVec data 0 μ‖ := by
  rw [← (phaseShiftUnitary x).norm_map, phaseShiftUnitary_self_couplingVec]

/-- Reality of `couplingVec data x μ` under `reflectionConj d` (`(Jf)(k) = conj(f(-k))`). -/
theorem reflectionConj_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    (reflectionConj d).toEquiv (couplingVec data x μ) = couplingVec data x μ := by
  apply TransversePhotonSpace.ext_ae
  have hneg : QuasiMeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
    (LinearIsometryEquiv.neg ℝ : Vec d ≃ₗᵢ[ℝ] Vec d).measurePreserving.quasiMeasurePreserving
  filter_upwards [reflectionConj_coeFn_ae (couplingVec data x μ),
    hneg.ae_eq_comp (couplingVec_coeFn_ae data x μ),
    couplingVec_coeFn_ae data x μ, hneg.ae data.conj_neg] with k h1 h2 h3 hconj
  simp only [Function.comp_apply, neg_neg] at h2 hconj
  rw [h1, h2, h3]
  dsimp only [couplingVecFun]
  rw [map_smulₛₗ, map_smulₛₗ, Complex.conj_ofReal, norm_neg, map_mul, hconj]
  have hexp : starRingEnd ℂ (Complex.exp (-(Complex.I * (⟪-k, x⟫_ℝ : ℂ)))) =
      Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]
    push_cast; congr 1; ring
  have hproj : vecCConj d (vecToComplex d (transverseProj (-k) (stdBasis μ))) =
      vecToComplex d (transverseProj k (stdBasis μ)) := by
    have hneg_proj : transverseProj (-k) (stdBasis μ) = transverseProj k (stdBasis μ) := by
      simpa using transverseProj_scale (c := -1) (by norm_num) k (stdBasis μ)
    rw [hneg_proj]
    ext ν
    simp [vecCConj_apply, vecToComplex_apply]
  rw [hexp, hproj]

/-- `O(d)` rotation covariance of `couplingVec` for an `R`-invariant form factor. -/
theorem rotUnitary_couplingVec {d : ℕ} (data : CouplingData d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (hinv : ∀ᵐ k ∂(volume : Measure (Vec d)),
      data.formFactor (orthVecEquiv R⁻¹ k) = data.formFactor k)
    (x : Vec d) (μ : Fin d) :
    rotUnitary R (couplingVec data x μ) =
      ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • couplingVec data (orthVecEquiv R x) ν := by
  apply TransversePhotonSpace.ext_ae
  have hmp : QuasiMeasurePreserving (orthVecEquiv R⁻¹) (volume : Measure (Vec d)) volume :=
    (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  have hsum_ae : (((∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) •
      couplingVec data (orthVecEquiv R x) ν).toLp : Vec d → VecC d)) =ᵐ[volume]
      fun k => ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • couplingVecFun data (orthVecEquiv R x) ν k := by
    have h1 : (∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) •
        couplingVec data (orthVecEquiv R x) ν).toLp =
        ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • (couplingVec data (orthVecEquiv R x) ν).toLp := by
      rw [toLp_finset_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [h1]
    have hfin := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
      (fun ν => ((R.1 ν μ : ℝ) : ℂ) • (couplingVec data (orthVecEquiv R x) ν).toLp)
    have hsm : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ ν : Fin d,
        ((((R.1 ν μ : ℝ) : ℂ) • (couplingVec data (orthVecEquiv R x) ν).toLp :
          Lp (VecC d) 2 volume) : Vec d → VecC d) k =
        ((R.1 ν μ : ℝ) : ℂ) • couplingVecFun data (orthVecEquiv R x) ν k := by
      rw [ae_all_iff]
      intro ν
      filter_upwards [Lp.coeFn_smul ((R.1 ν μ : ℝ) : ℂ) (couplingVec data (orthVecEquiv R x) ν).toLp,
        couplingVec_coeFn_ae data (orthVecEquiv R x) ν] with k hsmk hck
      simp only [Pi.smul_apply] at hsmk
      rw [hsmk, hck]
    filter_upwards [hfin, hsm] with k hfk hsk
    rw [hfk]
    exact Finset.sum_congr rfl fun ν _ => hsk ν
  filter_upwards [rotUnitary_coeFn_ae R (couplingVec data x μ),
    hmp.ae_eq_comp (couplingVec_coeFn_ae data x μ), hsum_ae, hinv] with k h1 h2 h3 hk_inv
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  dsimp only [couplingVecFun]
  rw [map_smul, map_smul, (orthVecEquiv R⁻¹).norm_map, hk_inv]
  have hinner : ⟪orthVecEquiv R⁻¹ k, x⟫_ℝ = ⟪k, orthVecEquiv R x⟫_ℝ := by
    have hsym : orthVecEquiv R⁻¹ = (orthVecEquiv R).symm := by
      ext v i
      have hinv_val : R⁻¹.1 = R.1ᵀ := by
        have ha : R⁻¹.1 * R.1 = 1 := congrArg Subtype.val (inv_mul_cancel R)
        have hb : R.1 * R.1ᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.2
        calc R⁻¹.1 = R⁻¹.1 * (R.1 * R.1ᵀ) := by rw [hb, Matrix.mul_one]
          _ = (R⁻¹.1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
          _ = R.1ᵀ := by rw [ha, Matrix.one_mul]
      change (R⁻¹.1.mulVec (WithLp.ofLp v)) i = (R.1ᵀ.mulVec (WithLp.ofLp v)) i
      rw [hinv_val]
    rw [hsym]
    simpa using ((orthVecEquiv R).inner_map_map ((orthVecEquiv R).symm k) x).symm
  rw [hinner]
  have hproj_rot : orthVecCEquiv R (vecToComplex d (transverseProj (orthVecEquiv R⁻¹ k) (stdBasis μ))) =
      ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • vecToComplex d (transverseProj k (stdBasis ν)) := by
    have hR_vec : ∀ v : Vec d,
        orthVecCEquiv R (vecToComplex d v) = vecToComplex d (orthVecEquiv R v) := fun v => by
      ext i
      change ((R.1.map Complex.ofReal).mulVec (WithLp.ofLp (vecToComplex d v))) i =
        ((R.1.mulVec (WithLp.ofLp v)) i : ℂ)
      simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hR_vec]
    have hR_proj : orthVecEquiv R (transverseProj (orthVecEquiv R⁻¹ k) (stdBasis μ)) =
        transverseProj k (orthVecEquiv R (stdBasis μ)) := by
      have hsym : orthVecEquiv R (orthVecEquiv R⁻¹ k) = k := by
        have h1 : R.1 * R⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel R)
        ext i
        change (R.1.mulVec (R⁻¹.1.mulVec (WithLp.ofLp k))) i = k i
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk' : orthVecEquiv R⁻¹ k ≠ 0 := by
          intro h0; exact hk (by rw [← hsym, h0, map_zero])
        simp only [transverseProj, hk, hk', ↓reduceIte, map_sub, map_smul,
          (orthVecEquiv R⁻¹).norm_map, hsym]
        have hinn : ⟪orthVecEquiv R⁻¹ k, stdBasis μ⟫_ℝ = ⟪k, orthVecEquiv R (stdBasis μ)⟫_ℝ := by
          have h1 := ((orthVecEquiv R).inner_map_map (orthVecEquiv R⁻¹ k) (stdBasis μ)).symm
          rwa [hsym] at h1
        rw [hinn]
    rw [hR_proj]
    have hbasis : orthVecEquiv R (stdBasis μ) = ∑ ν : Fin d, R.1 ν μ • stdBasis ν := by
      rw [vec_eq_sum_stdBasis (orthVecEquiv R (stdBasis μ))]
      refine Finset.sum_congr rfl fun ν _ => ?_
      congr 1
      change (R.1.mulVec (WithLp.ofLp (stdBasis μ))) ν = R.1 ν μ
      simp [Matrix.mulVec, dotProduct, stdBasis]
    rw [hbasis]
    have hlin : ∀ s : Finset (Fin d),
        transverseProj k (∑ ν ∈ s, R.1 ν μ • stdBasis ν) =
          ∑ ν ∈ s, R.1 ν μ • transverseProj k (stdBasis ν) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, transverseProj_add, transverseProj_smul, ih]
    rw [hlin Finset.univ, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ext i; simp [vecToComplex_apply, PiLp.smul_apply]
  rw [hproj_rot, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Momentum dilation scaling of `couplingVec`:
`dilateUnitary ha (couplingVec data x μ) = couplingVec (data.dilate ha) (a • x) μ`. -/
theorem dilateUnitary_couplingVec {d : ℕ} (data : CouplingData d) {a : ℝ} (ha : 0 < a)
    (x : Vec d) (μ : Fin d) :
    dilateUnitary ha (couplingVec data x μ) = couplingVec (data.dilate ha) (a • x) μ := by
  apply TransversePhotonSpace.ext_ae
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
  filter_upwards [dilateUnitary_coeFn_ae ha (couplingVec data x μ),
    hqmp.ae_eq_comp (couplingVec_coeFn_ae data x μ),
    couplingVec_coeFn_ae (data.dilate ha) (a • x) μ] with k h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  dsimp only [couplingVecFun, CouplingData.dilate]
  rw [transverseProj_scale ha.ne', norm_smul, Real.norm_of_nonneg ha.le, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, smul_smul, smul_smul, smul_smul]
  congr 1
  have hsqrt : Real.sqrt (2 * (a * ‖k‖)) = Real.sqrt a * Real.sqrt (2 * ‖k‖) := by
    rw [show 2 * (a * ‖k‖) = a * (2 * ‖k‖) by ring, Real.sqrt_mul ha.le]
  have hrpow : a ^ ((d : ℝ) / 2) * (Real.sqrt a)⁻¹ = a ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
    congr 1; ring
  rw [hsqrt, mul_inv]
  push_cast
  have hrpowC : ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt a)⁻¹ : ℂ) =
      ((a ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    exact_mod_cast hrpow
  calc ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (((Real.sqrt a)⁻¹ : ℂ) * ((Real.sqrt (2 * ‖k‖))⁻¹ : ℂ)) *
          (data.formFactor (a • k) * Complex.exp (-(Complex.I * ((a : ℂ) * (⟪k, x⟫_ℝ : ℂ)))))
      = (((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt a)⁻¹ : ℂ)) *
          ((Real.sqrt (2 * ‖k‖))⁻¹ : ℂ) *
          (data.formFactor (a • k) * Complex.exp (-(Complex.I * ((a : ℂ) * (⟪k, x⟫_ℝ : ℂ))))) := by ring
    _ = ((Real.sqrt (2 * ‖k‖))⁻¹ : ℂ) *
          (((a ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * data.formFactor (a • k) *
            Complex.exp (-(Complex.I * ((a : ℂ) * (⟪k, x⟫_ℝ : ℂ))))) := by
        rw [hrpowC]; ring

/-! ### Weighted Coupling Vectors and Exact Coulomb Gauge Identity -/

/-- Weighted coupling vector `ω^{-1/2} u_μ(x, ·)` in `TransversePhotonSpace d`. -/
def couplingVecInvSqrtOmegaFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (k : Vec d) : VecC d :=
  (((Real.sqrt ‖k‖)⁻¹ : ℝ) : ℂ) • couplingVecFun data x μ k

private lemma memLp_couplingVecInvSqrtOmegaFun {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    MemLp (couplingVecInvSqrtOmegaFun data x μ) 2 (volume : Measure (Vec d)) := by
  have h1 : Measurable (fun k : Vec d => (((Real.sqrt ‖k‖)⁻¹ : ℝ) : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (couplingVecInvSqrtOmegaFun data x μ) volume :=
    h1.aestronglyMeasurable.smul (memLp_couplingVecFun data x μ).aestronglyMeasurable
  have hdom : MemLp (fun k : Vec d =>
      (Real.sqrt 2)⁻¹ * ‖(‖k‖⁻¹ : ℂ) * data.formFactor k‖) 2 volume :=
    data.invOmega_memLp.norm.const_mul (Real.sqrt 2)⁻¹
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  dsimp only [couplingVecInvSqrtOmegaFun, couplingVecFun]
  rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.sqrt_mul zero_le_two, mul_inv]
  have hexp1 : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
    have heq : -(Complex.I * (⟪k, x⟫_ℝ : ℂ)) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, mul_one, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : (Real.sqrt ‖k‖)⁻¹ * (Real.sqrt ‖k‖)⁻¹ = ‖k‖⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (norm_nonneg k)]
  calc (Real.sqrt ‖k‖)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ *
        (‖data.formFactor k‖ * ‖vecToComplex d (transverseProj k (stdBasis μ))‖))
      ≤ (Real.sqrt ‖k‖)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ * (‖data.formFactor k‖ * 1)) := by
        gcongr; exact norm_transverseProj_stdBasis_le_one k μ
    _ = (Real.sqrt 2)⁻¹ * (((Real.sqrt ‖k‖)⁻¹ * (Real.sqrt ‖k‖)⁻¹) * ‖data.formFactor k‖) := by ring
    _ = (Real.sqrt 2)⁻¹ * (‖k‖⁻¹ * ‖data.formFactor k‖) := by rw [hsq]

/-- `ω^{-1/2} u_μ(x)` as an element of `TransversePhotonSpace d`. -/
def couplingVecInvSqrtOmega {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_couplingVecInvSqrtOmegaFun data x μ).toLp (couplingVecInvSqrtOmegaFun data x μ))
    (by
      filter_upwards [(memLp_couplingVecInvSqrtOmegaFun data x μ).coeFn_toLp] with k hk
      rw [hk]
      dsimp only [couplingVecInvSqrtOmegaFun, couplingVecFun]
      have hpull : ∀ (c : ℂ) (v : VecC d),
          ∑ ν : Fin d, (k ν : ℂ) * (c • v) ν = c * ∑ ν : Fin d, (k ν : ℂ) * v ν := fun c v => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp [PiLp.smul_apply]; ring
      rw [hpull, hpull, hpull]
      have hortho : ∑ ν : Fin d, (k ν : ℂ) * vecToComplex d (transverseProj k (stdBasis μ)) ν = 0 := by
        rw [← inner_vecToComplex_left, inner_vecToComplex_vecToComplex, inner_left_transverseProj,
          Complex.ofReal_zero]
      rw [hortho, mul_zero, mul_zero, mul_zero])

lemma couplingVecInvSqrtOmega_coeFn_ae {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((couplingVecInvSqrtOmega data x μ).toLp : Vec d → VecC d) =ᵐ[volume]
      couplingVecInvSqrtOmegaFun data x μ :=
  (memLp_couplingVecInvSqrtOmegaFun data x μ).coeFn_toLp

/-- Weighted coupling vector `ω^{1/2} u_μ(x, ·)` in `TransversePhotonSpace d`. -/
def couplingVecSqrtOmegaFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (k : Vec d) : VecC d :=
  ((Real.sqrt ‖k‖ : ℝ) : ℂ) • couplingVecFun data x μ k

private lemma memLp_couplingVecSqrtOmegaFun {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    MemLp (couplingVecSqrtOmegaFun data x μ) 2 (volume : Measure (Vec d)) := by
  have h1 : Measurable (fun k : Vec d => ((Real.sqrt ‖k‖ : ℝ) : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (couplingVecSqrtOmegaFun data x μ) volume :=
    h1.aestronglyMeasurable.smul (memLp_couplingVecFun data x μ).aestronglyMeasurable
  have hdom : MemLp (fun k : Vec d => (Real.sqrt 2)⁻¹ * ‖data.formFactor k‖) 2 volume :=
    data.formFactor_memLp.norm.const_mul (Real.sqrt 2)⁻¹
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  dsimp only [couplingVecSqrtOmegaFun, couplingVecFun]
  rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.sqrt_mul zero_le_two, mul_inv]
  have hexp1 : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
    have heq : -(Complex.I * (⟪k, x⟫_ℝ : ℂ)) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, mul_one]
  have hmul_le : Real.sqrt ‖k‖ * (Real.sqrt ‖k‖)⁻¹ ≤ 1 := by
    by_cases hk : Real.sqrt ‖k‖ = 0
    · simp [hk]
    · rw [mul_inv_cancel₀ hk]
  calc Real.sqrt ‖k‖ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ *
        (‖data.formFactor k‖ * ‖vecToComplex d (transverseProj k (stdBasis μ))‖))
      ≤ Real.sqrt ‖k‖ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ * (‖data.formFactor k‖ * 1)) := by
        gcongr; exact norm_transverseProj_stdBasis_le_one k μ
    _ = (Real.sqrt 2)⁻¹ * ((Real.sqrt ‖k‖ * (Real.sqrt ‖k‖)⁻¹) * ‖data.formFactor k‖) := by ring
    _ ≤ (Real.sqrt 2)⁻¹ * (1 * ‖data.formFactor k‖) := by gcongr
    _ = (Real.sqrt 2)⁻¹ * ‖data.formFactor k‖ := by ring

/-- `ω^{1/2} u_μ(x)` as an element of `TransversePhotonSpace d`. -/
def couplingVecSqrtOmega {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_couplingVecSqrtOmegaFun data x μ).toLp (couplingVecSqrtOmegaFun data x μ))
    (by
      filter_upwards [(memLp_couplingVecSqrtOmegaFun data x μ).coeFn_toLp] with k hk
      rw [hk]
      dsimp only [couplingVecSqrtOmegaFun, couplingVecFun]
      have hpull : ∀ (c : ℂ) (v : VecC d),
          ∑ ν : Fin d, (k ν : ℂ) * (c • v) ν = c * ∑ ν : Fin d, (k ν : ℂ) * v ν := fun c v => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp [PiLp.smul_apply]; ring
      rw [hpull, hpull, hpull]
      have hortho : ∑ ν : Fin d, (k ν : ℂ) * vecToComplex d (transverseProj k (stdBasis μ)) ν = 0 := by
        rw [← inner_vecToComplex_left, inner_vecToComplex_vecToComplex, inner_left_transverseProj,
          Complex.ofReal_zero]
      rw [hortho, mul_zero, mul_zero, mul_zero])

lemma couplingVecSqrtOmega_coeFn_ae {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((couplingVecSqrtOmega data x μ).toLp : Vec d → VecC d) =ᵐ[volume]
      couplingVecSqrtOmegaFun data x μ :=
  (memLp_couplingVecSqrtOmegaFun data x μ).coeFn_toLp

/-- Weighted coupling vector `ω u_μ(x, ·) = ‖k‖ u_μ(x, k)` in `TransversePhotonSpace d`. -/
def couplingVecOmegaFun {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (k : Vec d) : VecC d :=
  ((‖k‖ : ℝ) : ℂ) • couplingVecFun data x μ k

private lemma memLp_couplingVecOmegaFun {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    MemLp (couplingVecOmegaFun data x μ) 2 (volume : Measure (Vec d)) := by
  have h1 : Measurable (fun k : Vec d => ((‖k‖ : ℝ) : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (couplingVecOmegaFun data x μ) volume :=
    h1.aestronglyMeasurable.smul (memLp_couplingVecFun data x μ).aestronglyMeasurable
  have hdom : MemLp (fun k : Vec d =>
      (Real.sqrt 2)⁻¹ * ‖(Real.sqrt ‖k‖ : ℂ) * data.formFactor k‖) 2 volume :=
    data.sqrtOmega_memLp.norm.const_mul (Real.sqrt 2)⁻¹
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  dsimp only [couplingVecOmegaFun, couplingVecFun]
  rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.sqrt_mul zero_le_two, mul_inv]
  have hexp1 : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
    have heq : -(Complex.I * (⟪k, x⟫_ℝ : ℂ)) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmul : ‖k‖ * (Real.sqrt ‖k‖)⁻¹ = Real.sqrt ‖k‖ := by
    by_cases hk : Real.sqrt ‖k‖ = 0
    · have hk0 : ‖k‖ = 0 := by
        have := congrArg (fun t => t * t) hk
        simpa [Real.mul_self_sqrt (norm_nonneg k)] using this
      simp [hk0]
    · calc ‖k‖ * (Real.sqrt ‖k‖)⁻¹
          = (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) * (Real.sqrt ‖k‖)⁻¹ := by
              rw [Real.mul_self_sqrt (norm_nonneg k)]
        _ = Real.sqrt ‖k‖ := by rw [mul_assoc, mul_inv_cancel₀ hk, mul_one]
  calc ‖k‖ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ *
        (‖data.formFactor k‖ * ‖vecToComplex d (transverseProj k (stdBasis μ))‖))
      ≤ ‖k‖ * ((Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖)⁻¹ * (‖data.formFactor k‖ * 1)) := by
        gcongr; exact norm_transverseProj_stdBasis_le_one k μ
    _ = (Real.sqrt 2)⁻¹ * ((‖k‖ * (Real.sqrt ‖k‖)⁻¹) * ‖data.formFactor k‖) := by ring
    _ = (Real.sqrt 2)⁻¹ * (Real.sqrt ‖k‖ * ‖data.formFactor k‖) := by rw [hmul]

/-- `ω u_μ(x)` as an element of `TransversePhotonSpace d`. -/
def couplingVecOmega {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_couplingVecOmegaFun data x μ).toLp (couplingVecOmegaFun data x μ))
    (by
      filter_upwards [(memLp_couplingVecOmegaFun data x μ).coeFn_toLp] with k hk
      rw [hk]
      dsimp only [couplingVecOmegaFun, couplingVecFun]
      have hpull : ∀ (c : ℂ) (v : VecC d),
          ∑ ν : Fin d, (k ν : ℂ) * (c • v) ν = c * ∑ ν : Fin d, (k ν : ℂ) * v ν := fun c v => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp [PiLp.smul_apply]; ring
      rw [hpull, hpull, hpull]
      have hortho : ∑ ν : Fin d, (k ν : ℂ) * vecToComplex d (transverseProj k (stdBasis μ)) ν = 0 := by
        rw [← inner_vecToComplex_left, inner_vecToComplex_vecToComplex, inner_left_transverseProj,
          Complex.ofReal_zero]
      rw [hortho, mul_zero, mul_zero, mul_zero])

lemma couplingVecOmega_coeFn_ae {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((couplingVecOmega data x μ).toLp : Vec d → VecC d) =ᵐ[volume]
      couplingVecOmegaFun data x μ :=
  (memLp_couplingVecOmegaFun data x μ).coeFn_toLp

/-- Momentum-weighted coupling vector `k_ν u_μ(x, k)` in `TransversePhotonSpace d`. -/
def couplingVecKFun {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d)
    (k : Vec d) : VecC d :=
  ((k ν : ℝ) : ℂ) • couplingVecFun data x μ k

private lemma memLp_couplingVecKFun {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d) :
    MemLp (couplingVecKFun data x ν μ) 2 (volume : Measure (Vec d)) := by
  have h1 : Continuous (fun k : Vec d => ((k ν : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ ν)
  have hmeas : AEStronglyMeasurable (couplingVecKFun data x ν μ) volume :=
    h1.aestronglyMeasurable.smul (memLp_couplingVecFun data x μ).aestronglyMeasurable
  refine (memLp_couplingVecOmegaFun data x μ).mono hmeas (Eventually.of_forall fun k => ?_)
  dsimp only [couplingVecKFun, couplingVecOmegaFun]
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (norm_nonneg k)]
  have hle : |k ν| ≤ ‖k‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k ν
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- `k_ν u_μ(x)` as an element of `TransversePhotonSpace d`. -/
def couplingVecK {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d) :
    TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_couplingVecKFun data x ν μ).toLp (couplingVecKFun data x ν μ))
    (by
      filter_upwards [(memLp_couplingVecKFun data x ν μ).coeFn_toLp] with k hk
      rw [hk]
      dsimp only [couplingVecKFun, couplingVecFun]
      have hpull : ∀ (c : ℂ) (v : VecC d),
          ∑ α : Fin d, (k α : ℂ) * (c • v) α = c * ∑ α : Fin d, (k α : ℂ) * v α := fun c v => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [PiLp.smul_apply]; ring
      rw [hpull, hpull, hpull]
      have hortho : ∑ α : Fin d, (k α : ℂ) * vecToComplex d (transverseProj k (stdBasis μ)) α = 0 := by
        rw [← inner_vecToComplex_left, inner_vecToComplex_vecToComplex, inner_left_transverseProj,
          Complex.ofReal_zero]
      rw [hortho, mul_zero, mul_zero, mul_zero])

lemma couplingVecK_coeFn_ae {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d) :
    ((couplingVecK data x ν μ).toLp : Vec d → VecC d) =ᵐ[volume]
      couplingVecKFun data x ν μ :=
  (memLp_couplingVecKFun data x ν μ).coeFn_toLp

/-- Norm invariance of weighted coupling vectors under position shifts. -/
theorem phaseShiftUnitary_couplingVecInvSqrtOmega {d : ℕ} (data : CouplingData d)
    (x y : Vec d) (μ : Fin d) :
    phaseShiftUnitary y (couplingVecInvSqrtOmega data x μ) =
      couplingVecInvSqrtOmega data (x - y) μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae y (couplingVecInvSqrtOmega data x μ),
    couplingVecInvSqrtOmega_coeFn_ae data x μ,
    couplingVecInvSqrtOmega_coeFn_ae data (x - y) μ] with k h1 h2 h3
  rw [h1, h2, h3]
  dsimp only [couplingVecInvSqrtOmegaFun, couplingVecFun]
  simp only [smul_smul]
  congr 1
  have hexp : Complex.exp (-(Complex.I * (⟪k, x - y⟫_ℝ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_add, inner_sub_right]; push_cast; congr 1; ring
  rw [hexp]; ring

theorem phaseShiftUnitary_couplingVecOmega {d : ℕ} (data : CouplingData d)
    (x y : Vec d) (μ : Fin d) :
    phaseShiftUnitary y (couplingVecOmega data x μ) =
      couplingVecOmega data (x - y) μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae y (couplingVecOmega data x μ),
    couplingVecOmega_coeFn_ae data x μ,
    couplingVecOmega_coeFn_ae data (x - y) μ] with k h1 h2 h3
  rw [h1, h2, h3]
  dsimp only [couplingVecOmegaFun, couplingVecFun]
  simp only [smul_smul]
  congr 1
  have hexp : Complex.exp (-(Complex.I * (⟪k, x - y⟫_ℝ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_add, inner_sub_right]; push_cast; congr 1; ring
  rw [hexp]; ring

theorem phaseShiftUnitary_couplingVecK {d : ℕ} (data : CouplingData d)
    (x y : Vec d) (ν μ : Fin d) :
    phaseShiftUnitary y (couplingVecK data x ν μ) =
      couplingVecK data (x - y) ν μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [phaseShiftUnitary_coeFn_ae y (couplingVecK data x ν μ),
    couplingVecK_coeFn_ae data x ν μ,
    couplingVecK_coeFn_ae data (x - y) ν μ] with k h1 h2 h3
  rw [h1, h2, h3]
  dsimp only [couplingVecKFun, couplingVecFun]
  simp only [smul_smul]
  congr 1
  have hexp : Complex.exp (-(Complex.I * (⟪k, x - y⟫_ℝ : ℂ))) =
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_add, inner_sub_right]; push_cast; congr 1; ring
  rw [hexp]; ring

@[simp]
theorem norm_couplingVecInvSqrtOmega_eq_zero {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ‖couplingVecInvSqrtOmega data x μ‖ = ‖couplingVecInvSqrtOmega data 0 μ‖ := by
  rw [← (phaseShiftUnitary x).norm_map, phaseShiftUnitary_couplingVecInvSqrtOmega, sub_self]

@[simp]
theorem norm_couplingVecOmega_eq_zero {d : ℕ} (data : CouplingData d)
    (x : Vec d) (μ : Fin d) :
    ‖couplingVecOmega data x μ‖ = ‖couplingVecOmega data 0 μ‖ := by
  rw [← (phaseShiftUnitary x).norm_map, phaseShiftUnitary_couplingVecOmega, sub_self]

/-- **Exact Coulomb Gauge Identity**: `∑ μ, k_μ u_μ(x, k) = 0` in `TransversePhotonSpace d`. -/
theorem sum_couplingVecK_diag_eq_zero {d : ℕ} (data : CouplingData d) (x : Vec d) :
    ∑ μ : Fin d, couplingVecK data x μ μ = 0 := by
  apply TransversePhotonSpace.ext_ae
  have h1 : (∑ μ : Fin d, couplingVecK data x μ μ).toLp =
      ∑ μ : Fin d, (couplingVecK data x μ μ).toLp := toLp_finset_sum _ _
  rw [h1, TransversePhotonSpace.toLp_zero]
  have hfin := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
    (fun μ => (couplingVecK data x μ μ).toLp)
  have hmem : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ μ : Fin d,
      ((couplingVecK data x μ μ).toLp : Vec d → VecC d) k = couplingVecKFun data x μ μ k := by
    rw [ae_all_iff]
    exact fun μ => couplingVecK_coeFn_ae data x μ μ
  filter_upwards [hfin, hmem, Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hfk hmk h0
  rw [hfk, h0]
  have hsum : ∑ μ : Fin d, ((couplingVecK data x μ μ).toLp : Vec d → VecC d) k =
      (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) •
        (data.formFactor k * Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) •
          vecToComplex d (∑ μ : Fin d, (k μ) • transverseProj k (stdBasis μ)) := by
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hmk μ]
    dsimp only [couplingVecKFun, couplingVecFun]
    ext α
    simp [vecToComplex_apply, PiLp.smul_apply]
    ring
  rw [hsum]
  have hproj0 : ∑ μ : Fin d, (k μ) • transverseProj k (stdBasis μ) = 0 := by
    have hlin : ∀ s : Finset (Fin d),
        ∑ μ ∈ s, (k μ) • transverseProj k (stdBasis μ) =
          transverseProj k (∑ μ ∈ s, (k μ) • stdBasis μ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, transverseProj_add, transverseProj_smul, ih]
    rw [hlin Finset.univ, ← vec_eq_sum_stdBasis k, transverseProj_self]
  rw [hproj0, map_zero, smul_zero, smul_zero]
  rfl

/-! ### Fréchet Differentiability and Continuity in Position `x` -/

/-- The Fréchet derivative linear map `h ↦ ∑ ν, h_ν • (-i k_ν u_μ(x))` of `x ↦ couplingVec data x μ`. -/
def couplingVecDerivCLM {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    Vec d →L[ℝ] TransversePhotonSpace d :=
  ∑ ν : Fin d,
    (EuclideanSpace.proj ν : Vec d →L[ℝ] ℝ).smulRight ((-Complex.I) • couplingVecK data x ν μ)

lemma couplingVecDerivCLM_apply {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (h : Vec d) :
    couplingVecDerivCLM data x μ h =
      ∑ ν : Fin d, ((h ν : ℝ) : ℂ) • ((-Complex.I) • couplingVecK data x ν μ) := by
  simp only [couplingVecDerivCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change (h ν) • ((-Complex.I) • couplingVecK data x ν μ) = _
  exact (Complex.coe_smul (h ν) _).symm

/-- **Position Fréchet Differentiability of `couplingVec`**: requiring only `CouplingData d`
(specifically `sqrtOmega_memLp`), `x ↦ couplingVec data x μ` is Fréchet differentiable everywhere
with derivative `couplingVecDerivCLM data x μ`. -/
theorem hasFDerivAt_couplingVec {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    HasFDerivAt (fun y : Vec d => couplingVec data y μ) (couplingVecDerivCLM data x μ) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  -- Prove the normalized remainder squared converges to `0` as `h → 0` via dominated convergence.
  have hrem_tend : Tendsto (fun h : Vec d =>
      if h = 0 then (0 : ℝ)
      else ‖couplingVec data (x + h) μ - couplingVec data x μ -
          couplingVecDerivCLM data x μ h‖ ^ 2 / ‖h‖ ^ 2)
      (nhds 0) (nhds 0) := by
    let G : Vec d → Vec d → ℝ := fun h k =>
      if h = 0 then 0
      else (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
          Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2 * ‖couplingVecFun data x μ k‖ ^ 2
    have hrew : ∀ h : Vec d,
        (if h = 0 then (0 : ℝ)
          else ‖couplingVec data (x + h) μ - couplingVec data x μ -
            couplingVecDerivCLM data x μ h‖ ^ 2 / ‖h‖ ^ 2) =
        ∫ k : Vec d, G h k ∂volume := by
      intro h
      by_cases hh : h = 0
      · simp [hh, G]
      · simp only [hh, ↓reduceIte, G]
        set diff : TransversePhotonSpace d :=
          couplingVec data (x + h) μ - couplingVec data x μ - couplingVecDerivCLM data x μ h
        have hlp : ‖diff‖ ^ 2 = ∫ k : Vec d, ‖diff.toLp k‖ ^ 2 ∂volume := by
          have h1 : ‖diff.toLp‖ ^ 2 = (⟪diff.toLp, diff.toLp⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) diff.toLp).symm
          rw [← TransversePhotonSpace.norm_toLp, h1, L2.inner_def, ← Complex.reCLM_apply,
            ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner diff.toLp diff.toLp)]
          refine integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
        have hdiff_ae : (diff.toLp : Vec d → VecC d) =ᵐ[volume]
            fun k => (Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
              Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) • couplingVecFun data x μ k := by
          have hderiv_toLp : (couplingVecDerivCLM data x μ h).toLp =
              ∑ ν : Fin d, ((h ν : ℝ) : ℂ) • ((-Complex.I) • (couplingVecK data x ν μ).toLp) := by
            rw [couplingVecDerivCLM_apply, toLp_finset_sum]
            exact Finset.sum_congr rfl fun _ _ => rfl
          have hfin := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
            (fun ν => ((h ν : ℝ) : ℂ) • ((-Complex.I) • (couplingVecK data x ν μ).toLp))
          have hsm : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ ν : Fin d,
              ((((h ν : ℝ) : ℂ) • ((-Complex.I) • (couplingVecK data x ν μ).toLp) :
                Lp (VecC d) 2 volume) : Vec d → VecC d) k =
              ((h ν : ℝ) : ℂ) • ((-Complex.I) • couplingVecKFun data x ν μ k) := by
            rw [ae_all_iff]
            intro ν
            filter_upwards [Lp.coeFn_smul ((h ν : ℝ) : ℂ) ((-Complex.I) • (couplingVecK data x ν μ).toLp),
              Lp.coeFn_smul (-Complex.I) (couplingVecK data x ν μ).toLp,
              couplingVecK_coeFn_ae data x ν μ] with k h1 h2 h3
            simp only [Pi.smul_apply] at h1 h2
            rw [h1, h2, h3]
          have hsub1 := Lp.coeFn_sub
            ((couplingVec data (x + h) μ).toLp - (couplingVec data x μ).toLp)
            (couplingVecDerivCLM data x μ h).toLp
          have hsub2 := Lp.coeFn_sub
            (couplingVec data (x + h) μ).toLp (couplingVec data x μ).toLp
          filter_upwards [hsub1, hsub2, couplingVec_coeFn_ae data (x + h) μ,
            couplingVec_coeFn_ae data x μ, hfin, hsm] with k hs1 hs2 hxh hx hfk hsk
          change (((couplingVec data (x + h) μ).toLp - (couplingVec data x μ).toLp) -
            (couplingVecDerivCLM data x μ h).toLp) k = _
          simp only [Pi.sub_apply] at hs1 hs2
          rw [hs1, hs2, hxh, hx, hderiv_toLp, hfk]
          have hsum_k : ∑ ν : Fin d,
              ((((h ν : ℝ) : ℂ) • ((-Complex.I) • (couplingVecK data x ν μ).toLp) :
                Lp (VecC d) 2 volume) : Vec d → VecC d) k =
              (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) • couplingVecFun data x μ k := by
            have heq1 : ∑ ν : Fin d,
                ((((h ν : ℝ) : ℂ) • ((-Complex.I) • (couplingVecK data x ν μ).toLp) :
                  Lp (VecC d) 2 volume) : Vec d → VecC d) k =
                (∑ ν : Fin d, ((h ν : ℝ) : ℂ) * (-Complex.I) * ((k ν : ℝ) : ℂ)) •
                  couplingVecFun data x μ k := by
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [hsk ν]
              dsimp only [couplingVecKFun]
              rw [smul_smul, smul_smul]
            rw [heq1]
            congr 1
            have hdot : (⟪k, h⟫_ℝ : ℂ) = ∑ ν : Fin d, (h ν : ℂ) * (k ν : ℂ) := by
              rw [PiLp.inner_apply]
              simp [Complex.ofReal_sum, Complex.ofReal_mul]
            rw [Complex.ofReal_neg, hdot, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ν _ => by ring
          rw [hsum_k]
          have hxh_eq : couplingVecFun data (x + h) μ k =
              Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) • couplingVecFun data x μ k := by
            dsimp only [couplingVecFun]
            rw [smul_smul, smul_smul, smul_smul]
            congr 1
            have hexp : Complex.exp (-(Complex.I * (⟪k, x + h⟫_ℝ : ℂ))) =
                Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) *
                  Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
              rw [← Complex.exp_add, inner_add_right]
              push_cast; congr 1; ring
            rw [hexp]; ring
          rw [hxh_eq]
          module
        rw [hlp, ← integral_div]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_ae] with k hk
        rw [hk, norm_smul, mul_pow, div_pow]
        ring
    simp_rw [hrew]
    have hzero : nhds (0 : ℝ) = nhds (∫ _ : Vec d, (0 : ℝ) ∂volume) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : Vec d => 4 * ‖couplingVecOmegaFun data x μ k‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun h => ?_
      by_cases hh : h = 0
      · simp only [G, hh, ↓reduceIte]
        exact aestronglyMeasurable_const
      · simp only [G, hh, ↓reduceIte]
        have hcont : Continuous (fun k : Vec d =>
            (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
              Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2) := by
          fun_prop
        exact hcont.aestronglyMeasurable.mul
          (((memLp_couplingVecFun data x μ).aestronglyMeasurable.norm).pow 2)
    · refine Eventually.of_forall fun h => Eventually.of_forall fun k => ?_
      by_cases hh : h = 0
      · simp only [G, hh, ↓reduceIte, norm_zero]; positivity
      · simp only [G, hh, ↓reduceIte]
        rw [Real.norm_of_nonneg (by positivity)]
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
        have hbound_q : ‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
            Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖ ≤ 2 * ‖k‖ := by
          rw [div_le_iff₀ hh_pos]
          calc ‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
                Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖
              ≤ 2 * |-⟪k, h⟫_ℝ| := norm_exp_I_mul_sub_one_sub_le_two_abs _
            _ = 2 * |⟪k, h⟫_ℝ| := by rw [abs_neg]
            _ ≤ 2 * (‖k‖ * ‖h‖) := by gcongr; exact abs_real_inner_le_norm k h
            _ = 2 * ‖k‖ * ‖h‖ := by ring
        have hsq_q : (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
            Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2 ≤ 4 * ‖k‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hbound_q 2
          linarith [show (2 * ‖k‖) ^ 2 = 4 * ‖k‖ ^ 2 by ring]
        calc (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
              Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2 * ‖couplingVecFun data x μ k‖ ^ 2
            ≤ (4 * ‖k‖ ^ 2) * ‖couplingVecFun data x μ k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_q (sq_nonneg _)
          _ = 4 * ‖couplingVecOmegaFun data x μ k‖ ^ 2 := by
              dsimp only [couplingVecOmegaFun]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
              ring
    · exact ((memLp_couplingVecOmegaFun data x μ).norm.integrable_sq).const_mul 4
    · refine Eventually.of_forall fun k => ?_
      refine squeeze_zero (fun h => by
          by_cases hh : h = 0
          · simp [G, hh]
          · simp only [G, hh, ↓reduceIte]; positivity)
        (fun h => ?_) (show Tendsto (fun h : Vec d =>
          (‖k‖ ^ 4 * ‖couplingVecFun data x μ k‖ ^ 2) * ‖h‖ ^ 2) (nhds 0) (nhds 0) by
          have h1 : Tendsto (fun h : Vec d => ‖h‖ ^ 2) (nhds 0) (nhds 0) := by
            have hc : Continuous (fun h : Vec d => ‖h‖ ^ 2) := by fun_prop
            have ht := (hc.continuousAt (x := (0 : Vec d))).tendsto
            simpa using ht
          simpa using tendsto_const_nhds.mul h1)
      by_cases hh : h = 0
      · simp only [G, hh, ↓reduceIte]; positivity
      · simp only [G, hh, ↓reduceIte]
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
        have hq : ‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
            Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖ ≤ ‖k‖ ^ 2 * ‖h‖ := by
          rw [div_le_iff₀ hh_pos]
          calc ‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
                Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖
              ≤ (-⟪k, h⟫_ℝ) ^ 2 := norm_exp_I_mul_sub_one_sub_le_sq _
            _ = |⟪k, h⟫_ℝ| ^ 2 := by rw [neg_sq, sq_abs]
            _ ≤ (‖k‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k h) 2
            _ = ‖k‖ ^ 2 * ‖h‖ * ‖h‖ := by ring
        have hq2 : (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
            Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2 ≤ ‖k‖ ^ 4 * ‖h‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hq 2
          linarith [show (‖k‖ ^ 2 * ‖h‖) ^ 2 = ‖k‖ ^ 4 * ‖h‖ ^ 2 by ring]
        calc (‖Complex.exp (Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)) - 1 -
              Complex.I * ((-⟪k, h⟫_ℝ : ℝ) : ℂ)‖ / ‖h‖) ^ 2 * ‖couplingVecFun data x μ k‖ ^ 2
            ≤ (‖k‖ ^ 4 * ‖h‖ ^ 2) * ‖couplingVecFun data x μ k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
          _ = ‖k‖ ^ 4 * ‖couplingVecFun data x μ k‖ ^ 2 * ‖h‖ ^ 2 := by ring
  have hev := Metric.tendsto_nhds.mp hrem_tend (c ^ 2) (sq_pos_of_pos hc)
  filter_upwards [hev] with h hh
  by_cases h0 : h = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte, Real.dist_eq, sub_zero] at hh
    rw [abs_of_nonneg (by positivity)] at hh
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have hsq : ‖couplingVec data (x + h) μ - couplingVec data x μ -
        couplingVecDerivCLM data x μ h‖ ^ 2 ≤ (c * ‖h‖) ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hh_pos)] at hh
      linarith [show (c * ‖h‖) ^ 2 = c ^ 2 * ‖h‖ ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le hh_pos.le)).mp hsq

/-- Continuity of `x ↦ couplingVec data x μ` in `TransversePhotonSpace d`. -/
theorem continuous_couplingVec {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    Continuous (fun x : Vec d => couplingVec data x μ) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_couplingVec data x μ).continuousAt

/-- Directional derivative of `couplingVec` along coordinate axis `ν`:
`d/dt|_{t=0} couplingVec data (x + t e_ν) μ = -i couplingVecK data x ν μ`. -/
theorem hasDerivAt_couplingVec_axis {d : ℕ} (data : CouplingData d) (x : Vec d) (ν μ : Fin d) :
    HasDerivAt (fun t : ℝ => couplingVec data (x + t • stdBasis ν) μ)
      ((-Complex.I) • couplingVecK data x ν μ) 0 := by
  have h1 : HasFDerivAt (fun y : Vec d => couplingVec data y μ) (couplingVecDerivCLM data x μ)
      (x + (0 : ℝ) • stdBasis ν) := by
    simpa using hasFDerivAt_couplingVec data x μ
  have h2 : HasDerivAt (fun t : ℝ => x + t • stdBasis ν) (stdBasis ν) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdBasis ν) |>.const_add x
  have h3 : HasDerivAt ((fun y : Vec d => couplingVec data y μ) ∘ (fun t : ℝ => x + t • stdBasis ν))
      (couplingVecDerivCLM data x μ (stdBasis ν)) 0 := h1.comp_hasDerivAt 0 h2
  change HasDerivAt (fun t : ℝ => couplingVec data (x + t • stdBasis ν) μ) _ 0 at h3
  convert h3 using 1
  rw [couplingVecDerivCLM_apply]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro α _ hαν
    simp [stdBasis_apply, hαν]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- Continuity of `x ↦ couplingVecInvSqrtOmega data x μ`. -/
theorem continuous_couplingVecInvSqrtOmega {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    Continuous (fun x : Vec d => couplingVecInvSqrtOmega data x μ) := by
  have heq : (fun x : Vec d => couplingVecInvSqrtOmega data x μ) =
      fun x => phaseShiftUnitary (-x) (couplingVecInvSqrtOmega data 0 μ) := by
    ext x
    rw [phaseShiftUnitary_couplingVecInvSqrtOmega, zero_sub, neg_neg]
  rw [heq]
  exact (continuous_phaseShiftUnitary_apply _).comp continuous_neg

/-- Continuity of `x ↦ couplingVecOmega data x μ`. -/
theorem continuous_couplingVecOmega {d : ℕ} (data : CouplingData d) (μ : Fin d) :
    Continuous (fun x : Vec d => couplingVecOmega data x μ) := by
  have heq : (fun x : Vec d => couplingVecOmega data x μ) =
      fun x => phaseShiftUnitary (-x) (couplingVecOmega data 0 μ) := by
    ext x
    rw [phaseShiftUnitary_couplingVecOmega, zero_sub, neg_neg]
  rw [heq]
  exact (continuous_phaseShiftUnitary_apply _).comp continuous_neg

/-- Continuity of `x ↦ couplingVecK data x ν μ`. -/
theorem continuous_couplingVecK {d : ℕ} (data : CouplingData d) (ν μ : Fin d) :
    Continuous (fun x : Vec d => couplingVecK data x ν μ) := by
  have heq : (fun x : Vec d => couplingVecK data x ν μ) =
      fun x => phaseShiftUnitary (-x) (couplingVecK data 0 ν μ) := by
    ext x
    rw [phaseShiftUnitary_couplingVecK, zero_sub, neg_neg]
  rw [heq]
  exact (continuous_phaseShiftUnitary_apply _).comp continuous_neg

end CouplingVec

end PauliFierzUV.Foundations.MinimalCoupling
