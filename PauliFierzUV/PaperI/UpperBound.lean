import PauliFierzUV.PaperI.FieldEnergy
import PauliFierzUV.PaperI.ModelAndScaling
import PauliFierzUV.PaperI.Periodization

/-!
# Paper I, Section 4.4 (`thm:main(a)`, `rem:upper-rate`): Unconditional Ground-State Upper Bound

Paper I is arXiv:2610.34122. Combining:
- the working-unit product-state bound `E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ T(φ) + E_field^{ℝ³}(φ²)`
  (`PaperI.ModelAndScaling.E_LL_working_le_kinetic_add_workingContFieldEnergyFock`),
- the field-energy periodization limit `E_field^{𝕋_L}(φ²) → E_field^{ℝ³}(φ²)`
  (`PaperI.Periodization.tendsto_torusFieldEnergy_workingContFieldEnergyFock_of_hasCompactSupport`),
- the torus coherent-state upper bound on the rescaled `C^{1,1}` minimizer `uStar`
  (`PaperI.FieldEnergy.limsup_torusFieldEnergy_uStar_rescale_le`), and
- the exact energy evaluation of `uStar` (`PaperI.MinimizerODE` & `PaperI.MinimizerProof`),

this module proves unconditionally:
1. **Continuum field-energy upper bounds** (`workingContFieldEnergyFock_le_coherent` and
   `workingContFieldEnergyFock_uStar_rescale_le`), establishing `E_field^{ℝ³}(φ_R²) ≤ β ‖φ_R‖₁
   (1 + C_* R^{-1/2})` for `R ≥ 1` and `g ≥ 0`.
2. **Working-unit upper bound with explicit `O(ℓ^{-1/2})` rate** (`paperI_upper_working_rate`
   and `paperI_upper_working_cF`): for all `λ > 0`, `e ≠ 0`, and `ℓ = (λ / e²)^{1/7} ≥ 1`,
   `E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (1 + upperRateConst · ℓ^{-1/2}) F_λ[β]`.
3. **Paper I, Theorem 1.1(a) (`thm:main(a)`) and Remark 4.5 (`rem:upper-rate`)**:
   - `paperI_remark_4_5_upper_rate`: for all `α > 0`, `Λ > 0` with `ell_I α Λ ≥ 1`,
     `E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤
       1 + upperRateConst · (ell_I α Λ)^{-1/2}`.
   - `paperI_theorem_1_1_a`: exact existence of `ε_+ : ℝ → ℝ` with `ε_+(ℓ) → 0` as `ℓ → ∞` and
     `ε_+(ℓ) ≤ C ℓ^{-1/2}` for `ℓ ≥ 1`.
4. **Zero-momentum fiber upper bounds** (`fiberGroundEnergy_zero_upper_rate`,
   `fiberGroundEnergy_zero_working_upper_rate`, `pfFiberComp_zero_upper_rate`), transferring the
   explicit `O(ℓ^{-1/2})` mean-field upper bound directly to the zero-momentum fiber Hamiltonians
   in both physical and working/computational units.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped ContDiff InnerProductSpace BigOperators ENNReal

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Statements

/-! ### Section 1: Countable Orthonormal Basis & Continuum Field-Energy Upper Bounds -/

section ContinuumFieldEnergyUpper

/-- Any separable complex Hilbert space admits a countable `HilbertBasis` (explicitly instantiated
on `Lp Vec3C 2 volume` using `instSeparableSpaceLpVecC 3`). -/
private lemma exists_countable_hilbertBasis_lpVec3C :
    ∃ (ι : Type) (_ : Countable ι),
      Nonempty (HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ (Lp Vec3C 2 (volume : Measure Vec3))
  have hsep : TopologicalSpace.SeparableSpace (Lp Vec3C 2 (volume : Measure Vec3)) :=
    instSeparableSpaceLpVecC 3
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense
    (Lp Vec3C 2 (volume : Measure Vec3))
  have hpick : ∀ i : ι, ∃ d : D, d.1 ∈ Metric.ball (b i) (1 / 2 : ℝ) := fun i => by
    obtain ⟨x, hx_ball, hx_D⟩ := Metric.dense_iff.mp hD_dense (b i) (1 / 2) (by norm_num)
    exact ⟨⟨x, hx_D⟩, hx_ball⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist_ij : dist (b i) (b j) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j,
          b.orthonormal.2 hne]
        simp
        norm_num
      have hnn : 0 ≤ ‖b i - b j‖ := norm_nonneg _
      rw [← Real.sqrt_sq hnn, hsq]
    have hdi : dist (f i).1 (b i) < 1 / 2 := Metric.mem_ball.mp (hf i)
    have hdj : dist (f j).1 (b j) < 1 / 2 := Metric.mem_ball.mp (hf j)
    rw [← hij] at hdj
    have htri : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j)
          ≤ dist (b i) (f i).1 + dist (f i).1 (b j) := dist_triangle _ _ _
        _ = dist (f i).1 (b i) + dist (f i).1 (b j) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add hdi hdj
        _ = 1 := by norm_num
    rw [hdist_ij] at htri
    have hsq1 : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
    norm_num at hsq1
  have : Countable D := hD_count.to_subtype
  exact ⟨ι, Function.Injective.countable hf_inj, ⟨b⟩⟩

/-- Any `CoherentProfile` has compact support (contained in `closedBall 0 R`). -/
private lemma hasCompactSupport_of_coherentProfile {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ}
    (P : CoherentProfile φ R L₁ L₂) : HasCompactSupport φ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (P.support_ball x hgt)

/-- **Continuum field-energy coherent-state bound (`sec4_upper`, Proposition 4.3(b) + Theorem 5.1(b))**:
for any `CoherentProfile φ R L₁ L₂`, `g ≥ 0`, and `t ≥ 1`,
`E_field^{ℝ³}(g, φ²) ≤ (1/2) √(2 g) ((π / 3) (1 + C / t) ∫ φ + C (R + t)³ (L₁ t + L₂ + L₁ / t))`. -/
theorem workingContFieldEnergyFock_le_coherent {g : ℝ} (hg : 0 ≤ g)
    {φ : Vec3 → ℝ} {R L₁ L₂ : ℝ} (P : CoherentProfile φ R L₁ L₂) {t : ℝ} (ht : 1 ≤ t) :
    workingContFieldEnergyFock g hg (fun x => φ x ^ 2) (fun x => sq_nonneg (φ x))
        (coherentProfile_sq_integrable P) ≤
      (1 / 2 : ℝ) * Real.sqrt (2 * g) *
        ((Real.pi / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
          coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
  obtain ⟨ι, hcount, ⟨b⟩⟩ := exists_countable_hilbertBasis_lpVec3C
  have hcs : HasCompactSupport (fun x : Vec3 => φ x ^ 2) :=
    (hasCompactSupport_of_coherentProfile P).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have htend := tendsto_torusFieldEnergy_workingContFieldEnergyFock_of_hasCompactSupport
    hg (fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P) hcs
  have htend_enn : Tendsto (fun L : ℕ =>
      ENNReal.ofReal (torusFieldEnergy L g hg (fun x => φ x ^ 2)
        (Eventually.of_forall fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)))
      atTop (𝓝 (ENNReal.ofReal (workingContFieldEnergyFock g hg (fun x => φ x ^ 2)
        (fun x => sq_nonneg (φ x)) (coherentProfile_sq_integrable P)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend
  have hlimsup := limsup_torusFieldEnergy_le_coherent hg P ht b
  rw [htend_enn.limsup_eq] at hlimsup
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * g) *
      ((Real.pi / 3) * (1 + coherentConst / t) * (∫ x : Vec3, φ x) +
        coherentConst * (R + t) ^ 3 * (L₁ * t + L₂ + L₁ / t)) := by
    have hI_nn : 0 ≤ ∫ x : Vec3, φ x := integral_nonneg P.nonneg
    have hR := P.R_nonneg
    have hL1 := P.L₁_nonneg
    have hL2 := P.L₂_nonneg
    have hC := coherentConst_pos
    have hpi := Real.pi_pos
    have htpos : 0 < t := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlimsup

/-- Rescaled normalized `C^{1,1}` minimizer `φ_R(x) = R^{-3/2} u_*(R^{-1} x)` of Paper I,
Section 4.4 and Remark 4.5 (`rem:upper-rate`). -/
def uStarRescale (R : ℝ) (x : Vec3) : ℝ :=
  R ^ (-(3 : ℝ) / 2) * uStar (R⁻¹ • x)

lemma uStarRescale_nonneg {R : ℝ} (hR : 0 < R) (x : Vec3) : 0 ≤ uStarRescale R x :=
  mul_nonneg (Real.rpow_nonneg hR.le _) (uStar_nonneg _)

lemma contDiff_uStarRescale (R : ℝ) : ContDiff ℝ 1 (uStarRescale R) := by
  unfold uStarRescale
  have hsmul : ContDiff ℝ 1 (fun x : Vec3 => R⁻¹ • x) :=
    (R⁻¹ • ContinuousLinearMap.id ℝ Vec3).contDiff
  exact contDiff_const.mul (contDiff_uStar.comp hsmul)

lemma hasCompactSupport_uStarRescale {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (uStarRescale R) :=
  hasCompactSupport_of_coherentProfile (coherentProfile_rescale coherentProfile_uStar hR)

lemma uStarRateConst_pos : 0 < uStarRateConst := by
  unfold uStarRateConst
  have hIu : 0 < ∫ x : Vec3, uStar x := by
    rw [integral_uStar_L1]
    have hx := x1Root_pos
    have hpi := Real.pi_pos
    unfold F1Closed
    positivity
  have h1 := coherentConst_pos
  have h2 := coherentRescaleConst_nonneg coherentProfile_uStar hIu
  linarith

/-- **Continuum field-energy bound on the rescaled minimizer `uStarRescale R`**
(Paper I, Section 4.4 & Remark 4.5): for all `g ≥ 0` and `R ≥ 1`,
`E_field^{ℝ³}(g, φ_R²) ≤ (1/2) √(2 g) * (π / 3) * (∫ φ_R) * (1 + uStarRateConst / √R)`. -/
theorem workingContFieldEnergyFock_uStarRescale_le {g : ℝ} (hg : 0 ≤ g) {R : ℝ} (hR : 1 ≤ R)
    (hρ_int : Integrable (fun x : Vec3 => (uStarRescale R x) ^ 2) volume) :
    workingContFieldEnergyFock g hg (fun x => (uStarRescale R x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int ≤
      (1 / 2 : ℝ) * Real.sqrt (2 * g) *
        ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) *
          (1 + uStarRateConst / Real.sqrt R)) := by
  obtain ⟨ι, hcount, ⟨b⟩⟩ := exists_countable_hilbertBasis_lpVec3C
  have hRpos : 0 < R := by linarith
  have hcs : HasCompactSupport (fun x : Vec3 => (uStarRescale R x) ^ 2) :=
    (hasCompactSupport_uStarRescale hRpos).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have htend := tendsto_torusFieldEnergy_workingContFieldEnergyFock_of_hasCompactSupport
    hg (fun _ => sq_nonneg _) hρ_int hcs
  have htend_enn : Tendsto (fun L : ℕ =>
      ENNReal.ofReal (torusFieldEnergy L g hg (fun x => (uStarRescale R x) ^ 2)
        (Eventually.of_forall fun _ => sq_nonneg _) hρ_int))
      atTop (𝓝 (ENNReal.ofReal (workingContFieldEnergyFock g hg (fun x => (uStarRescale R x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend
  have hlimsup := limsup_torusFieldEnergy_uStar_rescale_le hg hR b
  have hlimsup' : Filter.limsup (fun L : ℕ =>
      ENNReal.ofReal (torusFieldEnergy L g hg (fun x => (uStarRescale R x) ^ 2)
        (Eventually.of_forall fun _ => sq_nonneg _) hρ_int)) atTop ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (2 * g) *
        ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) *
          (1 + uStarRateConst / Real.sqrt R))) := hlimsup
  rw [htend_enn.limsup_eq] at hlimsup'
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * g) *
      ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) *
        (1 + uStarRateConst / Real.sqrt R)) := by
    have hI_nn : 0 ≤ ∫ x : Vec3, uStarRescale R x := integral_nonneg (uStarRescale_nonneg hRpos)
    have hpi := Real.pi_pos
    have hC := uStarRateConst_pos
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlimsup'

end ContinuumFieldEnergyUpper

/-! ### Section 2: Exact Scaling Integrals of `uStarRescale R` -/

section RescaledMinimizerIntegrals

/-- Operator norm squared of a linear functional `L : Vec3 →L[ℝ] ℝ` equals the sum of squares of
its evaluations on the standard orthonormal basis `stdBasis k`. -/
private lemma norm_clm_vec3_sq (L : Vec3 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ k : Fin 3, (L (stdBasis k)) ^ 2 := by
  let v : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm L
  have hLv : L = InnerProductSpace.toDual ℝ Vec3 v :=
    ((InnerProductSpace.toDual ℝ Vec3).apply_symm_apply L).symm
  have hnorm : ‖L‖ = ‖v‖ := by
    rw [hLv, (InnerProductSpace.toDual ℝ Vec3).norm_map]
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs, hLv, InnerProductSpace.toDual_apply_apply, inner_stdBasis_right]

/-- Exact `L²` normalization of `uStarRescale R`: `∫ (uStarRescale R x)² = 1` for `R > 0`. -/
lemma integral_uStarRescale_L2_sq {R : ℝ} (hR : 0 < R) :
    ∫ x : Vec3, (uStarRescale R x) ^ 2 = 1 := by
  have hrew : (fun x : Vec3 => (uStarRescale R x) ^ 2) =
      fun x => R ^ (-3 : ℝ) * (uStar (R⁻¹ • x)) ^ 2 := by
    funext x
    unfold uStarRescale
    rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR.le]
    norm_num
  rw [hrew, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3)) (fun y => (uStar y) ^ 2)
      R⁻¹ (hR := inv_nonneg.2 hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv, integral_uStar_L2_sq, mul_one,
    ← Real.rpow_natCast R 3, ← Real.rpow_add hR]
  norm_num

/-- Exact `L¹` integral of `uStarRescale R`: `∫ uStarRescale R = R^{3/2} * (4/7) * F[1]`. -/
lemma integral_uStarRescale_L1 {R : ℝ} (hR : 0 < R) :
    ∫ x : Vec3, uStarRescale R x = R ^ (3 / 2 : ℝ) * ((4 / 7 : ℝ) * F1) := by
  unfold uStarRescale
  rw [integral_coherentProfile_rescale uStar hR, integral_uStar_L1]
  have hF1 : F1 = F1Closed x1Root := pfFinfH1_eq_F1Closed
  rw [hF1]

/-- Exact kinetic energy of `uStarRescale R`:
`(1/2) ∫ ‖fderiv ℝ (uStarRescale R) x‖² = R^{-2} * (3/7) * F[1]` for `R > 0`. -/
lemma integral_fderiv_uStarRescale_sq {R : ℝ} (hR : 0 < R) :
    (1 / 2 : ℝ) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2) =
      R ^ (-2 : ℝ) * ((3 / 7 : ℝ) * F1) := by
  have hderiv : ∀ x : Vec3,
      fderiv ℝ (uStarRescale R) x =
        (R ^ (-(5 : ℝ) / 2)) • fderiv ℝ uStar (R⁻¹ • x) := fun x => by
    have hsmul : HasFDerivAt (fun y : Vec3 => R⁻¹ • y)
        (R⁻¹ • ContinuousLinearMap.id ℝ Vec3) x :=
      (ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.const_smul R⁻¹
    have hcomp : HasFDerivAt (fun y : Vec3 => uStar (R⁻¹ • y))
        ((fderiv ℝ uStar (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Vec3)) x :=
      (contDiff_uStar.differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x hsmul
    have hmul : HasFDerivAt (uStarRescale R)
        (R ^ (-(3 : ℝ) / 2) •
          ((fderiv ℝ uStar (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Vec3))) x :=
      hcomp.const_mul (R ^ (-(3 : ℝ) / 2))
    rw [hmul.fderiv]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hR]
    norm_num
  have hnorm_sq : (fun x : Vec3 => ‖fderiv ℝ (uStarRescale R) x‖ ^ 2) =
      fun x => R ^ (-5 : ℝ) * ‖fderiv ℝ uStar (R⁻¹ • x)‖ ^ 2 := by
    funext x
    rw [hderiv x, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow,
      ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR.le]
    norm_num
  rw [hnorm_sq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3))
      (fun y => ‖fderiv ℝ uStar y‖ ^ 2) R⁻¹ (hR := inv_nonneg.2 hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv]
  have hgrad_uStar : (1 / 2 : ℝ) * ∫ y : Vec3, ‖fderiv ℝ uStar y‖ ^ 2 = (3 / 7 : ℝ) * F1 := by
    have hpt : (fun y : Vec3 => ‖fderiv ℝ uStar y‖ ^ 2) =
        fun y => ∑ k : Fin 3, (fderiv ℝ uStar y (stdBasis k)) ^ 2 :=
      funext fun y => norm_clm_vec3_sq (fderiv ℝ uStar y)
    rw [hpt, integral_grad_uStar_sq]
    have hF1 : F1 = F1Closed x1Root := pfFinfH1_eq_F1Closed
    rw [hF1]
  have hpow : R ^ (-5 : ℝ) * R ^ (3 : ℕ) = R ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]
    norm_num
  calc (1 / 2 : ℝ) * (R ^ (-5 : ℝ) * (R ^ (3 : ℕ) * ∫ y : Vec3, ‖fderiv ℝ uStar y‖ ^ 2))
      = (R ^ (-5 : ℝ) * R ^ (3 : ℕ)) * ((1 / 2 : ℝ) * ∫ y : Vec3, ‖fderiv ℝ uStar y‖ ^ 2) := by ring
    _ = R ^ (-2 : ℝ) * ((3 / 7 : ℝ) * F1) := by rw [hpow, hgrad_uStar]

end RescaledMinimizerIntegrals

/-! ### Section 3: Explicit Rate Constant & Working-Unit Upper Bound (`§4.4` + `rem:upper-rate`) -/

section WorkingUpperBound

/-- Explicit universal positive constant `C_+ = (4/7) uStarRateConst (π / 6)^{1/7}` for the
quantitative `O(ℓ^{-1/2})` upper bound rate of Paper I, Theorem 1.1(a) and Remark 4.5. -/
def upperRateConst : ℝ :=
  (4 / 7 : ℝ) * uStarRateConst * (Real.pi / 6) ^ (1 / 7 : ℝ)

lemma upperRateConst_pos : 0 < upperRateConst := by
  unfold upperRateConst
  have hC := uStarRateConst_pos
  have hpi := Real.pi_pos
  positivity

/-- Explicit upper-bound relative error function `ε_+(ℓ) = upperRateConst · ℓ^{-1/2}`
for Paper I, Theorem 1.1(a) and Remark 4.5 (`rem:upper-rate`). -/
def upperEps (ell : ℝ) : ℝ :=
  upperRateConst * ell ^ (-(1 / 2 : ℝ))

lemma upperEps_pos {ell : ℝ} (hell : 0 < ell) : 0 < upperEps ell := by
  unfold upperEps
  have hC := upperRateConst_pos
  positivity

/-- `ε_+(ℓ) → 0` as `ℓ → ∞` (`Paper I, Theorem 1.1(a)`). -/
theorem tendsto_upperEps : Tendsto upperEps atTop (𝓝 0) := by
  unfold upperEps
  have h0 : Tendsto (fun ell : ℝ => ell ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  simpa only [mul_zero] using h0.const_mul upperRateConst

/-- Pure scaling algebra for the optimal scale `R = (λ / β)^{2/7}` in Section 4.4. -/
private lemma paperI_upper_working_scale_algebra {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0)
    (hell : 1 ≤ (lam / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    let β : ℝ := (Real.pi / 6) * |e| * Real.sqrt lam
    let R : ℝ := (lam / β) ^ (2 / 7 : ℝ)
    1 ≤ R ∧
    lam * R ^ (-2 : ℝ) = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) ∧
    β * R ^ (3 / 2 : ℝ) = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) ∧
    (4 / 7 : ℝ) * (uStarRateConst / Real.sqrt R) = upperRateConst * ell ^ (-(1 / 2 : ℝ)) := by
  intro ell β R
  have hpi := Real.pi_pos
  have he_abs : 0 < |e| := abs_pos.mpr he
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hell_pos : 0 < ell := by linarith
  have hlam_div_β : lam / β = (6 / Real.pi) * ell ^ (7 / 2 : ℝ) := by
    have he2_eq : lam / e ^ 2 = ell ^ (7 : ℝ) := by
      dsimp only [ell]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hsqrt_eq : Real.sqrt lam / |e| = ell ^ (7 / 2 : ℝ) := by
      have hsq : Real.sqrt (lam / e ^ 2) = Real.sqrt lam / |e| := by
        rw [Real.sqrt_div hlam.le, Real.sqrt_sq_eq_abs]
      rw [← hsq, he2_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hell_pos.le]
      norm_num
    have hdiv : lam / β = (6 / Real.pi) * (Real.sqrt lam / |e|) := by
      dsimp only [β]
      have hsl : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [hpi.ne', he_abs.ne', hsl]
      rw [Real.sq_sqrt hlam.le]
    rw [hdiv, hsqrt_eq]
  have hR_eq : R = (6 / Real.pi) ^ (2 / 7 : ℝ) * ell := by
    dsimp only [R]
    rw [hlam_div_β, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hell_pos.le]
    norm_num
  have h6pi_ge1 : (1 : ℝ) ≤ 6 / Real.pi := by
    rw [one_le_div hpi]
    linarith [Real.pi_lt_four]
  have hR_ge1 : 1 ≤ R := by
    rw [hR_eq]
    have h1 : (1 : ℝ) ≤ (6 / Real.pi) ^ (2 / 7 : ℝ) := Real.one_le_rpow h6pi_ge1 (by norm_num)
    nlinarith
  have hkin_exp : lam * R ^ (-2 : ℝ) = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), show (2 / 7 : ℝ) * (-2 : ℝ) = -(4 / 7 : ℝ) by norm_num,
      Real.div_rpow hlam.le hβ.le, Real.rpow_neg hlam.le, Real.rpow_neg hβ.le,
      div_inv_eq_mul, ← mul_assoc, ← Real.rpow_neg hlam.le]
    have hl : lam * lam ^ (-(4 / 7 : ℝ)) = lam ^ (3 / 7 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hlam.ne']
      norm_num
    rw [hl]
  have hfld_exp : β * R ^ (3 / 2 : ℝ) = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_mul (by positivity), show (2 / 7 : ℝ) * (3 / 2 : ℝ) = 3 / 7 by norm_num,
      Real.div_rpow hlam.le hβ.le, mul_div_left_comm, ← Real.rpow_one_sub' hβ.le]
    · norm_num
    · norm_num
  have hrate_eq : (4 / 7 : ℝ) * (uStarRateConst / Real.sqrt R) =
      upperRateConst * ell ^ (-(1 / 2 : ℝ)) := by
    have hinv_sqrt : (Real.sqrt R)⁻¹ = (Real.pi / 6) ^ (1 / 7 : ℝ) * ell ^ (-(1 / 2 : ℝ)) := by
      rw [hR_eq, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hell_pos.le,
        ← Real.rpow_mul (by positivity), mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hell_pos.le,
        show -((2 / 7 : ℝ) * (1 / 2 : ℝ)) = -(1 / 7 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    unfold upperRateConst
    rw [div_eq_mul_inv uStarRateConst (Real.sqrt R), hinv_sqrt]
    ring
  exact ⟨hR_ge1, hkin_exp, hfld_exp, hrate_eq⟩

/-- **Paper I, Section 4.4 & Remark 4.5 (`rem:upper-rate`) — Working-Unit Upper Bound**:
for all `λ > 0`, `e ≠ 0`, and `ℓ = (λ / e²)^{1/7} ≥ 1`, letting `β = (π / 6) |e| √λ`,
`E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (1 + upperRateConst · ℓ^{-1/2}) · F_λ[β]`. -/
theorem paperI_upper_working_rate {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0)
    (hell : 1 ≤ (lam / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    let β : ℝ := (Real.pi / 6) * |e| * Real.sqrt lam
    E0_working lam e ≤ E_LL_working lam e ∧
    E_LL_working lam e ≤ (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * F_inf lam β := by
  intro ell β
  have hpi := Real.pi_pos
  have he_abs : 0 < |e| := abs_pos.mpr he
  have hβ : 0 < β := by dsimp only [β]; positivity
  let R : ℝ := (lam / β) ^ (2 / 7 : ℝ)
  obtain ⟨hR_ge1, hkin_exp, hfld_exp, hrate_eq⟩ := paperI_upper_working_scale_algebra hlam he hell
  have hR_pos : 0 < R := by linarith
  -- Apply `eq:ELL-MF` to `φ_R = uStarRescale R`.
  obtain ⟨hE0_le, hELL_le⟩ := E_LL_working_le_kinetic_add_workingContFieldEnergyFock lam e hlam
    (contDiff_uStarRescale R) (hasCompactSupport_uStarRescale hR_pos)
    (integral_uStarRescale_L2_sq hR_pos)
  refine ⟨hE0_le, ?_⟩
  -- Bound the continuum field energy via Periodization (Thm 5.1(b)) + CoherentBound (Rem 4.5).
  have hstep1 : E_LL_working lam e ≤
      (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2) +
        (1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) *
          ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) *
            (1 + uStarRateConst / Real.sqrt R)) :=
    hELL_le.trans (add_le_add le_rfl (workingContFieldEnergyFock_uStarRescale_le _ hR_ge1 _))
  have hβ_eq : (1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) * (Real.pi / 3) = β := by
    dsimp only [β]
    have h2g : 2 * (lam * e ^ 2 / 2) = lam * e ^ 2 := by ring
    rw [h2g, Real.sqrt_mul hlam.le, Real.sqrt_sq_eq_abs]
    ring
  have hF_scale : F_inf lam β = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * F1 := by
    change pfFinfH1 3 lam β = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * pfFinfH1 3 1 1
    exact pfFinfH1_lambda_scaling_dim3 hlam hβ
  have hkin_val : (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2) =
      lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((3 / 7 : ℝ) * F1) := by
    have h1 := integral_fderiv_uStarRescale_sq hR_pos
    calc (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2)
        = lam * ((1 / 2 : ℝ) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2)) := by ring
      _ = lam * (R ^ (-2 : ℝ) * ((3 / 7 : ℝ) * F1)) := by rw [h1]
      _ = (lam * R ^ (-2 : ℝ)) * ((3 / 7 : ℝ) * F1) := by ring
      _ = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((3 / 7 : ℝ) * F1) := by rw [hkin_exp]
  have hfld_val : (1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) *
        ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) * (1 + uStarRateConst / Real.sqrt R)) =
      lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((4 / 7 : ℝ) * F1) *
        (1 + uStarRateConst / Real.sqrt R) := by
    rw [integral_uStarRescale_L1 hR_pos]
    calc (1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) *
          ((Real.pi / 3) * (R ^ (3 / 2 : ℝ) * ((4 / 7 : ℝ) * F1)) *
            (1 + uStarRateConst / Real.sqrt R))
        = ((1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) * (Real.pi / 3)) * R ^ (3 / 2 : ℝ) *
            ((4 / 7 : ℝ) * F1) * (1 + uStarRateConst / Real.sqrt R) := by ring
      _ = (β * R ^ (3 / 2 : ℝ)) * ((4 / 7 : ℝ) * F1) *
            (1 + uStarRateConst / Real.sqrt R) := by rw [hβ_eq]
      _ = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((4 / 7 : ℝ) * F1) *
            (1 + uStarRateConst / Real.sqrt R) := by rw [hfld_exp]
  calc E_LL_working lam e
      ≤ (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ (uStarRescale R) x‖ ^ 2) +
          (1 / 2 : ℝ) * Real.sqrt (2 * (lam * e ^ 2 / 2)) *
            ((Real.pi / 3) * (∫ x : Vec3, uStarRescale R x) *
              (1 + uStarRateConst / Real.sqrt R)) := hstep1
    _ = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((3 / 7 : ℝ) * F1) +
          lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * ((4 / 7 : ℝ) * F1) *
            (1 + uStarRateConst / Real.sqrt R) := by rw [hkin_val, hfld_val]
    _ = (1 + (4 / 7 : ℝ) * (uStarRateConst / Real.sqrt R)) *
          (lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * F1) := by ring
    _ = (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * F_inf lam β := by
          rw [hrate_eq, hF_scale]

/-- Working-unit `F_λ[β] = c_F e² ℓ⁵` identity for arbitrary `λ > 0` and `e ≠ 0`. -/
lemma F_inf_working_eq_cF {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    let β : ℝ := (Real.pi / 6) * |e| * Real.sqrt lam
    F_inf lam β = c_F * e ^ 2 * ell ^ 5 := by
  intro ell β
  have hpi := Real.pi_pos
  have he_abs : 0 < |e| := abs_pos.mpr he
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hell_pos : 0 < ell := by dsimp only [ell]; positivity
  have hlam_eq : lam = e ^ 2 * ell ^ 7 := by
    dsimp only [ell]
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp [he]
  have hβ_eq : β = (Real.pi / 6) * e ^ 2 * ell ^ (7 / 2 : ℝ) := by
    dsimp only [β]
    rw [hlam_eq, Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq_eq_abs,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast ell 7, ← Real.rpow_mul hell_pos.le]
    have hsq : |e| * |e| = e ^ 2 := by rw [← sq, sq_abs]
    calc (Real.pi / 6) * |e| * (|e| * ell ^ ((7 : ℝ) * (1 / 2 : ℝ)))
        = (Real.pi / 6) * (|e| * |e|) * ell ^ (7 / 2 : ℝ) := by
          rw [show (7 : ℝ) * (1 / 2 : ℝ) = 7 / 2 by norm_num]; ring
      _ = (Real.pi / 6) * e ^ 2 * ell ^ (7 / 2 : ℝ) := by rw [hsq]
  have hF_scale : F_inf lam β = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * F1 :=
    pfFinfH1_lambda_scaling_dim3 hlam hβ
  rw [hF_scale, hlam_eq, hβ_eq]
  have h1 : (e ^ 2 * ell ^ (7 : ℕ)) ^ (3 / 7 : ℝ) = (e ^ 2) ^ (3 / 7 : ℝ) * ell ^ (3 : ℝ) := by
    rw [Real.mul_rpow (sq_nonneg e) (pow_nonneg hell_pos.le 7),
      ← Real.rpow_natCast ell 7, ← Real.rpow_mul hell_pos.le]
    norm_num
  have h2 : ((Real.pi / 6) * e ^ 2 * ell ^ (7 / 2 : ℝ)) ^ (4 / 7 : ℝ) =
      (Real.pi / 6) ^ (4 / 7 : ℝ) * (e ^ 2) ^ (4 / 7 : ℝ) * ell ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (sq_nonneg e),
      ← Real.rpow_mul hell_pos.le]
    norm_num
  have he_comb : (e ^ 2) ^ (3 / 7 : ℝ) * (e ^ 2) ^ (4 / 7 : ℝ) = e ^ 2 := by
    rw [← Real.rpow_add (sq_pos_of_ne_zero he)]
    norm_num
  have hell_comb : ell ^ (3 : ℝ) * ell ^ (2 : ℝ) = ell ^ (5 : ℕ) := by
    rw [← Real.rpow_add hell_pos, ← Real.rpow_natCast ell 5]
    norm_num
  rw [h1, h2]
  unfold c_F
  calc (e ^ 2) ^ (3 / 7 : ℝ) * ell ^ (3 : ℝ) *
        ((Real.pi / 6) ^ (4 / 7 : ℝ) * (e ^ 2) ^ (4 / 7 : ℝ) * ell ^ (2 : ℝ)) * F1
      = ((Real.pi / 6) ^ (4 / 7 : ℝ) * F1) *
          ((e ^ 2) ^ (3 / 7 : ℝ) * (e ^ 2) ^ (4 / 7 : ℝ)) *
          (ell ^ (3 : ℝ) * ell ^ (2 : ℝ)) := by ring
    _ = (Real.pi / 6) ^ (4 / 7 : ℝ) * F1 * e ^ 2 * ell ^ 5 := by rw [he_comb, hell_comb]

/-- **Working-unit upper bound in `c_F e² ℓ⁵` form**:
for all `λ > 0`, `e ≠ 0`, and `ℓ = (λ / e²)^{1/7} ≥ 1`,
`E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (1 + upperRateConst · ℓ^{-1/2}) (c_F e² ℓ⁵)`. -/
theorem paperI_upper_working_cF {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0)
    (hell : 1 ≤ (lam / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    E0_working lam e ≤ E_LL_working lam e ∧
    E_LL_working lam e ≤ (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * (c_F * e ^ 2 * ell ^ 5) := by
  have h := paperI_upper_working_rate hlam he hell
  dsimp only at h ⊢
  rwa [F_inf_working_eq_cF hlam he] at h

end WorkingUpperBound

/-! ### Section 4: Paper I Theorem 1.1(a), Remark 4.5 (`rem:upper-rate`), and Fiber Hooks -/

section PhysicalAndFiberUpperBounds

/-- **Paper I, Remark 4.5 (`rem:upper-rate`) — Physical-Unit Ratio Form**:
for all `α > 0` and `Λ > 0` with `ell_I α Λ ≥ 1`,
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤
  1 + upperRateConst · (ell_I α Λ)^{-1/2}`. -/
theorem paperI_remark_4_5_upper_rate {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ)
    (hell : 1 ≤ ell_I α Λ) :
    E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
      E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
    E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
      1 + upperRateConst * (ell_I α Λ) ^ (-(1 / 2 : ℝ)) := by
  let e : ℝ := Real.sqrt (4 * Real.pi * α)
  let lam : ℝ := workingLambda Λ
  have hpi := Real.pi_pos
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hlam : 0 < lam := workingLambda_pos hΛ
  have hbundle := paperI_unit_conversions_bundle hα hΛ
  have hell_eq : (lam / e ^ 2) ^ (1 / 7 : ℝ) = ell_I α Λ := by
    exact hbundle.2.2.2.2.1.symm.trans hbundle.2.2.2.1
  have hβ_eq : (Real.pi / 6) * |e| * Real.sqrt lam = workingBeta e Λ := by
    rw [abs_of_pos he]; rfl
  have hF_pos : 0 < F_inf lam (workingBeta e Λ) := by
    have hβ : 0 < workingBeta e Λ := by unfold workingBeta; positivity
    change 0 < pfFinfH1 3 lam (workingBeta e Λ)
    rw [pfFinfH1_lambda_scaling_dim3 hlam hβ]
    have hF1 : 0 < F1 := F1_pos
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hβ _)) hF1
  have hw := paperI_upper_working_rate hlam he.ne' (hell_eq.symm ▸ hell)
  rw [hell_eq, hβ_eq] at hw
  rw [E0_ratio_physical_eq_working hα hΛ, E_LL_ratio_physical_eq_working hα hΛ]
  exact ⟨div_le_div_of_nonneg_right hw.1 hF_pos.le, (div_le_iff₀ hF_pos).mpr hw.2⟩

/-- **Paper I, Remark 4.5 (`rem:upper-rate`) — Physical-Unit Multiplicative Form**:
for all `α > 0` and `Λ > 0` with `ell_I α Λ ≥ 1`,
`E_0(α, Λ) ≤ E_LL(α, Λ) ≤ (1 + upperRateConst · (ell_I α Λ)^{-1/2}) (c_α α^{2/7} Λ^{12/7})`. -/
theorem paperI_remark_4_5_upper_rate_mul {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ)
    (hell : 1 ≤ ell_I α Λ) :
    E0 α Λ ≤ E_LL α Λ ∧
    E_LL α Λ ≤
      (1 + upperRateConst * (ell_I α Λ) ^ (-(1 / 2 : ℝ))) *
        (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  have hden : 0 < c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
    have hc := c_alpha_pos
    positivity
  have h := paperI_remark_4_5_upper_rate hα hΛ hell
  exact ⟨E0_le_E_LL hΛ, (div_le_iff₀ hden).mp h.2⟩

/-- **Paper I, Theorem 1.1(a) (`thm:main(a)`) and Remark 4.5 (`rem:upper-rate`)**:
there exists `ε_+ : ℝ → ℝ` with `ε_+(ℓ) → 0` as `ℓ → ∞` and `ε_+(ℓ) ≤ C ℓ^{-1/2}` (`ℓ ≥ 1`,
explicitly `ε_+ = upperEps`, `C = upperRateConst > 0`) such that for all `α > 0` and `Λ > 0`
with `ell_I α Λ ≥ 1`,
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ 1 + ε_+(ell_I α Λ)`. -/
theorem paperI_theorem_1_1_a :
    ∃ ε_plus : ℝ → ℝ,
      Tendsto ε_plus atTop (𝓝 0) ∧
      (∃ C > 0, ∀ ell : ℝ, 1 ≤ ell → ε_plus ell ≤ C * ell ^ (-(1 / 2 : ℝ))) ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ → 1 ≤ ell_I α Λ →
        E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          1 + ε_plus (ell_I α Λ) :=
  ⟨upperEps, tendsto_upperEps, ⟨upperRateConst, upperRateConst_pos, fun _ _ => le_rfl⟩,
    fun hα hΛ hell => paperI_remark_4_5_upper_rate hα hΛ hell⟩

/-- **Paper I, Theorem 1.1(a) (`thm:main(a)`) — Direct Bare Form**:
existence of `ε_+ : ℝ → ℝ` with `ε_+(ℓ) → 0` as `ℓ → ∞` such that for all `α > 0`, `Λ > 0`
with `ell_I α Λ ≥ 1`,
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) ≤ 1 + ε_+(ell_I α Λ)`. -/
theorem paperI_theorem_1_1_a_bare :
    ∃ ε_plus : ℝ → ℝ,
      Tendsto ε_plus atTop (𝓝 0) ∧
      ∀ {α Λ : ℝ}, 0 < α → 0 < Λ → 1 ≤ ell_I α Λ →
        E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ∧
        E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) ≤
          1 + ε_plus (ell_I α Λ) :=
  let ⟨ε, h1, _, h2⟩ := paperI_theorem_1_1_a
  ⟨ε, h1, fun hα hΛ hell => h2 hα hΛ hell⟩

/-- **Zero-momentum fiber ground-state energy upper bound (physical units, `m = 1`)**:
for all `α > 0`, `Λ > 0` with `ell_I α Λ ≥ 1` and `e = √(4π α)`,
`fiberGroundEnergy 1 Λ e 0 ≤ (1 + upperRateConst · (ell_I α Λ)^{-1/2}) (c_α α^{2/7} Λ^{12/7})`. -/
theorem fiberGroundEnergy_zero_upper_rate {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ)
    (hell : 1 ≤ ell_I α Λ) :
    fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 ≤
      (1 + upperRateConst * (ell_I α Λ) ^ (-(1 / 2 : ℝ))) *
        (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) := by
  have heq : fiberGroundEnergy 1 Λ (Real.sqrt (4 * Real.pi * α)) 0 = E0 α Λ := by
    rw [← E0_full_eq_fiberGroundEnergy_zero one_pos hΛ, div_one, E0_full_charge_sign]
    rfl
  rw [heq]
  have h := paperI_remark_4_5_upper_rate_mul hα hΛ hell
  exact h.1.trans h.2

/-- **Zero-momentum fiber ground-state energy upper bound (working/computational units, `Λ = π`)**:
for all `lam > 0`, `e ≠ 0`, and `ℓ = (lam / e²)^{1/7} ≥ 1`,
`fiberGroundEnergy (1 / lam) π e 0 ≤ (1 + upperRateConst · ℓ^{-1/2}) F_lam[(π/6)|e|√lam]`. -/
theorem fiberGroundEnergy_zero_working_upper_rate {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0)
    (hell : 1 ≤ (lam / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    let β : ℝ := (Real.pi / 6) * |e| * Real.sqrt lam
    fiberGroundEnergy (1 / lam) Real.pi e 0 ≤
      (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * F_inf lam β := by
  have heq : fiberGroundEnergy (1 / lam) Real.pi e 0 = E0_working lam e := by
    have h1 := E0_full_eq_fiberGroundEnergy_zero (m := 1 / lam) (Λ := Real.pi) (e := e)
      (by positivity) Real.pi_pos
    rw [one_div_one_div, E0_full_charge_sign] at h1
    exact h1.symm
  rw [heq]
  have h := paperI_upper_working_rate hlam he hell
  exact h.1.trans h.2

/-- **Zero-momentum fiber ground-state energy upper bound in `c_F e² ℓ⁵` form (working units)**:
for all `lam > 0`, `e ≠ 0`, and `ℓ = (lam / e²)^{1/7} ≥ 1`,
`fiberGroundEnergy (1 / lam) π e 0 ≤ (1 + upperRateConst · ℓ^{-1/2}) (c_F e² ℓ⁵)`. -/
theorem fiberGroundEnergy_zero_working_cF_upper_rate {lam e : ℝ} (hlam : 0 < lam) (he : e ≠ 0)
    (hell : 1 ≤ (lam / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (lam / e ^ 2) ^ (1 / 7 : ℝ)
    fiberGroundEnergy (1 / lam) Real.pi e 0 ≤
      (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * (c_F * e ^ 2 * ell ^ 5) := by
  have h := fiberGroundEnergy_zero_working_upper_rate hlam he hell
  dsimp only at h ⊢
  rwa [F_inf_working_eq_cF hlam he] at h

/-- **Direct computational-unit `pfFiberComp` zero-momentum upper bound**:
for all `c > 0`, `e ≠ 0`, and `ℓ = (c / e²)^{1/7} ≥ 1`,
`inf σ(pfFiberComp c π e 0) ≤ (1 + upperRateConst · ℓ^{-1/2}) (c_F e² ℓ⁵)`. -/
theorem pfFiberComp_zero_upper_rate {c e : ℝ} (hc : 0 < c) (he : e ≠ 0)
    (hell : 1 ≤ (c / e ^ 2) ^ (1 / 7 : ℝ)) :
    let ell : ℝ := (c / e ^ 2) ^ (1 / 7 : ℝ)
    infSpectrum (pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap ≤
      (1 + upperRateConst * ell ^ (-(1 / 2 : ℝ))) * (c_F * e ^ 2 * ell ^ 5) := by
  have heq : infSpectrum (pfFiberComp c Real.pi e hc Real.pi_pos 0).toPMap =
      fiberGroundEnergy (1 / c) Real.pi (-e) 0 := by
    rw [fiberGroundEnergy, dite_eq_left ⟨by positivity, Real.pi_pos⟩]
    have hcomp : pfFiberComp c Real.pi e hc Real.pi_pos 0 =
        pfFiberHamiltonian (1 / c) Real.pi (-e) (by positivity) Real.pi_pos 0 := by
      unfold pfFiberComp pfFiberHamiltonian
      simp only [one_div_one_div]
    rw [hcomp]
  rw [heq, fiberGroundEnergy_charge_sign]
  exact fiberGroundEnergy_zero_working_cF_upper_rate hc he hell

end PhysicalAndFiberUpperBounds

end PauliFierzUV.PaperI
