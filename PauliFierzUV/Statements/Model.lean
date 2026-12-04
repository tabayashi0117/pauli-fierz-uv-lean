import PauliFierzUV.Foundations.MinimalCoupling
import PauliFierzUV.PaperI.MinimizerProof
import PauliFierzUV.PaperII.Model.Scaling
import PauliFierzUV.PaperII.PartI.AngularIntegrals
import PauliFierzUV.PaperII.PartI.MainTheorem

/-!
# Shared Pauli–Fierz Model Definitions and Core Identities (Papers I & II)

This module defines the concrete, self-contained spinless three-dimensional Pauli–Fierz model shared
by Paper I (`arXiv:2610.34122`) and Paper II (`arXiv:2610.34125`), specializing
`PauliFierzUV.Foundations.MinimalCoupling` to dimension `d = 3`, dispersion scale `κ = 1`, and
the sharp ultraviolet cutoff form factor `(2π)^{-3/2} 1_{|k| ≤ Λ}`:

1. **Sharp-cutoff coupling data** `sharpCutoffData Λ hΛ : CouplingData 3`, with exact `O(3)`
   invariance, dilation scaling, and exact vacuum field-fluctuation integral
   `∑ μ, ‖u_{Λ,x,μ}‖² = Λ² / (4 π²)`.
2. **Concrete full-space and fiber quadratic forms and Friedrichs self-adjoint Hamiltonians**:
   - `pfFullForm`, `pfFullKineticForm`, `pfFullFieldForm`, `pfFullHamiltonian`,
     `pfFullHamiltonianPol` (Paper I sign `(p + e A_Λ)`),
   - `pfHamiltonianI` (Paper I physical units), `pfWorkingHamiltonianI` (Paper I working units),
   - `pfFullHamiltonianII` (Paper II physical full-space Hamiltonian `(1/(2m))(p - e A_Λ)² + H_f`),
   - `pfFiberForm`, `pfFiberHamiltonian`, `pfFiberHamiltonianPol` (Paper II fiber Hamiltonian
     `(1/(2m))(P - P_f - e A_Λ(0))² + H_f`), and `pfFiberComp` (Paper II Part II computational-unit
     fiber Hamiltonian `(c/2)(P - P_f + e A_Λ(0))² + H_f`).
3. **Spectral-form coincidence, realization coincidence, and symmetry theorems**:
   - `infSpectrum_pfFullHamiltonian_eq_formInf` and `infSpectrum_pfFiberHamiltonian_eq_formInf`,
   - anti-junk attainment `infSpectrum_pfFullHamiltonian_mem_realSpectrum` and
     `infSpectrum_pfFiberHamiltonian_mem_realSpectrum`,
   - exact operator domains (`D(-Δ ⊗ I) ∩ D(I ⊗ H_f)` and `D(H_f) ∩ D(P_f²)`), smooth/ball cores,
     exact Lee–Low–Pines fiber decomposition `H ≅ ∫^⊕ H(P) dP`, and closed-form kinetic/field split,
   - charge-sign reflection `Γ(-1)` (`A ↦ -A`), `O(3)` rotation covariance, measurable
     polarization-frame unitary equivalence (`polEquiv`), and exact dilation scaling laws
     (Paper I Lemma 3.5 and Paper II Lemma 2.3).
4. **Paper I & II spectral, variational, and mass-renormalization observables**:
   - `E0_full`, `E_LL_full`, `E0`, `E_LL`, `F_inf`, `F1`, `c_alpha`, `c_F`, `ell_I`, `Xi_I`,
   - `fiberGroundEnergy`, `inverseEffectiveMassRatio`, `h_ls`, `m_eff`, `h_ratio`, `iotaPF`,
   - exact scaling, charge-sign, polarization-frame, and physical/computational unit conversions.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal Matrix Pointwise

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII

namespace PauliFierzUV.Statements

/-! ### 1. Hilbert-Space Abbreviations and Sharp-Cutoff Coupling Data -/

/-- Transverse one-photon Hilbert space `𝔥_⊥ ⊂ L²(ℝ³; ℂ³)` (polarization-free). -/
abbrev PFPhotonSpace : Type := TransversePhotonSpace 3

/-- Bosonic Fock space `ℱ = ℱ_s(𝔥_⊥)` over the transverse one-photon space. -/
abbrev PFFockSpace : Type := FockSpace PFPhotonSpace

/-- Full electron-plus-field Hilbert space `L²(ℝ³; ℱ) ≅ L²(ℝ³) ⊗ ℱ`. -/
abbrev PFFullHilbert : Type := Lp PFFockSpace 2 (volume : Measure Vec3)

/-- Polarized-frame bosonic Fock space `ℱ_s(L²(ℝ³ × Fin 2; ℂ))`. -/
abbrev PFFockSpacePol : Type := FockSpace (PhotonSpace 3)

/-- Polarized-frame full Hilbert space `L²(ℝ³; ℱ_s(L²(ℝ³ × Fin 2; ℂ)))`. -/
abbrev PFFullHilbertPol : Type := Lp PFFockSpacePol 2 (volume : Measure Vec3)

/-- Sharp UV-cutoff form factor `k ↦ 1_{|k| ≤ Λ} · (2π)^{-3/2}` on `ℝ³`. -/
def sharpCutoffFormFactor (Λ : ℝ) (k : Vec3) : ℂ :=
  if ‖k‖ ≤ Λ then (((2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) else 0

private lemma measurable_sharpCutoffFormFactor (Λ : ℝ) :
    Measurable (sharpCutoffFormFactor Λ) := by
  unfold sharpCutoffFormFactor
  exact Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const measurable_const

private lemma integrable_sharpCutoff_radial_pow {Φ : ℝ → ℝ}
    (hΦ_m : Measurable Φ) (hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0)) :
    Integrable (fun k : Vec3 => Φ ‖k‖) volume := by
  have hΨ : IntegrableOn (fun θ => Real.sin θ * (1 : ℝ)) (Ioo 0 π) := by
    simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simpa only [mul_one] using
    PauliFierzUV.PaperII.PartI.integrable_vec3_spherical (norm_stdBasis 2) Φ (fun _ => 1)
      hΦ_m measurable_const hΦ_int hΨ

private lemma sharpCutoff_const_sq :
    ((2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = (2 * Real.pi) ^ (-3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma ae_ne_zero_vec3 : ∀ᵐ k : Vec3 ∂(volume : Measure Vec3), k ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton (0 : Vec3)

private lemma sharpCutoffFormFactor_sqrtOmega_memLp (Λ : ℝ) :
    MemLp (fun k : Vec3 => (Real.sqrt ‖k‖ : ℂ) * sharpCutoffFormFactor Λ k) 2 volume := by
  have hmeas : Measurable (fun k : Vec3 => (Real.sqrt ‖k‖ : ℂ) * sharpCutoffFormFactor Λ k) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul
      (measurable_sharpCutoffFormFactor Λ)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  let c : ℝ := (2 * Real.pi) ^ (-3 : ℝ)
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => c * r)
  have hΦ_m : Measurable Φ := (measurable_const.mul measurable_id).indicator measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun r => c * r ^ 3) := by
      ext r; by_cases hr : r ∈ Ioc 0 Λ <;> simp [Φ, hr]; ring
    rw [heq]
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (fun _ hr => hr.1)]
    exact (continuous_const.mul (continuous_id.pow 3)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine (integrable_sharpCutoff_radial_pow hΦ_m hΦ_int).congr ?_
  filter_upwards [ae_ne_zero_vec3] with k hk
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [Φ, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hk0, hle⟩),
      sharpCutoffFormFactor, hle, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(3 / 2 : ℝ))),
      mul_pow, Real.sq_sqrt hk0.le, sharpCutoff_const_sq, c]
    ring
  · simp [Φ, sharpCutoffFormFactor, hle]

private lemma sharpCutoffFormFactor_invSqrtOmega_memLp (Λ : ℝ) :
    MemLp (fun k : Vec3 => ((Real.sqrt ‖k‖)⁻¹ : ℂ) * sharpCutoffFormFactor Λ k) 2 volume := by
  have hmeas : Measurable (fun k : Vec3 => ((Real.sqrt ‖k‖)⁻¹ : ℂ) * sharpCutoffFormFactor Λ k) :=
    ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).inv).mul
      (measurable_sharpCutoffFormFactor Λ)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  let c : ℝ := (2 * Real.pi) ^ (-3 : ℝ)
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => c * r⁻¹)
  have hΦ_m : Measurable Φ := (measurable_const.mul measurable_id.inv).indicator measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun r => c * r) := by
      ext r; by_cases hr : r ∈ Ioc 0 Λ
      · simp only [Φ, Set.indicator_of_mem hr]
        have hr0 : r ≠ 0 := hr.1.ne'
        field_simp [hr0]
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq]
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (fun _ hr => hr.1)]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine (integrable_sharpCutoff_radial_pow hΦ_m hΦ_int).congr ?_
  filter_upwards [ae_ne_zero_vec3] with k hk
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [Φ, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hk0, hle⟩),
      sharpCutoffFormFactor, hle, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(3 / 2 : ℝ))),
      mul_pow, inv_pow, Real.sq_sqrt hk0.le, sharpCutoff_const_sq, c]
    ring
  · simp [Φ, sharpCutoffFormFactor, hle]

private lemma sharpCutoffFormFactor_invOmega_memLp (Λ : ℝ) :
    MemLp (fun k : Vec3 => (‖k‖⁻¹ : ℂ) * sharpCutoffFormFactor Λ k) 2 volume := by
  have hmeas : Measurable (fun k : Vec3 => (‖k‖⁻¹ : ℂ) * sharpCutoffFormFactor Λ k) :=
    ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).inv).mul
      (measurable_sharpCutoffFormFactor Λ)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  let c : ℝ := (2 * Real.pi) ^ (-3 : ℝ)
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => c * (r ^ 2)⁻¹)
  have hΦ_m : Measurable Φ :=
    (measurable_const.mul (measurable_id.pow_const 2).inv).indicator measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun _ => c) := by
      ext r; by_cases hr : r ∈ Ioc 0 Λ
      · simp only [Φ, Set.indicator_of_mem hr]
        have hr0 : r ≠ 0 := hr.1.ne'
        field_simp [hr0]
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq]
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (fun _ hr => hr.1)]
    exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (integrable_sharpCutoff_radial_pow hΦ_m hΦ_int).congr ?_
  filter_upwards [ae_ne_zero_vec3] with k hk
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [Φ, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hk0, hle⟩),
      sharpCutoffFormFactor, hle, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hk0.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(3 / 2 : ℝ))),
      mul_pow, inv_pow, sharpCutoff_const_sq, c]
    ring
  · simp [Φ, sharpCutoffFormFactor, hle]

private lemma sharpCutoffFormFactor_conj_neg (Λ : ℝ) :
    ∀ᵐ k : Vec3 ∂volume, starRingEnd ℂ (sharpCutoffFormFactor Λ k) = sharpCutoffFormFactor Λ (-k) :=
  Eventually.of_forall fun k => by
    unfold sharpCutoffFormFactor
    rw [norm_neg]
    split_ifs <;> simp

/-- Concrete sharp-cutoff Pauli–Fierz coupling data in `d = 3` (`Λ > 0`), corresponding to
`u_{Λ,x,μ}(k) = 1_{|k| ≤ Λ} (2π)^{-3/2} (2|k|)^{-1/2} e^{-i k·x} P_⊥(k̂) e_μ`
(Paper I, Section 3.1; Paper II, Section 2.1). -/
def sharpCutoffData (Λ : ℝ) (_hΛ : 0 < Λ) : CouplingData 3 where
  formFactor := sharpCutoffFormFactor Λ
  meas := (measurable_sharpCutoffFormFactor Λ).aestronglyMeasurable
  sqrtOmega_memLp := sharpCutoffFormFactor_sqrtOmega_memLp Λ
  invSqrtOmega_memLp := sharpCutoffFormFactor_invSqrtOmega_memLp Λ
  invOmega_memLp := sharpCutoffFormFactor_invOmega_memLp Λ
  conj_neg := sharpCutoffFormFactor_conj_neg Λ

lemma sharpCutoffData_rot_inv (Λ : ℝ) (hΛ : 0 < Λ) (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      (sharpCutoffData Λ hΛ).formFactor (orthVecEquiv R⁻¹ k) =
        (sharpCutoffData Λ hΛ).formFactor k :=
  Eventually.of_forall fun k => by
    change sharpCutoffFormFactor Λ (orthVecEquiv R⁻¹ k) = sharpCutoffFormFactor Λ k
    unfold sharpCutoffFormFactor
    rw [(orthVecEquiv R⁻¹).norm_map]

lemma sharpCutoffData_dilate_formFactor (Λ Λ' : ℝ) (hΛ : 0 < Λ) (hΛ' : 0 < Λ')
    {a : ℝ} (ha : 0 < a) (hEq : Λ / a = Λ') (k : Vec3) :
    ((sharpCutoffData Λ hΛ).dilate ha).formFactor k =
      (a : ℂ) * (sharpCutoffData Λ' hΛ').formFactor k := by
  change ((a ^ (((3 : ℕ) - 1 : ℝ) / 2) : ℝ) : ℂ) * sharpCutoffFormFactor Λ (a • k) =
    (a : ℂ) * sharpCutoffFormFactor Λ' k
  have hexp : (((3 : ℕ) - 1 : ℝ) / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  unfold sharpCutoffFormFactor
  rw [norm_smul, Real.norm_of_nonneg ha.le, ← hEq]
  have hiff : a * ‖k‖ ≤ Λ ↔ ‖k‖ ≤ Λ / a := (le_div_iff₀' ha).symm
  by_cases hle : ‖k‖ ≤ Λ / a
  · simp [hle, hiff.mpr hle]
  · simp [hle, show ¬ a * ‖k‖ ≤ Λ from fun h => hle (hiff.mp h)]

private lemma couplingVec_eq_smul_of_formFactor {d₁ d₂ : CouplingData 3} {b : ℝ}
    (hff : ∀ k : Vec3, d₁.formFactor k = (b : ℂ) * d₂.formFactor k) (x : Vec3) (μ : Fin 3) :
    couplingVec d₁ x μ = (b : ℂ) • couplingVec d₂ x μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [couplingVec_coeFn_ae d₁ x μ,
    Lp.coeFn_smul (b : ℂ) (couplingVec d₂ x μ).toLp,
    couplingVec_coeFn_ae d₂ x μ] with k h1 h2 h3
  simp only [TransversePhotonSpace.toLp_smul, Pi.smul_apply] at h2 ⊢
  rw [h1, h2, h3]
  unfold couplingVecFun
  rw [hff k]
  simp only [smul_smul]
  congr 1
  ring

/-- Exact three-dimensional vacuum field-fluctuation integral:
`∑_{μ=0}^2 ‖u_{Λ,x,μ}‖² = Λ² / (4 π²)` for every `Λ > 0` and `x ∈ ℝ³`. -/
theorem sum_norm_sq_couplingVec_sharpCutoffData (Λ : ℝ) (hΛ : 0 < Λ) (x : Vec3) :
    ∑ μ : Fin 3, ‖couplingVec (sharpCutoffData Λ hΛ) x μ‖ ^ 2 = Λ ^ 2 / (4 * Real.pi ^ 2) := by
  have hnorm_eq : ∀ μ : Fin 3,
      ‖couplingVec (sharpCutoffData Λ hΛ) x μ‖ ^ 2 =
        ∫ k : Vec3, ‖couplingVecFun (sharpCutoffData Λ hΛ) x μ k‖ ^ 2 ∂volume := fun μ => by
    rw [← TransversePhotonSpace.norm_toLp, DirectIntegral.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) x μ] with k hk
    rw [hk]
  have hint_μ : ∀ μ : Fin 3,
      Integrable (fun k : Vec3 => ‖couplingVecFun (sharpCutoffData Λ hΛ) x μ k‖ ^ 2) volume := fun μ => by
    refine ((Lp.memLp (couplingVec (sharpCutoffData Λ hΛ) x μ).toLp).norm.integrable_sq).congr ?_
    filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) x μ] with k hk
    rw [hk]
  simp_rw [hnorm_eq]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  let c : ℝ := (2 * Real.pi) ^ (-3 : ℝ)
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => c * r⁻¹)
  have hΦ_m : Measurable Φ := (measurable_const.mul measurable_id.inv).indicator measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun r => c * r) := by
      ext r; by_cases hr : r ∈ Ioc 0 Λ
      · simp only [Φ, Set.indicator_of_mem hr]; field_simp [hr.1.ne']
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq]
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (fun _ hr => hr.1)]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hae : (fun k : Vec3 => ∑ μ : Fin 3, ‖couplingVecFun (sharpCutoffData Λ hΛ) x μ k‖ ^ 2) =ᵐ[volume]
      fun k => Φ ‖k‖ := by
    filter_upwards [ae_ne_zero_vec3] with k hk
    have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hpt : ∀ μ : Fin 3,
        ‖couplingVecFun (sharpCutoffData Λ hΛ) x μ k‖ ^ 2 =
          (2 * ‖k‖)⁻¹ * ‖(sharpCutoffData Λ hΛ).formFactor k‖ ^ 2 *
            ‖transverseProj k (stdBasis μ)‖ ^ 2 := fun μ => by
      unfold couplingVecFun
      rw [norm_smul, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        show -(Complex.I * (⟪k, x⟫_ℝ : ℂ)) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, (vecToComplex 3).norm_map,
        mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum_proj : ∑ μ : Fin 3, ‖transverseProj k (stdBasis μ)‖ ^ 2 = 2 := by
      rw [sum_norm_sq_transverseProj_stdBasis hk]
      norm_num
    rw [hsum_proj]
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [Φ, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hk0, hle⟩),
        sharpCutoffData, sharpCutoffFormFactor, hle, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(3 / 2 : ℝ))),
        sharpCutoff_const_sq, c]
      field_simp [hk0.ne']
    · simp [Φ, sharpCutoffData, sharpCutoffFormFactor, hle]
  rw [integral_congr_ae hae, PauliFierzUV.PaperII.PartI.integral_radial_vec3 Φ hΦ_m hΦ_int]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ 2 * Φ r = c * (Λ ^ 2 / 2) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun r => c * r) := by
      ext r; by_cases hr : r ∈ Ioc 0 Λ
      · simp only [Φ, Set.indicator_of_mem hr]; field_simp [hr.1.ne']
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (fun _ hr => hr.1),
      ← intervalIntegral.integral_of_le hΛ.le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hrad]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_eq : c = (8 * Real.pi ^ 3)⁻¹ := by
    dsimp only [c]
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hc_eq]
  field_simp [hpi.ne']
  ring

/-! ### 2. Concrete Full-Space and Fiber Quadratic Forms & Friedrichs Hamiltonians -/

/-- Full-space minimal-coupling kinetic quadratic form `(c / 2) ∑_μ ‖(p_μ + e A_{Λ,μ}) Φ‖²`
on `fullFormDomain 3` (Paper I sign convention `p + e A_Λ`). -/
def pfFullKineticForm (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) : SemiboundedForm PFFullHilbert :=
  fullKineticForm (sharpCutoffData Λ hΛ) c (-e) hc

/-- Full-space free photon field quadratic form `q_{I ⊗ H_f}[Φ]` on `Q(I ⊗ H_f)`. -/
def pfFullFieldForm : SemiboundedForm PFFullHilbert :=
  fullFieldForm (d := 3) 1 one_pos

/-- Full-space Pauli–Fierz quadratic form `(c / 2) ∑_μ ‖(p_μ + e A_{Λ,μ}) Φ‖² + q_{I ⊗ H_f}[Φ]`
(Paper I, Section 3.1). -/
def pfFullForm (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) : SemiboundedForm PFFullHilbert :=
  fullForm (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Full-space Friedrichs self-adjoint Pauli–Fierz Hamiltonian
`H_{c,e,Λ} = (c / 2) (p + e A_Λ)² + H_f` on `L²(ℝ³; ℱ)` (Paper I, Section 3.1). -/
def pfFullHamiltonian (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) : SelfAdjointOperator PFFullHilbert :=
  fullHamiltonian (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Polarized-frame full-space Pauli–Fierz Hamiltonian `H^{pol}_{c,e,Λ}` on
`L²(ℝ³; ℱ_s(L²(ℝ³ × Fin 2; ℂ)))` for any measurable `pol : PolarizationFrame 3`. -/
def pfFullHamiltonianPol (pol : PolarizationFrame 3) (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    SelfAdjointOperator PFFullHilbertPol :=
  fullHamiltonianPol pol (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Paper I physical-unit Pauli–Fierz Hamiltonian `H = (1 / 2) (p + e A_Λ)² + H_f`
(`m = 1`, `c = 1`, Paper I, Section 3.1). -/
def pfHamiltonianI (e Λ : ℝ) (hΛ : 0 < Λ) : SelfAdjointOperator PFFullHilbert :=
  pfFullHamiltonian 1 e Λ one_pos hΛ

/-- Paper I working-unit Pauli–Fierz Hamiltonian `H^{(λ)} = (λ / 2) (p + e A_π)² + H_f`
with `λ = Λ / π` and fixed cutoff `|k| ≤ π` (Paper I, Section 3.2). -/
def pfWorkingHamiltonianI (e Λ : ℝ) (hΛ : 0 < Λ) : SelfAdjointOperator PFFullHilbert :=
  pfFullHamiltonian (Λ / Real.pi) e Real.pi (div_pos hΛ Real.pi_pos) Real.pi_pos

/-- Paper II physical-unit full-space Pauli–Fierz Hamiltonian
`H_{m,Λ} = (1 / (2 m)) (p - e A_Λ)² + H_f` (Paper II, Section 2.1). -/
def pfFullHamiltonianII (m e Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    SelfAdjointOperator PFFullHilbert :=
  fullHamiltonian (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos

/-- Paper II fiber quadratic form `(1 / (2 m)) ∑_μ ‖(P_μ - P_{f,μ} - e A_{Λ,μ}(0)) ψ‖² + q_{H_f}[ψ]`
on `fiberFormDomain 3` (Paper II, Section 2.1). -/
def pfFiberForm (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) : SemiboundedForm PFFockSpace :=
  fiberForm (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Paper II fiber Hamiltonian `H_{m,Λ}(P) = (1 / (2 m)) (P - P_f - e A_Λ(0))² + H_f`
on `ℱ` (Paper II, Section 2.1). -/
def pfFiberHamiltonian (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator PFFockSpace :=
  fiberHamiltonian (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Polarized-frame fiber Hamiltonian `H^{pol}_{m,Λ}(P)` on `ℱ_s(L²(ℝ³ × Fin 2; ℂ))`
for any measurable `pol : PolarizationFrame 3`. -/
def pfFiberHamiltonianPol (pol : PolarizationFrame 3) (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (P : Vec3) : SelfAdjointOperator PFFockSpacePol :=
  fiberHamiltonianPol pol (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Paper II Part II computational-unit fiber Hamiltonian
`H_c(P) = (c / 2) (P - P_f + e A_Λ(0))² + H_f` (Paper II, Section 2.2). -/
def pfFiberComp (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator PFFockSpace :=
  fiberHamiltonian (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos P

/-! ### 3. Spectral-Form Coincidence, Realization Coincidence, and Symmetries -/

lemma pfFullHamiltonian_isSemiboundedBelow_zero (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFullHamiltonian c e Λ hc hΛ).toPMap.IsSemiboundedBelow 0 :=
  fullHamiltonian_isSemiboundedBelow_zero (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

lemma pfFullHamiltonian_bddBelow (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFullHamiltonian c e Λ hc hΛ).toPMap.BddBelow :=
  fullHamiltonian_bddBelow (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

lemma pfFiberHamiltonian_isSemiboundedBelow_zero (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.IsSemiboundedBelow 0 :=
  fiberHamiltonian_isSemiboundedBelow_zero (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

lemma pfFiberHamiltonian_bddBelow (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.BddBelow :=
  fiberHamiltonian_bddBelow (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

instance instNontrivialPFFullHilbert : Nontrivial PFFullHilbert :=
  DirectIntegral.nontrivial_of_sigmaFinite (NeZero.ne (volume : Measure Vec3))

/-- Spectral bottom equals the quadratic-form infimum for the full Pauli–Fierz Hamiltonian. -/
theorem infSpectrum_pfFullHamiltonian_eq_formInf (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    infSpectrum (pfFullHamiltonian c e Λ hc hΛ).toPMap =
      (pfFullForm c e Λ hc hΛ).formInf :=
  infSpectrum_fullHamiltonian_eq_formInf (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Anti-junk theorem: `inf σ(H_{c,e,Λ}) ∈ σ_ℝ(H_{c,e,Λ})` (spectrum is nonempty and attained). -/
theorem infSpectrum_pfFullHamiltonian_mem_realSpectrum (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    infSpectrum (pfFullHamiltonian c e Λ hc hΛ).toPMap ∈
      realSpectrum (pfFullHamiltonian c e Λ hc hΛ).toPMap :=
  infSpectrum_mem_realSpectrum (pfFullHamiltonian c e Λ hc hΛ).isSelfAdjoint
    (pfFullHamiltonian_bddBelow c e Λ hc hΛ)

/-- Spectral bottom equals the quadratic-form infimum for the fiber Pauli–Fierz Hamiltonian. -/
theorem infSpectrum_pfFiberHamiltonian_eq_formInf (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    infSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap =
      (pfFiberForm m Λ e hm hΛ P).formInf :=
  infSpectrum_fiberHamiltonian_eq_formInf (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Anti-junk theorem: `inf σ(H_{m,Λ,e}(P)) ∈ σ_ℝ(H_{m,Λ,e}(P))`. -/
theorem infSpectrum_pfFiberHamiltonian_mem_realSpectrum (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (P : Vec3) :
    infSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap ∈
      realSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap :=
  infSpectrum_mem_realSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).isSelfAdjoint
    (pfFiberHamiltonian_bddBelow m Λ e hm hΛ P)

/-- Closed-form kinetic + field decomposition for `pfFullForm` (used in Paper I, Corollary 8.4). -/
theorem pfFullForm_closure_eval_eq_add (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (Φ : (pfFullForm c e Λ hc hΛ).closure.domain) :
    ∃ (hkin : Φ.1 ∈ (pfFullKineticForm c e Λ hc hΛ).domain)
      (hfld : Φ.1 ∈ pfFullFieldForm.domain),
      (pfFullForm c e Λ hc hΛ).closure.eval Φ =
        (pfFullKineticForm c e Λ hc hΛ).eval ⟨Φ.1, hkin⟩ +
        pfFullFieldForm.eval ⟨Φ.1, hfld⟩ :=
  fullForm_closure_eval_eq_add (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos Φ

/-- Exact operator domain coincidence for the full Pauli–Fierz Hamiltonian
(Paper I, Remark 3.1): `D(H_{c,e,Λ}) = D(-Δ ⊗ I) ∩ D(I ⊗ H_f)`. -/
theorem pfFullHamiltonian_domain_eq (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFullHamiltonian c e Λ hc hΛ).toPMap.domain =
      (negLaplacianTensor 3).toPMap.domain ⊓ (HfTensor 3).toPMap.domain :=
  fullHamiltonian_domain_eq (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Smooth tensor core theorem for the full Pauli–Fierz Hamiltonian. -/
theorem pfFullHamiltonian_hasCore (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFullHamiltonian c e Λ hc hΛ).toPMap.HasCore (tensorCore 3 (ballCore 3)) :=
  fullHamiltonian_hasCore (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Exact operator domain coincidence for the fiber Pauli–Fierz Hamiltonian
(Paper II, Theorem 2.1(i)): `D(H_{m,Λ,e}(P)) = D(H_f) ∩ D(P_f²)`. -/
theorem pfFiberHamiltonian_domain_eq (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain =
      (Hf 3).toPMap.domain ⊓ (PfSq 3).toPMap.domain :=
  fiberHamiltonian_domain_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Ball-cutoff finite-particle core theorem for the fiber Hamiltonian. -/
theorem pfFiberHamiltonian_hasCore_ballCore (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.HasCore (ballCore 3) :=
  fiberHamiltonian_hasCore_ballCore (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Exact Lee–Low–Pines direct-integral fiber decomposition (Paper II, Theorem 2.1(i)):
`H_{m,Λ} ≅ ∫^⊕ H_{m,Λ}(P) dP`. -/
theorem pfFullHamiltonianII_fiber_decomposition (m e Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    SelfAdjointOperator.conjUnitary (totalLLPUnitary 3) (pfFullHamiltonianII m e Λ hm hΛ) =
      directIntegralOp (volume : Measure Vec3) (pfFiberHamiltonian m Λ e hm hΛ)
        (fiberHamiltonian_isMeasurableOperatorFamily (sharpCutoffData Λ hΛ) (1 / m) e 1
          (by positivity) one_pos) :=
  fullHamiltonian_fiber_decomposition (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos

/-- Spectral bottom equals essential infimum of fiber energies. -/
theorem infSpectrum_pfFullHamiltonianII_eq_essInf_fiber (m e Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    infSpectrum (pfFullHamiltonianII m e Λ hm hΛ).toPMap =
      essInf (fun P : Vec3 => infSpectrum (pfFiberHamiltonian m Λ e hm hΛ P).toPMap) volume :=
  infSpectrum_fullHamiltonian_eq_essInf_fiber (sharpCutoffData Λ hΛ) (1 / m) e 1
    (by positivity) one_pos

/-- Charge-sign symmetry `I ⊗ Γ(-1)` for the full Pauli–Fierz Hamiltonian:
maps `p + e A_Λ` to `p - e A_Λ` (Paper I, Section 3.1; Paper II, Section 2.1). -/
theorem pfFullHamiltonian_charge_sign (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    SelfAdjointOperator.conjUnitary (fullFieldReflection 3) (pfFullHamiltonian c e Λ hc hΛ) =
      pfFullHamiltonian c (-e) Λ hc hΛ := by
  unfold pfFullHamiltonian
  simpa only [neg_neg] using
    fullHamiltonian_charge_sign (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Paper II's `(p - e A_Λ)` full Hamiltonian coincides with `pfFullHamiltonian (1/m) (-e) Λ`. -/
theorem pfFullHamiltonianII_eq_pfFullHamiltonian_neg (m e Λ : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    pfFullHamiltonianII m e Λ hm hΛ = pfFullHamiltonian (1 / m) (-e) Λ (by positivity) hΛ := by
  unfold pfFullHamiltonianII pfFullHamiltonian
  simp only [neg_neg]

/-- Charge-sign symmetry `Γ(-1)` for the fiber Pauli–Fierz Hamiltonian
(Paper II, Section 2.1 & 2.2): `Γ(-1) H_{m,Λ,e}(P) Γ(-1)⁻¹ = H_{m,Λ,-e}(P)`. -/
theorem pfFiberHamiltonian_charge_sign (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator.conjUnitary (fieldReflection PFPhotonSpace)
        (pfFiberHamiltonian m Λ e hm hΛ P) =
      pfFiberHamiltonian m Λ (-e) hm hΛ P :=
  fiberHamiltonian_charge_sign (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- Unitary equivalence between the polarized-frame full Hamiltonian and the polarization-free
full Hamiltonian for EVERY measurable `pol : PolarizationFrame 3`. -/
theorem pfFullHamiltonian_polEquiv (pol : PolarizationFrame 3) (c e Λ : ℝ)
    (hc : 0 < c) (hΛ : 0 < Λ) :
    SelfAdjointOperator.conjUnitary (fullPolEquiv pol)
        (pfFullHamiltonianPol pol c e Λ hc hΛ) =
      pfFullHamiltonian c e Λ hc hΛ :=
  fullHamiltonian_polEquiv pol (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos

/-- Unitary equivalence between the polarized-frame fiber Hamiltonian and the polarization-free
fiber Hamiltonian for EVERY measurable `pol : PolarizationFrame 3`. -/
theorem pfFiberHamiltonian_polEquiv (pol : PolarizationFrame 3) (m Λ e : ℝ)
    (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol))
        (pfFiberHamiltonianPol pol m Λ e hm hΛ P) =
      pfFiberHamiltonian m Λ e hm hΛ P :=
  fiberHamiltonian_polEquiv pol (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P

/-- `O(3)` rotation invariance of the sharp-cutoff full Pauli–Fierz Hamiltonian. -/
theorem pfFullHamiltonian_rotUnitary (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    SelfAdjointOperator.conjUnitary (fullRotUnitary R) (pfFullHamiltonian c e Λ hc hΛ) =
      pfFullHamiltonian c e Λ hc hΛ :=
  fullHamiltonian_rotUnitary (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos R
    (sharpCutoffData_rot_inv Λ hΛ R)

/-- `O(3)` rotation covariance of the sharp-cutoff fiber Hamiltonian:
`Γ(U_R) H_{m,Λ,e}(P) Γ(U_R)⁻¹ = H_{m,Λ,e}(R P)` (Paper II, Lemma 5.1). -/
theorem pfFiberHamiltonian_rotUnitary (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (rotUnitary R))
        (pfFiberHamiltonian m Λ e hm hΛ P) =
      pfFiberHamiltonian m Λ e hm hΛ (orthVecEquiv R P) :=
  fiberHamiltonian_rotUnitary (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P R
    (sharpCutoffData_rot_inv Λ hΛ R)

/-! #### Exact Dilation Scaling Laws (Paper I Lemma 3.5 & Paper II Lemma 2.3) -/

private lemma fieldOp_eq_of_eq' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f₁ f₂ : ℌ} (hf : f₁ = f₂) {ψ : FockSpace ℌ}
    (h₁ : ψ ∈ createDomain f₁) (h₂ : ψ ∈ createDomain f₂) :
    fieldOp f₁ ⟨ψ, h₁⟩ = fieldOp f₂ ⟨ψ, h₂⟩ := by
  subst hf; rfl

private lemma fieldOp_real_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (r : ℝ) (g : ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ createDomain g) (hψr : ψ ∈ createDomain ((r : ℂ) • g)) :
    fieldOp ((r : ℂ) • g) ⟨ψ, hψr⟩ = (r : ℂ) • fieldOp g ⟨ψ, hψ⟩ := by
  have hsum_eq : ∑ _i ∈ ({()} : Finset Unit), ((r : ℝ) : ℂ) • g = (r : ℂ) • g :=
    Finset.sum_singleton _ ()
  have h := fieldOp_sum_real_smul ({()} : Finset Unit) (fun _ => r) (fun _ => g)
    (fun _ => hψ) (hsum_eq.symm ▸ hψr)
  exact (fieldOp_eq_of_eq' hsum_eq (hsum_eq.symm ▸ hψr) hψr).symm.trans
    (h.trans (Finset.sum_singleton _ ()))

private lemma smulRealSelfAdjoint_eq_of_form_eval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {T₁ T₂ : SelfAdjointOperator H}
    (hB₁ : T₁.toPMap.BddBelow) (hB₂ : T₂.toPMap.BddBelow)
    (hdom : (T₁.form hB₁).domain = (T₂.form hB₂).domain)
    (heval : ∀ x : (T₁.form hB₁).domain,
      s₁ * (T₁.form hB₁).eval x = s₂ * (T₂.form hB₂).eval ⟨x.1, hdom ▸ x.2⟩) :
    smulRealSelfAdjoint s₁ hs₁ T₁ = smulRealSelfAdjoint s₂ hs₂ T₂ := by
  have hB₁' : (smulRealSelfAdjoint s₁ hs₁ T₁).toPMap.BddBelow := by
    obtain ⟨m, hm⟩ := hB₁
    refine ⟨s₁ * m, fun x y => ?_, fun x => ?_⟩
    · change ⟪(s₁ : ℂ) • T₁.toPMap x, (y : H)⟫_ℂ = ⟪(x : H), (s₁ : ℂ) • T₁.toPMap y⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hm.1 x y]
    · change (s₁ * m) * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), (s₁ : ℂ) • T₁.toPMap x⟫_ℂ).re
      rw [inner_smul_right, Complex.re_ofReal_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm.2 x) hs₁.le
  have hB₂' : (smulRealSelfAdjoint s₂ hs₂ T₂).toPMap.BddBelow := by
    obtain ⟨m, hm⟩ := hB₂
    refine ⟨s₂ * m, fun x y => ?_, fun x => ?_⟩
    · change ⟪(s₂ : ℂ) • T₂.toPMap x, (y : H)⟫_ℂ = ⟪(x : H), (s₂ : ℂ) • T₂.toPMap y⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hm.1 x y]
    · change (s₂ * m) * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), (s₂ : ℂ) • T₂.toPMap x⟫_ℂ).re
      rw [inner_smul_right, Complex.re_ofReal_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm.2 x) hs₂.le
  have hconj_refl : ∀ S : SelfAdjointOperator H,
      SelfAdjointOperator.conjUnitary (LinearIsometryEquiv.refl ℂ H) S = S := fun S => by
    apply SelfAdjointOperator.ext
    refine LinearPMap.ext ?_ ?_
    · ext x; change x ∈ S.toPMap.domain.map LinearMap.id ↔ x ∈ S.toPMap.domain; simp
    · intro x h1 h2
      have hsub : (⟨x, h1⟩ : (LinearPMap.conjUnitary (LinearIsometryEquiv.refl ℂ H) S.toPMap).domain) =
          ⟨(LinearIsometryEquiv.refl ℂ H) x, conjUnitary_mem (LinearIsometryEquiv.refl ℂ H) S.toPMap h2⟩ :=
        Subtype.ext rfl
      exact (congrArg (LinearPMap.conjUnitary (LinearIsometryEquiv.refl ℂ H) S.toPMap) hsub).trans
        (conjUnitary_apply (LinearIsometryEquiv.refl ℂ H) S.toPMap ⟨x, h2⟩)
  have hmem₁ := selfAdjoint_form_mem_conjUnitary_smul (LinearIsometryEquiv.refl ℂ H) hs₁ hB₁' hB₁
    (hconj_refl _)
  have hev₁ := selfAdjoint_form_eval_conjUnitary_smul (LinearIsometryEquiv.refl ℂ H) hs₁ hB₁' hB₁
    (hconj_refl _)
  have hmem₂ := selfAdjoint_form_mem_conjUnitary_smul (LinearIsometryEquiv.refl ℂ H) hs₂ hB₂' hB₂
    (hconj_refl _)
  have hev₂ := selfAdjoint_form_eval_conjUnitary_smul (LinearIsometryEquiv.refl ℂ H) hs₂ hB₂' hB₂
    (hconj_refl _)
  have hdom' : ((smulRealSelfAdjoint s₁ hs₁ T₁).form hB₁').domain =
      ((smulRealSelfAdjoint s₂ hs₂ T₂).form hB₂').domain := by
    ext x
    have h1 : x ∈ ((smulRealSelfAdjoint s₁ hs₁ T₁).form hB₁').domain ↔ x ∈ (T₁.form hB₁).domain :=
      (hmem₁ x).symm
    have h2 : x ∈ ((smulRealSelfAdjoint s₂ hs₂ T₂).form hB₂').domain ↔ x ∈ (T₂.form hB₂).domain :=
      (hmem₂ x).symm
    rw [h1, h2, hdom]
  have hform_eq : (smulRealSelfAdjoint s₁ hs₁ T₁).form hB₁' =
      (smulRealSelfAdjoint s₂ hs₂ T₂).form hB₂' := by
    refine SemiboundedForm.ext_eval hdom' fun x hx1 hx2 => ?_
    have hxT1 : x ∈ (T₁.form hB₁).domain := (hmem₁ x).mpr hx1
    have hxT2 : x ∈ (T₂.form hB₂).domain := (hmem₂ x).mpr hx2
    have e1 := hev₁ ⟨x, hxT1⟩
    have e2 := hev₂ ⟨x, hxT2⟩
    exact e1.trans ((heval ⟨x, hxT1⟩).trans e2.symm)
  have htoSA : ∀ (q₁ q₂ : SemiboundedForm H) (hc₁ : q₁.IsClosed) (hc₂ : q₂.IsClosed)
      (hD₁ : Dense (q₁.domain : Set H)) (hD₂ : Dense (q₂.domain : Set H)),
      q₁ = q₂ → q₁.toSelfAdjointOperator hc₁ hD₁ = q₂.toSelfAdjointOperator hc₂ hD₂ := by
    rintro q₁ _ hc₁ hc₂ hD₁ hD₂ rfl; rfl
  rw [← (smulRealSelfAdjoint s₁ hs₁ T₁).form_toSelfAdjointOperator hB₁',
    ← (smulRealSelfAdjoint s₂ hs₂ T₂).form_toSelfAdjointOperator hB₂']
  exact htoSA _ _ _ _ _ _ hform_eq

private lemma semiboundedForm_eval_eq_of_eq' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q₁ q₂ : SemiboundedForm H} (hq : q₁ = q₂)
    {x : H} (h1 : x ∈ q₁.domain) (h2 : x ∈ q₂.domain) :
    q₁.eval ⟨x, h1⟩ = q₂.eval ⟨x, h2⟩ := by
  subst hq; rfl

private lemma fiberHamiltonian_smul_congr {d₁ d₂ : CouplingData 3}
    {b s₁ s₂ c₁ c₂ e₁ e₂ κ₁ κ₂ : ℝ} {P₁ P₂ : Vec3}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hff : ∀ k : Vec3, d₁.formFactor k = (b : ℂ) * d₂.formFactor k)
    (hP : P₁ = P₂) (he : e₁ * b = e₂) (hsc : s₁ * c₁ = s₂ * c₂) (hsκ : s₁ * κ₁ ^ 2 = s₂ * κ₂ ^ 2) :
    smulRealSelfAdjoint s₁ hs₁ (fiberHamiltonian d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁) =
      smulRealSelfAdjoint s₂ hs₂ (fiberHamiltonian d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₂) := by
  subst hP
  have hkin_eq : ∀ (ψ : fiberFormDomain 3) (μ : Fin 3),
      fiberKinMap d₁ e₁ P₁ μ ψ = fiberKinMap d₂ e₂ P₁ μ ψ := fun ψ μ => by
    change (((P₁ μ : ℝ) : ℂ) • ψ.1 - _ - (e₁ : ℂ) • fieldOp (couplingVec d₁ 0 μ) _) =
      (((P₁ μ : ℝ) : ℂ) • ψ.1 - _ - (e₂ : ℂ) • fieldOp (couplingVec d₂ 0 μ) _)
    congr 1
    have hcv := couplingVec_eq_smul_of_formFactor hff 0 μ
    have hmem2 := Hf_form_domain_le_createDomain_couplingVec d₂ 0 μ ψ.2.2
    have hmem_s : ψ.1 ∈ createDomain ((b : ℂ) • couplingVec d₂ 0 μ) := by
      rw [← hcv]; exact Hf_form_domain_le_createDomain_couplingVec d₁ 0 μ ψ.2.2
    rw [fieldOp_eq_of_eq' hcv _ hmem_s, fieldOp_real_smul b _ hmem2 hmem_s, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, he]
  have hfeq₁ := fiberHamiltonian_form_eq d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁
  have hfeq₂ := fiberHamiltonian_form_eq d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₁
  have hdom_eq :
      ((fiberHamiltonian d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁).form
        (fiberHamiltonian_bddBelow d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁)).domain =
      ((fiberHamiltonian d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₁).form
        (fiberHamiltonian_bddBelow d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₁)).domain := by
    rw [hfeq₁, hfeq₂]; rfl
  refine smulRealSelfAdjoint_eq_of_form_eval hs₁ hs₂
    (fiberHamiltonian_bddBelow d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁)
    (fiberHamiltonian_bddBelow d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₁) hdom_eq ?_
  intro ψ
  have hψ₁ : ψ.1 ∈ (fiberForm d₁ c₁ e₁ κ₁ hc₁ hκ₁ P₁).domain :=
    (congrArg SemiboundedForm.domain hfeq₁) ▸ ψ.2
  have hψ₂ : ψ.1 ∈ (fiberForm d₂ c₂ e₂ κ₂ hc₂ hκ₂ P₁).domain := hψ₁
  rw [semiboundedForm_eval_eq_of_eq' hfeq₁ ψ.2 hψ₁,
    semiboundedForm_eval_eq_of_eq' hfeq₂ (hdom_eq ▸ ψ.2) hψ₂,
    fiberForm_eval, fiberForm_eval]
  have hsum : ∑ μ : Fin 3, ‖fiberKinMap d₁ e₁ P₁ μ ⟨ψ.1, hψ₁⟩‖ ^ 2 =
      ∑ μ : Fin 3, ‖fiberKinMap d₂ e₂ P₁ μ ⟨ψ.1, hψ₂⟩‖ ^ 2 :=
    Finset.sum_congr rfl fun μ _ => congrArg (fun v => ‖v‖ ^ 2) (hkin_eq ⟨ψ.1, hψ₁⟩ μ)
  rw [hsum]
  linear_combination (∑ μ : Fin 3, ‖fiberKinMap d₂ e₂ P₁ μ ⟨ψ.1, hψ₂⟩‖ ^ 2) / 2 * hsc +
    ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, hψ₁.2⟩ * hsκ

private lemma conjUnitary_injective' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {T₁ T₂ : SelfAdjointOperator H₁}
    (h : T₁.conjUnitary U = T₂.conjUnitary U) : T₁ = T₂ := by
  have hpm : T₁.toPMap.conjUnitary U = T₂.toPMap.conjUnitary U :=
    congrArg SelfAdjointOperator.toPMap h
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ fun x hx1 hx2 => ?_
  · ext x
    have hmem := congrArg (fun S : H₂ →ₗ.[ℂ] H₂ => U x ∈ S.domain) hpm
    have h1 : U x ∈ (T₁.toPMap.conjUnitary U).domain ↔ x ∈ T₁.toPMap.domain := by
      rw [conjUnitary_domain, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ => U.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have h2 : U x ∈ (T₂.toPMap.conjUnitary U).domain ↔ x ∈ T₂.toPMap.domain := by
      rw [conjUnitary_domain, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ => U.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [← h1, ← h2]
    exact eq_iff_iff.mp hmem
  · apply U.injective
    have hc1 := conjUnitary_apply U T₁.toPMap ⟨x, hx1⟩
    have hc2 := conjUnitary_apply U T₂.toPMap ⟨x, hx2⟩
    rw [← hc1, ← hc2]
    have haux : ∀ {A B : H₂ →ₗ.[ℂ] H₂} (_h : A = B) {y : H₂}
        (h1 : y ∈ A.domain) (h2 : y ∈ B.domain), A ⟨y, h1⟩ = B ⟨y, h2⟩ := by
      rintro A _ rfl _ _ _; rfl
    exact haux hpm _ _

private lemma conjUnitary_smulRealSelfAdjoint' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {s : ℝ} (hs : 0 < s) (T : SelfAdjointOperator H₁) :
    (smulRealSelfAdjoint s hs T).conjUnitary U = smulRealSelfAdjoint s hs (T.conjUnitary U) :=
  SelfAdjointOperator.ext (conjUnitary_smul U (s : ℂ) T.toPMap)

private lemma directIntegralOp_smul_congr {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {A₁ A₂ : X → SelfAdjointOperator K}
    (hA₁ : IsMeasurableOperatorFamily μ A₁) (hA₂ : IsMeasurableOperatorFamily μ A₂)
    (hpt : ∀ x, smulRealSelfAdjoint s₁ hs₁ (A₁ x) = smulRealSelfAdjoint s₂ hs₂ (A₂ x)) :
    smulRealSelfAdjoint s₁ hs₁ (directIntegralOp μ A₁ hA₁) =
      smulRealSelfAdjoint s₂ hs₂ (directIntegralOp μ A₂ hA₂) := by
  classical
  have hdom_pt : ∀ x, (A₁ x).toPMap.domain = (A₂ x).toPMap.domain := fun x =>
    show (smulRealSelfAdjoint s₁ hs₁ (A₁ x)).toPMap.domain =
        (smulRealSelfAdjoint s₂ hs₂ (A₂ x)).toPMap.domain from
      congrArg (fun S : SelfAdjointOperator K => S.toPMap.domain) (hpt x)
  have happ_pt : ∀ (x : X) (v : K) (h1 : v ∈ (A₁ x).toPMap.domain) (h2 : v ∈ (A₂ x).toPMap.domain),
      (s₁ : ℂ) • (A₁ x).toPMap ⟨v, h1⟩ = (s₂ : ℂ) • (A₂ x).toPMap ⟨v, h2⟩ := fun x v h1 h2 => by
    have hpm := congrArg SelfAdjointOperator.toPMap (hpt x)
    have haux : ∀ {S₁ S₂ : K →ₗ.[ℂ] K} (_h : S₁ = S₂)
        (h1' : v ∈ S₁.domain) (h2' : v ∈ S₂.domain), S₁ ⟨v, h1'⟩ = S₂ ⟨v, h2'⟩ := by
      rintro S₁ _ rfl _ _; rfl
    exact haux hpm h1 h2
  have hdom_eq : (directIntegralPMap μ A₁).domain = (directIntegralPMap μ A₂).domain := by
    ext f
    change (∀ᵐ x ∂μ, (f : X → K) x ∈ (A₁ x).toPMap.domain) ∧
        MemLp (fun x => if h : (f : X → K) x ∈ (A₁ x).toPMap.domain
          then (A₁ x).toPMap ⟨(f : X → K) x, h⟩ else 0) 2 μ ↔
      (∀ᵐ x ∂μ, (f : X → K) x ∈ (A₂ x).toPMap.domain) ∧
        MemLp (fun x => if h : (f : X → K) x ∈ (A₂ x).toPMap.domain
          then (A₂ x).toPMap ⟨(f : X → K) x, h⟩ else 0) 2 μ
    constructor
    · rintro ⟨hae, hmem⟩
      refine ⟨hae.mono fun x hx => (hdom_pt x) ▸ hx, ?_⟩
      refine (hmem.const_smul (((s₁ / s₂ : ℝ) : ℂ))).ae_eq ?_
      filter_upwards [hae] with x hx1
      have hx2 : (f : X → K) x ∈ (A₂ x).toPMap.domain := (hdom_pt x) ▸ hx1
      simp only [Pi.smul_apply, hx1, hx2, ↓reduceDIte]
      have hsc := happ_pt x ((f : X → K) x) hx1 hx2
      have hs2 : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂.ne'
      calc (((s₁ / s₂ : ℝ) : ℂ) • (A₁ x).toPMap ⟨(f : X → K) x, hx1⟩)
          = (s₂ : ℂ)⁻¹ • ((s₁ : ℂ) • (A₁ x).toPMap ⟨(f : X → K) x, hx1⟩) := by
            rw [smul_smul, Complex.ofReal_div, div_eq_inv_mul]
        _ = (s₂ : ℂ)⁻¹ • ((s₂ : ℂ) • (A₂ x).toPMap ⟨(f : X → K) x, hx2⟩) := by rw [hsc]
        _ = (A₂ x).toPMap ⟨(f : X → K) x, hx2⟩ := by rw [smul_smul, inv_mul_cancel₀ hs2, one_smul]
    · rintro ⟨hae, hmem⟩
      refine ⟨hae.mono fun x hx => (hdom_pt x).symm ▸ hx, ?_⟩
      refine (hmem.const_smul (((s₂ / s₁ : ℝ) : ℂ))).ae_eq ?_
      filter_upwards [hae] with x hx2
      have hx1 : (f : X → K) x ∈ (A₁ x).toPMap.domain := (hdom_pt x).symm ▸ hx2
      simp only [Pi.smul_apply, hx1, hx2, ↓reduceDIte]
      have hsc := happ_pt x ((f : X → K) x) hx1 hx2
      have hs1 : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₁.ne'
      calc (((s₂ / s₁ : ℝ) : ℂ) • (A₂ x).toPMap ⟨(f : X → K) x, hx2⟩)
          = (s₁ : ℂ)⁻¹ • ((s₂ : ℂ) • (A₂ x).toPMap ⟨(f : X → K) x, hx2⟩) := by
            rw [smul_smul, Complex.ofReal_div, div_eq_inv_mul]
        _ = (s₁ : ℂ)⁻¹ • ((s₁ : ℂ) • (A₁ x).toPMap ⟨(f : X → K) x, hx1⟩) := by rw [← hsc]
        _ = (A₁ x).toPMap ⟨(f : X → K) x, hx1⟩ := by rw [smul_smul, inv_mul_cancel₀ hs1, one_smul]
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext hdom_eq fun f hf1 hf2 => ?_
  change (s₁ : ℂ) • directIntegralPMap μ A₁ ⟨f, hf1⟩ = (s₂ : ℂ) • directIntegralPMap μ A₂ ⟨f, hf2⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (s₁ : ℂ) (directIntegralPMap μ A₁ ⟨f, hf1⟩),
    Lp.coeFn_smul (s₂ : ℂ) (directIntegralPMap μ A₂ ⟨f, hf2⟩),
    directIntegralPMap_coeFn A₁ ⟨f, hf1⟩,
    directIntegralPMap_coeFn A₂ ⟨f, hf2⟩, hf1.1, hf2.1] with x hsm1 hsm2 hc1 hc2 hd1 hd2
  simp only [Pi.smul_apply] at hsm1 hsm2
  rw [hsm1, hsm2, hc1, hc2]
  simp only [hd1, hd2, ↓reduceDIte]
  exact happ_pt x ((f : X → K) x) hd1 hd2

/-- **Paper I, Lemma 3.5 (`lem:scaling`)**: exact unitary dilation scaling of the full
sharp-cutoff Pauli–Fierz Hamiltonian:
`U_a H_{c, e, Λ} U_a⁻¹ = a⁻¹ H_{c / a, e, a Λ}` for every `a > 0`. -/
theorem pfFullHamiltonian_scaling (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (fullDilateUnitary (d := 3) (inv_pos.mpr ha))
        (pfFullHamiltonian c e Λ hc hΛ) =
      smulRealSelfAdjoint a⁻¹ (inv_pos.mpr ha)
        (pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)) := by
  unfold pfFullHamiltonian
  rw [fullHamiltonian_dilateUnitary (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos (inv_pos.mpr ha)]
  apply conjUnitary_injective' (totalLLPUnitary 3)
  rw [conjUnitary_smulRealSelfAdjoint', conjUnitary_smulRealSelfAdjoint',
    fullHamiltonian_fiber_decomposition ((sharpCutoffData Λ hΛ).dilate (inv_pos.mpr ha))
      c ((a⁻¹)⁻¹ * (-e)) (1 / Real.sqrt a⁻¹) hc (div_pos one_pos (Real.sqrt_pos.mpr (inv_pos.mpr ha))),
    fullHamiltonian_fiber_decomposition (sharpCutoffData (a * Λ) (mul_pos ha hΛ))
      (c / a) (-e) 1 (div_pos hc ha) one_pos]
  refine directIntegralOp_smul_congr (sq_pos_of_pos (inv_pos.mpr ha)) (inv_pos.mpr ha) _ _ fun P => ?_
  refine fiberHamiltonian_smul_congr (b := a⁻¹)
    (sq_pos_of_pos (inv_pos.mpr ha)) (inv_pos.mpr ha) hc (div_pos hc ha)
    (div_pos one_pos (Real.sqrt_pos.mpr (inv_pos.mpr ha))) one_pos
    (sharpCutoffData_dilate_formFactor Λ (a * Λ) hΛ (mul_pos ha hΛ) (inv_pos.mpr ha)
      (by field_simp [ha.ne']))
    rfl
    (by field_simp [ha.ne'])
    (by field_simp [ha.ne'])
    ?_
  rw [div_pow, one_pow, Real.sq_sqrt (inv_pos.mpr ha).le]
  field_simp [ha.ne']

/-- **Paper II, Lemma 2.3 (`lem:scaling`)**: exact unitary dilation scaling of the sharp-cutoff
fiber Pauli–Fierz Hamiltonian:
`U_a H_{m, Λ, e}(P) U_a⁻¹ = a⁻¹ H_{a m, a Λ, e}(a P)` for every `a > 0`. -/
theorem pfFiberHamiltonian_scaling (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))
        (pfFiberHamiltonian m Λ e hm hΛ P) =
      smulRealSelfAdjoint a⁻¹ (inv_pos.mpr ha)
        (pfFiberHamiltonian (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P)) := by
  unfold pfFiberHamiltonian
  rw [fiberHamiltonian_dilateUnitary (sharpCutoffData Λ hΛ) (1 / m) e 1
    (by positivity) one_pos P (inv_pos.mpr ha)]
  refine fiberHamiltonian_smul_congr (b := a⁻¹)
    (sq_pos_of_pos (inv_pos.mpr ha)) (inv_pos.mpr ha) (by positivity) (by positivity)
    (div_pos one_pos (Real.sqrt_pos.mpr (inv_pos.mpr ha))) one_pos
    (sharpCutoffData_dilate_formFactor Λ (a * Λ) hΛ (mul_pos ha hΛ) (inv_pos.mpr ha)
      (by field_simp [ha.ne']))
    (by rw [inv_inv])
    (by field_simp [ha.ne'])
    (by field_simp [ha.ne', hm.ne'])
    ?_
  rw [div_pow, one_pow, Real.sq_sqrt (inv_pos.mpr ha).le]
  field_simp [ha.ne']

/-! ### 4. Paper I Spectral/Variational Observables and Constants -/

/-- Ground-state energy `inf σ(H_{c,e,Λ})` for `c > 0, Λ > 0` (guarded by `0` outside the
positive parameter domain; every theorem assumes `0 < c` and `0 < Λ`). -/
def E0_full (c e Λ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < Λ then infSpectrum (pfFullHamiltonian c e Λ h.1 h.2).toPMap else 0

/-- Ground-state energy in an explicit measurable polarization frame `pol : PolarizationFrame 3`. -/
def E0_full_pol (pol : PolarizationFrame 3) (c e Λ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < Λ then infSpectrum (pfFullHamiltonianPol pol c e Λ h.1 h.2).toPMap else 0

/-- Lieb–Loss product-state infimum `E_LL(c, e, Λ)` over all normalized product states
`φ ⊗ Ψ ∈ Q(H_{c,e,Λ})` (`‖φ‖₂ = 1`, `‖Ψ‖_ℱ = 1`; Paper I, Section 1.2 & Section 3.1). -/
def E_LL_full (c e Λ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < Λ then
    sInf { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
      (hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ h.1 h.2).domain),
      ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ h.1 h.2).eval ⟨lpSmulVec φ Ψ, hmem⟩ }
  else 0

/-- Paper I physical-unit ground-state energy `E₀(α, Λ)` with `m = 1` and `e = √(4π α)`. -/
def E0 (α Λ : ℝ) : ℝ := E0_full 1 (Real.sqrt (4 * Real.pi * α)) Λ

/-- Paper I physical-unit ground-state energy in an explicit polarization frame `pol`. -/
def E0_pol (pol : PolarizationFrame 3) (α Λ : ℝ) : ℝ :=
  E0_full_pol pol 1 (Real.sqrt (4 * Real.pi * α)) Λ

/-- Paper I physical-unit Lieb–Loss product-state energy `E_LL(α, Λ)`. -/
def E_LL (α Λ : ℝ) : ℝ := E_LL_full 1 (Real.sqrt (4 * Real.pi * α)) Λ

/-- Paper I comparison infimum `F_κ[β]` over normalized `H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)`
(Paper I, Equation (1.3) and Section 3.3). -/
def F_inf (κ β : ℝ) : ℝ := PauliFierzUV.PaperI.pfFinfH1 3 κ β

/-- Paper I universal constant `F[1] = F_1[1]` (Paper I, Equation (1.3) & Proposition B.1). -/
def F1 : ℝ := F_inf 1 1

/-- Paper I leading physical constant `c_α = (6π²)^{-4/7} (4π)^{2/7} F[1]` (Paper I, Section 1.2). -/
def c_alpha : ℝ := PauliFierzUV.PaperI.pfCAlpha

/-- Paper I working constant `c_F = (π / 6)^{4/7} F[1]` (Paper I, Section 3.3). -/
def c_F : ℝ := (Real.pi / 6) ^ (4 / 7 : ℝ) * F1

/-- Paper I length-scale parameter `ℓ = (Λ / (4 π² α))^{1/7}` (Paper I, Section 1.2). -/
def ell_I (α Λ : ℝ) : ℝ := (Λ / (4 * Real.pi ^ 2 * α)) ^ (1 / 7 : ℝ)

/-- Paper I window parameter `Ξ = e² ℓ² = 4 π α ℓ²` (Paper I, Section 1.2). -/
def Xi_I (α Λ : ℝ) : ℝ := (4 * Real.pi * α) * (ell_I α Λ) ^ 2

lemma F1_pos : 0 < F1 := by
  have h := pfFinfH1_enclosure.1
  unfold F1 F_inf
  linarith

lemma c_alpha_pos : 0 < c_alpha := by
  have h := pfCAlpha_enclosure.1
  unfold c_alpha
  linarith

lemma c_alpha_eq :
    c_alpha = (6 * Real.pi ^ 2) ^ (-(4 / 7) : ℝ) * (4 * Real.pi) ^ (2 / 7 : ℝ) * F1 := by
  unfold c_alpha pfCAlpha cAlphaClosed cEClosed F1 F_inf
  ring

theorem E0_full_nonneg {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) : 0 ≤ E0_full c e Λ := by
  rw [E0_full, dite_eq_left ⟨hc, hΛ⟩, infSpectrum_pfFullHamiltonian_eq_formInf]
  have hne : { r : ℝ | ∃ x : (pfFullForm c e Λ hc hΛ).domain,
      ‖(x : PFFullHilbert)‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval x }.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : PFFullHilbert)
    have hmem := (fullForm_dense_domain (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos) v
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, hu, huv⟩ := hmem ‖v‖ (norm_pos_iff.mpr hv)
    have hu0 : u ≠ 0 := fun h0 => lt_irrefl ‖v‖ (by simp [h0] at huv)
    let x : (pfFullForm c e Λ hc hΛ).domain :=
      ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, (pfFullForm c e Λ hc hΛ).domain.smul_mem _ hu⟩
    have hx1 : ‖(x : PFFullHilbert)‖ = 1 := by
      change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
    exact ⟨(pfFullForm c e Λ hc hΛ).eval x, x, hx1, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, _, rfl⟩
  exact fullForm_eval_nonneg (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos x

theorem E0_full_pol_eq (pol : PolarizationFrame 3) (c e Λ : ℝ) :
    E0_full_pol pol c e Λ = E0_full c e Λ := by
  unfold E0_full_pol E0_full
  split_ifs with h
  · have h1 := infSpectrum_conjUnitary (fullPolEquiv pol)
      (pfFullHamiltonianPol pol c e Λ h.1 h.2).toPMap
    have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFullHamiltonian_polEquiv pol c e Λ h.1 h.2)
    exact h1.symm.trans h2
  · rfl

theorem E0_pol_eq (pol : PolarizationFrame 3) (α Λ : ℝ) :
    E0_pol pol α Λ = E0 α Λ :=
  E0_full_pol_eq pol 1 (Real.sqrt (4 * Real.pi * α)) Λ

theorem E0_full_charge_sign (c e Λ : ℝ) : E0_full c (-e) Λ = E0_full c e Λ := by
  unfold E0_full
  split_ifs with h
  · have h1 := infSpectrum_conjUnitary (fullFieldReflection 3)
      (pfFullHamiltonian c e Λ h.1 h.2).toPMap
    have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFullHamiltonian_charge_sign c e Λ h.1 h.2)
    exact h2.symm.trans h1
  · rfl

theorem E0_full_eq_E0 {α e Λ : ℝ} (he : e ^ 2 = 4 * Real.pi * α) :
    E0_full 1 e Λ = E0 α Λ := by
  unfold E0
  have hsqrt : Real.sqrt (4 * Real.pi * α) = |e| := by
    rw [← he, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  rcases le_or_gt 0 e with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, E0_full_charge_sign]

theorem E0_full_scaling {c e Λ a : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (ha : 0 < a) :
    E0_full c e Λ = a⁻¹ * E0_full (c / a) e (a * Λ) := by
  rw [E0_full, dite_eq_left ⟨hc, hΛ⟩, E0_full, dite_eq_left ⟨div_pos hc ha, mul_pos ha hΛ⟩]
  have h1 := infSpectrum_conjUnitary (fullDilateUnitary (d := 3) (inv_pos.mpr ha))
    (pfFullHamiltonian c e Λ hc hΛ).toPMap
  have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
    (pfFullHamiltonian_scaling c e Λ hc hΛ ha)
  rw [← h1]
  change infSpectrum ((pfFullHamiltonian c e Λ hc hΛ).conjUnitary
    (fullDilateUnitary (d := 3) (inv_pos.mpr ha))).toPMap = _
  rw [h2]
  exact infSpectrum_smul_pos
    (pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).isSelfAdjoint
    (pfFullHamiltonian_bddBelow (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ))
    (inv_pos.mpr ha)

private lemma fullFieldReflection_lpSmulVec (φ : Lp ℂ 2 (volume : Measure Vec3))
    (Ψ : PFFockSpace) :
    fullFieldReflection 3 (lpSmulVec φ Ψ) = lpSmulVec φ (fieldReflection PFPhotonSpace Ψ) := by
  apply Lp.ext
  filter_upwards [decomposableUnitary_coeFn (fun _ : Vec3 => fieldReflection PFPhotonSpace)
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const) (lpSmulVec φ Ψ),
    lpSmulVec_coeFn_ae φ Ψ, lpSmulVec_coeFn_ae φ (fieldReflection PFPhotonSpace Ψ)] with x h1 h2 h3
  exact h1.trans (by rw [h2, h3, map_smul])

private lemma fullDilateUnitary_lpSmulVec {b : ℝ} (hb : 0 < b)
    (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace) :
    fullDilateUnitary (d := 3) hb (lpSmulVec φ Ψ) =
      lpSmulVec (dilateL2ₗᵢ (inv_pos.mpr hb) φ) (secondQuantUnitary (dilateUnitary (d := 3) hb) Ψ) := by
  dsimp only [fullDilateUnitary, LinearIsometryEquiv.trans_apply]
  rw [dilateL2Vecₗᵢ_lpSmulVec (inv_pos.mpr hb) φ Ψ]
  apply Lp.ext
  filter_upwards [decomposableUnitary_coeFn
      (fun _ : Vec3 => secondQuantUnitary (dilateUnitary (d := 3) hb))
      (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
      (lpSmulVec (dilateL2ₗᵢ (inv_pos.mpr hb) φ) Ψ),
    lpSmulVec_coeFn_ae (dilateL2ₗᵢ (inv_pos.mpr hb) φ) Ψ,
    lpSmulVec_coeFn_ae (dilateL2ₗᵢ (inv_pos.mpr hb) φ)
      (secondQuantUnitary (dilateUnitary (d := 3) hb) Ψ)] with x h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- Exact unitary scaling of `E_LL_full`:
`E_LL_full c e Λ = a⁻¹ * E_LL_full (c / a) e (a * Λ)` for all `c, Λ, a > 0`. -/
theorem E_LL_full_scaling {c e Λ a : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (ha : 0 < a) :
    E_LL_full c e Λ = a⁻¹ * E_LL_full (c / a) e (a * Λ) := by
  rw [E_LL_full, dite_eq_left ⟨hc, hΛ⟩, E_LL_full, dite_eq_left ⟨div_pos hc ha, mul_pos ha hΛ⟩]
  let b : ℝ := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  let U := fullDilateUnitary (d := 3) hb
  let Uφ := dilateL2ₗᵢ (d := 3) (inv_pos.mpr hb)
  let UΨ := secondQuantUnitary (dilateUnitary (d := 3) hb)
  have hsc := pfFullHamiltonian_scaling c e Λ hc hΛ ha
  have hB1 := pfFullHamiltonian_bddBelow c e Λ hc hΛ
  have hB2 := pfFullHamiltonian_bddBelow (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)
  have hmem := selfAdjoint_form_mem_conjUnitary_smul U hb hB1 hB2 hsc
  have hev := selfAdjoint_form_eval_conjUnitary_smul U hb hB1 hB2 hsc
  have hf1 : (pfFullHamiltonian c e Λ hc hΛ).form hB1 = pfFullForm c e Λ hc hΛ :=
    fullHamiltonian_form_eq (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos
  have hf2 : (pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).form hB2 =
      pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ) :=
    fullHamiltonian_form_eq (sharpCutoffData (a * Λ) (mul_pos ha hΛ)) (c / a) (-e) 1
      (div_pos hc ha) one_pos
  have hset :
      { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
        (hmem₁ : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
        ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ Ψ, hmem₁⟩ } =
      b • { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
        (hmem₂ : lpSmulVec φ Ψ ∈ (pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).domain),
        ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧
          r = (pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).eval ⟨lpSmulVec φ Ψ, hmem₂⟩ } := by
    ext r
    simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, Ψ, hmem₁, hφ, hΨ, rfl⟩
      have hU_eq : U (lpSmulVec φ Ψ) = lpSmulVec (Uφ φ) (UΨ Ψ) := fullDilateUnitary_lpSmulVec hb φ Ψ
      have hUsymm : U.symm (lpSmulVec (Uφ φ) (UΨ Ψ)) = lpSmulVec φ Ψ := by
        rw [← hU_eq, U.symm_apply_apply]
      have hmem₂_sa : lpSmulVec (Uφ φ) (UΨ Ψ) ∈
          ((pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).form hB2).domain := by
        rw [hmem, hUsymm, hf1]; exact hmem₁
      have hmem₂ : lpSmulVec (Uφ φ) (UΨ Ψ) ∈
          (pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).domain := by
        rwa [hf2] at hmem₂_sa
      refine ⟨(pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).eval
          ⟨lpSmulVec (Uφ φ) (UΨ Ψ), hmem₂⟩,
        ⟨Uφ φ, UΨ Ψ, hmem₂, by rw [Uφ.norm_map, hφ], by rw [UΨ.norm_map, hΨ], rfl⟩, ?_⟩
      have he := hev ⟨lpSmulVec (Uφ φ) (UΨ Ψ), hmem₂_sa⟩
      have heL : ((pfFullHamiltonian c e Λ hc hΛ).form hB1).eval
            ⟨U.symm (lpSmulVec (Uφ φ) (UΨ Ψ)), (hmem _).mp hmem₂_sa⟩ =
          (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ Ψ, hmem₁⟩ := by
        have hsub : (⟨U.symm (lpSmulVec (Uφ φ) (UΨ Ψ)), (hmem _).mp hmem₂_sa⟩ :
            ((pfFullHamiltonian c e Λ hc hΛ).form hB1).domain) =
            ⟨lpSmulVec φ Ψ, (congrArg SemiboundedForm.domain hf1).symm ▸ hmem₁⟩ := Subtype.ext hUsymm
        rw [hsub]
        exact semiboundedForm_eval_eq_of_eq' hf1 _ hmem₁
      have heR : ((pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).form hB2).eval
            ⟨lpSmulVec (Uφ φ) (UΨ Ψ), hmem₂_sa⟩ =
          (pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).eval
            ⟨lpSmulVec (Uφ φ) (UΨ Ψ), hmem₂⟩ :=
        semiboundedForm_eval_eq_of_eq' hf2 hmem₂_sa hmem₂
      rw [← heL, he, heR]
    · rintro ⟨s, ⟨φ', Ψ', hmem₂, hφ', hΨ', rfl⟩, rfl⟩
      have hU_eq : U (lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ')) = lpSmulVec φ' Ψ' := by
        rw [fullDilateUnitary_lpSmulVec hb, Uφ.apply_symm_apply, UΨ.apply_symm_apply]
      have hUsymm : U.symm (lpSmulVec φ' Ψ') = lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ') := by
        rw [← hU_eq, U.symm_apply_apply]
      have hmem₂_sa : lpSmulVec φ' Ψ' ∈
          ((pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).form hB2).domain := by
        rwa [hf2]
      have hmem₁_sa : lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ') ∈
          ((pfFullHamiltonian c e Λ hc hΛ).form hB1).domain := by
        rw [← hUsymm]; exact (hmem _).mp hmem₂_sa
      have hmem₁ : lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ') ∈ (pfFullForm c e Λ hc hΛ).domain := by
        rwa [hf1] at hmem₁_sa
      refine ⟨Uφ.symm φ', UΨ.symm Ψ', hmem₁, by rw [Uφ.symm.norm_map, hφ'],
        by rw [UΨ.symm.norm_map, hΨ'], ?_⟩
      have he := hev ⟨lpSmulVec φ' Ψ', hmem₂_sa⟩
      have heL : ((pfFullHamiltonian c e Λ hc hΛ).form hB1).eval
            ⟨U.symm (lpSmulVec φ' Ψ'), (hmem _).mp hmem₂_sa⟩ =
          (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ'), hmem₁⟩ := by
        have hsub : (⟨U.symm (lpSmulVec φ' Ψ'), (hmem _).mp hmem₂_sa⟩ :
            ((pfFullHamiltonian c e Λ hc hΛ).form hB1).domain) =
            ⟨lpSmulVec (Uφ.symm φ') (UΨ.symm Ψ'), hmem₁_sa⟩ := Subtype.ext hUsymm
        rw [hsub]
        exact semiboundedForm_eval_eq_of_eq' hf1 hmem₁_sa hmem₁
      have heR : ((pfFullHamiltonian (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).form hB2).eval
            ⟨lpSmulVec φ' Ψ', hmem₂_sa⟩ =
          (pfFullForm (c / a) e (a * Λ) (div_pos hc ha) (mul_pos ha hΛ)).eval ⟨lpSmulVec φ' Ψ', hmem₂⟩ :=
        semiboundedForm_eval_eq_of_eq' hf2 hmem₂_sa hmem₂
      rw [← heL, he, heR]
  rw [hset, Real.sInf_smul_of_nonneg hb.le, smul_eq_mul]

/-- Exact charge-sign symmetry of `E_LL_full`: `E_LL_full c (-e) Λ = E_LL_full c e Λ`. -/
theorem E_LL_full_charge_sign (c e Λ : ℝ) : E_LL_full c (-e) Λ = E_LL_full c e Λ := by
  unfold E_LL_full
  split_ifs with h
  · let U := fullFieldReflection 3
    let UΨ := fieldReflection PFPhotonSpace
    have hcs := pfFullHamiltonian_charge_sign c e Λ h.1 h.2
    have hcs' : SelfAdjointOperator.conjUnitary U (pfFullHamiltonian c e Λ h.1 h.2) =
        smulRealSelfAdjoint 1 zero_lt_one (pfFullHamiltonian c (-e) Λ h.1 h.2) := by
      rw [smulRealSelfAdjoint_one]; exact hcs
    have hB1 := pfFullHamiltonian_bddBelow c e Λ h.1 h.2
    have hB2 := pfFullHamiltonian_bddBelow c (-e) Λ h.1 h.2
    have hmem := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one hB1 hB2 hcs'
    have hev := selfAdjoint_form_eval_conjUnitary_smul U zero_lt_one hB1 hB2 hcs'
    have hf1 : (pfFullHamiltonian c e Λ h.1 h.2).form hB1 = pfFullForm c e Λ h.1 h.2 :=
      fullHamiltonian_form_eq (sharpCutoffData Λ h.2) c (-e) 1 h.1 one_pos
    have hf2 : (pfFullHamiltonian c (-e) Λ h.1 h.2).form hB2 = pfFullForm c (-e) Λ h.1 h.2 :=
      fullHamiltonian_form_eq (sharpCutoffData Λ h.2) c (-(-e)) 1 h.1 one_pos
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, Ψ, hmem₂, hφ, hΨ, rfl⟩
      have hU_eq : U (lpSmulVec φ (UΨ.symm Ψ)) = lpSmulVec φ Ψ := by
        rw [fullFieldReflection_lpSmulVec, UΨ.apply_symm_apply]
      have hUsymm : U.symm (lpSmulVec φ Ψ) = lpSmulVec φ (UΨ.symm Ψ) := by
        rw [← hU_eq, U.symm_apply_apply]
      have hmem₂_sa : lpSmulVec φ Ψ ∈ ((pfFullHamiltonian c (-e) Λ h.1 h.2).form hB2).domain := by
        rwa [hf2]
      have hmem₁_sa : lpSmulVec φ (UΨ.symm Ψ) ∈ ((pfFullHamiltonian c e Λ h.1 h.2).form hB1).domain := by
        rw [← hUsymm]; exact (hmem _).mp hmem₂_sa
      have hmem₁ : lpSmulVec φ (UΨ.symm Ψ) ∈ (pfFullForm c e Λ h.1 h.2).domain := by
        rwa [hf1] at hmem₁_sa
      refine ⟨φ, UΨ.symm Ψ, hmem₁, hφ, by rw [UΨ.symm.norm_map, hΨ], ?_⟩
      have he := hev ⟨lpSmulVec φ Ψ, hmem₂_sa⟩
      rw [one_mul] at he
      have heL : ((pfFullHamiltonian c e Λ h.1 h.2).form hB1).eval
            ⟨U.symm (lpSmulVec φ Ψ), (hmem _).mp hmem₂_sa⟩ =
          (pfFullForm c e Λ h.1 h.2).eval ⟨lpSmulVec φ (UΨ.symm Ψ), hmem₁⟩ := by
        have hsub : (⟨U.symm (lpSmulVec φ Ψ), (hmem _).mp hmem₂_sa⟩ :
            ((pfFullHamiltonian c e Λ h.1 h.2).form hB1).domain) =
            ⟨lpSmulVec φ (UΨ.symm Ψ), hmem₁_sa⟩ := Subtype.ext hUsymm
        rw [hsub]
        exact semiboundedForm_eval_eq_of_eq' hf1 hmem₁_sa hmem₁
      have heR : ((pfFullHamiltonian c (-e) Λ h.1 h.2).form hB2).eval ⟨lpSmulVec φ Ψ, hmem₂_sa⟩ =
          (pfFullForm c (-e) Λ h.1 h.2).eval ⟨lpSmulVec φ Ψ, hmem₂⟩ :=
        semiboundedForm_eval_eq_of_eq' hf2 hmem₂_sa hmem₂
      rw [← heR, ← he, heL]
    · rintro ⟨φ, Ψ, hmem₁, hφ, hΨ, rfl⟩
      have hU_eq : U (lpSmulVec φ Ψ) = lpSmulVec φ (UΨ Ψ) := fullFieldReflection_lpSmulVec φ Ψ
      have hUsymm : U.symm (lpSmulVec φ (UΨ Ψ)) = lpSmulVec φ Ψ := by
        rw [← hU_eq, U.symm_apply_apply]
      have hmem₂_sa : lpSmulVec φ (UΨ Ψ) ∈ ((pfFullHamiltonian c (-e) Λ h.1 h.2).form hB2).domain := by
        rw [hmem, hUsymm, hf1]; exact hmem₁
      have hmem₂ : lpSmulVec φ (UΨ Ψ) ∈ (pfFullForm c (-e) Λ h.1 h.2).domain := by
        rwa [hf2] at hmem₂_sa
      refine ⟨φ, UΨ Ψ, hmem₂, hφ, by rw [UΨ.norm_map, hΨ], ?_⟩
      have he := hev ⟨lpSmulVec φ (UΨ Ψ), hmem₂_sa⟩
      rw [one_mul] at he
      have heL : ((pfFullHamiltonian c e Λ h.1 h.2).form hB1).eval
            ⟨U.symm (lpSmulVec φ (UΨ Ψ)), (hmem _).mp hmem₂_sa⟩ =
          (pfFullForm c e Λ h.1 h.2).eval ⟨lpSmulVec φ Ψ, hmem₁⟩ := by
        have hsub : (⟨U.symm (lpSmulVec φ (UΨ Ψ)), (hmem _).mp hmem₂_sa⟩ :
            ((pfFullHamiltonian c e Λ h.1 h.2).form hB1).domain) =
            ⟨lpSmulVec φ Ψ, (congrArg SemiboundedForm.domain hf1).symm ▸ hmem₁⟩ := Subtype.ext hUsymm
        rw [hsub]
        exact semiboundedForm_eval_eq_of_eq' hf1 _ hmem₁
      have heR : ((pfFullHamiltonian c (-e) Λ h.1 h.2).form hB2).eval ⟨lpSmulVec φ (UΨ Ψ), hmem₂_sa⟩ =
          (pfFullForm c (-e) Λ h.1 h.2).eval ⟨lpSmulVec φ (UΨ Ψ), hmem₂⟩ :=
        semiboundedForm_eval_eq_of_eq' hf2 hmem₂_sa hmem₂
      rw [← heL, he, heR]
  · rfl

/-- Explicit normalized smooth compactly supported product state `φ₀ ⊗ Ω ∈ (pfFullForm ...).domain`. -/
lemma exists_normalized_prodState_mem_pfFullForm (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)),
      ‖φ‖ = 1 ∧ lpSmulVec φ (vacuum PFPhotonSpace) ∈ (pfFullForm c e Λ hc hΛ).domain := by
  obtain ⟨u, hu_cd, hu_cs, _, hu_norm⟩ := exists_normalized_smooth_nonneg 3
  let uC : Vec3 → ℂ := fun x => (u x : ℂ)
  have huC_cd : ContDiff ℝ (⊤ : ℕ∞) uC := Complex.ofRealCLM.contDiff.comp hu_cd
  have huC_cs : HasCompactSupport uC := hu_cs.comp_left Complex.ofReal_zero
  have huC_memLp : MemLp uC 2 (volume : Measure Vec3) :=
    huC_cd.continuous.memLp_of_hasCompactSupport huC_cs
  let φ : Lp ℂ 2 (volume : Measure Vec3) := huC_memLp.toLp uC
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have hae : (fun x : Vec3 => ‖(φ : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => (u x) ^ 2 := by
        filter_upwards [huC_memLp.coeFn_toLp] with x hx
        rw [hx]
        simp [uC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      exact hu_norm
    nlinarith [norm_nonneg φ]
  have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  have hmem_core : lpSmulVec φ (vacuum PFPhotonSpace) ∈ tensorCore 3 (ballCore 3) := by
    refine Submodule.subset_span ?_
    exact ⟨⟨φ, uC, huC_cd, huC_cs, rfl⟩, ⟨vacuum PFPhotonSpace, hvac_core⟩, rfl⟩
  have hmem_dom : lpSmulVec φ (vacuum PFPhotonSpace) ∈ (pfFullForm c e Λ hc hΛ).domain := by
    rw [pfFullForm, fullForm_domain_eq]
    exact tensorCore_le_fullFormDomain 3 hmem_core
  exact ⟨φ, hφ_norm, hmem_dom⟩

/-- Variational ordering: `E₀(c, e, Λ) ≤ E_LL(c, e, Λ)` for all `c > 0, Λ > 0`. -/
theorem E0_full_le_E_LL_full {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    E0_full c e Λ ≤ E_LL_full c e Λ := by
  rw [E0_full, dite_eq_left ⟨hc, hΛ⟩, E_LL_full, dite_eq_left ⟨hc, hΛ⟩,
    infSpectrum_pfFullHamiltonian_eq_formInf]
  obtain ⟨φ₀, hφ₀, hmem₀⟩ := exists_normalized_prodState_mem_pfFullForm c e Λ hc hΛ
  have hne : { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
      (hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
      ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ Ψ, hmem⟩ }.Nonempty :=
    ⟨(pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ₀ (vacuum PFPhotonSpace), hmem₀⟩,
      φ₀, vacuum PFPhotonSpace, hmem₀, hφ₀, norm_vacuum, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨φ, Ψ, hmem, hφ, hΨ, rfl⟩
  have hbdd : BddBelow { s : ℝ | ∃ x : (pfFullForm c e Λ hc hΛ).domain,
      ‖(x : PFFullHilbert)‖ = 1 ∧ s = (pfFullForm c e Λ hc hΛ).eval x } :=
    ⟨0, by
      rintro s ⟨x, _, rfl⟩
      exact fullForm_eval_nonneg (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos x⟩
  refine csInf_le hbdd ⟨⟨lpSmulVec φ Ψ, hmem⟩, ?_, rfl⟩
  change ‖lpSmulVec φ Ψ‖ = 1
  rw [norm_lpSmulVec, hφ, hΨ, mul_one]

/-- Physical-unit variational ordering: `E₀(α, Λ) ≤ E_LL(α, Λ)` for all `Λ > 0`. -/
theorem E0_le_E_LL {α Λ : ℝ} (hΛ : 0 < Λ) : E0 α Λ ≤ E_LL α Λ :=
  E0_full_le_E_LL_full one_pos hΛ

/-! ### 5. Paper II Fiber Energy, Effective Mass Ratio, and Scaling Identities -/

/-- Fiber ground-state energy `E_{m,Λ,e}(P) = inf σ(H_{m,Λ,e}(P))` for `m > 0, Λ > 0`
(Paper II, Section 2.1). -/
def fiberGroundEnergy (m Λ e : ℝ) (P : Vec3) : ℝ :=
  if h : 0 < m ∧ 0 < Λ then infSpectrum (pfFiberHamiltonian m Λ e h.1 h.2 P).toPMap else 0

/-- Fiber ground-state energy in an explicit measurable polarization frame `pol`. -/
def fiberGroundEnergyPol (pol : PolarizationFrame 3) (m Λ e : ℝ) (P : Vec3) : ℝ :=
  if h : 0 < m ∧ 0 < Λ then infSpectrum (pfFiberHamiltonianPol pol m Λ e h.1 h.2 P).toPMap else 0

/-- Inverse effective mass ratio
`2 m limsup_{p → 0, p ≠ 0} (E(p e_z) - E(0)) / p²` in `EReal` (Paper II, Definition 2.2). -/
def inverseEffectiveMassRatio (m Λ e : ℝ) : EReal :=
  invEffMassRatioOf (fiberGroundEnergy m Λ e) m

/-- Extended-valued effective mass ratio `h_ls(m, Λ, e) ∈ [0, ∞]` (Paper II, Definition 2.2). -/
def h_ls (m Λ e : ℝ) : ENNReal :=
  hLsOf (fiberGroundEnergy m Λ e) m

/-- Extended-valued effective mass `m_eff(m, Λ, e) = m · h_ls(m, Λ, e) ∈ [0, ∞]`
(Paper II, Definition 2.2). -/
def m_eff (m Λ e : ℝ) : ENNReal :=
  mEffOf (fiberGroundEnergy m Λ e) m

/-- Dimensionless effective mass ratio `h(α, λ) = h_ls(1, λ, √(4π α))` (Paper II, Section 2.2). -/
def h_ratio (α lam : ℝ) : ENNReal :=
  h_ls 1 lam (Real.sqrt (4 * Real.pi * α))

/-- Pauli–Fierz mass-renormalization threshold `ι_PF(α) = inf_{λ > 0} h(α, λ) / λ ∈ [0, ∞]`
(Paper II, Definition 2.4). -/
def iotaPF (α : ℝ) : ENNReal :=
  iota_gen (h_ratio α)

theorem fiberGroundEnergy_nonneg {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    0 ≤ fiberGroundEnergy m Λ e P := by
  rw [fiberGroundEnergy, dite_eq_left ⟨hm, hΛ⟩, infSpectrum_pfFiberHamiltonian_eq_formInf]
  have hne : { r : ℝ | ∃ x : (pfFiberForm m Λ e hm hΛ P).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm m Λ e hm hΛ P).eval x }.Nonempty := by
    have hvac_dom : vacuum PFPhotonSpace ∈ (pfFiberForm m Λ e hm hΛ P).domain := by
      have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
        vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
      have hdom_sa := (pfFiberHamiltonian_hasCore_ballCore m Λ e hm hΛ P).le_domain hvac_core
      have hform := ((pfFiberHamiltonian m Λ e hm hΛ P).form_hasFormCore_domain
        (pfFiberHamiltonian_bddBelow m Λ e hm hΛ P)).le_domain hdom_sa
      exact (congrArg SemiboundedForm.domain
        (fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P)) ▸ hform
    exact ⟨(pfFiberForm m Λ e hm hΛ P).eval ⟨vacuum PFPhotonSpace, hvac_dom⟩,
      ⟨vacuum PFPhotonSpace, hvac_dom⟩, norm_vacuum, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨x, _, rfl⟩
  exact fiberForm_eval_nonneg (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P x

theorem fiberGroundEnergy_pol_eq (pol : PolarizationFrame 3) (m Λ e : ℝ) (P : Vec3) :
    fiberGroundEnergyPol pol m Λ e P = fiberGroundEnergy m Λ e P := by
  unfold fiberGroundEnergyPol fiberGroundEnergy
  split_ifs with h
  · have h1 := infSpectrum_conjUnitary (secondQuantUnitary (polEquiv pol))
      (pfFiberHamiltonianPol pol m Λ e h.1 h.2 P).toPMap
    have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFiberHamiltonian_polEquiv pol m Λ e h.1 h.2 P)
    exact h1.symm.trans h2
  · rfl

theorem fiberGroundEnergy_charge_sign (m Λ e : ℝ) (P : Vec3) :
    fiberGroundEnergy m Λ (-e) P = fiberGroundEnergy m Λ e P := by
  unfold fiberGroundEnergy
  split_ifs with h
  · have h1 := infSpectrum_conjUnitary (fieldReflection PFPhotonSpace)
      (pfFiberHamiltonian m Λ e h.1 h.2 P).toPMap
    have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFiberHamiltonian_charge_sign m Λ e h.1 h.2 P)
    exact h2.symm.trans h1
  · rfl

theorem fiberGroundEnergy_rot (m Λ e : ℝ) (R : Matrix.orthogonalGroup (Fin 3) ℝ) (P : Vec3) :
    fiberGroundEnergy m Λ e (orthVecEquiv R P) = fiberGroundEnergy m Λ e P := by
  unfold fiberGroundEnergy
  split_ifs with h
  · have h1 := infSpectrum_conjUnitary (secondQuantUnitary (rotUnitary R))
      (pfFiberHamiltonian m Λ e h.1 h.2 P).toPMap
    have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFiberHamiltonian_rotUnitary m Λ e h.1 h.2 P R)
    exact h2.symm.trans h1
  · rfl

theorem fiberGroundEnergy_scaling {m Λ e a : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (ha : 0 < a) (P : Vec3) :
    fiberGroundEnergy m Λ e P = a⁻¹ * fiberGroundEnergy (a * m) (a * Λ) e (a • P) := by
  rw [fiberGroundEnergy, dite_eq_left ⟨hm, hΛ⟩,
    fiberGroundEnergy, dite_eq_left ⟨mul_pos ha hm, mul_pos ha hΛ⟩]
  have h1 := infSpectrum_conjUnitary
    (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))
    (pfFiberHamiltonian m Λ e hm hΛ P).toPMap
  have h2 := congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
    (pfFiberHamiltonian_scaling m Λ e hm hΛ P ha)
  rw [← h1]
  change infSpectrum ((pfFiberHamiltonian m Λ e hm hΛ P).conjUnitary
    (secondQuantUnitary (dilateUnitary (d := 3) (inv_pos.mpr ha)))).toPMap = _
  rw [h2]
  exact infSpectrum_smul_pos
    (pfFiberHamiltonian (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P)).isSelfAdjoint
    (pfFiberHamiltonian_bddBelow (a * m) (a * Λ) e (mul_pos ha hm) (mul_pos ha hΛ) (a • P))
    (inv_pos.mpr ha)

theorem continuous_fiberGroundEnergy (m Λ e : ℝ) : Continuous (fiberGroundEnergy m Λ e) := by
  unfold fiberGroundEnergy
  split_ifs with h
  · have hm : 0 < m := h.1
    exact continuous_infSpectrum_fiberHamiltonian (sharpCutoffData Λ h.2) (1 / m) e 1
      (by positivity) one_pos
  · exact continuous_const

/-- **Paper II, Lemma 2.3(ii) (`lem:scaling`)**: exact scaling invariance of `h_ls`. -/
theorem h_ls_scaling {m Λ e a : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (ha : 0 < a) :
    h_ls m Λ e = h_ls (a * m) (a * Λ) e :=
  lemma_scaling_hLs ha fun p => by
    simpa [smul_smul] using fiberGroundEnergy_scaling hm hΛ ha (p • stdBasis 2)

/-- Charge-sign invariance of `h_ls`: `h_ls m Λ (-e) = h_ls m Λ e`. -/
theorem h_ls_charge_sign (m Λ e : ℝ) : h_ls m Λ (-e) = h_ls m Λ e :=
  hLsOf_congr fun p => fiberGroundEnergy_charge_sign m Λ e (p • stdBasis 2)

/-- Effective mass ratio in an explicit measurable polarization frame `pol`. -/
def h_ls_pol (pol : PolarizationFrame 3) (m Λ e : ℝ) : ENNReal :=
  hLsOf (fiberGroundEnergyPol pol m Λ e) m

/-- Polarization-frame independence of `h_ls`: holds identically for every measurable
`pol : PolarizationFrame 3`. -/
theorem h_ls_pol_eq (pol : PolarizationFrame 3) (m Λ e : ℝ) :
    h_ls_pol pol m Λ e = h_ls m Λ e :=
  hLsOf_congr fun p => fiberGroundEnergy_pol_eq pol m Λ e (p • stdBasis 2)

/-- **Paper II, Section 2.2**: `h_ls(m, Λ, e) = h(α, Λ / m)` with `α = e² / (4 π)`. -/
theorem h_ls_eq_h_ratio {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    h_ls m Λ e = h_ratio (e ^ 2 / (4 * Real.pi)) (Λ / m) :=
  ((paperII_unit_conversions_of_scaling fiberGroundEnergy
    (fun _ _ _ _ hm' hΛ' ha' P => fiberGroundEnergy_scaling hm' hΛ' ha' P)
    (fun m' Λ' e' _ _ P => fiberGroundEnergy_charge_sign m' Λ' e' P)).1 m Λ e hm hΛ).1

/-- **Paper II, Section 2.2**: `m_eff(m, Λ, e) = m · h(α, Λ / m)` in `ENNReal`. -/
theorem m_eff_eq {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    m_eff m Λ e = ENNReal.ofReal m * h_ratio (e ^ 2 / (4 * Real.pi)) (Λ / m) :=
  ((paperII_unit_conversions_of_scaling fiberGroundEnergy
    (fun _ _ _ _ hm' hΛ' ha' P => fiberGroundEnergy_scaling hm' hΛ' ha' P)
    (fun m' Λ' e' _ _ P => fiberGroundEnergy_charge_sign m' Λ' e' P)).1 m Λ e hm hΛ).2

/-- **Paper II, Section 2.2 & Remark 2.8**: physical-to-computational unit identity
`h(α, λ) = h_ls(π / λ, π, -√(4π α))` (matching `pfFiberComp (λ / π) π √(4π α)`). -/
theorem h_ratio_eq_comp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    h_ratio α lam = h_ls (Real.pi / lam) Real.pi (-Real.sqrt (4 * Real.pi * α)) :=
  (paperII_unit_conversions_of_scaling fiberGroundEnergy
    (fun _ _ _ _ hm' hΛ' ha' P => fiberGroundEnergy_scaling hm' hΛ' ha' P)
    (fun m' Λ' e' _ _ P => fiberGroundEnergy_charge_sign m' Λ' e' P)).2 α lam hα hlam

/-- Exact pointwise form-factor coincidence between `sharpCutoffData` and
`PauliFierzUV.PaperII.PartI.pfSharpCutoffData`. -/
lemma sharpCutoffData_formFactor_eq_partI (Λ : ℝ) (hΛ : 0 < Λ) (k : Vec3) :
    (sharpCutoffData Λ hΛ).formFactor k =
      (1 : ℂ) * (PauliFierzUV.PaperII.PartI.pfSharpCutoffData Λ hΛ).formFactor k := by
  rw [one_mul]
  change sharpCutoffFormFactor Λ k =
    if ‖k‖ ≤ Λ then (((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ : ℝ) : ℂ) else 0
  unfold sharpCutoffFormFactor
  have hconst : (2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hconst]

/-- Exact operator coincidence between `pfFiberHamiltonian` and
`PauliFierzUV.PaperII.PartI.pfFiberHamiltonian`. -/
theorem pfFiberHamiltonian_eq_partI (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    pfFiberHamiltonian m Λ e hm hΛ P =
      PauliFierzUV.PaperII.PartI.pfFiberHamiltonian m Λ e hm hΛ P := by
  have hsm := fiberHamiltonian_smul_congr (b := 1) one_pos one_pos (by positivity : 0 < 1 / m)
    (by positivity : 0 < 1 / m) one_pos one_pos (sharpCutoffData_formFactor_eq_partI Λ hΛ)
    rfl (mul_one e) rfl rfl (P₁ := P)
  rw [smulRealSelfAdjoint_one, smulRealSelfAdjoint_one] at hsm
  exact hsm

/-- Exact ground-state energy coincidence `fiberGroundEnergy = pfFiberEnergy`. -/
theorem fiberGroundEnergy_eq_partI (m Λ e : ℝ) (P : Vec3) :
    fiberGroundEnergy m Λ e P = PauliFierzUV.PaperII.PartI.pfFiberEnergy m Λ e P := by
  unfold fiberGroundEnergy PauliFierzUV.PaperII.PartI.pfFiberEnergy
  split_ifs with h
  · exact congrArg (fun S : SelfAdjointOperator _ => infSpectrum S.toPMap)
      (pfFiberHamiltonian_eq_partI m Λ e h.1 h.2 P)
  · rfl

/-- **Paper II, Theorem 2.1(ii) (`thm:facts(ii)`, fiber diamagnetic inequality)**:
`E_{m,Λ,e}(0) ≤ E_{m,Λ,e}(P)` for all `m > 0, Λ > 0, e ∈ ℝ, P ∈ ℝ³`. -/
theorem fiberGroundEnergy_diamagnetic {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3) :
    fiberGroundEnergy m Λ e 0 ≤ fiberGroundEnergy m Λ e P := by
  rw [fiberGroundEnergy_eq_partI, fiberGroundEnergy_eq_partI]
  exact PauliFierzUV.PaperII.PartI.pfFiberEnergy_diamagnetic hm hΛ P

/-- **Paper II, Theorem 2.1(ii) (`thm:facts(ii)`, full-space to zero-momentum fiber identity)**:
`E₀_full (1 / m) (-e) Λ = fiberGroundEnergy m Λ e 0` for all `m > 0, Λ > 0, e ∈ ℝ`. -/
theorem E0_full_eq_fiberGroundEnergy_zero {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    E0_full (1 / m) (-e) Λ = fiberGroundEnergy m Λ e 0 := by
  rw [E0_full, dite_eq_left ⟨by positivity, hΛ⟩, fiberGroundEnergy, dite_eq_left ⟨hm, hΛ⟩]
  have h1 := PauliFierzUV.PaperII.PartI.infSpectrum_fullHamiltonian_eq_fiber_zero
    (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos
  have h2 : pfFullHamiltonian (1 / m) (-e) Λ (by positivity) hΛ =
      fullHamiltonian (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos := by
    unfold pfFullHamiltonian
    simp only [neg_neg]
  rw [h2]
  exact h1

end PauliFierzUV.Statements
