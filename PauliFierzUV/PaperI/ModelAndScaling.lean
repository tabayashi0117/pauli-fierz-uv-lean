import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.FunctionalScaling
import PauliFierzUV.PaperI.FunctionalScalingExt
import PauliFierzUV.PaperI.LeadingConstant
import PauliFierzUV.PaperI.RemarksAlg
import PauliFierzUV.PaperI.Virial
import PauliFierzUV.Statements.Model

/-!
# Paper I, Section 3, Section 4.4, and Corollary 8.4: Working-Unit Scaling, `E_LL` Core Coincidence, Product-State Bound, and Virial Discharge

Paper I is arXiv:2610.34122. Building directly on the shared three-dimensional sharp-cutoff
Pauli–Fierz model in `PauliFierzUV.Statements.Model`, this module supplies:

1. **Form-factor congruence & working-unit scaling (`lem:scaling`)**:
   - General `CouplingData` a.e.-form-factor congruence (`fullForm_congr_formFactor`,
     `fullHamiltonian_congr_formFactor`).
   - Working-unit Hamiltonian `pfWorkingHamiltonianIOfLam`, energies `E0_working` and
     `E_LL_working` (`Λ = π`), exact working-unit scaling identities
     `E_0(H_{e,Λ}) = (Λ / π) E_0(H^{(λ)})` and `E_LL(H_{e,Λ}) = (Λ / π) E_LL(H^{(λ)})`
     (`λ = Λ / π`), virial scaling `E_0(c, e, Λ) = c⁻¹ E_0(1, e, c Λ)`, charge-sign identity
     `E_LL_full_eq_E_LL`, and exact ratio/unit conversions (`e = √(4π α)`, `g = λ e² / 2`, `ℓ`,
     `β`, `c_α`, `c_F`) matching `LeadingConstant.lean`, `RemarksAlg.lean`, and `Statements.Model`.
2. **`E_LL` form-domain = smooth-core coincidence**:
   - `E_LL_full_core`: infimum of `pfFullForm` over normalized product states in
     `smoothCompactLp 3 × ballCore 3` (`C_c^∞(ℝ³; ℂ) × ballCore 3`).
   - `E_LL_full_eq_core`: unconditional equality `E_LL_full c e Λ = E_LL_full_core c e Λ`.
3. **Continuum Fock field energy `E_field_fock^{ℝ³}(ρ)`, product-state bound (`eq:ELL-MF`), and
   vacuum upper bound (`rem:window`)**:
   - Closed nonnegative Fock quadratic form `contFieldForm` and Friedrichs operator `contFieldOp`
     for `H_f + g ∫ ρ(x) |A_Λ(x)|² dx` on `Q(H_f)`, with `contFieldEnergyFock` and working-unit
     specialization `workingContFieldEnergyFock` (`Λ = π`).
   - Exact real-electron product-state identity `pfFullForm_eval_real_prodState` (pointwise
     vanishing of the paramagnetic cross term for real `φ ∈ C¹_c(ℝ³; ℝ)`) and upper bound
     `E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (λ / 2) ∫ ‖∇φ‖² + E_field_fock^{ℝ³}(g, φ²)` (for every
     real `φ ∈ C¹_c(ℝ³; ℝ)` with `‖φ‖₂ = 1`, covering both `C_c^∞` and `uStar`), plus the
     vacuum trial-state bound `E_0(α, Λ) ≤ E_LL(α, Λ) ≤ α Λ² / (2 π)`.
4. **Discharge of `PaperI/Virial.lean` (`cor:virial`, Corollary 8.4)**:
   - Discharges `PaperI.virial_kinetic` and `PaperI.virial_field` on `fullFormDomain 3` via
     `pfFullForm_closure_eval_eq_add` and `E0_full_scaling`, parameterized by `0 < E_0` and
     the `c^{12/7}` scaling asymptotics (`paperI_cor_virial_of_E0_pos`), together with a wrapper
     taking the leading asymptotics directly (`paperI_cor_virial_of_leading_asymp`).
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped BigOperators ContDiff InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Statements

/-! ### Section 1: Form-Factor Congruence, Working-Unit Scaling, and Unit Conversions -/

section ScalingAndUnitConversions

private lemma fieldOp_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {u v : ℌ} (huv : u = v) {x y : FockSpace ℌ} (hxy : x = y)
    (hx : x ∈ createDomain u) (hy : y ∈ createDomain v) :
    fieldOp u ⟨x, hx⟩ = fieldOp v ⟨y, hy⟩ := by
  subst huv; subst hxy; rfl

/-- Any two `CouplingData d` with a.e.-equal form factors produce identical coupling vectors. -/
lemma couplingVec_congr_formFactor {d : ℕ} {d₁ d₂ : CouplingData d}
    (hff : d₁.formFactor =ᵐ[volume] d₂.formFactor) (x : Vec d) (μ : Fin d) :
    couplingVec d₁ x μ = couplingVec d₂ x μ := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [couplingVec_coeFn_ae d₁ x μ, couplingVec_coeFn_ae d₂ x μ, hff] with k h1 h2 hk
  rw [h1, h2]
  unfold couplingVecFun
  rw [hk]

/-- Any two `CouplingData d` with a.e.-equal form factors produce identical `fullFieldMultOp`. -/
lemma fullFieldMultOp_congr_formFactor {d : ℕ} {d₁ d₂ : CouplingData d}
    (hff : d₁.formFactor =ᵐ[volume] d₂.formFactor) (μ : Fin d)
    (Φ : ((HfTensor d).form (HfTensor_bddBelow d)).domain) :
    fullFieldMultOp d₁ μ Φ = fullFieldMultOp d₂ μ Φ := by
  classical
  apply Lp.ext
  filter_upwards [(fullFieldMultOp_coeFn_ae d₁ μ Φ).1, (fullFieldMultOp_coeFn_ae d₁ μ Φ).2,
    (fullFieldMultOp_coeFn_ae d₂ μ Φ).1, (fullFieldMultOp_coeFn_ae d₂ μ Φ).2] with x hd1 hv1 hd2 hv2
  rw [hv1, hv2, dite_eq_left hd1, dite_eq_left hd2]
  exact fieldOp_eq_of_eq (couplingVec_congr_formFactor hff x μ) rfl _ _

/-- Any two `CouplingData d` with a.e.-equal form factors produce identical `fullKineticForm`. -/
theorem fullKineticForm_congr_formFactor {d : ℕ} {d₁ d₂ : CouplingData d}
    (hff : d₁.formFactor =ᵐ[volume] d₂.formFactor) (c e : ℝ) (hc : 0 < c) :
    fullKineticForm d₁ c e hc = fullKineticForm d₂ c e hc := by
  refine SemiboundedForm.ext_eval rfl fun Φ h1 h2 => ?_
  rw [fullKineticForm_eval, fullKineticForm_eval]
  refine congrArg (fun s => (c / 2) * s) (Finset.sum_congr rfl fun μ _ => ?_)
  have hA := fullFieldMultOp_congr_formFactor hff μ ⟨Φ, h1.2⟩
  have hkin : fullKinMap d₁ e μ ⟨Φ, h1⟩ = fullKinMap d₂ e μ ⟨Φ, h2⟩ := by
    change (momOpTensor d μ).toPMap _ - (e : ℂ) • fullFieldMultOp d₁ μ ⟨Φ, h1.2⟩ =
      (momOpTensor d μ).toPMap _ - (e : ℂ) • fullFieldMultOp d₂ μ ⟨Φ, h2.2⟩
    rw [hA]
  exact congrArg (fun v => ‖v‖ ^ 2) hkin

/-- Any two `CouplingData d` with a.e.-equal form factors produce identical `fullForm`. -/
theorem fullForm_congr_formFactor {d : ℕ} {d₁ d₂ : CouplingData d}
    (hff : d₁.formFactor =ᵐ[volume] d₂.formFactor) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    fullForm d₁ c e κ hc hκ = fullForm d₂ c e κ hc hκ := by
  unfold fullForm
  rw [fullKineticForm_congr_formFactor hff c e hc]

/-- Any two `CouplingData d` with a.e.-equal form factors produce identical `fullHamiltonian`. -/
theorem fullHamiltonian_congr_formFactor {d : ℕ} {d₁ d₂ : CouplingData d}
    (hff : d₁.formFactor =ᵐ[volume] d₂.formFactor) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    fullHamiltonian d₁ c e κ hc hκ = fullHamiltonian d₂ c e κ hc hκ := by
  unfold fullHamiltonian
  let H := Lp (FockSpace (TransversePhotonSpace d)) 2 (volume : Measure (Vec d))
  have haux :
      ∀ (q₁ q₂ : SemiboundedForm H)
        (hc₁ : q₁.IsClosed) (hc₂ : q₂.IsClosed)
        (hD₁ : Dense (q₁.domain : Set H)) (hD₂ : Dense (q₂.domain : Set H)),
        q₁ = q₂ → q₁.toSelfAdjointOperator hc₁ hD₁ = q₂.toSelfAdjointOperator hc₂ hD₂ := by
    rintro q₁ _ hc₁ hc₂ hD₁ hD₂ rfl; rfl
  exact haux _ _ _ _ _ _ (fullForm_congr_formFactor hff c e κ hc hκ)

/-- Paper I working-unit Pauli–Fierz Hamiltonian `H^{(λ)} = (λ / 2) (p + e A_π)² + H_f`
for arbitrary kinetic coefficient `λ > 0` and fixed cutoff `|k| ≤ π` (Paper I, Section 3.2). -/
def pfWorkingHamiltonianIOfLam (lam e : ℝ) (hlam : 0 < lam) : SelfAdjointOperator PFFullHilbert :=
  pfFullHamiltonian lam e Real.pi hlam Real.pi_pos

/-- Paper I working-unit ground-state energy `E_0(H^{(λ)})` (`Λ = π`). -/
def E0_working (lam e : ℝ) : ℝ := E0_full lam e Real.pi

/-- Paper I working-unit Lieb–Loss product-state energy `E_LL(H^{(λ)})` (`Λ = π`). -/
def E_LL_working (lam e : ℝ) : ℝ := E_LL_full lam e Real.pi

/-- **Paper I, Lemma 3.5 (`lem:scaling`) — Working-unit scaling for `E_0`**:
`E_0(H_{e,Λ}) = (Λ / π) E_0(H^{(λ)})` with `λ = Λ / π`. -/
theorem E0_eq_working_mul {e Λ : ℝ} (hΛ : 0 < Λ) :
    E0_full 1 e Λ = workingLambda Λ * E0_working (workingLambda Λ) e := by
  have hpi := Real.pi_pos
  have hlam : 0 < workingLambda Λ := workingLambda_pos hΛ
  have hsc := E0_full_scaling (c := workingLambda Λ) (e := e) (Λ := Real.pi) (a := workingLambda Λ)
    hlam hpi hlam
  have h1 : workingLambda Λ / workingLambda Λ = 1 := div_self hlam.ne'
  have h2 : workingLambda Λ * Real.pi = Λ := div_mul_cancel₀ Λ hpi.ne'
  rw [h1, h2] at hsc
  calc E0_full 1 e Λ = workingLambda Λ * ((workingLambda Λ)⁻¹ * E0_full 1 e Λ) := by
        field_simp [hlam.ne']
    _ = workingLambda Λ * E0_working (workingLambda Λ) e := by rw [← hsc]; rfl

/-- **Paper I, Lemma 3.5 (`lem:scaling`) — Working-unit scaling for `E_LL`**:
`E_LL(H_{e,Λ}) = (Λ / π) E_LL(H^{(λ)})` with `λ = Λ / π`. -/
theorem E_LL_eq_working_mul {e Λ : ℝ} (hΛ : 0 < Λ) :
    E_LL_full 1 e Λ = workingLambda Λ * E_LL_working (workingLambda Λ) e := by
  have hpi := Real.pi_pos
  have hlam : 0 < workingLambda Λ := workingLambda_pos hΛ
  have hsc := E_LL_full_scaling (c := workingLambda Λ) (e := e) (Λ := Real.pi) (a := workingLambda Λ)
    hlam hpi hlam
  have h1 : workingLambda Λ / workingLambda Λ = 1 := div_self hlam.ne'
  have h2 : workingLambda Λ * Real.pi = Λ := div_mul_cancel₀ Λ hpi.ne'
  rw [h1, h2] at hsc
  calc E_LL_full 1 e Λ = workingLambda Λ * ((workingLambda Λ)⁻¹ * E_LL_full 1 e Λ) := by
        field_simp [hlam.ne']
    _ = workingLambda Λ * E_LL_working (workingLambda Λ) e := by rw [← hsc]; rfl

/-- Virial scaling identity: `inf σ(c 𝒯 + H_f) = c⁻¹ E_0(1, e, c Λ)`. -/
theorem E0_full_virial_scaling {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    E0_full c e Λ = c⁻¹ * E0_full 1 e (c * Λ) := by
  have hsc := E0_full_scaling (c := c) (e := e) (Λ := Λ) (a := c) hc hΛ hc
  rwa [div_self hc.ne'] at hsc

theorem E_LL_full_eq_E_LL {α e Λ : ℝ} (he : e ^ 2 = 4 * Real.pi * α) :
    E_LL_full 1 e Λ = E_LL α Λ := by
  unfold E_LL
  have hsqrt : Real.sqrt (4 * Real.pi * α) = |e| := by rw [← he, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  rcases le_or_gt 0 e with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, E_LL_full_charge_sign]

private lemma leadingCoeff_working_eq_physical {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    workingLambda Λ * F_inf (workingLambda Λ) (workingBeta e Λ) =
      c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
  intro e
  have hpi := Real.pi_pos
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hlam : 0 < workingLambda Λ := workingLambda_pos hΛ
  have hβ : 0 < workingBeta e Λ := by unfold workingBeta; positivity
  have hF1 : 0 < F1 := F1_pos
  change workingLambda Λ * pfFinfH1 3 (workingLambda Λ) (workingBeta e Λ) = _
  rw [pfFinfH1_lambda_scaling_dim3 hlam hβ]
  have h1 := coeff_working hF1 he hΛ
  have h2 := coeff_physical hF1 he hΛ
  have hαe : e ^ 2 / (4 * Real.pi) = α := by
    dsimp only [e]; rw [Real.sq_sqrt (by positivity)]; field_simp [hpi.ne']
  rw [hαe] at h2
  have hcA : cAlpha F1 = c_alpha := by
    rw [c_alpha_eq]; unfold cAlpha; rfl
  rw [hcA] at h2
  exact h1.symm.trans h2

/-- **Paper I, Section 3.2–3.3 physical ↔ working ratio conversion for `E_0`**:
`E_0(α, Λ) / (c_α α^{2/7} Λ^{12/7}) = E_0(H^{(λ)}) / F_λ[β]`
with `e = √(4π α)`, `λ = Λ / π`, `β = (π / 6) e √λ`. -/
theorem E0_ratio_physical_eq_working {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    E0 α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) =
      E0_working (workingLambda Λ) e / F_inf (workingLambda Λ) (workingBeta e Λ) := by
  intro e
  have hlam : 0 < workingLambda Λ := workingLambda_pos hΛ
  change E0_full 1 e Λ / _ = _
  rw [E0_eq_working_mul hΛ, ← leadingCoeff_working_eq_physical hα hΛ]
  exact mul_div_mul_left _ _ hlam.ne'

/-- **Paper I, Section 3.2–3.3 physical ↔ working ratio conversion for `E_LL`**:
`E_LL(α, Λ) / (c_α α^{2/7} Λ^{12/7}) = E_LL(H^{(λ)}) / F_λ[β]`. -/
theorem E_LL_ratio_physical_eq_working {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    E_LL α Λ / (c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ)) =
      E_LL_working (workingLambda Λ) e / F_inf (workingLambda Λ) (workingBeta e Λ) := by
  intro e
  have hlam : 0 < workingLambda Λ := workingLambda_pos hΛ
  change E_LL_full 1 e Λ / _ = _
  rw [E_LL_eq_working_mul hΛ, ← leadingCoeff_working_eq_physical hα hΛ]
  exact mul_div_mul_left _ _ hlam.ne'

/-- **Paper I, Section 3 unit-conversion identities** matching `LeadingConstant.lean`,
`RemarksAlg.lean`, and `Statements.Model`: with `e = √(4π α)`, `λ = Λ / π`, `g = λ e² / 2`,
`ℓ = (λ / e²)^{1/7}`, `Ξ = e² ℓ²`, and `β = (π / 6) e √λ`. -/
theorem paperI_unit_conversions_bundle {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    let e := Real.sqrt (4 * Real.pi * α)
    let lam := workingLambda Λ
    let g := workingG e Λ
    let ell := workingEll e Λ
    let β := workingBeta e Λ
    e ^ 2 = 4 * Real.pi * α ∧
    g = lam * e ^ 2 / 2 ∧
    lam = e ^ 2 * ell ^ 7 ∧
    ell = ell_I α Λ ∧
    ell = (lam / e ^ 2) ^ (1 / 7 : ℝ) ∧
    workingXi e Λ = Xi_I α Λ ∧
    β = (Real.pi / 6) * Real.sqrt (2 * g) ∧
    F_inf lam β = c_F * e ^ 2 * ell ^ 5 ∧
    lam * F_inf lam β = c_alpha * α ^ (2 / 7 : ℝ) * Λ ^ (12 / 7 : ℝ) := by
  intro e lam g ell β
  have hpi := Real.pi_pos
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hlam : 0 < lam := workingLambda_pos hΛ
  have hβ : 0 < β := by unfold β workingBeta; positivity
  have hF1 : 0 < F1 := F1_pos
  have hell_eq : workingEll e Λ = ell_I α Λ := by
    unfold ell_I
    exact workingEll_eq_div_alpha hα hΛ
  refine ⟨Real.sq_sqrt (by positivity), rfl, workingLambda_eq_e2_ell7 he hΛ, hell_eq, ?_, ?_, ?_, ?_,
    leadingCoeff_working_eq_physical hα hΛ⟩
  · unfold ell workingEll lam workingLambda
    rw [div_div]
  · unfold workingXi Xi_I
    rw [Real.sq_sqrt (by positivity), hell_eq]
  · dsimp only [β, g]
    rw [workingBeta_eq_rhom_sqrt_two_g he hΛ]; ring
  · change pfFinfH1 3 lam β = _
    rw [pfFinfH1_lambda_scaling_dim3 hlam hβ]
    have h1 := coeff_cF hF1 he hΛ
    simpa [lam, workingLambda, β, workingBeta, ell, workingEll, c_F, cF, F1, F_inf, div_div] using h1

end ScalingAndUnitConversions

/-! ### Section 2: `E_LL` Form-Domain = Smooth-Core Coincidence -/

section ELLCoreCoincidence

/-- Smooth-core Lieb–Loss product-state infimum over normalized product states
`φ ⊗ Ψ` with `φ ∈ smoothCompactLp 3` (`C_c^∞(ℝ³; ℂ)`) and `Ψ ∈ ballCore 3`. -/
def E_LL_full_core (c e Λ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < Λ then
    sInf { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
      (_hφ_core : φ ∈ smoothCompactLp 3) (_hΨ_core : Ψ ∈ ballCore 3)
      (hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ h.1 h.2).domain),
      ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ h.1 h.2).eval ⟨lpSmulVec φ Ψ, hmem⟩ }
  else 0

private lemma mem_iInf_submodule {ι H : Type*} [AddCommGroup H] [Module ℂ H]
    (S : ι → Submodule ℂ H) (x : H) : x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i :=
  Submodule.mem_iInf S

private lemma linearPMap_map_add_of_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ.[ℂ] H) {x y z : H} (heq : z = x + y)
    (hx : x ∈ T.domain) (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨z, hz⟩ = T ⟨x, hx⟩ + T ⟨y, hy⟩ := by
  have hsub : (⟨z, hz⟩ : T.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext heq
  rw [hsub]; exact T.map_add ⟨x, hx⟩ ⟨y, hy⟩

private lemma linearPMap_map_smul_of_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ.[ℂ] H) (a : ℂ) {x z : H} (heq : z = a • x)
    (hx : x ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨z, hz⟩ = a • T ⟨x, hx⟩ := by
  have hsub : (⟨z, hz⟩ : T.domain) = a • ⟨x, hx⟩ := Subtype.ext heq
  rw [hsub]; exact T.map_smul a ⟨x, hx⟩

private lemma conjUnitary_apply_symm_local {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₂ →ₗ.[ℂ] H₂) {x : H₁}
    (hx : x ∈ (LinearPMap.conjUnitary U.symm T).domain) (hUx : U x ∈ T.domain) :
    U (LinearPMap.conjUnitary U.symm T ⟨x, hx⟩) = T ⟨U x, hUx⟩ := by
  have h1 := conjUnitary_apply U.symm T ⟨U x, hUx⟩
  have h2 : (⟨U.symm (U x), conjUnitary_mem U.symm T hUx⟩ : (LinearPMap.conjUnitary U.symm T).domain) =
      ⟨x, hx⟩ := Subtype.ext (U.symm_apply_apply x)
  rw [← h2, h1, U.apply_symm_apply]

private lemma exists_normalized_core_prodState (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
      (_hφ_core : φ ∈ smoothCompactLp 3) (_hΨ_core : Ψ ∈ ballCore 3)
      (_hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
      ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 := by
  obtain ⟨u, hu_cd, hu_cs, _, hu_norm⟩ := exists_normalized_smooth_nonneg 3
  have huC_cd : ContDiff ℝ ∞ (fun x : Vec3 => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu_cd
  have huC_cs : HasCompactSupport (fun x : Vec3 => (u x : ℂ)) := hu_cs.comp_left Complex.ofReal_zero
  have hu2 : MemLp (fun x : Vec3 => (u x : ℂ)) 2 (volume : Measure Vec3) :=
    huC_cd.continuous.memLp_of_hasCompactSupport huC_cs
  let φ : Lp ℂ 2 (volume : Measure Vec3) := hu2.toLp (fun x => (u x : ℂ))
  have hφ_core : φ ∈ smoothCompactLp 3 := ⟨fun x => (u x : ℂ), huC_cd, huC_cs, rfl⟩
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have hcongr : (fun x : Vec3 => ‖(φ : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => (u x) ^ 2 := by
        filter_upwards [hu2.coeFn_toLp] with x hx
        rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hcongr, hu_norm]
    nlinarith [norm_nonneg φ]
  let Ψ : PFFockSpace := vacuum PFPhotonSpace
  have hΨ_core : Ψ ∈ ballCore 3 := vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  have hΨ_norm : ‖Ψ‖ = 1 := norm_vacuum
  have hmem_tc : lpSmulVec φ Ψ ∈ tensorCore 3 (ballCore 3) :=
    Submodule.subset_span ⟨⟨φ, hφ_core⟩, ⟨Ψ, hΨ_core⟩, rfl⟩
  have hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain := by
    rw [pfFullForm, fullForm_domain_eq]
    exact tensorCore_le_fullFormDomain 3 hmem_tc
  exact ⟨φ, Ψ, hφ_core, hΨ_core, hmem, hφ_norm, hΨ_norm⟩

private lemma hasFormCore_of_hasCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : SelfAdjointOperator H)
    (h0 : T.toPMap.IsSemiboundedBelow 0) {D : Submodule ℂ H} (hcore : T.toPMap.HasCore D) :
    (T.form ⟨0, h0⟩).HasFormCore D := by
  let q := T.form ⟨0, h0⟩
  have hγ : q.IsCoerciveShift 1 := fun x => by
    have hnn := selfAdjoint_form_eval_ge T h0 ⟨0, h0⟩ x
    linarith
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  have hle : D ≤ q.domain := hcore.1.trans (T.form_hasFormCore_domain ⟨0, h0⟩).le_domain
  refine ⟨hle, Metric.dense_iff.mpr fun x ε hε => ?_⟩
  obtain ⟨y, hy_dist, hy_dom⟩ := Metric.dense_iff.mp
    (((SemiboundedForm.hasFormCore_iff_of_shift hγ).mp (T.form_hasFormCore_domain ⟨0, h0⟩)).2)
    x (ε / 2) (half_pos hε)
  have hcl : (T.toPMap.domRestrict D).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_cl : (y.val.1, T.toPMap ⟨y.val.1, hy_dom⟩) ∈
      _root_.closure (((T.toPMap.domRestrict D).graph : Set (H × H))) := by
    have h1 := T.toPMap.mem_graph ⟨y.val.1, hy_dom⟩
    have hgr : T.toPMap.graph = (T.toPMap.domRestrict D).closure.graph :=
      congrArg LinearPMap.graph hcore.2.symm
    rw [hgr, ← hcl.graph_closure_eq_closure_graph] at h1
    exact h1
  rw [mem_closure_iff_seq_limit] at hmem_cl
  obtain ⟨p, hp_mem, hp_tend⟩ := hmem_cl
  have hp_D : ∀ n, (p n).1 ∈ D := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, _⟩ := hm
    simpa [hw1] using w.2.1
  have hp_T : ∀ n, (p n).2 = T.toPMap ⟨(p n).1, hcore.1 (hp_D n)⟩ := fun n => by
    have hm := hp_mem n
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hm
    obtain ⟨w, hw1, hw2⟩ := hm
    have heq : (⟨w.1, w.2.2⟩ : T.toPMap.domain) = ⟨(p n).1, hcore.1 (hp_D n)⟩ := Subtype.ext hw1
    rw [← hw2]; exact congrArg T.toPMap heq
  have h1 : Tendsto (fun n => ‖(p n).1 - y.val.1‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using ((continuous_fst.tendsto _).comp hp_tend).sub_const y.val.1)
  have h2 : Tendsto (fun n => ‖T.toPMap ⟨(p n).1, hcore.1 (hp_D n)⟩ - T.toPMap ⟨y.val.1, hy_dom⟩‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mp ?_
    have ht : Tendsto (fun n => (p n).2 - T.toPMap ⟨y.val.1, hy_dom⟩) atTop (𝓝 0) := by
      simpa using ((continuous_snd.tendsto _).comp hp_tend).sub_const (T.toPMap ⟨y.val.1, hy_dom⟩)
    exact ht.congr fun n => by rw [hp_T n]
  have hsum : Tendsto (fun n =>
      ‖(p n).1 - y.val.1‖ * ‖T.toPMap ⟨(p n).1, hcore.1 (hp_D n)⟩ - T.toPMap ⟨y.val.1, hy_dom⟩‖ +
      ‖(p n).1 - y.val.1‖ ^ 2) atTop (𝓝 0) := by
    simpa using (h1.mul h2).add (h1.pow 2)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hsum ((ε / 2) ^ 2) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
  let z : SemiboundedForm.FormSpace q 1 hγ := ⟨⟨(p n).1, hle (hp_D n)⟩⟩
  have hdz_sq : dist z y ^ 2 < (ε / 2) ^ 2 := by
    rw [dist_eq_norm, SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    let dxy : T.toPMap.domain := ⟨(p n).1, hcore.1 (hp_D n)⟩ - ⟨y.val.1, hy_dom⟩
    have hdxy_val : (dxy : H) = (p n).1 - y.val.1 := rfl
    have hev := T.form_eval_domain ⟨0, h0⟩ dxy
    have hsub_val : q.eval (z - y).val = (⟪(p n).1 - y.val.1, T.toPMap dxy⟫_ℂ).re := by
      have hsub : (⟨dxy.1, (T.form_hasFormCore_domain ⟨0, h0⟩).le_domain dxy.2⟩ : q.domain) = (z - y).val :=
        Subtype.ext rfl
      rw [← hsub, hev, hdxy_val]
    rw [hsub_val, T.toPMap.map_sub]
    have hcs : (⟪(p n).1 - y.val.1, T.toPMap ⟨(p n).1, hcore.1 (hp_D n)⟩ - T.toPMap ⟨y.val.1, hy_dom⟩⟫_ℂ).re ≤
        ‖(p n).1 - y.val.1‖ * ‖T.toPMap ⟨(p n).1, hcore.1 (hp_D n)⟩ - T.toPMap ⟨y.val.1, hy_dom⟩‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hnorm_d : ‖((z - y).val : H)‖ = ‖(p n).1 - y.val.1‖ := rfl
    rw [hnorm_d]
    linarith
  have hdz : dist z y < ε / 2 := by nlinarith [dist_nonneg (x := z) (y := y)]
  refine ⟨z, ?_, hp_D n⟩
  rw [Metric.mem_ball]
  exact (dist_triangle z y x).trans_lt (by linarith [Metric.mem_ball.mp hy_dist])

private lemma exists_core_seq_of_hasFormCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : SemiboundedForm H) {D : Submodule ℂ H}
    (hcore : q.HasFormCore D) (hγ : q.IsCoerciveShift 1) (x : q.domain) :
    ∃ u : ℕ → q.domain,
      (∀ n, (u n).1 ∈ D) ∧
      Tendsto (fun n => (u n).1) atTop (𝓝 x.1) ∧
      Tendsto (fun n => q.eval (u n - x) + ‖(u n - x).1‖ ^ 2) atTop (𝓝 0) := by
  have hcd := (SemiboundedForm.hasFormCore_iff_of_shift hγ).mp hcore
  have hex : ∀ n : ℕ, ∃ v : SemiboundedForm.FormSpace q 1 hγ,
      v.val.1 ∈ D ∧ dist v ⟨x⟩ < (n + 1 : ℝ)⁻¹ := fun n => by
    obtain ⟨v, hv_ball, hv_mem⟩ := Metric.dense_iff.mp hcd.2 ⟨x⟩ (n + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨v, hv_mem, Metric.mem_ball.mp hv_ball⟩
  choose vn hvn_D hvn_dist using hex
  have hvn_lim : Tendsto vn atTop (𝓝 ⟨x⟩) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    calc dist (vn n) ⟨x⟩ < (n + 1 : ℝ)⁻¹ := hvn_dist n
      _ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ = 1 / (N + 1 : ℝ) := (one_div _).symm
      _ < ε := hN
  refine ⟨fun n => (vn n).val, hvn_D,
    (SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.tendsto ⟨x⟩ |>.comp hvn_lim, ?_⟩
  have hsq : Tendsto (fun n => ‖vn n - ⟨x⟩‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hvn_lim).pow 2
  refine hsq.congr fun n => ?_
  rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; rfl

private lemma physFourierVecₗᵢ_scalar_eq {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    physFourierVecₗᵢ d ℂ f = physFourierₗᵢ d f := by
  have h1 := physFourierVecₗᵢ_lpSmulVec f (1 : ℂ)
  have hlp : ∀ g : Lp ℂ 2 (volume : Measure (Vec d)), lpSmulVec g (1 : ℂ) = g := fun g => by
    apply Lp.ext
    filter_upwards [lpSmulVec_coeFn_ae g (1 : ℂ)] with x hx; simpa using hx
  rwa [hlp, hlp] at h1

private lemma momOpVec_scalar_mem_iff {d : ℕ} (μ : Fin d)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) :
    φ ∈ (momOpVec d ℂ μ).toPMap.domain ↔
      MemLp (fun P : Vec d => (P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) 2 volume := by
  rw [mem_momOpVec_domain_iff, physFourierVecₗᵢ_scalar_eq]
  rfl

private lemma lpSmulVec_mem_momOpTensor_iff {d : ℕ} (μ : Fin d)
    (φ : Lp ℂ 2 (volume : Measure (Vec d))) (Ψ : FockSpace (TransversePhotonSpace d))
    (hΨ : Ψ ≠ 0) :
    lpSmulVec φ Ψ ∈ (momOpTensor d μ).toPMap.domain ↔ φ ∈ (momOpVec d ℂ μ).toPMap.domain := by
  change lpSmulVec φ Ψ ∈ (momOpVec d _ μ).toPMap.domain ↔ _
  rw [mem_momOpVec_domain_iff, momOpVec_scalar_mem_iff, physFourierVecₗᵢ_lpSmulVec]
  have hae : (fun P : Vec d => (P μ : ℂ) • (lpSmulVec (physFourierₗᵢ d φ) Ψ : Vec d → _) P) =ᵐ[volume]
      fun P : Vec d => ((P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) • Ψ := by
    filter_upwards [lpSmulVec_coeFn_ae (physFourierₗᵢ d φ) Ψ] with P hP
    rw [hP, smul_smul]
  rw [memLp_congr_ae hae]
  have hmeas_iff : AEStronglyMeasurable
        (fun P : Vec d => ((P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) • Ψ) volume ↔
      AEStronglyMeasurable (fun P : Vec d => (P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) volume := by
    have h1 : AEStronglyMeasurable (fun P : Vec d => (P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) volume :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ μ)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    exact ⟨fun _ => h1, fun h => h.smul aestronglyMeasurable_const⟩
  constructor
  · intro hm
    refine (memLp_two_iff_integrable_sq_norm (hmeas_iff.mp hm.aestronglyMeasurable)).mpr ?_
    have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hΨ_pos : 0 < ‖Ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΨ)
    refine (hint.const_mul (‖Ψ‖ ^ 2)⁻¹).congr (Eventually.of_forall fun P => ?_)
    dsimp only
    rw [norm_smul, mul_pow]
    field_simp [hΨ_pos.ne']
  · intro hm
    refine (memLp_two_iff_integrable_sq_norm (hmeas_iff.mpr hm.aestronglyMeasurable)).mpr ?_
    have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (hint.mul_const (‖Ψ‖ ^ 2)).congr (Eventually.of_forall fun P => ?_)
    dsimp only
    rw [norm_smul, mul_pow]

private lemma momOpTensor_lpSmulVec {d : ℕ} (μ : Fin d)
    (φ : (momOpVec d ℂ μ).toPMap.domain) (Ψ : FockSpace (TransversePhotonSpace d)) :
    ∃ hdom : lpSmulVec φ.1 Ψ ∈ (momOpTensor d μ).toPMap.domain,
      (momOpTensor d μ).toPMap ⟨lpSmulVec φ.1 Ψ, hdom⟩ =
        lpSmulVec ((momOpVec d ℂ μ).toPMap φ) Ψ := by
  rcases φ with ⟨φ, hφ⟩
  let E := FockSpace (TransversePhotonSpace d)
  have hdom : lpSmulVec φ Ψ ∈ (momOpTensor d μ).toPMap.domain := by
    by_cases hΨ : Ψ = 0
    · subst hΨ
      have h0 : lpSmulVec φ (0 : E) = 0 := by
        apply Lp.ext
        filter_upwards [lpSmulVec_coeFn_ae φ (0 : E),
          Lp.coeFn_zero E 2 (volume : Measure (Vec d))] with x h1 h2
        rw [h1, smul_zero, h2]; rfl
      rw [h0]; exact (momOpTensor d μ).toPMap.domain.zero_mem
    · exact (lpSmulVec_mem_momOpTensor_iff μ φ Ψ hΨ).mpr hφ
  refine ⟨hdom, ?_⟩
  apply (physFourierVecₗᵢ d E).injective
  have hdom_m1 : physFourierVecₗᵢ d E (lpSmulVec φ Ψ) ∈ (momMultOpVec d E μ).toPMap.domain := by
    rw [momMultOpVec, mem_scalarMultOpVec_domain_iff]
    exact (mem_momOpVec_domain_iff μ (lpSmulVec φ Ψ)).mp hdom
  have hdom_m2 : physFourierVecₗᵢ d ℂ φ ∈ (momMultOpVec d ℂ μ).toPMap.domain := by
    rw [momMultOpVec, mem_scalarMultOpVec_domain_iff]
    exact (mem_momOpVec_domain_iff μ φ).mp hφ
  have hc1 := conjUnitary_apply_symm_local (physFourierVecₗᵢ d E) (momMultOpVec d E μ).toPMap hdom hdom_m1
  have hc2 := conjUnitary_apply_symm_local (physFourierVecₗᵢ d ℂ) (momMultOpVec d ℂ μ).toPMap hφ hdom_m2
  change physFourierVecₗᵢ d E
    (LinearPMap.conjUnitary (physFourierVecₗᵢ d E).symm (momMultOpVec d E μ).toPMap ⟨lpSmulVec φ Ψ, hdom⟩) = _
  rw [hc1]
  rw [show physFourierVecₗᵢ d E (lpSmulVec ((momOpVec d ℂ μ).toPMap ⟨φ, hφ⟩) Ψ) =
      lpSmulVec (physFourierₗᵢ d ((momOpVec d ℂ μ).toPMap ⟨φ, hφ⟩)) Ψ from
    physFourierVecₗᵢ_lpSmulVec _ _]
  apply Lp.ext
  have hsc1 := scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
    (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨physFourierVecₗᵢ d E (lpSmulVec φ Ψ), hdom_m1⟩
  have hsc2 := scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
    (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨physFourierVecₗᵢ d ℂ φ, hdom_m2⟩
  change ((momMultOpVec d E μ).toPMap ⟨physFourierVecₗᵢ d E (lpSmulVec φ Ψ), hdom_m1⟩ : Vec d → E) =ᵐ[volume] _ at hsc1
  change ((momMultOpVec d ℂ μ).toPMap ⟨physFourierVecₗᵢ d ℂ φ, hdom_m2⟩ : Vec d → ℂ) =ᵐ[volume] _ at hsc2
  have hsc2' : ((physFourierₗᵢ d ((momOpVec d ℂ μ).toPMap ⟨φ, hφ⟩) : Vec d → ℂ)) =ᵐ[volume]
      fun P => (P μ : ℂ) • (physFourierVecₗᵢ d ℂ φ : Vec d → ℂ) P := by
    rw [← physFourierVecₗᵢ_scalar_eq]
    change (physFourierVecₗᵢ d ℂ
      (LinearPMap.conjUnitary (physFourierVecₗᵢ d ℂ).symm (momMultOpVec d ℂ μ).toPMap ⟨φ, hφ⟩) :
        Vec d → ℂ) =ᵐ[volume] _
    rw [hc2]
    exact hsc2
  have h4ae : (physFourierVecₗᵢ d E (lpSmulVec φ Ψ) : Vec d → E) =ᵐ[volume]
      fun P => (physFourierₗᵢ d φ : Vec d → ℂ) P • Ψ := by
    rw [physFourierVecₗᵢ_lpSmulVec]
    exact lpSmulVec_coeFn_ae (physFourierₗᵢ d φ) Ψ
  filter_upwards [hsc1, lpSmulVec_coeFn_ae (physFourierₗᵢ d ((momOpVec d ℂ μ).toPMap ⟨φ, hφ⟩)) Ψ,
    hsc2', h4ae] with P h1 h2 h3 h4
  rw [h1, h2, h3, h4, physFourierVecₗᵢ_scalar_eq, smul_smul, smul_eq_mul]

private lemma lpSmulVec_mem_HfTensor_form_3 (φ : Lp ℂ 2 (volume : Measure Vec3))
    (Ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    lpSmulVec φ Ψ.1 ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain :=
  (fullFieldMultOp_lpSmulVec (sharpCutoffData 1 one_pos) (0 : Fin 3) φ Ψ).1

private lemma lpSmulVec_mem_HfTensor_form_iff_3 (φ : Lp ℂ 2 (volume : Measure Vec3))
    (Ψ : PFFockSpace) (hφ : φ ≠ 0) :
    lpSmulVec φ Ψ ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain ↔
      Ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := by
  constructor
  · intro hmem
    have hdi := (directIntegralOp_form_eval_eq_integral (fun _ : Vec3 => Hf 3)
      (isMeasurableOperatorFamily_const volume (Hf 3)) (fun _ => Hf_isSemiboundedBelow_zero 3)
      ⟨lpSmulVec φ Ψ, hmem⟩).1
    have hne_set : ¬ (∀ᵐ x : Vec3 ∂volume, (φ : Vec3 → ℂ) x = 0) := fun h0 => by
      apply hφ
      apply Lp.ext
      filter_upwards [h0, Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)] with x hx hz
      rw [hx, hz]; rfl
    have hAE : ∀ᵐ x : Vec3 ∂volume, (φ : Vec3 → ℂ) x • Ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := by
      filter_upwards [hdi, lpSmulVec_coeFn_ae φ Ψ] with x hx hlp
      rwa [hlp] at hx
    by_contra hnot
    apply hne_set
    filter_upwards [hAE] with x hx
    by_contra hφx
    apply hnot
    have hsm := ((Hf 3).form (Hf_bddBelow 3)).domain.smul_mem ((φ : Vec3 → ℂ) x)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ hφx, one_smul] at hsm
  · intro hΨ
    exact lpSmulVec_mem_HfTensor_form_3 φ ⟨Ψ, hΨ⟩

private lemma HfTensor_form_eval_lpSmulVec_3 (φ : Lp ℂ 2 (volume : Measure Vec3))
    (Ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨lpSmulVec φ Ψ.1, lpSmulVec_mem_HfTensor_form_3 φ Ψ⟩ =
      ‖φ‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval Ψ := by
  classical
  have hdi := directIntegralOp_form_eval_eq_integral (fun _ : Vec3 => Hf 3)
    (isMeasurableOperatorFamily_const volume (Hf 3)) (fun _ => Hf_isSemiboundedBelow_zero 3)
    ⟨lpSmulVec φ Ψ.1, lpSmulVec_mem_HfTensor_form_3 φ Ψ⟩
  have hev : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨lpSmulVec φ Ψ.1, lpSmulVec_mem_HfTensor_form_3 φ Ψ⟩ =
      ∫ x : Vec3, if h : (lpSmulVec φ Ψ.1 : Vec3 → PFFockSpace) x ∈ ((Hf 3).form (Hf_bddBelow 3)).domain
        then ((Hf 3).form (Hf_bddBelow 3)).eval ⟨(lpSmulVec φ Ψ.1 : Vec3 → PFFockSpace) x, h⟩
        else 0 := hdi.2
  rw [hev]
  have hcongr : (fun x : Vec3 =>
      if h : (lpSmulVec φ Ψ.1 : Vec3 → PFFockSpace) x ∈ ((Hf 3).form (Hf_bddBelow 3)).domain
        then ((Hf 3).form (Hf_bddBelow 3)).eval ⟨(lpSmulVec φ Ψ.1 : Vec3 → PFFockSpace) x, h⟩
        else 0) =ᵐ[volume]
      fun x : Vec3 => ‖(φ : Vec3 → ℂ) x‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval Ψ := by
    filter_upwards [hdi.1, lpSmulVec_coeFn_ae φ Ψ.1] with x hdx hlp
    rw [dite_eq_left hdx]
    have hsub : (⟨(lpSmulVec φ Ψ.1 : Vec3 → PFFockSpace) x, hdx⟩ : ((Hf 3).form (Hf_bddBelow 3)).domain) =
        (φ : Vec3 → ℂ) x • Ψ := Subtype.ext hlp
    rw [hsub]
    let qf := ((Hf 3).form (Hf_bddBelow 3)).toSesq
    have hsc : qf ((φ : Vec3 → ℂ) x • Ψ) ((φ : Vec3 → ℂ) x • Ψ) =
        ((‖(φ : Vec3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) * qf Ψ Ψ := by
      have h1 : qf ((φ : Vec3 → ℂ) x • Ψ) ((φ : Vec3 → ℂ) x • Ψ) =
          (φ : Vec3 → ℂ) x * qf ((φ : Vec3 → ℂ) x • Ψ) Ψ :=
        (qf ((φ : Vec3 → ℂ) x • Ψ)).map_smul ((φ : Vec3 → ℂ) x) Ψ
      have h2 : qf ((φ : Vec3 → ℂ) x • Ψ) Ψ = starRingEnd ℂ ((φ : Vec3 → ℂ) x) * qf Ψ Ψ := by
        rw [qf.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      rw [h1, h2, ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
    change (qf ((φ : Vec3 → ℂ) x • Ψ) ((φ : Vec3 → ℂ) x • Ψ)).re = _
    rw [hsc, Complex.re_ofReal_mul]
    rfl
  rw [integral_congr_ae hcongr, integral_mul_const, ← DirectIntegral.norm_sq_eq_integral]

private def scalarMomDomain (d : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Vec d))) :=
  ⨅ μ : Fin d, (momOpVec d ℂ μ).toPMap.domain

private def scalarMomMap (d : ℕ) (μ : Fin d) :
    scalarMomDomain d →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) where
  toFun φ := (momOpVec d ℂ μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩
  map_add' φ₁ φ₂ := linearPMap_map_add_of_eq (momOpVec d ℂ μ).toPMap (Submodule.coe_add φ₁ φ₂)
    ((mem_iInf_submodule _ _).mp φ₁.2 μ) ((mem_iInf_submodule _ _).mp φ₂.2 μ)
    ((mem_iInf_submodule _ _).mp (φ₁ + φ₂).2 μ)
  map_smul' c φ := linearPMap_map_smul_of_eq (momOpVec d ℂ μ).toPMap c (Submodule.coe_smul c φ)
    ((mem_iInf_submodule _ _).mp φ.2 μ) ((mem_iInf_submodule _ _).mp (c • φ).2 μ)

private def scalarMomSqSesq (d : ℕ) :
    scalarMomDomain d →ₗ⋆[ℂ] scalarMomDomain d →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun := fun ψ => ∑ μ : Fin d, ⟪scalarMomMap d μ φ, scalarMomMap d μ ψ⟫_ℂ
      map_add' := fun ψ₁ ψ₂ => by
        simp only [map_add, inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        simp only [map_smul, inner_smul_right, ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply] }
  map_add' φ₁ φ₂ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left,
      Finset.sum_add_distrib]
  map_smul' c φ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, inner_smul_left,
      ← Finset.mul_sum, smul_eq_mul]

/-- Closed sum-of-squares form `∑_μ ‖(-i ∂_μ) φ‖²` on `⨅ μ, D(momOpVec d ℂ μ)`. -/
private def scalarMomSqForm (d : ℕ) : SemiboundedForm (Lp ℂ 2 (volume : Measure (Vec d))) where
  domain := scalarMomDomain d
  toSesq := scalarMomSqSesq d
  isHermitian := fun φ ψ => by
    change starRingEnd ℂ (∑ μ : Fin d, ⟪scalarMomMap d μ φ, scalarMomMap d μ ψ⟫_ℂ) = _
    simp only [map_sum, inner_conj_symm]; rfl
  bddBelow := ⟨0, fun φ => by
    rw [zero_mul]
    change 0 ≤ (∑ μ : Fin d, ⟪scalarMomMap d μ φ, scalarMomMap d μ φ⟫_ℂ).re
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun μ _ => ?_
    have hsq : (⟪scalarMomMap d μ φ, scalarMomMap d μ φ⟫_ℂ).re = ‖scalarMomMap d μ φ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]; exact sq_nonneg _⟩

private lemma scalarMomSqForm_eval_map {d : ℕ} (φ : (scalarMomSqForm d).domain) :
    (scalarMomSqForm d).eval φ = ∑ μ : Fin d, ‖scalarMomMap d μ φ‖ ^ 2 := by
  change (∑ μ : Fin d, ⟪scalarMomMap d μ φ, scalarMomMap d μ φ⟫_ℂ).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

private lemma scalarMomSqForm_eval {d : ℕ} (φ : (scalarMomSqForm d).domain) :
    (scalarMomSqForm d).eval φ =
      ∑ μ : Fin d, ‖(momOpVec d ℂ μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩‖ ^ 2 :=
  scalarMomSqForm_eval_map φ

private lemma scalarMomSqForm_isClosed (d : ℕ) : (scalarMomSqForm d).IsClosed := by
  have hγ : (scalarMomSqForm d).IsCoerciveShift 1 := fun φ => by
    rw [scalarMomSqForm_eval_map, one_mul]
    linarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => sq_nonneg ‖scalarMomMap d μ φ‖]
  refine ⟨1, hγ, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hH_c := (SemiboundedForm.FormSpace.toHilbert (scalarMomSqForm d) 1 hγ).uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hH_c
  have hμ_c : ∀ μ : Fin d, CauchySeq (fun n => scalarMomMap d μ (u n).val) := fun μ => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    rw [← (scalarMomMap d μ).map_sub (u m).val (u n).val]
    have hsq : ‖scalarMomMap d μ ((u m).val - (u n).val)‖ ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq (u m - u n), scalarMomSqForm_eval_map, one_mul]
      have h1 : ‖scalarMomMap d μ ((u m).val - (u n).val)‖ ^ 2 ≤
          ∑ ν : Fin d, ‖scalarMomMap d ν ((u m).val - (u n).val)‖ ^ 2 :=
        Finset.single_le_sum (f := fun ν : Fin d => ‖scalarMomMap d ν ((u m).val - (u n).val)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      have hsub_val : (u m - u n).val = (u m).val - (u n).val := rfl
      rw [hsub_val]
      linarith [sq_nonneg ‖(((u m).val - (u n).val : (scalarMomSqForm d).domain) :
        Lp ℂ 2 (volume : Measure (Vec d)))‖]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans_lt hd
  choose y hy using fun μ => cauchySeq_tendsto_of_complete (hμ_c μ)
  have hx_mem : ∀ μ : Fin d, ∃ hm : x ∈ (momOpVec d ℂ μ).toPMap.domain,
      (momOpVec d ℂ μ).toPMap ⟨x, hm⟩ = y μ := fun μ => by
    have hgr : (x, y μ) ∈ ((momOpVec d ℂ μ).toPMap.graph : Set _) := by
      rw [← (momOpVec d ℂ μ).isClosed.closure_eq]
      exact mem_closure_of_tendsto (hx.prodMk_nhds (hy μ)) (Eventually.of_forall fun n =>
        (momOpVec d ℂ μ).toPMap.mem_graph ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    dsimp only at hw1 hw2
    have hm : x ∈ (momOpVec d ℂ μ).toPMap.domain := by rw [← hw1]; exact w.2
    refine ⟨hm, ?_⟩
    have hsub : (⟨x, hm⟩ : (momOpVec d ℂ μ).toPMap.domain) = w := Subtype.ext hw1.symm
    rw [hsub, hw2]
  have hx_dom : x ∈ (scalarMomSqForm d).domain := (mem_iInf_submodule _ _).mpr fun μ => (hx_mem μ).1
  refine ⟨⟨⟨x, hx_dom⟩⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun n => ‖u n - ⟨⟨x, hx_dom⟩⟩‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖u n - ⟨⟨x, hx_dom⟩⟩‖ ^ 2 =
        (∑ μ : Fin d, ‖scalarMomMap d μ (u n).val - y μ‖ ^ 2) +
        ‖((u n).val : Lp ℂ 2 (volume : Measure (Vec d))) - x‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, scalarMomSqForm_eval_map, one_mul]
      refine congrArg (· + _) (Finset.sum_congr rfl fun μ _ => ?_)
      have hsub : scalarMomMap d μ ((u n - ⟨⟨x, hx_dom⟩⟩).val) =
          scalarMomMap d μ (u n).val - scalarMomMap d μ ⟨x, hx_dom⟩ :=
        (scalarMomMap d μ).map_sub (u n).val ⟨x, hx_dom⟩
      have hval : scalarMomMap d μ ⟨x, hx_dom⟩ = y μ := (hx_mem μ).2
      rw [hsub, hval]
    simp_rw [heq]
    have h1 : Tendsto (fun n => ∑ μ : Fin d, ‖scalarMomMap d μ (u n).val - y μ‖ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun μ _ =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hy μ)).pow 2
    have h2 : Tendsto (fun n => ‖((u n).val : Lp ℂ 2 (volume : Measure (Vec d))) - x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
    simpa using h1.add h2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt

private lemma norm_momOpVec_scalar_sq_eq {d : ℕ} (μ : Fin d) (φ : (momOpVec d ℂ μ).toPMap.domain) :
    ‖(momOpVec d ℂ μ).toPMap φ‖ ^ 2 =
      ∫ P : Vec d, (P μ) ^ 2 * ‖(physFourierₗᵢ d φ.1 : Vec d → ℂ) P‖ ^ 2 ∂volume := by
  rcases φ with ⟨φ, hφ⟩
  have hdom_m : physFourierVecₗᵢ d ℂ φ ∈ (momMultOpVec d ℂ μ).toPMap.domain := by
    rw [momMultOpVec, mem_scalarMultOpVec_domain_iff]
    exact (mem_momOpVec_domain_iff μ φ).mp hφ
  have hc := conjUnitary_apply_symm_local (physFourierVecₗᵢ d ℂ) (momMultOpVec d ℂ μ).toPMap hφ hdom_m
  rw [← (physFourierVecₗᵢ d ℂ).norm_map]
  change ‖physFourierVecₗᵢ d ℂ (LinearPMap.conjUnitary (physFourierVecₗᵢ d ℂ).symm (momMultOpVec d ℂ μ).toPMap ⟨φ, hφ⟩)‖ ^ 2 = _
  rw [hc, DirectIntegral.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  have hsc := scalarMultOpVec_coeFn_ae (m := fun P : Vec d => P μ)
    (PiLp.continuous_apply 2 _ μ).aestronglyMeasurable ⟨physFourierVecₗᵢ d ℂ φ, hdom_m⟩
  change ((momMultOpVec d ℂ μ).toPMap ⟨physFourierVecₗᵢ d ℂ φ, hdom_m⟩ : Vec d → ℂ) =ᵐ[volume] _ at hsc
  filter_upwards [hsc] with P hP
  rw [hP, physFourierVecₗᵢ_scalar_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact equality `(negLaplacian d).form = scalarMomSqForm d`. -/
private lemma negLaplacian_form_eq_scalarMomSqForm (d : ℕ) :
    (negLaplacian d).form (negLaplacian_bddBelow d) = scalarMomSqForm d := by
  have hle : (negLaplacian d).toPMap.domain ≤ (scalarMomSqForm d).domain := by
    intro φ hφ
    rw [mem_negLaplacian_domain_iff] at hφ
    change φ ∈ ⨅ μ : Fin d, (momOpVec d ℂ μ).toPMap.domain
    rw [mem_iInf_submodule]
    intro μ
    rw [momOpVec_scalar_mem_iff]
    have hmeas : AEStronglyMeasurable (fun P : Vec d => (P μ : ℂ) * (physFourierₗᵢ d φ : Vec d → ℂ) P) volume :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ μ)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    refine (hφ.norm.add (Lp.memLp (physFourierₗᵢ d φ)).norm).mono' hmeas (Eventually.of_forall fun P => ?_)
    simp only [Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P‖)]
    have h1 : |P μ| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P μ
    have h2 : ‖P‖ ≤ ‖P‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖P‖ - 1 / 2)]
    have h3 : |P μ| ≤ ‖P‖ ^ 2 + 1 := h1.trans h2
    nlinarith [norm_nonneg ((physFourierₗᵢ d φ : Vec d → ℂ) P)]
  have hcore_q : (scalarMomSqForm d).HasFormCore (negLaplacian d).toPMap.domain := by
    have hγ : (scalarMomSqForm d).IsCoerciveShift 1 := fun φ => by
      rw [scalarMomSqForm_eval, one_mul]
      linarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) =>
        sq_nonneg ‖(momOpVec d ℂ μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩‖]
    rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
    refine ⟨hle, Metric.dense_iff.mpr fun x ε hε => ?_⟩
    let g : Lp ℂ 2 (volume : Measure (Vec d)) := physFourierₗᵢ d x.val.1
    let cut : ℕ → Lp ℂ 2 (volume : Measure (Vec d)) := fun n =>
      let s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}
      have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
      ((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g)
    have hcut_ae : ∀ n, (cut n : Vec d → ℂ) =ᵐ[volume]
        ({P : Vec d | ‖P‖ ≤ (n : ℝ)}).indicator (g : Vec d → ℂ) := fun n =>
      ((Lp.memLp g).indicator (isClosed_le continuous_norm continuous_const).measurableSet.nullMeasurableSet).coeFn_toLp
    let φn : ℕ → Lp ℂ 2 (volume : Measure (Vec d)) := fun n => (physFourierₗᵢ d).symm (cut n)
    have hφn_dom : ∀ n, φn n ∈ (negLaplacian d).toPMap.domain := fun n => by
      rw [mem_negLaplacian_domain_iff]
      have hF : physFourierₗᵢ d (φn n) = cut n := (physFourierₗᵢ d).apply_symm_apply _
      rw [hF]
      have hmeas : AEStronglyMeasurable (fun P : Vec d => ((‖P‖ ^ 2 : ℝ) : ℂ) * (cut n : Vec d → ℂ) P) volume :=
        (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
      refine ((Lp.memLp g).norm.const_mul ((n : ℝ) ^ 2)).mono' hmeas ?_
      filter_upwards [hcut_ae n] with P hP
      rw [hP, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hleP : ‖P‖ ≤ (n : ℝ)
      · rw [Set.indicator_of_mem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hleP 2) (norm_nonneg _)
      · rw [Set.indicator_of_notMem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP, norm_zero, mul_zero]; positivity
    have hlim_L2 : Tendsto (fun n => ‖φn n - x.val.1‖ ^ 2) atTop (𝓝 0) := by
      let t : ℕ → Set (Vec d) := fun n => {P : Vec d | (n : ℝ) < ‖P‖}
      have ht_meas : ∀ n, MeasurableSet (t n) := fun n =>
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have heq : ∀ n, ‖φn n - x.val.1‖ ^ 2 =
          ∫ P : Vec d, (t n).indicator (fun P : Vec d => ‖(g : Vec d → ℂ) P‖ ^ 2) P ∂volume := fun n => by
        have hF : physFourierₗᵢ d (φn n - x.val.1) = cut n - g := by
          rw [map_sub]; exact congrArg (· - g) ((physFourierₗᵢ d).apply_symm_apply _)
        rw [← (physFourierₗᵢ d).norm_map, hF, DirectIntegral.norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (cut n) g, hcut_ae n] with P h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hleP : ‖P‖ ≤ (n : ℝ)
        · have hnot : P ∉ t n := not_lt.mpr hleP
          rw [Set.indicator_of_mem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP,
            Set.indicator_of_notMem hnot, sub_self, norm_zero, zero_pow two_ne_zero]
        · have hmem : P ∈ t n := lt_of_not_ge hleP
          rw [Set.indicator_of_notMem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP,
            Set.indicator_of_mem hmem, zero_sub, norm_neg]
      simp_rw [heq]
      have hmeas_F : ∀ n, AEStronglyMeasurable
          (fun P : Vec d => (t n).indicator (fun P : Vec d => ‖(g : Vec d → ℂ) P‖ ^ 2) P) volume := fun n =>
        (((Lp.aestronglyMeasurable g).norm.pow 2).congr (Eventually.of_forall fun _ => rfl)).indicator (ht_meas n)
      have h0 := tendsto_integral_of_dominated_convergence
        (F := fun n P => (t n).indicator (fun P : Vec d => ‖(g : Vec d → ℂ) P‖ ^ 2) P)
        (fun P : Vec d => ‖(g : Vec d → ℂ) P‖ ^ 2)
        hmeas_F
        (Lp.memLp g).norm.integrable_sq
        (fun n => Eventually.of_forall fun P => by
          by_cases hP : P ∈ t n
          · rw [Set.indicator_of_mem hP, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hP, norm_zero]; exact sq_nonneg _)
        (Eventually.of_forall fun P => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖P‖)] with n hn
          have hnot : P ∉ t n := not_lt.mpr ((Nat.le_ceil ‖P‖).trans (by exact_mod_cast hn))
          rw [Set.indicator_of_notMem hnot])
      simpa using h0
    have hlim_mom : ∀ μ : Fin d,
        Tendsto (fun n => ‖(momOpVec d ℂ μ).toPMap
          ⟨φn n - x.val.1, (mem_iInf_submodule _ _).mp (Submodule.sub_mem _ (hle (hφn_dom n)) x.val.2) μ⟩‖ ^ 2)
          atTop (𝓝 0) := fun μ => by
      let t : ℕ → Set (Vec d) := fun n => {P : Vec d | (n : ℝ) < ‖P‖}
      have ht_meas : ∀ n, MeasurableSet (t n) := fun n =>
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have hm_int : Integrable (fun P : Vec d => (P μ) ^ 2 * ‖(g : Vec d → ℂ) P‖ ^ 2) volume := by
        have hmem := (momOpVec_scalar_mem_iff μ x.val.1).mp ((mem_iInf_submodule _ _).mp x.val.2 μ)
        refine hmem.norm.integrable_sq.congr (Eventually.of_forall fun P => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have heq : ∀ n, ‖(momOpVec d ℂ μ).toPMap
            ⟨φn n - x.val.1, (mem_iInf_submodule _ _).mp (Submodule.sub_mem _ (hle (hφn_dom n)) x.val.2) μ⟩‖ ^ 2 =
          ∫ P : Vec d, (t n).indicator (fun P : Vec d => (P μ) ^ 2 * ‖(g : Vec d → ℂ) P‖ ^ 2) P ∂volume := fun n => by
        rw [norm_momOpVec_scalar_sq_eq]
        have hF : physFourierₗᵢ d (φn n - x.val.1) = cut n - g := by
          rw [map_sub]; exact congrArg (· - g) ((physFourierₗᵢ d).apply_symm_apply _)
        rw [hF]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (cut n) g, hcut_ae n] with P h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hleP : ‖P‖ ≤ (n : ℝ)
        · have hnot : P ∉ t n := not_lt.mpr hleP
          rw [Set.indicator_of_mem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP,
            Set.indicator_of_notMem hnot, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        · have hmem : P ∈ t n := lt_of_not_ge hleP
          rw [Set.indicator_of_notMem (s := {P : Vec d | ‖P‖ ≤ (n : ℝ)}) hleP,
            Set.indicator_of_mem hmem, zero_sub, norm_neg]
      simp_rw [heq]
      have hmeas_F : ∀ n, AEStronglyMeasurable
          (fun P : Vec d => (t n).indicator (fun P : Vec d => (P μ) ^ 2 * ‖(g : Vec d → ℂ) P‖ ^ 2) P) volume := fun n =>
        (((((PiLp.continuous_apply 2 _ μ).pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g).norm.pow 2)).congr (Eventually.of_forall fun _ => rfl))).indicator (ht_meas n)
      have h0 := tendsto_integral_of_dominated_convergence
        (F := fun n P => (t n).indicator (fun P : Vec d => (P μ) ^ 2 * ‖(g : Vec d → ℂ) P‖ ^ 2) P)
        (fun P : Vec d => (P μ) ^ 2 * ‖(g : Vec d → ℂ) P‖ ^ 2)
        hmeas_F
        hm_int
        (fun n => Eventually.of_forall fun P => by
          by_cases hP : P ∈ t n
          · rw [Set.indicator_of_mem hP, Real.norm_of_nonneg (by positivity)]
          · rw [Set.indicator_of_notMem hP, norm_zero]; positivity)
        (Eventually.of_forall fun P => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖P‖)] with n hn
          have hnot : P ∉ t n := not_lt.mpr ((Nat.le_ceil ‖P‖).trans (by exact_mod_cast hn))
          rw [Set.indicator_of_notMem hnot])
      simpa using h0
    have htot : Tendsto (fun n =>
        ‖(⟨⟨φn n, hle (hφn_dom n)⟩⟩ : SemiboundedForm.FormSpace (scalarMomSqForm d) 1 hγ) - x‖ ^ 2)
        atTop (𝓝 0) := by
      have heq : ∀ n,
          ‖(⟨⟨φn n, hle (hφn_dom n)⟩⟩ : SemiboundedForm.FormSpace (scalarMomSqForm d) 1 hγ) - x‖ ^ 2 =
            (∑ μ : Fin d, ‖(momOpVec d ℂ μ).toPMap
              ⟨φn n - x.val.1, (mem_iInf_submodule _ _).mp (Submodule.sub_mem _ (hle (hφn_dom n)) x.val.2) μ⟩‖ ^ 2) +
            ‖φn n - x.val.1‖ ^ 2 := fun n => by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, scalarMomSqForm_eval, one_mul]; rfl
      simp_rw [heq]
      simpa using (tendsto_finsetSum Finset.univ fun μ _ => hlim_mom μ).add hlim_L2
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp htot (ε ^ 2) (sq_pos_of_pos hε)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
    refine ⟨⟨⟨φn n, hle (hφn_dom n)⟩⟩, ?_, hφn_dom n⟩
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg ((⟨⟨φn n, hle (hφn_dom n)⟩⟩ :
      SemiboundedForm.FormSpace (scalarMomSqForm d) 1 hγ) - x)]
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((negLaplacian d).form_isClosed (negLaplacian_bddBelow d))
    (scalarMomSqForm_isClosed d)
    ((negLaplacian d).form_hasFormCore_domain (negLaplacian_bddBelow d))
    hcore_q fun φ => ?_
  rw [(negLaplacian d).form_eval_domain (negLaplacian_bddBelow d) φ, scalarMomSqForm_eval]
  simp_rw [norm_momOpVec_scalar_sq_eq]
  have hint_μ : ∀ μ : Fin d,
      Integrable (fun P : Vec d => (P μ) ^ 2 * ‖(physFourierₗᵢ d φ.1 : Vec d → ℂ) P‖ ^ 2) volume := fun μ => by
    have hm := (momOpVec_scalar_mem_iff μ φ.1).mp ((mem_iInf_submodule _ _).mp (hle φ.2) μ)
    refine hm.norm.integrable_sq.congr (Eventually.of_forall fun P => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  rw [← (physFourierₗᵢ d).inner_map_map, L2.inner_def]
  have hcongr : (fun P : Vec d =>
      ⟪(physFourierₗᵢ d φ.1 : Vec d → ℂ) P, (physFourierₗᵢ d ((negLaplacian d).toPMap φ) : Vec d → ℂ) P⟫_ℂ) =ᵐ[volume]
      fun P : Vec d => ((∑ μ : Fin d, (P μ) ^ 2 * ‖(physFourierₗᵢ d φ.1 : Vec d → ℂ) P‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [physFourierₗᵢ_negLaplacian_ae φ] with P hP
    rw [hP, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_re]

/-- Quantitative upper bound on `(pfFullForm c e Λ).eval Δ + ‖Δ‖²` in terms of
electron momentum `‖(-i ∂_μ ⊗ I) Δ‖²`, free field energy `q_{H_f}[Δ]`, and `‖Δ‖²`. -/
private lemma pfFullForm_eval_le_mom_add_Hf (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (Δ : (pfFullForm c e Λ hc hΛ).domain) (hΔ : Δ.1 ∈ fullFormDomain 3) :
    let K_H : ℝ := 2 * (-e) ^ 2 * ∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2
    let K_0 : ℝ := 2 * (-e) ^ 2 * ∑ μ : Fin 3, 2 * ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2
    (pfFullForm c e Λ hc hΛ).eval Δ + ‖Δ.1‖ ^ 2 ≤
      c * (∑ μ : Fin 3, ‖(momOpTensor 3 μ).toPMap ⟨Δ.1, (mem_iInf_submodule _ _).mp hΔ.1 μ⟩‖ ^ 2) +
      (1 + (c / 2) * K_H) * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ +
      (1 + (c / 2) * K_0) * ‖Δ.1‖ ^ 2 := by
  intro K_H K_0
  have hfe : (pfFullForm c e Λ hc hΛ).eval Δ =
      (c / 2) * ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨Δ.1, hΔ⟩‖ ^ 2 +
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ := by
    have h := fullForm_eval (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos Δ
    rw [one_pow, one_mul] at h
    exact h
  rw [hfe]
  have hA_sum : 2 * (-e) ^ 2 * ∑ μ : Fin 3, ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2 ≤
      K_H * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ + K_0 * ‖Δ.1‖ ^ 2 := by
    have hsum : ∑ μ : Fin 3, ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2 ≤
        (∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2) *
          ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ +
        (∑ μ : Fin 3, 2 * ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2) * ‖Δ.1‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ =>
        norm_fullFieldMultOp_sq_le_HfTensor_form (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * (-e) ^ 2)
    have hr : 2 * (-e) ^ 2 *
        ((∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2) *
          ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ +
        (∑ μ : Fin 3, 2 * ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2) * ‖Δ.1‖ ^ 2) =
        K_H * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Δ.1, hΔ.2⟩ +
        K_0 * ‖Δ.1‖ ^ 2 := by dsimp only [K_H, K_0]; ring
    exact hm.trans_eq hr
  have hkin : ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨Δ.1, hΔ⟩‖ ^ 2 ≤
      2 * (∑ μ : Fin 3, ‖(momOpTensor 3 μ).toPMap ⟨Δ.1, (mem_iInf_submodule _ _).mp hΔ.1 μ⟩‖ ^ 2) +
      2 * (-e) ^ 2 * ∑ μ : Fin 3, ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2 := by
    have hstep : ∀ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨Δ.1, hΔ⟩‖ ^ 2 ≤
        2 * ‖(momOpTensor 3 μ).toPMap ⟨Δ.1, (mem_iInf_submodule _ _).mp hΔ.1 μ⟩‖ ^ 2 +
        2 * (-e) ^ 2 * ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2 := fun μ => by
      let pμ := (momOpTensor 3 μ).toPMap ⟨Δ.1, (mem_iInf_submodule _ _).mp hΔ.1 μ⟩
      let aμ := ((-e : ℝ) : ℂ) • fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩
      change ‖pμ - aμ‖ ^ 2 ≤ 2 * ‖pμ‖ ^ 2 + 2 * (-e) ^ 2 * ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2
      have htri : ‖pμ - aμ‖ ≤ ‖pμ‖ + ‖aμ‖ := norm_sub_le _ _
      have hsq : ‖pμ - aμ‖ ^ 2 ≤ 2 * ‖pμ‖ ^ 2 + 2 * ‖aμ‖ ^ 2 := by
        nlinarith [sq_nonneg (‖pμ‖ - ‖aμ‖), norm_nonneg (pμ - aμ)]
      simpa only [pμ, aμ, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using hsq
    calc ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨Δ.1, hΔ⟩‖ ^ 2
        ≤ ∑ μ : Fin 3, (2 * ‖(momOpTensor 3 μ).toPMap ⟨Δ.1, (mem_iInf_submodule _ _).mp hΔ.1 μ⟩‖ ^ 2 +
            2 * (-e) ^ 2 * ‖fullFieldMultOp (sharpCutoffData Λ hΛ) μ ⟨Δ.1, hΔ.2⟩‖ ^ 2) :=
          Finset.sum_le_sum fun μ _ => hstep μ
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left (hkin.trans (add_le_add le_rfl hA_sum)) (by positivity : 0 ≤ c / 2)
  linarith

private lemma lpSmulVec_sub_lpSmulVec (φ₁ φ₂ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ₁ Ψ₂ : PFFockSpace) :
    lpSmulVec φ₁ Ψ₁ - lpSmulVec φ₂ Ψ₂ =
      lpSmulVec (φ₁ - φ₂) Ψ₁ + lpSmulVec φ₂ (Ψ₁ - Ψ₂) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (lpSmulVec φ₁ Ψ₁) (lpSmulVec φ₂ Ψ₂),
    Lp.coeFn_add (lpSmulVec (φ₁ - φ₂) Ψ₁) (lpSmulVec φ₂ (Ψ₁ - Ψ₂)),
    lpSmulVec_coeFn_ae φ₁ Ψ₁, lpSmulVec_coeFn_ae φ₂ Ψ₂,
    lpSmulVec_coeFn_ae (φ₁ - φ₂) Ψ₁, lpSmulVec_coeFn_ae φ₂ (Ψ₁ - Ψ₂),
    Lp.coeFn_sub φ₁ φ₂] with x h1 h2 h3 h4 h5 h6 h7
  calc ((lpSmulVec φ₁ Ψ₁ - lpSmulVec φ₂ Ψ₂ : PFFullHilbert) : Vec3 → PFFockSpace) x
      = (lpSmulVec φ₁ Ψ₁ : Vec3 → PFFockSpace) x - (lpSmulVec φ₂ Ψ₂ : Vec3 → PFFockSpace) x := h1
    _ = (φ₁ : Vec3 → ℂ) x • Ψ₁ - (φ₂ : Vec3 → ℂ) x • Ψ₂ := by rw [h3, h4]
    _ = ((φ₁ : Vec3 → ℂ) x - (φ₂ : Vec3 → ℂ) x) • Ψ₁ + (φ₂ : Vec3 → ℂ) x • (Ψ₁ - Ψ₂) := by
          rw [sub_smul, smul_sub]; abel
    _ = ((φ₁ - φ₂ : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) x • Ψ₁ + (φ₂ : Vec3 → ℂ) x • (Ψ₁ - Ψ₂) := by
          rw [h7]; rfl
    _ = (lpSmulVec (φ₁ - φ₂) Ψ₁ : Vec3 → PFFockSpace) x + (lpSmulVec φ₂ (Ψ₁ - Ψ₂) : Vec3 → PFFockSpace) x := by
          rw [h5, h6]
    _ = ((lpSmulVec (φ₁ - φ₂) Ψ₁ + lpSmulVec φ₂ (Ψ₁ - Ψ₂) : PFFullHilbert) : Vec3 → PFFockSpace) x := h2.symm

private lemma prodState_mom_tendsto_zero
    {φ_dom : (scalarMomSqForm 3).domain} {Ψ_dom : ((Hf 3).form (Hf_bddBelow 3)).domain}
    {φt : ℕ → (scalarMomSqForm 3).domain} {Ψt : ℕ → ((Hf 3).form (Hf_bddBelow 3)).domain}
    (hΨt_L2 : Tendsto (fun n => ‖(Ψt n).1 - Ψ_dom.1‖) atTop (𝓝 0))
    (hΨt_norm_lim : Tendsto (fun n => ‖(Ψt n).1‖) atTop (𝓝 ‖Ψ_dom.1‖))
    (hφt_mom : ∀ μ : Fin 3, Tendsto (fun n => ‖scalarMomMap 3 μ (φt n - φ_dom)‖ ^ 2) atTop (𝓝 0))
    (hmem_fd_diff : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1 ∈ fullFormDomain 3)
    (μ : Fin 3) :
    Tendsto (fun n => ‖(momOpTensor 3 μ).toPMap ⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1,
      (mem_iInf_submodule _ _).mp (hmem_fd_diff n).1 μ⟩‖ ^ 2) atTop (𝓝 0) := by
  have hup : Tendsto (fun n =>
      2 * (‖scalarMomMap 3 μ (φt n - φ_dom)‖ ^ 2 * ‖(Ψt n).1‖ ^ 2) +
      2 * (‖scalarMomMap 3 μ φ_dom‖ ^ 2 * ‖(Ψt n).1 - Ψ_dom.1‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((hφt_mom μ).mul (hΨt_norm_lim.pow 2)).const_mul 2).add
      ((tendsto_const_nhds.mul (hΨt_L2.pow 2)).const_mul 2)
  refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hup
  have h1 := momOpTensor_lpSmulVec μ ⟨(φt n).1 - φ_dom.1, (mem_iInf_submodule _ _).mp (φt n - φ_dom).2 μ⟩ (Ψt n).1
  have h2 := momOpTensor_lpSmulVec μ ⟨φ_dom.1, (mem_iInf_submodule _ _).mp φ_dom.2 μ⟩ ((Ψt n).1 - Ψ_dom.1)
  have hadd := (momOpTensor 3 μ).toPMap.map_add ⟨_, h1.1⟩ ⟨_, h2.1⟩
  have hsub_eq : (⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1,
        (mem_iInf_submodule _ _).mp (hmem_fd_diff n).1 μ⟩ :
        (momOpTensor 3 μ).toPMap.domain) =
      ⟨_, h1.1⟩ + ⟨_, h2.1⟩ := Subtype.ext (lpSmulVec_sub_lpSmulVec (φt n).1 φ_dom.1 (Ψt n).1 Ψ_dom.1)
  rw [hsub_eq, hadd, h1.2, h2.2]
  let v1 := lpSmulVec (scalarMomMap 3 μ (φt n - φ_dom)) (Ψt n).1
  let v2 := lpSmulVec (scalarMomMap 3 μ φ_dom) ((Ψt n).1 - Ψ_dom.1)
  change ‖v1 + v2‖ ^ 2 ≤ _
  have htr := norm_add_le v1 v2
  have hsq : ‖v1 + v2‖ ^ 2 ≤ 2 * ‖v1‖ ^ 2 + 2 * ‖v2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v1‖ - ‖v2‖), norm_nonneg (v1 + v2)]
  simpa only [v1, v2, norm_lpSmulVec, mul_pow] using hsq

private lemma prodState_Hf_tendsto_zero
    {φ_dom : (scalarMomSqForm 3).domain} {Ψ_dom : ((Hf 3).form (Hf_bddBelow 3)).domain}
    {φt : ℕ → (scalarMomSqForm 3).domain} {Ψt : ℕ → ((Hf 3).form (Hf_bddBelow 3)).domain}
    (hφt_L2 : Tendsto (fun n => ‖(φt n).1 - φ_dom.1‖) atTop (𝓝 0))
    (hΨt_Hf_diff : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n - Ψ_dom)) atTop (𝓝 0))
    (hΨt_Hf_eval : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n)) atTop
      (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval Ψ_dom)))
    (hmem_fd_diff : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1 ∈ fullFormDomain 3) :
    Tendsto (fun n =>
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
        ⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1, (hmem_fd_diff n).2⟩) atTop (𝓝 0) := by
  have hup : Tendsto (fun n =>
      2 * (‖(φt n).1 - φ_dom.1‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n)) +
      2 * (‖φ_dom.1‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n - Ψ_dom))) atTop (𝓝 0) := by
    simpa using (((hφt_L2.pow 2).mul hΨt_Hf_eval).const_mul 2).add
      ((tendsto_const_nhds.mul hΨt_Hf_diff).const_mul 2)
  refine squeeze_zero (fun _ => HfTensor_form_eval_nonneg _) (fun n => ?_) hup
  let x1 : ((HfTensor 3).form (HfTensor_bddBelow 3)).domain :=
    ⟨lpSmulVec ((φt n).1 - φ_dom.1) (Ψt n).1, lpSmulVec_mem_HfTensor_form_3 ((φt n).1 - φ_dom.1) (Ψt n)⟩
  let x2 : ((HfTensor 3).form (HfTensor_bddBelow 3)).domain :=
    ⟨lpSmulVec φ_dom.1 (Ψt n - Ψ_dom).1, lpSmulVec_mem_HfTensor_form_3 φ_dom.1 (Ψt n - Ψ_dom)⟩
  have hsub_eq : (⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1, (hmem_fd_diff n).2⟩ :
        ((HfTensor 3).form (HfTensor_bddBelow 3)).domain) = x1 + x2 :=
    Subtype.ext (lpSmulVec_sub_lpSmulVec (φt n).1 φ_dom.1 (Ψt n).1 Ψ_dom.1)
  rw [hsub_eq]
  have hpar : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval (x1 + x2) +
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval (x1 - x2) =
      2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval x1 +
      2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval x2 := by
    unfold SemiboundedForm.eval
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, Complex.add_re, Complex.sub_re]
    ring
  have hle_par : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval (x1 + x2) ≤
      2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval x1 +
      2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval x2 := by
    linarith [HfTensor_form_eval_nonneg (x1 - x2)]
  refine hle_par.trans_eq ?_
  rw [HfTensor_form_eval_lpSmulVec_3 ((φt n).1 - φ_dom.1) (Ψt n),
    HfTensor_form_eval_lpSmulVec_3 φ_dom.1 (Ψt n - Ψ_dom)]

/-- Continuity of the Pauli–Fierz quadratic form on product states `φ_n ⊗ Ψ_n → φ ⊗ Ψ`
when `φ_n → φ` in `Q(-Δ)` and `Ψ_n → Ψ` in `Q(H_f)`. -/
private lemma pfFullForm_eval_tendsto_of_prodState (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (hγ_φ : (scalarMomSqForm 3).IsCoerciveShift 1)
    {φ_dom : (scalarMomSqForm 3).domain} {Ψ_dom : ((Hf 3).form (Hf_bddBelow 3)).domain}
    {φt : ℕ → (scalarMomSqForm 3).domain} {Ψt : ℕ → ((Hf 3).form (Hf_bddBelow 3)).domain}
    (hφt_FS : Tendsto (fun n => (⟨φt n⟩ : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ))
      atTop (𝓝 ⟨φ_dom⟩))
    (hΨt_FS : Tendsto (fun n => (⟨Ψt n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
      (Hf_form_isCoerciveShift_one 3))) atTop (𝓝 ⟨Ψ_dom⟩))
    (hmem_fd : lpSmulVec φ_dom.1 Ψ_dom.1 ∈ fullFormDomain 3)
    (hmem : lpSmulVec φ_dom.1 Ψ_dom.1 ∈ (pfFullForm c e Λ hc hΛ).domain)
    (hmem_fd_prod : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 ∈ fullFormDomain 3)
    (hmem_prod : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 ∈ (pfFullForm c e Λ hc hΛ).domain) :
    Tendsto (fun n => (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩)
      atTop (𝓝 ((pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩)) := by
  let q := pfFullForm c e Λ hc hΛ
  have hγ_q : q.IsCoerciveShift 1 := fun x => by
    dsimp only [q, pfFullForm]
    linarith [fullForm_eval_nonneg (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos x]
  have hφt_L2 : Tendsto (fun n => ‖(φt n).1 - φ_dom.1‖) atTop (𝓝 0) := by
    have h1 := ((SemiboundedForm.FormSpace.toHilbert (scalarMomSqForm 3) 1 hγ_φ).continuous.tendsto _).comp hφt_FS
    exact tendsto_iff_norm_sub_tendsto_zero.mp h1
  have hΨt_L2 : Tendsto (fun n => ‖(Ψt n).1 - Ψ_dom.1‖) atTop (𝓝 0) := by
    have h1 := ((SemiboundedForm.FormSpace.toHilbert ((Hf 3).form (Hf_bddBelow 3)) 1
      (Hf_form_isCoerciveShift_one 3)).continuous.tendsto _).comp hΨt_FS
    exact tendsto_iff_norm_sub_tendsto_zero.mp h1
  have hΨt_norm_lim : Tendsto (fun n => ‖(Ψt n).1‖) atTop (𝓝 ‖Ψ_dom.1‖) := by
    have h1 := ((SemiboundedForm.FormSpace.toHilbert ((Hf 3).form (Hf_bddBelow 3)) 1
      (Hf_form_isCoerciveShift_one 3)).continuous.tendsto _).comp hΨt_FS
    exact h1.norm
  have hφt_mom : ∀ μ : Fin 3,
      Tendsto (fun n => ‖scalarMomMap 3 μ (φt n - φ_dom)‖ ^ 2) atTop (𝓝 0) := fun μ => by
    have hsq : Tendsto (fun n => ‖(⟨φt n⟩ : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ) -
        ⟨φ_dom⟩‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hφt_FS).pow 2
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hsq
    let w : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ := ⟨φt n⟩ - ⟨φ_dom⟩
    change ‖scalarMomMap 3 μ (φt n - φ_dom)‖ ^ 2 ≤ ‖w‖ ^ 2
    rw [SemiboundedForm.FormSpace.norm_sq_eq w, scalarMomSqForm_eval_map, one_mul]
    have hsub_val : w.val = φt n - φ_dom := rfl
    rw [hsub_val]
    have h1 : ‖scalarMomMap 3 μ (φt n - φ_dom)‖ ^ 2 ≤
        ∑ ν : Fin 3, ‖scalarMomMap 3 ν (φt n - φ_dom)‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 => ‖scalarMomMap 3 ν (φt n - φ_dom)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    linarith [sq_nonneg ‖((φt n - φ_dom : (scalarMomSqForm 3).domain) : Lp ℂ 2 (volume : Measure Vec3))‖]
  have hΨt_Hf_diff : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n - Ψ_dom)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖(⟨Ψt n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
        (Hf_form_isCoerciveShift_one 3)) - ⟨Ψ_dom⟩‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hΨt_FS).pow 2
    refine squeeze_zero (fun _ => Hf_form_eval_nonneg _) (fun n => ?_) hsq
    let wΨ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1 (Hf_form_isCoerciveShift_one 3) :=
      ⟨Ψt n⟩ - ⟨Ψ_dom⟩
    change ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n - Ψ_dom) ≤ ‖wΨ‖ ^ 2
    rw [SemiboundedForm.FormSpace.norm_sq_eq wΨ, one_mul]
    have hsub : wΨ.val = Ψt n - Ψ_dom := rfl
    rw [hsub]
    linarith [sq_nonneg ‖((Ψt n - Ψ_dom : ((Hf 3).form (Hf_bddBelow 3)).domain) : PFFockSpace)‖]
  have hΨt_Hf_eval : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval (Ψt n)) atTop
      (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval Ψ_dom)) := by
    have h1 : Tendsto (fun n => ‖(⟨Ψt n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
        (Hf_form_isCoerciveShift_one 3))‖ ^ 2 - ‖(Ψt n).1‖ ^ 2) atTop
        (𝓝 (‖(⟨Ψ_dom⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
          (Hf_form_isCoerciveShift_one 3))‖ ^ 2 - ‖Ψ_dom.1‖ ^ 2)) :=
      (hΨt_FS.norm.pow 2).sub (hΨt_norm_lim.pow 2)
    have heq_rhs : ‖(⟨Ψ_dom⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
        (Hf_form_isCoerciveShift_one 3))‖ ^ 2 - ‖Ψ_dom.1‖ ^ 2 =
        ((Hf 3).form (Hf_bddBelow 3)).eval Ψ_dom := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right]
    rw [heq_rhs] at h1
    refine h1.congr fun n => ?_
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right]
  have hmem_fd_diff : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1 ∈ fullFormDomain 3 := fun n =>
    (fullFormDomain 3).sub_mem (hmem_fd_prod n) hmem_fd
  have hΔ_L2 : Tendsto (fun n => ‖lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖(φt n).1 - φ_dom.1‖ * ‖(Ψt n).1‖ + ‖φ_dom.1‖ * ‖(Ψt n).1 - Ψ_dom.1‖)
        atTop (𝓝 0) := by
      simpa using (hφt_L2.mul hΨt_norm_lim).add (tendsto_const_nhds.mul hΨt_L2)
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) (by simpa using h1.pow 2)
    rw [lpSmulVec_sub_lpSmulVec]
    have htr : ‖lpSmulVec ((φt n).1 - φ_dom.1) (Ψt n).1 + lpSmulVec φ_dom.1 ((Ψt n).1 - Ψ_dom.1)‖ ≤
        ‖(φt n).1 - φ_dom.1‖ * ‖(Ψt n).1‖ + ‖φ_dom.1‖ * ‖(Ψt n).1 - Ψ_dom.1‖ := by
      have hna := norm_add_le (lpSmulVec ((φt n).1 - φ_dom.1) (Ψt n).1)
        (lpSmulVec φ_dom.1 ((Ψt n).1 - Ψ_dom.1))
      rw [norm_lpSmulVec, norm_lpSmulVec] at hna
      exact hna
    exact pow_le_pow_left₀ (norm_nonneg _) htr 2
  have hΔ_mom := prodState_mom_tendsto_zero hΨt_L2 hΨt_norm_lim hφt_mom hmem_fd_diff
  have hΔ_Hf := prodState_Hf_tendsto_zero hφt_L2 hΨt_Hf_diff hΨt_Hf_eval hmem_fd_diff
  let K_H : ℝ := 2 * (-e) ^ 2 * ∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2
  let K_0 : ℝ := 2 * (-e) ^ 2 * ∑ μ : Fin 3, 2 * ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2
  have hprod_FS : Tendsto (fun n => (⟨⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ_q)) atTop (𝓝 ⟨⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩⟩) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hup : Tendsto (fun n =>
        c * (∑ μ : Fin 3, ‖(momOpTensor 3 μ).toPMap ⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1,
          (mem_iInf_submodule _ _).mp (hmem_fd_diff n).1 μ⟩‖ ^ 2) +
        (1 + (c / 2) * K_H) * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval
          ⟨lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1, (hmem_fd_diff n).2⟩ +
        (1 + (c / 2) * K_0) * ‖lpSmulVec (φt n).1 (Ψt n).1 - lpSmulVec φ_dom.1 Ψ_dom.1‖ ^ 2) atTop (𝓝 0) := by
      have hm := (tendsto_finsetSum Finset.univ fun μ _ => hΔ_mom μ).const_mul c
      have hh := hΔ_Hf.const_mul (1 + (c / 2) * K_H)
      have hl := hΔ_L2.const_mul (1 + (c / 2) * K_0)
      simpa using (hm.add hh).add hl
    have hsq : Tendsto (fun n => ‖(⟨⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ_q) - ⟨⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩⟩‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hup
      let wn : SemiboundedForm.FormSpace q 1 hγ_q :=
        ⟨⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩⟩ - ⟨⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩⟩
      have hns : ‖wn‖ ^ 2 = q.eval wn.val + ‖wn.val.1‖ ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq wn, one_mul]
      exact hns.trans_le (pfFullForm_eval_le_mom_add_Hf c e Λ hc hΛ wn.val (hmem_fd_diff n))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have h1 : Tendsto (fun n => ‖(⟨⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ_q)‖ ^ 2 - ‖lpSmulVec (φt n).1 (Ψt n).1‖ ^ 2) atTop
      (𝓝 (‖(⟨⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩⟩ : SemiboundedForm.FormSpace q 1 hγ_q)‖ ^ 2 -
        ‖lpSmulVec φ_dom.1 Ψ_dom.1‖ ^ 2)) :=
    (hprod_FS.norm.pow 2).sub
      ((((SemiboundedForm.FormSpace.toHilbert q 1 hγ_q).continuous.tendsto _).comp hprod_FS).norm.pow 2)
  have heq_rhs : ‖(⟨⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩⟩ : SemiboundedForm.FormSpace q 1 hγ_q)‖ ^ 2 -
      ‖lpSmulVec φ_dom.1 Ψ_dom.1‖ ^ 2 = q.eval ⟨lpSmulVec φ_dom.1 Ψ_dom.1, hmem⟩ := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right]
  rw [heq_rhs] at h1
  refine h1.congr fun n => ?_
  rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul, add_sub_cancel_right]

/-- **Form-Domain = Smooth-Core Coincidence for `E_LL`**:
the Lieb–Loss product-state infimum over the full quadratic form domain `Q(H)` coincides with the
infimum over normalized smooth core product states `C_c^∞(ℝ³; ℂ) × ballCore 3`. -/
theorem E_LL_full_eq_core (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    E_LL_full c e Λ = E_LL_full_core c e Λ := by
  rw [E_LL_full, dite_eq_left ⟨hc, hΛ⟩, E_LL_full_core, dite_eq_left ⟨hc, hΛ⟩]
  let S_dom : Set ℝ := { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
    (hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
    ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ Ψ, hmem⟩ }
  let S_core : Set ℝ := { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
    (_hφ_core : φ ∈ smoothCompactLp 3) (_hΨ_core : Ψ ∈ ballCore 3)
    (hmem : lpSmulVec φ Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
    ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ Ψ, hmem⟩ }
  obtain ⟨φ0, Ψ0, hφ0c, hΨ0c, hmem0, hφ0n, hΨ0n⟩ := exists_normalized_core_prodState c e Λ hc hΛ
  have hne_core : S_core.Nonempty := ⟨_, φ0, Ψ0, hφ0c, hΨ0c, hmem0, hφ0n, hΨ0n, rfl⟩
  have hbdd_dom : BddBelow S_dom :=
    ⟨0, by rintro r ⟨_, _, hmem, _, _, rfl⟩; exact fullForm_eval_nonneg _ c (-e) 1 hc one_pos ⟨_, hmem⟩⟩
  have hbdd_core : BddBelow S_core :=
    ⟨0, by rintro r ⟨_, _, _, _, hmem, _, _, rfl⟩; exact fullForm_eval_nonneg _ c (-e) 1 hc one_pos ⟨_, hmem⟩⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf hbdd_dom hne_core ?_
    rintro r ⟨φ, Ψ, _, _, hmem, hφ, hΨ, rfl⟩
    exact ⟨φ, Ψ, hmem, hφ, hΨ, rfl⟩
  · refine le_csInf ⟨_, φ0, Ψ0, hmem0, hφ0n, hΨ0n, rfl⟩ ?_
    rintro _ ⟨φ, Ψ, hmem, hφ_norm, hΨ_norm, rfl⟩
    have hφ_ne : φ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hφ_norm; norm_num at hφ_norm
    have hΨ_ne : Ψ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hΨ_norm; norm_num at hΨ_norm
    have hdom_eq : (pfFullForm c e Λ hc hΛ).domain = fullFormDomain 3 :=
      fullForm_domain_eq (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos
    have hmem_fd : lpSmulVec φ Ψ ∈ fullFormDomain 3 := hdom_eq ▸ hmem
    have hφ_mom : φ ∈ (scalarMomSqForm 3).domain :=
      (mem_iInf_submodule _ _).mpr fun μ =>
        (lpSmulVec_mem_momOpTensor_iff μ φ Ψ hΨ_ne).mp ((mem_iInf_submodule _ _).mp hmem_fd.1 μ)
    have hΨ_Hf : Ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
      (lpSmulVec_mem_HfTensor_form_iff_3 φ Ψ hφ_ne).mp hmem_fd.2
    have hcore_φ : (scalarMomSqForm 3).HasFormCore (smoothCompactLp 3) := by
      rw [← negLaplacian_form_eq_scalarMomSqForm 3]
      exact hasFormCore_of_hasCore (negLaplacian 3) (negLaplacian_isSemiboundedBelow 3)
        (negLaplacian_hasCore_smoothCompactLp 3)
    have hγ_φ : (scalarMomSqForm 3).IsCoerciveShift 1 := fun f => by
      rw [scalarMomSqForm_eval, one_mul]
      linarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) =>
        sq_nonneg ‖(momOpVec 3 ℂ μ).toPMap ⟨f.1, (mem_iInf_submodule _ _).mp f.2 μ⟩‖]
    obtain ⟨φn, hφn_core, hφn_L2, hφn_form⟩ :=
      exists_core_seq_of_hasFormCore (scalarMomSqForm 3) hcore_φ hγ_φ ⟨φ, hφ_mom⟩
    have hcore_Ψ : ((Hf 3).form (Hf_bddBelow 3)).HasFormCore (ballCore 3) :=
      hasFormCore_of_hasCore (Hf 3) (Hf_isSemiboundedBelow_zero 3) (Hf_hasCore_ballCore 3)
    obtain ⟨Ψn, hΨn_core, hΨn_L2, hΨn_form⟩ :=
      exists_core_seq_of_hasFormCore ((Hf 3).form (Hf_bddBelow 3)) hcore_Ψ
        (Hf_form_isCoerciveShift_one 3) ⟨Ψ, hΨ_Hf⟩
    have hφn_nlim : Tendsto (fun n => ‖(φn n).1‖) atTop (𝓝 1) := by
      simpa [hφ_norm] using hφn_L2.norm
    have hΨn_nlim : Tendsto (fun n => ‖(Ψn n).1‖) atTop (𝓝 1) := by
      simpa [hΨ_norm] using hΨn_L2.norm
    let aφ : ℕ → ℂ := fun n => ((‖(φn n).1‖⁻¹ : ℝ) : ℂ)
    let aΨ : ℕ → ℂ := fun n => ((‖(Ψn n).1‖⁻¹ : ℝ) : ℂ)
    have haφ_lim : Tendsto aφ atTop (𝓝 (1 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (hφn_nlim.inv₀ one_ne_zero)
      rw [inv_one, Complex.ofReal_one] at h
      exact h
    have haΨ_lim : Tendsto aΨ atTop (𝓝 (1 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (hΨn_nlim.inv₀ one_ne_zero)
      rw [inv_one, Complex.ofReal_one] at h
      exact h
    let φ_dom : (scalarMomSqForm 3).domain := ⟨φ, hφ_mom⟩
    let φt : ℕ → (scalarMomSqForm 3).domain := fun n => aφ n • φn n
    let Ψt : ℕ → ((Hf 3).form (Hf_bddBelow 3)).domain := fun n => aΨ n • Ψn n
    have hφt_core : ∀ n, (φt n).1 ∈ smoothCompactLp 3 := fun n =>
      (smoothCompactLp 3).smul_mem (aφ n) (hφn_core n)
    have hΨt_core : ∀ n, (Ψt n).1 ∈ ballCore 3 := fun n =>
      (ballCore 3).smul_mem (aΨ n) (hΨn_core n)
    have hφn_FS : Tendsto (fun n => (⟨φn n⟩ : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ))
        atTop (𝓝 ⟨φ_dom⟩) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n => ‖(⟨φn n⟩ : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ) -
          ⟨φ_dom⟩‖ ^ 2) atTop (𝓝 0) :=
        hφn_form.congr fun n => by rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; rfl
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hφt_FS : Tendsto (fun n => (⟨φt n⟩ : SemiboundedForm.FormSpace (scalarMomSqForm 3) 1 hγ_φ))
        atTop (𝓝 ⟨φ_dom⟩) := by
      have h := haφ_lim.smul hφn_FS
      rw [one_smul] at h
      exact h
    have hΨn_FS : Tendsto (fun n => (⟨Ψn n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
          (Hf_form_isCoerciveShift_one 3))) atTop (𝓝 ⟨⟨Ψ, hΨ_Hf⟩⟩) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n => ‖(⟨Ψn n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
          (Hf_form_isCoerciveShift_one 3)) - ⟨⟨Ψ, hΨ_Hf⟩⟩‖ ^ 2) atTop (𝓝 0) :=
        hΨn_form.congr fun n => by rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; rfl
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hΨt_FS : Tendsto (fun n => (⟨Ψt n⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
          (Hf_form_isCoerciveShift_one 3))) atTop (𝓝 ⟨⟨Ψ, hΨ_Hf⟩⟩) := by
      have h := haΨ_lim.smul hΨn_FS
      rw [one_smul] at h
      exact h
    let q := pfFullForm c e Λ hc hΛ
    have hmem_fd_prod : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 ∈ fullFormDomain 3 := fun n =>
      ⟨(mem_iInf_submodule _ _).mpr fun μ =>
          (momOpTensor_lpSmulVec μ ⟨(φt n).1, (mem_iInf_submodule _ _).mp (φt n).2 μ⟩ (Ψt n).1).1,
        lpSmulVec_mem_HfTensor_form_3 (φt n).1 (Ψt n)⟩
    have hmem_prod : ∀ n, lpSmulVec (φt n).1 (Ψt n).1 ∈ q.domain := fun n => by
      rw [hdom_eq]; exact hmem_fd_prod n
    have hq_lim : Tendsto (fun n => q.eval ⟨lpSmulVec (φt n).1 (Ψt n).1, hmem_prod n⟩) atTop
        (𝓝 (q.eval ⟨lpSmulVec φ Ψ, hmem⟩)) :=
      pfFullForm_eval_tendsto_of_prodState c e Λ hc hΛ hγ_φ hφt_FS hΨt_FS hmem_fd hmem hmem_fd_prod hmem_prod
    refine ge_of_tendsto hq_lim ?_
    filter_upwards [hφn_nlim.eventually (lt_mem_nhds zero_lt_one),
      hΨn_nlim.eventually (lt_mem_nhds zero_lt_one)] with n hφn_pos hΨn_pos
    have hφt_n1 : ‖(φt n).1‖ = 1 := by
      change ‖aφ n • (φn n).1‖ = 1
      dsimp only [aφ]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hφn_pos.ne']
    have hΨt_n1 : ‖(Ψt n).1‖ = 1 := by
      change ‖aΨ n • (Ψn n).1‖ = 1
      dsimp only [aΨ]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hΨn_pos.ne']
    exact csInf_le hbdd_core ⟨(φt n).1, (Ψt n).1, hφt_core n, hΨt_core n, hmem_prod n, hφt_n1, hΨt_n1, rfl⟩

end ELLCoreCoincidence

/-! ### Section 3: Continuum Fock Field Energy `E_field_fock^{ℝ³}(ρ)` & Product-State Bound (`eq:ELL-MF`) -/

section ContinuumFieldEnergyAndProductBound

/-- Clean linear-map wrapper for `fieldOp (couplingVec data x μ)` restricted to `Q(H_f)`. -/
private def fieldOpAt {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((Hf d).form (Hf_bddBelow d)).domain →ₗ[ℂ] FockSpace (TransversePhotonSpace d) where
  toFun Ψ := fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩
  map_add' Ψ₁ Ψ₂ :=
    linearPMap_map_add_of_eq (fieldOp (couplingVec data x μ)) rfl
      (Hf_form_domain_le_createDomain_couplingVec data x μ Ψ₁.2)
      (Hf_form_domain_le_createDomain_couplingVec data x μ Ψ₂.2)
      (Hf_form_domain_le_createDomain_couplingVec data x μ (Ψ₁ + Ψ₂).2)
  map_smul' a Ψ :=
    linearPMap_map_smul_of_eq (fieldOp (couplingVec data x μ)) a rfl
      (Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2)
      (Hf_form_domain_le_createDomain_couplingVec data x μ (a • Ψ).2)

private lemma fieldOpAt_apply {d : ℕ} (data : CouplingData d) (x : Vec d) (μ : Fin d)
    (Ψ : ((Hf d).form (Hf_bddBelow d)).domain) :
    fieldOpAt data x μ Ψ =
      fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩ := rfl

/-- Strong measurability of `x ↦ fieldOpAt data x μ Ψ` for every `Ψ ∈ Q(H_f)`. -/
private lemma aestronglyMeasurable_fieldOpAt {d : ℕ} (data : CouplingData d) (μ : Fin d)
    (Ψ : ((Hf d).form (Hf_bddBelow d)).domain) :
    AEStronglyMeasurable (fun x : Vec d => fieldOpAt data x μ Ψ) volume := by
  let f : Vec d → FockSpace (TransversePhotonSpace d) := fun x => fieldOpAt data x μ Ψ
  let B : ℕ → Set (Vec d) := fun n => Metric.ball (0 : Vec d) ((n : ℝ) + 1)
  have hBm : ∀ n, MeasurableSet (B n) := fun _ => Metric.isOpen_ball.measurableSet
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable ((B n).indicator f) volume := fun n => by
    have hfin : volume (B n) < ⊤ := measure_ball_lt_top
    have hg_mem : MemLp ((B n).indicator (fun _ : Vec d => (1 : ℂ))) 2 (volume : Measure (Vec d)) :=
      memLp_indicator_const 2 (hBm n).nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne)
    obtain ⟨hdom, hae⟩ := fullFieldMultOp_lpSmulVec data μ (hg_mem.toLp _) Ψ
    refine (Lp.aestronglyMeasurable (fullFieldMultOp data μ ⟨_, hdom⟩)).congr ?_
    filter_upwards [hae, hg_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ B n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_smul]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_smul]
  refine aestronglyMeasurable_of_tendsto_ae atTop hfn_meas (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  have hx : x ∈ B n := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (Set.indicator_of_mem hx f).symm

/-- Integrability of `x ↦ ρ(x) * ⟪fieldOpAt data x μ Ψ₁, fieldOpAt data x μ Ψ₂⟫` for `ρ ∈ L¹`. -/
private lemma integrable_rho_mul_inner_fieldOpAt {d : ℕ} (data : CouplingData d) (μ : Fin d)
    {ρ : Vec d → ℝ} (hρ_int : Integrable ρ volume)
    (Ψ₁ Ψ₂ : ((Hf d).form (Hf_bddBelow d)).domain) :
    Integrable (fun x : Vec d => (ρ x : ℂ) * ⟪fieldOpAt data x μ Ψ₁, fieldOpAt data x μ Ψ₂⟫_ℂ) volume := by
  have hm : AEStronglyMeasurable
      (fun x : Vec d => (ρ x : ℂ) * ⟪fieldOpAt data x μ Ψ₁, fieldOpAt data x μ Ψ₂⟫_ℂ) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_int.aestronglyMeasurable).mul
      ((aestronglyMeasurable_fieldOpAt data μ Ψ₁).inner (aestronglyMeasurable_fieldOpAt data μ Ψ₂))
  let C₁ : ℝ := Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval Ψ₁ +
    2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖Ψ₁.1‖ ^ 2)
  let C₂ : ℝ := Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval Ψ₂ +
    2 * ‖couplingVec data 0 μ‖ ^ 2 * ‖Ψ₂.1‖ ^ 2)
  refine (hρ_int.norm.const_mul (C₁ * C₂)).mono' hm (Eventually.of_forall fun x => ?_)
  have hb₁ : ‖fieldOpAt data x μ Ψ₁‖ ≤ C₁ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_fieldOp_couplingVec_sq_le_Hf_form data x μ Ψ₁)
  have hb₂ : ‖fieldOpAt data x μ Ψ₂‖ ≤ C₂ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_fieldOp_couplingVec_sq_le_Hf_form data x μ Ψ₂)
  rw [norm_mul, Complex.norm_real]
  calc ‖ρ x‖ * ‖⟪fieldOpAt data x μ Ψ₁, fieldOpAt data x μ Ψ₂⟫_ℂ‖
      ≤ ‖ρ x‖ * (‖fieldOpAt data x μ Ψ₁‖ * ‖fieldOpAt data x μ Ψ₂‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ ‖ρ x‖ * (C₁ * C₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb₁ hb₂ (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ = C₁ * C₂ * ‖ρ x‖ := mul_comm _ _

private def contFieldSesq (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (ρ : Vec3 → ℝ)
    (hρ_int : Integrable ρ volume) :
    ((Hf 3).form (Hf_bddBelow 3)).domain →ₗ⋆[ℂ] ((Hf 3).form (Hf_bddBelow 3)).domain →ₗ[ℂ] ℂ where
  toFun Ψ₁ :=
    { toFun := fun Ψ₂ =>
        ((Hf 3).form (Hf_bddBelow 3)).toSesq Ψ₁ Ψ₂ +
          (g : ℂ) * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ
      map_add' := fun Φ₁ Φ₂ => by
        have hadd : ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ (Φ₁ + Φ₂)⟫_ℂ =
          (∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ₁⟫_ℂ) +
          (∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ₂⟫_ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← integral_add (integrable_rho_mul_inner_fieldOpAt (sharpCutoffData Λ hΛ) μ hρ_int Ψ₁ Φ₁)
            (integrable_rho_mul_inner_fieldOpAt (sharpCutoffData Λ hΛ) μ hρ_int Ψ₁ Φ₂)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [map_add, inner_add_right, mul_add]
        rw [map_add, hadd, mul_add]; ring
      map_smul' := fun a Φ => by
        have hsm : ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ (a • Φ)⟫_ℂ =
          a * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
            ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ⟫_ℂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [map_smul, inner_smul_right]; ring
        rw [map_smul, hsm, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' Φ₁ Φ₂ := by
    ext Ψ₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hadd : ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ (Φ₁ + Φ₂), fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ =
      (∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ) +
      (∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ₂, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← integral_add (integrable_rho_mul_inner_fieldOpAt (sharpCutoffData Λ hΛ) μ hρ_int Φ₁ Ψ₂)
        (integrable_rho_mul_inner_fieldOpAt (sharpCutoffData Λ hΛ) μ hρ_int Φ₂ Ψ₂)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [map_add, inner_add_left, mul_add]
    rw [map_add, LinearMap.add_apply, hadd, mul_add]; ring
  map_smul' a Φ := by
    ext Ψ₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    have hsm : ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ (a • Φ), fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ =
      starRingEnd ℂ a * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Φ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [map_smul, inner_smul_left]; ring
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hsm]; ring

/-- Continuum Fock quadratic form `q_{field}^{ℝ³}(Λ, g, ρ)[Ψ] = q_{H_f}[Ψ] + g ∫ ρ(x) |A_Λ(x) Ψ|² dx`
on `Q(H_f)` for any cutoff `Λ > 0`, coupling `g ≥ 0`, and nonnegative integrable density `ρ`. -/
def contFieldForm (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : SemiboundedForm PFFockSpace where
  domain := ((Hf 3).form (Hf_bddBelow 3)).domain
  toSesq := contFieldSesq Λ hΛ g ρ hρ_int
  isHermitian := fun Ψ₁ Ψ₂ => by
    change starRingEnd ℂ (((Hf 3).form (Hf_bddBelow 3)).toSesq Ψ₁ Ψ₂ +
      (g : ℂ) * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₁, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ₂⟫_ℂ) = _
    rw [map_add, ((Hf 3).form (Hf_bddBelow 3)).isHermitian, map_mul, Complex.conj_ofReal, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  bddBelow := ⟨0, fun Ψ => by
    rw [zero_mul]
    change 0 ≤ (((Hf 3).form (Hf_bddBelow 3)).toSesq Ψ Ψ +
      (g : ℂ) * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
    refine add_nonneg (Hf_form_eval_nonneg Ψ) (mul_nonneg hg (Finset.sum_nonneg fun μ _ => ?_))
    have hre : (∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re =
        ∫ x : Vec3, ρ x * ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2 := by
      have hcongr : (fun x : Vec3 => (ρ x : ℂ) *
          ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ) =
          fun x : Vec3 => ((ρ x * ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_mul, Complex.ofReal_pow]; rfl
      rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
    rw [hre]
    exact integral_nonneg fun x => mul_nonneg (hρ_nn x) (sq_nonneg _)⟩

/-- Exact real evaluation formula for `contFieldForm`. -/
theorem contFieldForm_eval (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (Ψ : (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).domain) :
    (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).eval Ψ =
      ((Hf 3).form (Hf_bddBelow 3)).eval Ψ +
        g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
          ‖fieldOp (couplingVec (sharpCutoffData Λ hΛ) x μ)
            ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Λ hΛ) x μ Ψ.2⟩‖ ^ 2 := by
  change (((Hf 3).form (Hf_bddBelow 3)).toSesq Ψ Ψ +
    (g : ℂ) * ∑ μ : Fin 3, ∫ x : Vec3, (ρ x : ℂ) *
      ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  congr 2
  have hterm : ∀ μ : Fin 3,
      (∫ x : Vec3, (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re =
      ∫ x : Vec3, ρ x * ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2 := fun μ => by
    have hcongr : (fun x : Vec3 => (ρ x : ℂ) *
        ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ) =
        fun x : Vec3 => ((ρ x * ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Complex.ofReal_mul, Complex.ofReal_pow]; rfl
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  have hint_μ : ∀ μ : Fin 3,
      Integrable (fun x : Vec3 => ρ x * ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2) volume := fun μ => by
    have h := (integrable_rho_mul_inner_fieldOpAt (sharpCutoffData Λ hΛ) μ hρ_int Ψ Ψ).re
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ((ρ x : ℂ) * ⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul]
    have hsq : (⟪fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ, fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ⟫_ℂ).re =
        ‖fieldOpAt (sharpCutoffData Λ hΛ) x μ Ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.mul_sum]; rfl

/-- `contFieldForm` is closed on `Q(H_f)` (form norm equivalent to `Q(H_f)`). -/
theorem contFieldForm_isClosed (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).IsClosed := by
  let data := sharpCutoffData Λ hΛ
  let q0 := (Hf 3).form (Hf_bddBelow 3)
  let q := contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int
  have hγ0 : q0.IsCoerciveShift 1 := Hf_form_isCoerciveShift_one 3
  have hγ : q.IsCoerciveShift 1 := fun Ψ => by
    rw [contFieldForm_eval]
    have h1 := Hf_form_eval_nonneg Ψ
    have h2 : 0 ≤ g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2 :=
      mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    linarith
  let Iρ : ℝ := ∫ x : Vec3, ρ x
  have hIρ_nn : 0 ≤ Iρ := integral_nonneg hρ_nn
  let C_H : ℝ := g * Iρ * ∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let C_0 : ℝ := g * Iρ * ∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2
  have hCH_nn : 0 ≤ C_H := mul_nonneg (mul_nonneg hg hIρ_nn) (Finset.sum_nonneg fun _ _ => by positivity)
  have hC0_nn : 0 ≤ C_0 := mul_nonneg (mul_nonneg hg hIρ_nn) (Finset.sum_nonneg fun _ _ => by positivity)
  let c₂ : ℝ := 1 + C_H + C_0
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; linarith
  refine isClosed_of_equiv_norm ((Hf 3).form_isClosed (Hf_bddBelow 3)) rfl hγ hγ0 one_pos hc₂
    (fun Ψ => ?_) (fun Ψ => ?_)
  · change 1 * (q0.eval Ψ + 1 * ‖Ψ.1‖ ^ 2) ≤ q.eval Ψ + 1 * ‖Ψ.1‖ ^ 2
    rw [one_mul, contFieldForm_eval]
    have h2 : 0 ≤ g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec (sharpCutoffData Λ hΛ) x μ)
          ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Λ hΛ) x μ Ψ.2⟩‖ ^ 2 :=
      mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    change q0.eval Ψ + 1 * ‖Ψ.1‖ ^ 2 ≤ q0.eval Ψ + _ + 1 * ‖Ψ.1‖ ^ 2
    linarith
  · change q.eval Ψ + 1 * ‖Ψ.1‖ ^ 2 ≤ c₂ * (q0.eval Ψ + 1 * ‖Ψ.1‖ ^ 2)
    rw [contFieldForm_eval]
    have hsum_bd : ∀ x : Vec3,
        ∑ μ : Fin 3, ‖fieldOp (couplingVec data x μ)
            ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2 ≤
          (∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) * q0.eval Ψ +
          (∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖Ψ.1‖ ^ 2 := fun x => by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ => norm_fieldOp_couplingVec_sq_le_Hf_form data x μ Ψ
    have hint_lhs : Integrable (fun x : Vec3 => ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) volume := by
      have heq : (fun x : Vec3 => ρ x * ∑ μ : Fin 3,
          ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) =
          fun x : Vec3 => ∑ μ : Fin 3, ρ x * ‖fieldOpAt data x μ Ψ‖ ^ 2 := by
        ext x; rw [Finset.mul_sum]; rfl
      rw [heq]
      refine integrable_finsetSum Finset.univ fun μ _ => ?_
      have h := (integrable_rho_mul_inner_fieldOpAt data μ hρ_int Ψ Ψ).re
      refine h.congr (Eventually.of_forall fun x => ?_)
      change ((ρ x : ℂ) * ⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = _
      rw [Complex.re_ofReal_mul]
      have hsq : (⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = ‖fieldOpAt data x μ Ψ‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hsq]
    set M : ℝ := (∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) * q0.eval Ψ +
      (∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖Ψ.1‖ ^ 2
    have hint_le : ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2 ≤
        Iρ * M := by
      calc ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
            ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2
          ≤ ∫ x : Vec3, ρ x * M :=
            integral_mono hint_lhs (hρ_int.mul_const M) fun x => mul_le_mul_of_nonneg_left (hsum_bd x) (hρ_nn x)
        _ = Iρ * M := integral_mul_const M ρ
    have hmul := mul_le_mul_of_nonneg_left hint_le hg
    have heq_M : g * (Iρ * M) = C_H * q0.eval Ψ + C_0 * ‖Ψ.1‖ ^ 2 := by
      dsimp only [C_H, C_0, M]; ring
    rw [heq_M] at hmul
    have hq0_nn : 0 ≤ q0.eval Ψ := Hf_form_eval_nonneg Ψ
    have hN_nn : 0 ≤ ‖Ψ.1‖ ^ 2 := sq_nonneg _
    have hgoal : (q0.eval Ψ + g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) +
        1 * ‖Ψ.1‖ ^ 2 ≤ c₂ * (q0.eval Ψ + 1 * ‖Ψ.1‖ ^ 2) := by
      dsimp only [c₂]
      nlinarith
    exact hgoal

lemma contFieldForm_dense_domain (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    Dense ((contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).domain : Set PFFockSpace) :=
  (Hf 3).dense_domain.mono ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain

/-- Friedrichs self-adjoint continuum field Hamiltonian `H_f + g ∫ ρ(x) |A_Λ(x)|² dx` on `PFFockSpace`. -/
def contFieldOp (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : SelfAdjointOperator PFFockSpace :=
  (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).toSelfAdjointOperator
    (contFieldForm_isClosed Λ hΛ g hg ρ hρ_nn hρ_int)
    (contFieldForm_dense_domain Λ hΛ g hg ρ hρ_nn hρ_int)

lemma contFieldOp_isSemiboundedBelow_zero (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).toPMap.IsSemiboundedBelow 0 :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow (contFieldForm_dense_domain Λ hΛ g hg ρ hρ_nn hρ_int)
    fun Ψ => by
      rw [zero_mul, contFieldForm_eval]
      exact add_nonneg (Hf_form_eval_nonneg Ψ)
        (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

lemma contFieldOp_bddBelow (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).toPMap.BddBelow :=
  ⟨0, contFieldOp_isSemiboundedBelow_zero Λ hΛ g hg ρ hρ_nn hρ_int⟩

theorem contFieldOp_form_eq (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    (contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).form (contFieldOp_bddBelow Λ hΛ g hg ρ hρ_nn hρ_int) =
      contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int := by
  have hcl := contFieldForm_isClosed Λ hΛ g hg ρ hρ_nn hρ_int
  have hD := contFieldForm_dense_domain Λ hΛ g hg ρ hρ_nn hρ_int
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).form_isClosed _) hcl
    ((contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).form_hasFormCore_domain _)
    (SemiboundedForm.hasFormCore_associatedDomain hcl hD) fun Ψ => ?_
  rw [(contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).form_eval_domain]
  exact congrArg Complex.re
    (SemiboundedForm.associatedPMap_inner (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int) hD Ψ
      ⟨Ψ.1, (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).associatedDomain_le Ψ.2⟩)

/-- Continuum Fock field ground-state energy `E_field_fock^{ℝ³}(Λ, g, ρ)` (form infimum on `Q(H_f)`). -/
def contFieldEnergyFock (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : ℝ :=
  (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).formInf

/-- Paper I working-unit continuum Fock field energy `E_field_fock^{ℝ³}(g, ρ)` (`Λ = π`). -/
def workingContFieldEnergyFock (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : ℝ :=
  contFieldEnergyFock Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int

/-- Spectral-form coincidence `E_field_fock^{ℝ³}(Λ, g, ρ) = inf σ(contFieldOp Λ g ρ)`. -/
theorem contFieldEnergyFock_eq_infSpectrum (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    contFieldEnergyFock Λ hΛ g hg ρ hρ_nn hρ_int =
      infSpectrum (contFieldOp Λ hΛ g hg ρ hρ_nn hρ_int).toPMap := by
  rw [SelfAdjointOperator.infSpectrum_eq_formInf _ (contFieldOp_bddBelow Λ hΛ g hg ρ hρ_nn hρ_int),
    contFieldOp_form_eq]
  rfl

/-- Nonnegativity `0 ≤ contFieldEnergyFock Λ hΛ g hg ρ hρ_nn hρ_int`. -/
theorem contFieldEnergyFock_nonneg (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    0 ≤ contFieldEnergyFock Λ hΛ g hg ρ hρ_nn hρ_int := by
  have hvac : vacuum PFPhotonSpace ∈ (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
      (ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)))
  refine le_csInf ⟨_, ⟨vacuum PFPhotonSpace, hvac⟩, norm_vacuum, rfl⟩ ?_
  rintro r ⟨Ψ, _, rfl⟩
  rw [contFieldForm_eval]
  exact add_nonneg (Hf_form_eval_nonneg Ψ)
    (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- Upper bound `contFieldEnergyFock ≤ (contFieldForm).eval Ψ` for any normalized `Ψ ∈ Q(H_f)`. -/
theorem contFieldEnergyFock_le_eval (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (Ψ : (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).domain) (hΨ : ‖Ψ.1‖ = 1) :
    contFieldEnergyFock Λ hΛ g hg ρ hρ_nn hρ_int ≤
      (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).eval Ψ := by
  have hbdd : BddBelow { r : ℝ | ∃ x : (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).domain,
      ‖(x : PFFockSpace)‖ = 1 ∧ r = (contFieldForm Λ hΛ g hg ρ hρ_nn hρ_int).eval x } := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, _, rfl⟩
    rw [contFieldForm_eval]
    exact add_nonneg (Hf_form_eval_nonneg x)
      (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  exact csInf_le hbdd ⟨Ψ, hΨ, rfl⟩

private lemma hasCompactSupport_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)

/-- Pointwise orthogonality of `(-i a) • Ψ` and `(b) • A(f) Ψ` for real `a, b` and normalized `Ψ`:
`‖(-i a) • Ψ + b • A(f) Ψ‖² = a² + b² ‖A(f) Ψ‖²`. -/
private lemma norm_sq_imag_smul_add_real_fieldOp (f : PFPhotonSpace) (a b : ℝ)
    {Ψ : PFFockSpace} (hΨ : Ψ ∈ (fieldOp f).domain) (hΨ_norm : ‖Ψ‖ = 1) :
    ‖((-Complex.I) * (a : ℂ)) • Ψ + (b : ℂ) • fieldOp f ⟨Ψ, hΨ⟩‖ ^ 2 =
      a ^ 2 + b ^ 2 * ‖fieldOp f ⟨Ψ, hΨ⟩‖ ^ 2 := by
  let u : PFFockSpace := ((-Complex.I) * (a : ℂ)) • Ψ
  let v : PFFockSpace := (b : ℂ) • fieldOp f ⟨Ψ, hΨ⟩
  have hre0 : (⟪u, v⟫_ℂ).re = 0 := by
    dsimp only [u, v]
    rw [inner_smul_left, inner_smul_right]
    have hsymm : starRingEnd ℂ ⟪Ψ, fieldOp f ⟨Ψ, hΨ⟩⟫_ℂ = ⟪Ψ, fieldOp f ⟨Ψ, hΨ⟩⟫_ℂ := by
      rw [inner_conj_symm]
      exact fieldOp_isFormalAdjoint f ⟨Ψ, hΨ⟩ ⟨Ψ, hΨ⟩
    have him0 : (⟪Ψ, fieldOp f ⟨Ψ, hΨ⟩⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hsymm
    have hcoeff : starRingEnd ℂ (-Complex.I * (a : ℂ)) * (b : ℂ) = Complex.I * ((a * b : ℝ) : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, Complex.ofReal_mul]
      ring
    rw [← mul_assoc, hcoeff, mul_assoc]
    have hreal : (((a * b : ℝ) : ℂ) * ⟪Ψ, fieldOp f ⟨Ψ, hΨ⟩⟫_ℂ).im = 0 := by
      rw [Complex.im_ofReal_mul, him0, mul_zero]
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, hreal]; ring
  have hnorm_add : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) u v
    change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 at h
    rw [hre0] at h
    linarith
  change ‖u + v‖ ^ 2 = _
  rw [hnorm_add]
  dsimp only [u, v]
  rw [norm_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    hΨ_norm, one_pow, mul_one]

/-- Component-wise vanishing of the paramagnetic cross term for real `φ ∈ C¹_c(ℝ³; ℝ)` and
normalized `Ψ ∈ Q(H_f)`: `‖(-i ∂_μ + e A_μ(x))(φ ⊗ Ψ)‖² = ∫ (∂_μ φ)² + e² ∫ φ² ‖A_μ(x) Ψ‖²`. -/
private lemma pfFullKin_real_prodState_μ (e Λ : ℝ) (hΛ : 0 < Λ)
    {φ : Vec3 → ℝ} (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (Ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) (hΨ_norm : ‖Ψ.1‖ = 1) (μ : Fin 3)
    (hφC_cd : ContDiff ℝ 1 (fun x : Vec3 => (φ x : ℂ)))
    (hφC_cs : HasCompactSupport (fun x : Vec3 => (φ x : ℂ)))
    (hφ2 : MemLp (fun x : Vec3 => (φ x : ℂ)) 2 (volume : Measure Vec3))
    (hρ_int : Integrable (fun x : Vec3 => (φ x) ^ 2) volume)
    (hmem_fd : lpSmulVec (hφ2.toLp (fun x => (φ x : ℂ))) Ψ.1 ∈ fullFormDomain 3) :
    ‖fullKinMap (sharpCutoffData Λ hΛ) (-e) μ ⟨lpSmulVec (hφ2.toLp (fun x => (φ x : ℂ))) Ψ.1, hmem_fd⟩‖ ^ 2 =
      (∫ x : Vec3, (fderiv ℝ φ x (stdBasis μ)) ^ 2) +
      e ^ 2 * ∫ x : Vec3, (φ x) ^ 2 * ‖fieldOp (couplingVec (sharpCutoffData Λ hΛ) x μ)
        ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Λ hΛ) x μ Ψ.2⟩‖ ^ 2 := by
  let data := sharpCutoffData Λ hΛ
  let φLp : Lp ℂ 2 (volume : Measure Vec3) := hφ2.toLp (fun x => (φ x : ℂ))
  have hderiv_ofReal : ∀ x : Vec3,
      fderiv ℝ (fun y : Vec3 => (φ y : ℂ)) x (stdBasis μ) = (fderiv ℝ φ x (stdBasis μ) : ℂ) := fun x => by
    have hd := (hcd.differentiable (by simp) x).hasFDerivAt
    have hc' := (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (stdBasis μ) = _
    rw [hc']; rfl
  rw [fullKinMap_apply]
  have hdom_m := (momOpVec_apply_lpSmulVec (K := PFFockSpace) hφC_cd hφC_cs μ Ψ.1).1
  have hact_m := (momOpVec_apply_lpSmulVec (K := PFFockSpace) hφC_cd hφC_cs μ Ψ.1).2
  have hdom_A := (fullFieldMultOp_lpSmulVec data μ φLp Ψ).1
  have hact_A := (fullFieldMultOp_lpSmulVec data μ φLp Ψ).2
  let dφ : Vec3 → ℂ := fun x => (-Complex.I) * fderiv ℝ (fun y : Vec3 => (φ y : ℂ)) x (stdBasis μ)
  have hdφ2 : MemLp dφ 2 (volume : Measure Vec3) :=
    (((hφC_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφC_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℂ => L (stdBasis μ)) (by simp))).const_mul _
  have hsub_m : (momOpTensor 3 μ).toPMap ⟨lpSmulVec φLp Ψ.1, (mem_iInf_submodule _ _).mp hmem_fd.1 μ⟩ =
      lpSmulVec (hdφ2.toLp dφ) Ψ.1 := by
    have h1 : (momOpTensor 3 μ).toPMap ⟨lpSmulVec φLp Ψ.1, (mem_iInf_submodule _ _).mp hmem_fd.1 μ⟩ =
        (momOpTensor 3 μ).toPMap ⟨lpSmulVec φLp Ψ.1, hdom_m⟩ :=
      congrArg (momOpTensor 3 μ).toPMap (Subtype.ext rfl)
    exact h1.trans hact_m
  have hsub_A : fullFieldMultOp data μ ⟨lpSmulVec φLp Ψ.1, hmem_fd.2⟩ =
      fullFieldMultOp data μ ⟨lpSmulVec φLp Ψ.1, hdom_A⟩ := rfl
  rw [hsub_m, hsub_A, DirectIntegral.norm_sq_eq_integral]
  let gLp : Lp ℂ 2 (volume : Measure Vec3) := hdφ2.toLp dφ
  let ALp : PFFullHilbert := fullFieldMultOp data μ ⟨lpSmulVec φLp Ψ.1, hdom_A⟩
  have hg_ae : (gLp : Vec3 → ℂ) =ᵐ[volume] dφ := hdφ2.coeFn_toLp
  have hφ_ae : (φLp : Vec3 → ℂ) =ᵐ[volume] fun x => (φ x : ℂ) := hφ2.coeFn_toLp
  have hA_ae : (ALp : Vec3 → PFFockSpace) =ᵐ[volume] fun x =>
      (φLp : Vec3 → ℂ) x • fieldOp (couplingVec data x μ)
        ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩ := hact_A
  have hae : (fun x : Vec3 => ‖((lpSmulVec gLp Ψ.1 - ((-e : ℝ) : ℂ) • ALp : PFFullHilbert) :
          Vec3 → PFFockSpace) x‖ ^ 2) =ᵐ[volume]
      fun x : Vec3 => (fderiv ℝ φ x (stdBasis μ)) ^ 2 +
        e ^ 2 * ((φ x) ^ 2 * ‖fieldOp (couplingVec data x μ)
          ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub (lpSmulVec gLp Ψ.1) (((-e : ℝ) : ℂ) • ALp),
      lpSmulVec_coeFn_ae gLp Ψ.1, hg_ae,
      Lp.coeFn_smul ((-e : ℝ) : ℂ) ALp, hA_ae, hφ_ae] with x h1 h2 h3 h4 h5 h6
    have hx_eq : ((lpSmulVec gLp Ψ.1 - ((-e : ℝ) : ℂ) • ALp : PFFullHilbert) :
        Vec3 → PFFockSpace) x =
        ((-Complex.I) * (fderiv ℝ φ x (stdBasis μ) : ℂ)) • Ψ.1 +
        ((e * φ x : ℝ) : ℂ) • fieldOp (couplingVec data x μ)
          ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩ := by
      have hs1 : ((lpSmulVec gLp Ψ.1 - ((-e : ℝ) : ℂ) • ALp : PFFullHilbert) : Vec3 → PFFockSpace) x =
          (lpSmulVec gLp Ψ.1 : Vec3 → PFFockSpace) x -
          (((((-e : ℝ) : ℂ) • ALp) : PFFullHilbert) : Vec3 → PFFockSpace) x := h1
      have hs4 : (((((-e : ℝ) : ℂ) • ALp) : PFFullHilbert) : Vec3 → PFFockSpace) x =
          ((-e : ℝ) : ℂ) • (ALp : Vec3 → PFFockSpace) x := h4
      rw [hs1, hs4, h2, h3, h5, h6]
      dsimp only [dφ]
      rw [hderiv_ofReal x, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, smul_smul, Complex.ofReal_mul]
    have hdom_x : Ψ.1 ∈ (fieldOp (couplingVec data x μ)).domain :=
      Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2
    have hnorm := norm_sq_imag_smul_add_real_fieldOp (couplingVec data x μ) (fderiv ℝ φ x (stdBasis μ)) (e * φ x)
      hdom_x hΨ_norm
    rw [hx_eq]
    exact hnorm.trans (by rw [mul_pow, mul_assoc])
  have hint1 : Integrable (fun x : Vec3 => (fderiv ℝ φ x (stdBasis μ)) ^ 2) volume :=
    (((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis μ)) (by simp)))
  have hint2 : Integrable (fun x : Vec3 => (φ x) ^ 2 * ‖fieldOp (couplingVec data x μ)
      ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) volume := by
    have h := (integrable_rho_mul_inner_fieldOpAt data μ hρ_int Ψ Ψ).re
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ((((φ x) ^ 2 : ℝ) : ℂ) * ⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul]
    have hsq : (⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = ‖fieldOpAt data x μ Ψ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]; rfl
  rw [integral_congr_ae hae, integral_add hint1 (hint2.const_mul (e ^ 2)), integral_const_mul]

/-- **Exact Real-Electron Product-State Identity (Paper I, Section 4.4)**:
for EVERY real `φ ∈ C¹_c(ℝ³; ℝ)` with `∫ (φ x)² = 1` and EVERY normalized `Ψ ∈ Q(H_f)`, the
paramagnetic cross term vanishes pointwise and
`q_H[φ ⊗ Ψ] = (c / 2) ∫ ‖∇φ‖² + q_{field}^{ℝ³}(Λ, c e² / 2, φ²)[Ψ]`. -/
theorem pfFullForm_eval_real_prodState (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    {φ : Vec3 → ℝ} (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (hφ_norm : ∫ x : Vec3, (φ x) ^ 2 = 1)
    (Ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) (hΨ_norm : ‖Ψ.1‖ = 1) :
    let hφC_cd : ContDiff ℝ 1 (fun x : Vec3 => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd
    let hφC_cs : HasCompactSupport (fun x : Vec3 => (φ x : ℂ)) := hcs.comp_left Complex.ofReal_zero
    let hφ2 : MemLp (fun x : Vec3 => (φ x : ℂ)) 2 (volume : Measure Vec3) :=
      hφC_cd.continuous.memLp_of_hasCompactSupport hφC_cs
    let hρ_int : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
      (hcd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs)
    ∃ hmem : lpSmulVec (hφ2.toLp (fun x => (φ x : ℂ))) Ψ.1 ∈ (pfFullForm c e Λ hc hΛ).domain,
      ‖hφ2.toLp (fun x => (φ x : ℂ))‖ = 1 ∧
      (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec (hφ2.toLp (fun x => (φ x : ℂ))) Ψ.1, hmem⟩ =
        (c / 2) * (∫ x : Vec3, ‖fderiv ℝ φ x‖ ^ 2) +
        (contFieldForm Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
          (fun _ => sq_nonneg _) hρ_int).eval Ψ := by
  intro hφC_cd hφC_cs hφ2 hρ_int
  let data := sharpCutoffData Λ hΛ
  let φLp : Lp ℂ 2 (volume : Measure Vec3) := hφ2.toLp (fun x => (φ x : ℂ))
  have hφLp_norm : ‖φLp‖ = 1 := by
    have hsq : ‖φLp‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have hcongr : (fun x : Vec3 => ‖(φLp : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => (φ x) ^ 2 := by
        filter_upwards [hφ2.coeFn_toLp] with x hx
        rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hcongr, hφ_norm]
    nlinarith [norm_nonneg φLp]
  have hmem_Hf : lpSmulVec φLp Ψ.1 ∈ ((HfTensor 3).form (HfTensor_bddBelow 3)).domain :=
    lpSmulVec_mem_HfTensor_form_3 φLp Ψ
  have hmem_mom : lpSmulVec φLp Ψ.1 ∈ ⨅ μ : Fin 3, (momOpTensor 3 μ).toPMap.domain :=
    (mem_iInf_submodule _ _).mpr fun μ => (momOpVec_apply_lpSmulVec hφC_cd hφC_cs μ Ψ.1).1
  have hmem_fd : lpSmulVec φLp Ψ.1 ∈ fullFormDomain 3 := ⟨hmem_mom, hmem_Hf⟩
  have hmem : lpSmulVec φLp Ψ.1 ∈ (pfFullForm c e Λ hc hΛ).domain := by
    rw [pfFullForm, fullForm_domain_eq]; exact hmem_fd
  refine ⟨hmem, hφLp_norm, ?_⟩
  have hfe : (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φLp Ψ.1, hmem⟩ =
      (c / 2) * ∑ μ : Fin 3, ‖fullKinMap data (-e) μ ⟨lpSmulVec φLp Ψ.1, hmem_fd⟩‖ ^ 2 +
      ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨lpSmulVec φLp Ψ.1, hmem_Hf⟩ := by
    have h := fullForm_eval (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos ⟨lpSmulVec φLp Ψ.1, hmem⟩
    rw [one_pow, one_mul] at h
    exact h
  have hcf := contFieldForm_eval Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
    (fun _ => sq_nonneg _) hρ_int Ψ
  rw [hfe, hcf]
  have hHf_eq : ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨lpSmulVec φLp Ψ.1, hmem_Hf⟩ =
      ((Hf 3).form (Hf_bddBelow 3)).eval Ψ := by
    rw [HfTensor_form_eval_lpSmulVec_3 φLp Ψ, hφLp_norm, one_pow, one_mul]
  rw [hHf_eq]
  have hsum_kin : ∑ μ : Fin 3, ‖fullKinMap data (-e) μ ⟨lpSmulVec φLp Ψ.1, hmem_fd⟩‖ ^ 2 =
      ∑ μ : Fin 3, ((∫ x : Vec3, (fderiv ℝ φ x (stdBasis μ)) ^ 2) +
        e ^ 2 * ∫ x : Vec3, (φ x) ^ 2 * ‖fieldOp (couplingVec data x μ)
          ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) :=
    Finset.sum_congr rfl fun μ _ =>
      pfFullKin_real_prodState_μ e Λ hΛ hcd hcs Ψ hΨ_norm μ hφC_cd hφC_cs hφ2 hρ_int hmem_fd
  rw [hsum_kin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint_df : ∀ μ : Fin 3, Integrable (fun x : Vec3 => (fderiv ℝ φ x (stdBasis μ)) ^ 2) volume := fun μ =>
    (((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq ((hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis μ)) (by simp)))
  have hint_A : ∀ μ : Fin 3, Integrable (fun x : Vec3 => (φ x) ^ 2 * ‖fieldOp (couplingVec data x μ)
      ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) volume := fun μ => by
    have h := (integrable_rho_mul_inner_fieldOpAt data μ hρ_int Ψ Ψ).re
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ((((φ x) ^ 2 : ℝ) : ℂ) * ⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul]
    have hsq : (⟪fieldOpAt data x μ Ψ, fieldOpAt data x μ Ψ⟫_ℂ).re = ‖fieldOpAt data x μ Ψ‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hsq]; rfl
  rw [← integral_finsetSum Finset.univ fun μ _ => hint_df μ,
    ← integral_finsetSum Finset.univ fun μ _ => hint_A μ]
  have hgrad_eq : (fun x : Vec3 => ∑ μ : Fin 3, (fderiv ℝ φ x (stdBasis μ)) ^ 2) =
      fun x : Vec3 => ‖fderiv ℝ φ x‖ ^ 2 := by
    ext x
    rw [← norm_gradC_sq_eq_opNorm_fderiv_sq φ x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [gradC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hA_eq : (fun x : Vec3 => ∑ μ : Fin 3, (φ x) ^ 2 * ‖fieldOp (couplingVec data x μ)
      ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2) =
      fun x : Vec3 => (φ x) ^ 2 * ∑ μ : Fin 3, ‖fieldOp (couplingVec data x μ)
        ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2 := by
    ext x; rw [Finset.mul_sum]
  rw [hgrad_eq, hA_eq]
  ring

/-- **Paper I, Equation (`eq:ELL-MF`) — General Product-State Upper Bound**:
for ALL `c > 0`, `Λ > 0`, `e : ℝ` and EVERY real `φ ∈ C¹_c(ℝ³; ℝ)` with `∫ (φ x)² = 1`,
`E_0(c, e, Λ) ≤ E_LL(c, e, Λ) ≤ (c / 2) ∫ ‖∇φ‖² + E_field_fock^{ℝ³}(Λ, c e² / 2, φ²)`. -/
theorem E_LL_full_le_kinetic_add_contFieldEnergyFock (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    {φ : Vec3 → ℝ} (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (hφ_norm : ∫ x : Vec3, (φ x) ^ 2 = 1) :
    let hρ_int : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
      (hcd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs)
    E0_full c e Λ ≤ E_LL_full c e Λ ∧
    E_LL_full c e Λ ≤
      (c / 2) * (∫ x : Vec3, ‖fderiv ℝ φ x‖ ^ 2) +
      contFieldEnergyFock Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int := by
  intro hρ_int
  refine ⟨E0_full_le_E_LL_full hc hΛ, ?_⟩
  rw [E_LL_full, dite_eq_left ⟨hc, hΛ⟩]
  have hbdd_ELL : BddBelow { r : ℝ | ∃ (φ' : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
      (hmem : lpSmulVec φ' Ψ ∈ (pfFullForm c e Λ hc hΛ).domain),
      ‖φ'‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval ⟨lpSmulVec φ' Ψ, hmem⟩ } :=
    ⟨0, by rintro r ⟨_, _, hmem, _, _, rfl⟩; exact fullForm_eval_nonneg _ c (-e) 1 hc one_pos ⟨_, hmem⟩⟩
  have hvac : vacuum PFPhotonSpace ∈ (contFieldForm Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
      (fun _ => sq_nonneg _) hρ_int).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
      (ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)))
  have hne_F : { r : ℝ | ∃ Ψ : (contFieldForm Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
      (fun _ => sq_nonneg _) hρ_int).domain,
      ‖(Ψ : PFFockSpace)‖ = 1 ∧
      r = (contFieldForm Λ hΛ (c * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int).eval Ψ }.Nonempty :=
    ⟨_, ⟨vacuum PFPhotonSpace, hvac⟩, norm_vacuum, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf hne_F ?_
  rintro r ⟨Ψ, hΨ_norm, rfl⟩
  rw [sub_le_iff_le_add']
  obtain ⟨hmem, hφLp_norm, heval⟩ :=
    pfFullForm_eval_real_prodState c e Λ hc hΛ hcd hcs hφ_norm Ψ hΨ_norm
  rw [← heval]
  exact csInf_le hbdd_ELL ⟨_, Ψ.1, hmem, hφLp_norm, hΨ_norm, rfl⟩

/-- **Paper I, Equation (`eq:ELL-MF`) — Working-Unit Product-State Upper Bound** (`C¹_c` form,
covering both `C_c^∞` and the `C^{1,1}` minimizer `uStar`):
`E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (λ / 2) ∫ ‖∇φ‖² + E_field_fock^{ℝ³}(g, φ²)` with `g = λ e² / 2`. -/
theorem E_LL_working_le_kinetic_add_workingContFieldEnergyFock (lam e : ℝ) (hlam : 0 < lam)
    {φ : Vec3 → ℝ} (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (hφ_norm : ∫ x : Vec3, (φ x) ^ 2 = 1) :
    let hρ_int : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
      (hcd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs)
    E0_working lam e ≤ E_LL_working lam e ∧
    E_LL_working lam e ≤
      (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ φ x‖ ^ 2) +
      workingContFieldEnergyFock (lam * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int :=
  E_LL_full_le_kinetic_add_contFieldEnergyFock lam e Real.pi hlam Real.pi_pos hcd hcs hφ_norm

/-- **Paper I, Equation (`eq:ELL-MF`) — Smooth Compact-Support Working-Unit Form** (`φ ∈ C_c^∞(ℝ³; ℝ)`):
`E_0(H^{(λ)}) ≤ E_LL(H^{(λ)}) ≤ (λ / 2) ∫ ‖∇φ‖² + E_field_fock^{ℝ³}(g, φ²)`. -/
theorem E_LL_working_le_kinetic_add_workingContFieldEnergyFock_smooth (lam e : ℝ) (hlam : 0 < lam)
    {φ : Vec3 → ℝ} (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hφ_norm : ∫ x : Vec3, (φ x) ^ 2 = 1) :
    let hρ_int : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
      (hcd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs)
    E0_working lam e ≤ E_LL_working lam e ∧
    E_LL_working lam e ≤
      (lam / 2) * (∫ x : Vec3, ‖fderiv ℝ φ x‖ ^ 2) +
      workingContFieldEnergyFock (lam * e ^ 2 / 2) (by positivity) (fun x => (φ x) ^ 2)
        (fun _ => sq_nonneg _) hρ_int :=
  E_LL_working_le_kinetic_add_workingContFieldEnergyFock lam e hlam (hcd.of_le (by simp)) hcs hφ_norm

/-- Vacuum trial-state upper bound on `contFieldEnergyFock`:
`E_field_fock^{ℝ³}(Λ, g, ρ) ≤ g * (Λ² / (4 π²)) * ∫ ρ`. -/
theorem contFieldEnergyFock_le_vacuum (Λ : ℝ) (hΛ : 0 < Λ) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    contFieldEnergyFock Λ hΛ g hg ρ hρ_nn hρ_int ≤
      g * (Λ ^ 2 / (4 * Real.pi ^ 2)) * ∫ x : Vec3, ρ x := by
  let data := sharpCutoffData Λ hΛ
  have hvac_Hf : vacuum PFPhotonSpace ∈ (Hf 3).toPMap.domain :=
    ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3))
  have hvac_q0 : vacuum PFPhotonSpace ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hvac_Hf
  have hle := contFieldEnergyFock_le_eval Λ hΛ g hg ρ hρ_nn hρ_int
    ⟨vacuum PFPhotonSpace, hvac_q0⟩ norm_vacuum
  refine hle.trans_eq ?_
  rw [contFieldForm_eval]
  have hHf0 : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨vacuum PFPhotonSpace, hvac_q0⟩ = 0 := by
    rw [(Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨vacuum PFPhotonSpace, hvac_Hf⟩]
    have h0 : (Hf 3).toPMap ⟨vacuum PFPhotonSpace, hvac_Hf⟩ = 0 := by
      ext n
      change (dGamma (photonEnergyOp 3)).toPMap ⟨vacuum PFPhotonSpace, hvac_Hf⟩ n = 0
      rw [dGamma_apply]
      cases n with
      | zero =>
        have hv0 : vacuum PFPhotonSpace 0 ∈ (dGammaSectorPre 0 (photonEnergyOp 3).toPMap).domain := by
          rw [vacuum_apply_zero, ← SymHilbert.symPow_zero_eq_vacuumZero (0 : PFPhotonSpace)]
          exact symPow_mem_symCore (0 : (photonEnergyOp 3).toPMap.domain)
        rw [((dGammaSectorPre_le_dGammaSector 0 (photonEnergyOp 3)).2 (x := ⟨vacuum PFPhotonSpace 0, hv0⟩) rfl).symm]
        exact dGammaSectorPre_zero _ _
      | succ m =>
        have h0s : (⟨vacuum PFPhotonSpace (m + 1), hvac_Hf.1 (m + 1)⟩ :
            (dGammaSector (m + 1) (photonEnergyOp 3)).toPMap.domain) = 0 :=
          Subtype.ext (vacuum_apply_succ m)
        rw [h0s, LinearPMap.map_zero]
    rw [h0, inner_zero_right, Complex.zero_re]
  have hfield_vac : ∀ x : Vec3,
      ∑ μ : Fin 3, ‖fieldOp (couplingVec data x μ)
        ⟨vacuum PFPhotonSpace, Hf_form_domain_le_createDomain_couplingVec data x μ hvac_q0⟩‖ ^ 2 =
      Λ ^ 2 / (4 * Real.pi ^ 2) := fun x => by
    have hterm : ∀ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ)
          ⟨vacuum PFPhotonSpace, Hf_form_domain_le_createDomain_couplingVec data x μ hvac_q0⟩‖ ^ 2 =
        ‖couplingVec data x μ‖ ^ 2 := fun μ => by
      have h1 : ‖fieldOp (couplingVec data x μ)
          ⟨vacuum PFPhotonSpace, Hf_form_domain_le_createDomain_couplingVec data x μ hvac_q0⟩‖ ^ 2 =
          (⟪fieldOp (couplingVec data x μ) ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩,
            fieldOp (couplingVec data x μ) ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩⟫_ℂ).re := by
        have hsq : (⟪fieldOp (couplingVec data x μ) ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩,
            fieldOp (couplingVec data x μ) ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩⟫_ℂ).re =
            ‖fieldOp (couplingVec data x μ) ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [hsq]
      have h2 : (⟪couplingVec data x μ, couplingVec data x μ⟫_ℂ).re = ‖couplingVec data x μ‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [h1, inner_fieldOp_vacuum, h2]
    simp_rw [hterm]
    exact sum_norm_sq_couplingVec_sharpCutoffData Λ hΛ x
  change ((Hf 3).form (Hf_bddBelow 3)).eval ⟨vacuum PFPhotonSpace, hvac_q0⟩ +
      g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ)
          ⟨vacuum PFPhotonSpace, Hf_form_domain_le_createDomain_couplingVec data x μ hvac_q0⟩‖ ^ 2 = _
  rw [hHf0, zero_add]
  simp_rw [hfield_vac]
  rw [integral_mul_const]
  ring

/-- **Paper I, Section 3.1 & Remark 3.6 (`rem:window`, Vacuum Trial-State Upper Bound)**:
spreading out a smooth real electron wavepacket with the photon vacuum gives
`E_0(c, e, Λ) ≤ E_LL(c, e, Λ) ≤ c e² Λ² / (8 π²)`. -/
theorem E_LL_full_le_vacuum_energy (c e Λ : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    E0_full c e Λ ≤ E_LL_full c e Λ ∧ E_LL_full c e Λ ≤ c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2) := by
  refine ⟨E0_full_le_E_LL_full hc hΛ, ?_⟩
  obtain ⟨u, hu_cd, hu_cs, hu_nn, hu_norm⟩ := exists_normalized_smooth_nonneg 3
  have hpi := Real.pi_pos
  have hbound_R : ∀ R : ℝ, 0 < R →
      E_LL_full c e Λ ≤
        (c / 2) * (R ^ (-2 : ℝ) * (∫ x : Vec3, ‖fderiv ℝ u x‖ ^ 2)) +
        c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2) := fun R hR => by
    let φR : Vec3 → ℝ := Scaling.dilate R u
    have hcd1 : ContDiff ℝ 1 u := hu_cd.of_le (by simp)
    have hadm : Scaling.Admissible (volume : Measure Vec3) u := ⟨hcd1, hu_cs, hu_nn, hu_norm⟩
    have hadmR : Scaling.Admissible (volume : Measure Vec3) φR := Scaling.admissible_dilate hR hadm
    have hstep := (E_LL_full_le_kinetic_add_contFieldEnergyFock c e Λ hc hΛ hadmR.1 hadmR.2.1 hadmR.2.2.2).2
    have hkinR : ∫ x : Vec3, ‖fderiv ℝ φR x‖ ^ 2 = R ^ (-2 : ℝ) * ∫ x : Vec3, ‖fderiv ℝ u x‖ ^ 2 :=
      Scaling.kinetic_dilate hR hcd1
    have hvac_le : contFieldEnergyFock Λ hΛ (c * e ^ 2 / 2) (by positivity)
        (fun x => (φR x) ^ 2) (fun _ => sq_nonneg _)
        ((hadmR.1.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hadmR.2.1)) ≤
        c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2) := by
      calc contFieldEnergyFock Λ hΛ (c * e ^ 2 / 2) (by positivity)
              (fun x => (φR x) ^ 2) (fun _ => sq_nonneg _)
              ((hadmR.1.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hadmR.2.1))
          ≤ c * e ^ 2 / 2 * (Λ ^ 2 / (4 * Real.pi ^ 2)) * ∫ x : Vec3, (φR x) ^ 2 :=
            contFieldEnergyFock_le_vacuum Λ hΛ (c * e ^ 2 / 2) (by positivity)
              (fun x => (φR x) ^ 2) (fun _ => sq_nonneg _) _
        _ = c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2) := by rw [hadmR.2.2.2]; ring
    rw [hkinR] at hstep
    linarith
  have hlim : Tendsto (fun R : ℝ =>
      (c / 2) * (R ^ (-2 : ℝ) * (∫ x : Vec3, ‖fderiv ℝ u x‖ ^ 2)) +
      c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2))
      atTop (𝓝 (c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2))) := by
    have hpow : Tendsto (fun R : ℝ => R ^ (-2 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa using ((hpow.mul_const _).const_mul (c / 2)).add_const (c * e ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2))
  exact ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact hbound_R R hR)

/-- **Paper I, Remark 3.6 (`rem:window`)** in physical units:
`E_0(α, Λ) ≤ E_LL(α, Λ) ≤ α Λ² / (2 π)` for all `α > 0, Λ > 0`. -/
theorem E0_le_vacuum_energy {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 < Λ) :
    E0 α Λ ≤ E_LL α Λ ∧ E_LL α Λ ≤ α * Λ ^ 2 / (2 * Real.pi) := by
  have h := E_LL_full_le_vacuum_energy 1 (Real.sqrt (4 * Real.pi * α)) Λ one_pos hΛ
  have hpi := Real.pi_pos
  have heq : 1 * (Real.sqrt (4 * Real.pi * α)) ^ 2 * Λ ^ 2 / (8 * Real.pi ^ 2) =
      α * Λ ^ 2 / (2 * Real.pi) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hpi.ne']; ring
  exact ⟨h.1, h.2.trans_eq heq⟩

end ContinuumFieldEnergyAndProductBound

/-! ### Section 4: Discharge of `PaperI/Virial.lean` (`cor:virial`, Corollary 8.4) -/

section VirialDischarge

open Classical in
/-- Closed kinetic quadratic-form value `(c / 2) ∑_μ ‖(p_μ + e A_{Λ,μ}) Ψ‖²` on `fullFormDomain 3`. -/
def pfKineticEnergyI (c e Λ : ℝ) (Ψ : PFFullHilbert) : ℝ :=
  if h : 0 < c ∧ 0 < Λ ∧ Ψ ∈ fullFormDomain 3 then
    (pfFullKineticForm c e Λ h.1 h.2.1).eval ⟨Ψ, h.2.2⟩
  else 0

open Classical in
/-- Closed field quadratic-form value `q_{I ⊗ H_f}[Ψ]` on `Q(I ⊗ H_f)`. -/
def pfFieldEnergyI (Ψ : PFFullHilbert) : ℝ :=
  if h : Ψ ∈ pfFullFieldForm.domain then pfFullFieldForm.eval ⟨Ψ, h⟩ else 0

open Classical in
/-- Closed total quadratic-form value `q_{c,e,Λ}[Ψ]` on `fullFormDomain 3`. -/
def pfFullEnergyI (c e Λ : ℝ) (Ψ : PFFullHilbert) : ℝ :=
  if h : 0 < c ∧ 0 < Λ ∧ Ψ ∈ fullFormDomain 3 then
    (pfFullForm c e Λ h.1 h.2.1).eval
      ⟨Ψ, (fullForm_domain_eq (sharpCutoffData Λ h.2.1) c (-e) 1 h.1 one_pos).symm ▸ h.2.2⟩
  else 0

lemma pfFullEnergyI_eq_add {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) :
    pfFullEnergyI c e Λ Ψ = pfKineticEnergyI c e Λ Ψ + pfFieldEnergyI Ψ := by
  have hcl_eq : (pfFullForm c e Λ hc hΛ).closure = pfFullForm c e Λ hc hΛ :=
    SemiboundedForm.closure_eq_self (fullForm_isClosed (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos)
  have hcl_dom : Ψ ∈ (pfFullForm c e Λ hc hΛ).closure.domain := by
    rw [hcl_eq, pfFullForm, fullForm_domain_eq]; exact hΨ
  obtain ⟨hkin, hfld, hsplit⟩ := pfFullForm_closure_eval_eq_add c e Λ hc hΛ ⟨Ψ, hcl_dom⟩
  have hev : (pfFullForm c e Λ hc hΛ).closure.eval ⟨Ψ, hcl_dom⟩ =
      (pfFullForm c e Λ hc hΛ).eval
        ⟨Ψ, (fullForm_domain_eq (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos).symm ▸ hΨ⟩ := by
    have aux : ∀ {q₁ q₂ : SemiboundedForm PFFullHilbert} (hq : q₁ = q₂)
        (h1 : Ψ ∈ q₁.domain) (h2 : Ψ ∈ q₂.domain), q₁.eval ⟨Ψ, h1⟩ = q₂.eval ⟨Ψ, h2⟩ := by
      rintro q₁ _ rfl _ _; rfl
    exact aux hcl_eq hcl_dom _
  rw [pfFullEnergyI, dite_eq_left ⟨hc, hΛ, hΨ⟩, pfKineticEnergyI, dite_eq_left ⟨hc, hΛ, hΨ⟩,
    pfFieldEnergyI, dite_eq_left hfld, ← hev, hsplit]

lemma pfKineticEnergyI_scale {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) :
    pfKineticEnergyI c e Λ Ψ = c * pfKineticEnergyI 1 e Λ Ψ := by
  rw [pfKineticEnergyI, dite_eq_left ⟨hc, hΛ, hΨ⟩, pfKineticEnergyI, dite_eq_left ⟨one_pos, hΛ, hΨ⟩]
  dsimp only [pfFullKineticForm]
  rw [fullKineticForm_eval, fullKineticForm_eval, ← mul_assoc]
  congr 1; ring

lemma E0_full_le_pfFullEnergyI {c e Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {Ψ : PFFullHilbert} (hΨ : Ψ ∈ fullFormDomain 3) (hnorm : ‖Ψ‖ = 1) :
    E0_full c e Λ ≤ pfFullEnergyI c e Λ Ψ := by
  rw [E0_full, dite_eq_left ⟨hc, hΛ⟩, infSpectrum_pfFullHamiltonian_eq_formInf,
    pfFullEnergyI, dite_eq_left ⟨hc, hΛ, hΨ⟩]
  have hbdd : BddBelow { r : ℝ | ∃ x : (pfFullForm c e Λ hc hΛ).domain,
      ‖(x : PFFullHilbert)‖ = 1 ∧ r = (pfFullForm c e Λ hc hΛ).eval x } :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact fullForm_eval_nonneg _ c (-e) 1 hc one_pos x⟩
  exact csInf_le hbdd ⟨⟨Ψ, (fullForm_domain_eq _ c (-e) 1 hc one_pos).symm ▸ hΨ⟩, hnorm, rfl⟩

/-- **Paper I, Corollary 8.4 (`cor:virial`) — Concrete Form-Domain Discharge of `PaperI/Virial.lean`**
(parameterized by `0 < E_0` and `E_0(α, c Λ) / E_0(α, Λ) → c^{12/7}` for `c ∈ [1/2, 3/2]`):
for any family of normalized approximate minimizers `Ψ i ∈ fullFormDomain 3` with
`q_H[Ψ i] ≤ (1 + ε' i) E_0(α i, Λ i)` and `ε' → 0`,
`⟨𝒯⟩ / E_0 → 5 / 7` and `⟨H_f⟩ / E_0 → 2 / 7`. -/
theorem paperI_cor_virial_of_E0_pos {ι : Type*} {l : Filter ι}
    {α Λ ε' e : ι → ℝ} {Ψ : ι → PFFullHilbert}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (he : ∀ᶠ i in l, (e i) ^ 2 = 4 * Real.pi * α i)
    (hE_pos : ∀ᶠ i in l, 0 < E0 (α i) (Λ i))
    (hE_scale : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Tendsto (fun i => E0 (α i) (c * Λ i) / E0 (α i) (Λ i)) l (𝓝 (c ^ (12 / 7 : ℝ))))
    (hε' : Tendsto ε' l (𝓝 0))
    (hΨ : ∀ᶠ i in l,
      Ψ i ∈ fullFormDomain 3 ∧
      ‖Ψ i‖ = 1 ∧
      pfFullEnergyI 1 (e i) (Λ i) (Ψ i) ≤ (1 + ε' i) * E0 (α i) (Λ i)) :
    Tendsto (fun i => pfKineticEnergyI 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (5 / 7)) ∧
    Tendsto (fun i => pfFieldEnergyI (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (2 / 7)) := by
  let S : Set ι := { i | (0 < α i ∧ 0 < Λ i) ∧ (e i) ^ 2 = 4 * Real.pi * α i ∧
    0 < E0 (α i) (Λ i) ∧
    (Ψ i ∈ fullFormDomain 3 ∧ ‖Ψ i‖ = 1 ∧
      pfFullEnergyI 1 (e i) (Λ i) (Ψ i) ≤ (1 + ε' i) * E0 (α i) (Λ i)) }
  have hS : S ∈ l := hpos.and (he.and (hE_pos.and hΨ))
  let lS : Filter S := Filter.comap Subtype.val l
  have hlim_Ec : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Tendsto (fun x : S => E0_full c (e x.1) (Λ x.1) / E0 (α x.1) (Λ x.1)) lS (𝓝 (c ^ (5 / 7 : ℝ))) := by
    intro c hcI
    have hc : 0 < c := by linarith [hcI.1]
    have ht : Tendsto (fun i => c⁻¹ * (E0 (α i) (c * Λ i) / E0 (α i) (Λ i))) l
        (𝓝 (c⁻¹ * c ^ (12 / 7 : ℝ))) :=
      (hE_scale c hcI).const_mul c⁻¹
    have hexp : c⁻¹ * c ^ (12 / 7 : ℝ) = c ^ (5 / 7 : ℝ) := by
      have h := virial_exponent hc one_pos
      simpa using h
    rw [hexp] at ht
    refine (ht.comp tendsto_comap).congr fun x => ?_
    obtain ⟨⟨_, hΛ⟩, hei, _, _⟩ := x.2
    have hsc := E0_full_virial_scaling (c := c) (e := e x.1) (Λ := Λ x.1) hc hΛ
    rw [E0_full_eq_E0 hei] at hsc
    dsimp only [Function.comp]
    rw [hsc, mul_div_assoc]
  have hvar : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ x : S,
      E0_full c (e x.1) (Λ x.1) ≤
        (1 + ε' x.1) * E0 (α x.1) (Λ x.1) + (c - 1) * pfKineticEnergyI 1 (e x.1) (Λ x.1) (Ψ x.1) := by
    intro c hcI x
    have hc : 0 < c := by linarith [hcI.1]
    obtain ⟨⟨_, hΛ⟩, _, _, hdom, hnorm, hup⟩ := x.2
    have hle := E0_full_le_pfFullEnergyI (e := e x.1) hc hΛ hdom hnorm
    rw [pfFullEnergyI_eq_add hc hΛ hdom, pfKineticEnergyI_scale hc hΛ hdom] at hle
    have h1 := pfFullEnergyI_eq_add (e := e x.1) one_pos hΛ hdom
    linarith
  have hT_sub : Tendsto (fun x : S => pfKineticEnergyI 1 (e x.1) (Λ x.1) (Ψ x.1) / E0 (α x.1) (Λ x.1))
      lS (𝓝 (5 / 7)) :=
    virial_kinetic (l := lS) (E := fun x : S => E0 (α x.1) (Λ x.1))
      (T := fun x : S => pfKineticEnergyI 1 (e x.1) (Λ x.1) (Ψ x.1))
      (ε' := fun x : S => ε' x.1)
      (Ec := fun c (x : S) => E0_full c (e x.1) (Λ x.1))
      (fun x => x.2.2.2.1) (hε'.comp tendsto_comap) hlim_Ec hvar
  have hF_sub : Tendsto (fun x : S => pfFieldEnergyI (Ψ x.1) / E0 (α x.1) (Λ x.1)) lS (𝓝 (2 / 7)) := by
    have hF' := virial_field (l := lS) (E := fun x : S => E0 (α x.1) (Λ x.1))
      (T := fun x : S => pfKineticEnergyI 1 (e x.1) (Λ x.1) (Ψ x.1))
      (ε' := fun x : S => ε' x.1)
      (Hexp := fun x : S => pfFullEnergyI 1 (e x.1) (Λ x.1) (Ψ x.1))
      (fun x => x.2.2.2.1) (hε'.comp tendsto_comap) hT_sub
      (fun x => by
        obtain ⟨⟨_, hΛ⟩, hei, _, hdom, hnorm, _⟩ := x.2
        rw [← E0_full_eq_E0 hei]
        exact E0_full_le_pfFullEnergyI one_pos hΛ hdom hnorm)
      (fun x => x.2.2.2.2.2.2)
    refine hF'.congr fun x => ?_
    obtain ⟨⟨_, hΛ⟩, _, _, hdom, _, _⟩ := x.2
    rw [pfFullEnergyI_eq_add one_pos hΛ hdom, add_sub_cancel_left]
  exact ⟨(Filter.tendsto_comap'_iff (Subtype.range_coe.symm ▸ hS)).mp hT_sub,
    (Filter.tendsto_comap'_iff (Subtype.range_coe.symm ▸ hS)).mp hF_sub⟩

/-- **Paper I, Corollary 8.4 (`cor:virial`) from Leading Asymptotics**:
given `E_0(α, c Λ) / (c_α α^{2/7} (c Λ)^{12/7}) → 1` for every `c ∈ [1/2, 3/2]` (which
`MainTheorem.lean` supplies unconditionally via Theorem 1.1), discharges `0 < E_0` and proves
`⟨𝒯⟩ / E_0 → 5 / 7` and `⟨H_f⟩ / E_0 → 2 / 7`. -/
theorem paperI_cor_virial_of_leading_asymp {ι : Type*} {l : Filter ι}
    {α Λ ε' e : ι → ℝ} {Ψ : ι → PFFullHilbert}
    (hpos : ∀ᶠ i in l, 0 < α i ∧ 0 < Λ i)
    (he : ∀ᶠ i in l, (e i) ^ 2 = 4 * Real.pi * α i)
    (hasymp : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Tendsto (fun i => E0 (α i) (c * Λ i) /
          (c_alpha * (α i) ^ (2 / 7 : ℝ) * (c * Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1))
    (hε' : Tendsto ε' l (𝓝 0))
    (hΨ : ∀ᶠ i in l,
      Ψ i ∈ fullFormDomain 3 ∧
      ‖Ψ i‖ = 1 ∧
      pfFullEnergyI 1 (e i) (Λ i) (Ψ i) ≤ (1 + ε' i) * E0 (α i) (Λ i)) :
    Tendsto (fun i => pfKineticEnergyI 1 (e i) (Λ i) (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (5 / 7)) ∧
    Tendsto (fun i => pfFieldEnergyI (Ψ i) / E0 (α i) (Λ i)) l (𝓝 (2 / 7)) := by
  have hcA_pos : 0 < c_alpha := c_alpha_pos
  have h1 : Tendsto (fun i => E0 (α i) (Λ i) /
      (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ))) l (𝓝 1) := by
    simpa using hasymp 1 ⟨by norm_num, by norm_num⟩
  have hE_pos : ∀ᶠ i in l, 0 < E0 (α i) (Λ i) := by
    filter_upwards [hpos, h1.eventually (lt_mem_nhds zero_lt_one)] with i ⟨hα, hΛ⟩ hr
    have hD : 0 < c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ) := by positivity
    exact (div_pos_iff_of_pos_right hD).mp hr
  have hE_scale : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Tendsto (fun i => E0 (α i) (c * Λ i) / E0 (α i) (Λ i)) l (𝓝 (c ^ (12 / 7 : ℝ))) := by
    intro c hcI
    have hc : 0 < c := by linarith [hcI.1]
    have hq : Tendsto (fun i => c ^ (12 / 7 : ℝ) *
        ((E0 (α i) (c * Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (c * Λ i) ^ (12 / 7 : ℝ))) /
          (E0 (α i) (Λ i) / (c_alpha * (α i) ^ (2 / 7 : ℝ) * (Λ i) ^ (12 / 7 : ℝ)))))
        l (𝓝 (c ^ (12 / 7 : ℝ))) := by
      simpa using ((hasymp c hcI).div h1 one_ne_zero).const_mul (c ^ (12 / 7 : ℝ))
    refine hq.congr' ?_
    filter_upwards [hpos, hE_pos] with i ⟨hα, hΛ⟩ hEi
    rw [Real.mul_rpow hc.le hΛ.le]
    have h1n : c_alpha ≠ 0 := hcA_pos.ne'
    have h2n : (α i) ^ (2 / 7 : ℝ) ≠ 0 := by positivity
    have h3n : (Λ i) ^ (12 / 7 : ℝ) ≠ 0 := by positivity
    have h4n : c ^ (12 / 7 : ℝ) ≠ 0 := by positivity
    field_simp [h1n, h2n, h3n, h4n, hEi.ne']
  exact paperI_cor_virial_of_E0_pos hpos he hE_pos hE_scale hε' hΨ

end VirialDischarge

end PauliFierzUV.PaperI
