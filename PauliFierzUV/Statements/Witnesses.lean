import PauliFierzUV.Statements.Model
import PauliFierzUV.Statements.PaperI
import PauliFierzUV.Statements.PaperII

/-!
# Non-Vacuousness Witnesses for Models and Main Theorems (Papers I & II)

This module provides explicit, self-contained, fully proved non-vacuousness witnesses for every model
definition and every main theorem statement of Papers I (`arXiv:2610.34122`) and II
(`arXiv:2610.34125`):

1. **Model non-triviality**:
   - `canonicalPolarizationFrame`: concrete measurable orthonormal transverse frame on `ℝ³`.
   - `fock_nontrivial`: explicit vacuum `Ω` (`‖Ω‖ = 1`) and orthogonal nonzero 1-photon state
     `a*(f₀) Ω` (`‖a*(f₀) Ω‖ > 0`).
   - `F1_pos_and_finite` & `c_alpha_pos_and_finite`: `0 < F[1] < 5`, `0 < c_α < 1`, and explicit
     normalized `C¹_c(ℝ³) ⊂ H¹ ∩ L¹` minimizer `uStar` attaining `F[1]`.
   - `pfFullHamiltonian_nonzero_and_finite`: concrete normalized `φ₀ ⊗ Ω ∈ fullFormDomain 3` with
     strictly positive finite form value `≥ 1 / (8 π²)`, proving `pfFullHamiltonian 1 1 1 ≠ 0` and
     `0 ≤ E₀(1/(4π), 1) ≤ E_LL(1/(4π), 1) < ∞`.
   - `pfFiberHamiltonian_nonzero_and_finite`: exact vacuum form evaluation
     `q^{fiber}_{1,1,1,0}[Ω] = 1 / (8 π²) > 0`, proving `pfFiberHamiltonian 1 1 1 0 ≠ 0`,
     `0 ≤ fiberGroundEnergy 1 1 1 0 ≤ 1 / (8 π²)`, and non-vanishing at `e = 0` (`P = e₀` gives
     `1 / 2 > 0`).
2. **Premise witnesses for every Paper I & II main theorem**:
   - `witness_paperI_1_1_a`, `witness_paperI_1_1_b`, `witness_paperI_1_2`,
     `witness_paperI_1_2_i`, `witness_paperI_1_2_ii`, `witness_paperI_1_2_iii`,
     `witness_paperI_8_4`.
   - `witness_paperII_1_1_i` & `witness_paperII_1_1_ii` (both using `[1, ∞]`-valued functions
     `ℝ → ENNReal` that genuinely attain the value `⊤ = +∞`), `witness_paperII_3_1`,
     `witness_paperII_A`, `witness_paperII_3_4_ii`, `witness_paperII_B`, `witness_paperII_C`.
-/

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ENNReal

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.PaperI
open PauliFierzUV.PaperII

namespace PauliFierzUV.Statements

/-! ### 1. Model Non-Triviality Witnesses -/

/-- Explicit measurable orthonormal transverse polarization frame on `ℝ³`. -/
def canonicalPolarizationFrame : PolarizationFrame 3 :=
  standardPolarizationFrame3

private lemma dGamma_vacuum_eq_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ)
    (hvac : vacuum ℌ ∈ (dGamma T).toPMap.domain) :
    (dGamma T).toPMap ⟨vacuum ℌ, hvac⟩ = 0 := by
  have hexp := dGamma_expVec T ⟨0, Submodule.zero_mem _⟩
  have hsub : (⟨vacuum ℌ, hvac⟩ : (dGamma T).toPMap.domain) =
      ⟨expVec (0 : ℌ), expVec_mem_dGamma T ⟨0, Submodule.zero_mem _⟩⟩ :=
    Subtype.ext (expVec_zero (ℌ := ℌ)).symm
  rw [hsub, hexp]
  have hT0 : T.toPMap ⟨0, Submodule.zero_mem _⟩ = 0 := T.toPMap.map_zero
  ext n
  have hcreate0 : create (T.toPMap ⟨0, Submodule.zero_mem _⟩)
      ⟨expVec (0 : ℌ), expVec_mem_createDomain _ _⟩ n = 0 := by
    rw [hT0]
    cases n with
    | zero => rfl
    | succ k =>
      change createSector k (0 : ℌ) (expVec (0 : ℌ) k) = 0
      have h0 : (0 : ℌ) = (0 : ℂ) • (0 : ℌ) := by simp
      rw [h0, createSector_smul, zero_smul]
      simp
  exact hcreate0

private lemma fieldOp_vacuum_eq_create {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (f : ℌ) (hmem : vacuum ℌ ∈ (fieldOp f).domain) :
    fieldOp f ⟨vacuum ℌ, hmem⟩ = create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ := by
  have hsub : (⟨vacuum ℌ, hmem⟩ : (fieldOp f).domain) =
      ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ := Subtype.ext rfl
  rw [hsub]
  change create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ +
      annihilate f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ = _
  rw [annihilate_vacuum, add_zero]

private lemma inner_vacuum_fieldOp_vacuum {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (f : ℌ) (hmem : vacuum ℌ ∈ createDomain f) :
    ⟪vacuum ℌ, fieldOp f ⟨vacuum ℌ, hmem⟩⟫_ℂ = 0 := by
  rw [fieldOp_vacuum_eq_create f hmem, lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ, ⟪vacuum ℌ n, create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ n⟫_ℂ = 0 := fun n => by
    cases n with
    | zero => rw [create_vacuum_apply, inner_zero_right]
    | succ k => rw [vacuum_apply_succ, inner_zero_left]
  simp_rw [hterm]
  simp

private lemma norm_sq_fieldOp_vacuum {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (f : ℌ) (hmem : vacuum ℌ ∈ createDomain f) :
    ‖fieldOp f ⟨vacuum ℌ, hmem⟩‖ ^ 2 = ‖f‖ ^ 2 := by
  have hsub : (⟨vacuum ℌ, hmem⟩ : (fieldOp f).domain) =
      ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ := Subtype.ext rfl
  rw [hsub, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_fieldOp_vacuum f f]

private lemma norm_add_sq_of_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {a b : H} (h : ⟪a, b⟫_ℂ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), h, map_zero]; ring

/-- Non-triviality of `PFFockSpace`: the vacuum `Ω` has unit norm, and there is a concrete
nonzero 1-photon state `a*(u_{1,0,μ}) Ω` orthogonal to `Ω`. -/
theorem fock_nontrivial :
    ‖vacuum PFPhotonSpace‖ = 1 ∧
    ∃ ψ₁ : PFFockSpace, 0 < ‖ψ₁‖ ∧ ⟪vacuum PFPhotonSpace, ψ₁⟫_ℂ = 0 := by
  refine ⟨norm_vacuum, ?_⟩
  have hsum := sum_norm_sq_couplingVec_sharpCutoffData 1 one_pos 0
  have hpos_sum : 0 < ∑ μ : Fin 3, ‖couplingVec (sharpCutoffData 1 one_pos) 0 μ‖ ^ 2 := by
    rw [hsum]; positivity
  have hex : ∃ μ : Fin 3, 0 < ‖couplingVec (sharpCutoffData 1 one_pos) 0 μ‖ := by
    by_contra h
    push Not at h
    have hzero : ∑ μ : Fin 3, ‖couplingVec (sharpCutoffData 1 one_pos) 0 μ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun μ _ => ?_
      have h0 : ‖couplingVec (sharpCutoffData 1 one_pos) 0 μ‖ = 0 :=
        le_antisymm (h μ) (norm_nonneg _)
      rw [h0]; norm_num
    linarith
  obtain ⟨μ, hμ_pos⟩ := hex
  let f₀ : PFPhotonSpace := couplingVec (sharpCutoffData 1 one_pos) 0 μ
  let ψ₁ : PFFockSpace := create f₀ ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain f₀⟩
  refine ⟨ψ₁, ?_, ?_⟩
  · have hnorm_sq : ‖ψ₁‖ ^ 2 = ‖f₀‖ ^ 2 := by
      have hinner := inner_fieldOp_vacuum f₀ f₀
      have hfield : fieldOp f₀ ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain f₀⟩ = ψ₁ :=
        fieldOp_vacuum_eq_create f₀ (vacuum_mem_createDomain f₀)
      rw [hfield] at hinner
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    have hnorm : ‖ψ₁‖ = ‖f₀‖ := by
      nlinarith [norm_nonneg ψ₁, norm_nonneg f₀]
    rw [hnorm]
    exact hμ_pos
  · rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ, ⟪vacuum PFPhotonSpace n, ψ₁ n⟫_ℂ = 0 := fun n => by
      cases n with
      | zero =>
        have h0 : ψ₁ 0 = 0 := create_vacuum_apply f₀ 0
        rw [h0, inner_zero_right]
      | succ k =>
        rw [vacuum_apply_succ, inner_zero_left]
    simp [hterm]

/-- Non-vacuousness and finiteness of `F[1]` and `c_α` (Paper I, Equation (1.3) & Appendix B.2),
with explicit normalized `C¹_c(ℝ³) ⊂ H¹ ∩ L¹` minimizer `uStar`. -/
theorem F1_and_c_alpha_pos_and_finite :
    (0 < F1 ∧ F1 < 5) ∧
    (0 < c_alpha ∧ c_alpha < 1) ∧
    (ContDiff ℝ 1 uStar ∧ HasCompactSupport uStar ∧ (∀ x, 0 ≤ uStar x) ∧
      (∫ x : Vec3, (uStar x) ^ 2 = 1) ∧
      pfCompEnergy 1 1 (fun x => (uStar x : ℂ)) (gradC uStar) = F1) := by
  have hF := pfFinfH1_enclosure
  have hc := pfCAlpha_enclosure
  have hB1 := paperI_proposition_B1.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hB1⟩
  · unfold F1 F_inf; linarith [hF.1]
  · unfold F1 F_inf; linarith [hF.2]
  · unfold c_alpha; linarith [hc.1]
  · unfold c_alpha; linarith [hc.2]

private lemma vacuum_mem_Hf_form_domain :
    vacuum PFPhotonSpace ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
  ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
    (ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)))

private lemma vacuum_mem_fiberFormDomain : vacuum PFPhotonSpace ∈ fiberFormDomain 3 := by
  have hcore : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  refine ⟨Submodule.mem_iInf _ |>.mpr fun μ => ballCore_le_Pf_domain 3 μ hcore,
    vacuum_mem_Hf_form_domain⟩

private lemma Hf_form_eval_vacuum :
    ((Hf 3).form (Hf_bddBelow 3)).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain.2⟩ = 0 := by
  have hvac_dom : vacuum PFPhotonSpace ∈ (Hf 3).toPMap.domain :=
    ballCore_le_Hf_domain 3 (vacuum_mem_finiteParticleCore (ballSupportSubmodule 3))
  have hsub : (⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain.2⟩ :
      ((Hf 3).form (Hf_bddBelow 3)).domain) =
      ⟨vacuum PFPhotonSpace, ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hvac_dom⟩ :=
    Subtype.ext rfl
  rw [hsub, (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨vacuum PFPhotonSpace, hvac_dom⟩]
  have h0 : (Hf 3).toPMap ⟨vacuum PFPhotonSpace, hvac_dom⟩ = 0 := dGamma_vacuum_eq_zero _ hvac_dom
  rw [h0, inner_zero_right, Complex.zero_re]

/-- Exact vacuum expectation value of the fiber quadratic form at `P = 0`:
`q^{fiber}_{m, Λ, e, 0}[Ω] = e² Λ² / (8 m π²)`. -/
theorem pfFiberForm_eval_vacuum_zero (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfFiberForm m Λ e hm hΛ 0).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ =
      e ^ 2 * Λ ^ 2 / (8 * m * Real.pi ^ 2) := by
  dsimp only [pfFiberForm]
  rw [fiberForm_eval, Hf_form_eval_vacuum, mul_zero, add_zero]
  have hterm : ∀ μ : Fin 3,
      ‖fiberKinMap (sharpCutoffData Λ hΛ) e 0 μ
        ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩‖ ^ 2 =
      e ^ 2 * ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2 := fun μ => by
    have hPf0 : (Pf 3 μ).toPMap
        ⟨vacuum PFPhotonSpace, (Submodule.mem_iInf _).mp vacuum_mem_fiberFormDomain.1 μ⟩ = 0 :=
      dGamma_vacuum_eq_zero _ _
    have hkin : fiberKinMap (sharpCutoffData Λ hΛ) e 0 μ
        ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ =
        -(e : ℂ) • fieldOp (couplingVec (sharpCutoffData Λ hΛ) 0 μ)
          ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩ := by
      change (((0 : Vec3) μ : ℝ) : ℂ) • vacuum PFPhotonSpace -
          (Pf 3 μ).toPMap ⟨vacuum PFPhotonSpace, _⟩ -
          (e : ℂ) • fieldOp (couplingVec (sharpCutoffData Λ hΛ) 0 μ) _ = _
      rw [hPf0]
      simp [neg_smul]
    rw [hkin, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hfield_sq : ‖fieldOp (couplingVec (sharpCutoffData Λ hΛ) 0 μ)
        ⟨vacuum PFPhotonSpace, vacuum_mem_createDomain _⟩‖ ^ 2 =
        ‖couplingVec (sharpCutoffData Λ hΛ) 0 μ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_fieldOp_vacuum (couplingVec (sharpCutoffData Λ hΛ) 0 μ)
          (couplingVec (sharpCutoffData Λ hΛ) 0 μ)]
    rw [hfield_sq]
  simp_rw [hterm, ← Finset.mul_sum, sum_norm_sq_couplingVec_sharpCutoffData Λ hΛ 0]
  have hpi := Real.pi_pos
  field_simp [hm.ne', hpi.ne']
  ring

/-- Non-triviality and finite spectral bottom of the fiber Pauli–Fierz Hamiltonian:
at `(m, Λ, e, P) = (1, 1, 1, 0)`, `q^{fiber}[Ω] = 1 / (8 π²) > 0`, the operator is nonzero,
`0 ≤ E(0) ≤ 1 / (8 π²) < ∞`, and the free (`e = 0`) fiber Hamiltonian is also nonzero at `P = e₀`. -/
theorem pfFiberHamiltonian_nonzero_and_finite :
    (pfFiberForm 1 1 1 one_pos one_pos 0).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ =
      1 / (8 * Real.pi ^ 2) ∧
    (0 : ℝ) < 1 / (8 * Real.pi ^ 2) ∧
    (pfFiberHamiltonian 1 1 1 one_pos one_pos 0).toPMap ≠ 0 ∧
    (0 ≤ fiberGroundEnergy 1 1 1 0 ∧ fiberGroundEnergy 1 1 1 0 ≤ 1 / (8 * Real.pi ^ 2)) ∧
    (pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).toPMap ≠ 0 := by
  have heval : (pfFiberForm 1 1 1 one_pos one_pos 0).eval
      ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ = 1 / (8 * Real.pi ^ 2) := by
    simpa using pfFiberForm_eval_vacuum_zero 1 1 1 one_pos one_pos
  have hpos : (0 : ℝ) < 1 / (8 * Real.pi ^ 2) := by positivity
  have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  have hne1 : (pfFiberHamiltonian 1 1 1 one_pos one_pos 0).toPMap ≠ 0 := by
    intro h0
    have hdom : vacuum PFPhotonSpace ∈ (pfFiberHamiltonian 1 1 1 one_pos one_pos 0).toPMap.domain :=
      (pfFiberHamiltonian_hasCore_ballCore 1 1 1 one_pos one_pos 0).le_domain hvac_core
    have hform_eq := fiberHamiltonian_form_eq (sharpCutoffData 1 one_pos) (1 / 1) 1 1
      (by positivity) one_pos 0
    have hval_sa := (pfFiberHamiltonian 1 1 1 one_pos one_pos 0).form_eval_domain
      (pfFiberHamiltonian_bddBelow 1 1 1 one_pos one_pos 0) ⟨vacuum PFPhotonSpace, hdom⟩
    have happ0 : (pfFiberHamiltonian 1 1 1 one_pos one_pos 0).toPMap ⟨vacuum PFPhotonSpace, hdom⟩ = 0 := by
      have aux : ∀ (S : PFFockSpace →ₗ.[ℂ] PFFockSpace), S = 0 →
          ∀ hx : vacuum PFPhotonSpace ∈ S.domain, S ⟨vacuum PFPhotonSpace, hx⟩ = 0 := by
        rintro _ rfl _; rfl
      exact aux _ h0 hdom
    rw [happ0, inner_zero_right, Complex.zero_re] at hval_sa
    have hev_eq : ((pfFiberHamiltonian 1 1 1 one_pos one_pos 0).form
        (pfFiberHamiltonian_bddBelow 1 1 1 one_pos one_pos 0)).eval
        ⟨vacuum PFPhotonSpace, ((pfFiberHamiltonian 1 1 1 one_pos one_pos 0).form_hasFormCore_domain _).le_domain hdom⟩ =
        (pfFiberForm 1 1 1 one_pos one_pos 0).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ := by
      have aux : ∀ {q₁ q₂ : SemiboundedForm PFFockSpace} (hq : q₁ = q₂)
          (h1 : vacuum PFPhotonSpace ∈ q₁.domain) (h2 : vacuum PFPhotonSpace ∈ q₂.domain),
          q₁.eval ⟨vacuum PFPhotonSpace, h1⟩ = q₂.eval ⟨vacuum PFPhotonSpace, h2⟩ := by
        rintro q₁ _ rfl _ _; rfl
      exact aux hform_eq _ _
    linarith
  have hE_le : fiberGroundEnergy 1 1 1 0 ≤ 1 / (8 * Real.pi ^ 2) := by
    rw [fiberGroundEnergy, dite_eq_left ⟨one_pos, one_pos⟩, infSpectrum_pfFiberHamiltonian_eq_formInf, ← heval]
    have hbdd : BddBelow { r : ℝ | ∃ x : (pfFiberForm 1 1 1 one_pos one_pos 0).domain,
        ‖(x : PFFockSpace)‖ = 1 ∧ r = (pfFiberForm 1 1 1 one_pos one_pos 0).eval x } :=
      ⟨0, by rintro r ⟨x, _, rfl⟩; exact fiberForm_eval_nonneg _ (1 / 1) 1 1 (by positivity) one_pos 0 x⟩
    exact csInf_le hbdd ⟨⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩, norm_vacuum, rfl⟩
  have hne0 : (pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).toPMap ≠ 0 := by
    intro h0
    have hdom : vacuum PFPhotonSpace ∈
        (pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).toPMap.domain :=
      (pfFiberHamiltonian_hasCore_ballCore 1 1 0 one_pos one_pos (stdBasis 0)).le_domain hvac_core
    have hform_eq := fiberHamiltonian_form_eq (sharpCutoffData 1 one_pos) (1 / 1) 0 1
      (by positivity) one_pos (stdBasis 0)
    have hval_sa := (pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).form_eval_domain
      (pfFiberHamiltonian_bddBelow 1 1 0 one_pos one_pos (stdBasis 0)) ⟨vacuum PFPhotonSpace, hdom⟩
    have happ0 : (pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).toPMap
        ⟨vacuum PFPhotonSpace, hdom⟩ = 0 := by
      have aux : ∀ (S : PFFockSpace →ₗ.[ℂ] PFFockSpace), S = 0 →
          ∀ hx : vacuum PFPhotonSpace ∈ S.domain, S ⟨vacuum PFPhotonSpace, hx⟩ = 0 := by
        rintro _ rfl _; rfl
      exact aux _ h0 hdom
    rw [happ0, inner_zero_right, Complex.zero_re] at hval_sa
    have hev_eq : ((pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).form
        (pfFiberHamiltonian_bddBelow 1 1 0 one_pos one_pos (stdBasis 0))).eval
        ⟨vacuum PFPhotonSpace, ((pfFiberHamiltonian 1 1 0 one_pos one_pos (stdBasis 0)).form_hasFormCore_domain _).le_domain hdom⟩ =
        (pfFiberForm 1 1 0 one_pos one_pos (stdBasis 0)).eval ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ := by
      have aux : ∀ {q₁ q₂ : SemiboundedForm PFFockSpace} (hq : q₁ = q₂)
          (h1 : vacuum PFPhotonSpace ∈ q₁.domain) (h2 : vacuum PFPhotonSpace ∈ q₂.domain),
          q₁.eval ⟨vacuum PFPhotonSpace, h1⟩ = q₂.eval ⟨vacuum PFPhotonSpace, h2⟩ := by
        rintro q₁ _ rfl _ _; rfl
      exact aux hform_eq _ _
    have hhalf : (pfFiberForm 1 1 0 one_pos one_pos (stdBasis 0)).eval
        ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩ = 1 / 2 := by
      dsimp only [pfFiberForm]
      rw [fiberForm_eval, Hf_form_eval_vacuum, mul_zero, add_zero]
      have hterm : ∀ μ : Fin 3,
          ‖fiberKinMap (sharpCutoffData 1 one_pos) 0 (stdBasis 0) μ
            ⟨vacuum PFPhotonSpace, vacuum_mem_fiberFormDomain⟩‖ ^ 2 =
          ((stdBasis (d := 3) 0) μ) ^ 2 := fun μ => by
        have hPf0 : (Pf 3 μ).toPMap
            ⟨vacuum PFPhotonSpace, (Submodule.mem_iInf _).mp vacuum_mem_fiberFormDomain.1 μ⟩ = 0 :=
          dGamma_vacuum_eq_zero _ _
        change ‖(((stdBasis (d := 3) 0 μ : ℝ) : ℂ) • vacuum PFPhotonSpace -
            (Pf 3 μ).toPMap _ - (0 : ℂ) • _)‖ ^ 2 = _
        rw [hPf0, zero_smul, sub_zero, sub_zero, norm_smul, norm_vacuum, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      simp [stdBasis_apply]
    linarith
  exact ⟨heval, hpos, hne1, ⟨fiberGroundEnergy_nonneg one_pos one_pos 0, hE_le⟩, hne0⟩

/-- Non-triviality and finite spectral bottom of the full-space Pauli–Fierz Hamiltonian:
there exists a normalized smooth compactly supported product state `Φ₀ = φ₀ ⊗ Ω ∈ tensorCore 3 (ballCore 3)`
such that `q^{full}_{1,1,1}[Φ₀] ≥ 1 / (8 π²) > 0`, `pfFullHamiltonian 1 1 1 ≠ 0`, and
`0 ≤ E₀(1/(4π), 1) ≤ E_LL(1/(4π), 1) ≤ q^{full}_{1,1,1}[Φ₀] < ∞`. -/
theorem pfFullHamiltonian_nonzero_and_finite :
    ∃ (Φ₀ : PFFullHilbert) (hmem : Φ₀ ∈ (pfFullForm 1 1 1 one_pos one_pos).domain),
      ‖Φ₀‖ = 1 ∧
      1 / (8 * Real.pi ^ 2) ≤ (pfFullForm 1 1 1 one_pos one_pos).eval ⟨Φ₀, hmem⟩ ∧
      (pfFullHamiltonian 1 1 1 one_pos one_pos).toPMap ≠ 0 ∧
      0 ≤ E0 (1 / (4 * Real.pi)) 1 ∧
      E0 (1 / (4 * Real.pi)) 1 ≤ E_LL (1 / (4 * Real.pi)) 1 ∧
      E_LL (1 / (4 * Real.pi)) 1 ≤ (pfFullForm 1 1 1 one_pos one_pos).eval ⟨Φ₀, hmem⟩ := by
  obtain ⟨u, hu_cd, hu_cs, _, hu_norm⟩ := exists_normalized_smooth_nonneg 3
  let uC : Vec3 → ℂ := fun x => (u x : ℂ)
  have huC_cd : ContDiff ℝ (⊤ : ℕ∞) uC := Complex.ofRealCLM.contDiff.comp hu_cd
  have huC_cs : HasCompactSupport uC := hu_cs.comp_left Complex.ofReal_zero
  have huC_memLp : MemLp uC 2 (volume : Measure Vec3) :=
    huC_cd.continuous.memLp_of_hasCompactSupport huC_cs
  let φ₀ : Lp ℂ 2 (volume : Measure Vec3) := huC_memLp.toLp uC
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by
      rw [DirectIntegral.norm_sq_eq_integral]
      have hae : (fun x : Vec3 => ‖(φ₀ : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => (u x) ^ 2 := by
        filter_upwards [huC_memLp.coeFn_toLp] with x hx
        rw [hx]; simp [uC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]; exact hu_norm
    nlinarith [norm_nonneg φ₀]
  have hvac_core : vacuum PFPhotonSpace ∈ ballCore 3 :=
    vacuum_mem_finiteParticleCore (ballSupportSubmodule 3)
  let Φ₀ : PFFullHilbert := lpSmulVec φ₀ (vacuum PFPhotonSpace)
  have hΦ₀_core : Φ₀ ∈ tensorCore 3 (ballCore 3) :=
    Submodule.subset_span ⟨⟨φ₀, uC, huC_cd, huC_cs, rfl⟩, ⟨vacuum PFPhotonSpace, hvac_core⟩, rfl⟩
  have hΦ₀_dom : Φ₀ ∈ (pfFullForm 1 1 1 one_pos one_pos).domain := by
    rw [pfFullForm, fullForm_domain_eq]
    exact tensorCore_le_fullFormDomain 3 hΦ₀_core
  have hΦ₀_norm : ‖Φ₀‖ = 1 := by
    change ‖lpSmulVec φ₀ (vacuum PFPhotonSpace)‖ = 1
    rw [norm_lpSmulVec, hφ₀_norm, norm_vacuum, mul_one]
  -- Evaluate the kinetic lower bound: `p_μ Φ₀` is in sector `0`, `A_μ Φ₀` is in sector `1`, hence orthogonal!
  have hkin_ge : 1 / (8 * Real.pi ^ 2) ≤ (pfFullForm 1 1 1 one_pos one_pos).eval ⟨Φ₀, hΦ₀_dom⟩ := by
    dsimp only [pfFullForm]
    rw [fullForm_eval]
    have hHf_nn := HfTensor_form_eval_nonneg ⟨Φ₀, hΦ₀_dom.2⟩
    have hint_u : ∀ μ : Fin 3,
        Integrable (fun x : Vec3 => (u x) ^ 2 * ‖couplingVec (sharpCutoffData 1 one_pos) x μ‖ ^ 2) volume := by
      intro μ
      have hconst : ∀ x : Vec3, ‖couplingVec (sharpCutoffData 1 one_pos) x μ‖ ^ 2 =
          ‖couplingVec (sharpCutoffData 1 one_pos) 0 μ‖ ^ 2 := fun x => by
        have hph := phaseShiftUnitary_couplingVec (sharpCutoffData 1 one_pos) x x μ
        have hsub : x - x = 0 := sub_self x
        rw [hsub] at hph
        have hn := congrArg norm hph
        rw [(phaseShiftUnitary x).norm_map] at hn
        rw [hn]
      simp_rw [hconst]
      have hint_sq : Integrable (fun x : Vec3 => (u x) ^ 2) volume :=
        huC_memLp.norm.integrable_sq.congr (Eventually.of_forall fun x => by
          simp [uC, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      exact hint_sq.mul_const _
    have hterm_ge : ∀ μ : Fin 3,
        ∫ x : Vec3, (u x) ^ 2 * ‖couplingVec (sharpCutoffData 1 one_pos) x μ‖ ^ 2 ≤
          ‖fullKinMap (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩‖ ^ 2 := fun μ => by
      obtain ⟨hd_mom, hact_mom⟩ := momOpVec_apply_lpSmulVec (huC_cd.of_le (by simp)) huC_cs μ
        (vacuum PFPhotonSpace)
      obtain ⟨hd_A, hact_A⟩ := fullFieldMultOp_lpSmulVec (sharpCutoffData 1 one_pos) μ φ₀
        ⟨vacuum PFPhotonSpace, vacuum_mem_Hf_form_domain⟩
      have hsub_neg_one : ∀ a b : PFFullHilbert, a - ((-1 : ℝ) : ℂ) • b = a + b := fun a b => by
        rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add]
      have hkin_eq : fullKinMap (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩ =
          (momOpVec 3 PFFockSpace μ).toPMap ⟨Φ₀, hd_mom⟩ +
          fullFieldMultOp (sharpCutoffData 1 one_pos) μ ⟨Φ₀, hd_A⟩ :=
        (fullKinMap_apply (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩).trans
          (hsub_neg_one _ _)
      rw [hkin_eq, hact_mom, DirectIntegral.norm_sq_eq_integral]
      refine integral_mono_ae (hint_u μ) (Lp.memLp _).norm.integrable_sq ?_
      filter_upwards [Lp.coeFn_add
          (lpSmulVec _ (vacuum PFPhotonSpace))
          (fullFieldMultOp (sharpCutoffData 1 one_pos) μ ⟨Φ₀, hd_A⟩),
        lpSmulVec_coeFn_ae _ (vacuum PFPhotonSpace), hact_A, huC_memLp.coeFn_toLp] with x hadd h1 h2 hu
      rw [hadd, Pi.add_apply, h1, h2]
      have horth_x : ∀ (c₁ c₂ : ℂ),
          ⟪c₁ • vacuum PFPhotonSpace,
            c₂ • fieldOp (couplingVec (sharpCutoffData 1 one_pos) x μ)
              ⟨vacuum PFPhotonSpace, Hf_form_domain_le_createDomain_couplingVec
                (sharpCutoffData 1 one_pos) x μ vacuum_mem_Hf_form_domain⟩⟫_ℂ = 0 := fun c₁ c₂ => by
        rw [inner_smul_left, inner_smul_right, inner_vacuum_fieldOp_vacuum, mul_zero, mul_zero]
      have hu_sq : ‖(φ₀ : Vec3 → ℂ) x‖ ^ 2 = (u x) ^ 2 := by
        rw [hu]; simp [uC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hfsq := norm_sq_fieldOp_vacuum (couplingVec (sharpCutoffData 1 one_pos) x μ)
        (Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData 1 one_pos) x μ
          vacuum_mem_Hf_form_domain)
      rw [norm_add_sq_of_inner_zero (horth_x _ _), norm_smul, norm_smul, mul_pow, mul_pow,
        hu_sq, hfsq]
      exact le_add_of_nonneg_left (by positivity)
    have hsum_ge : 1 / (4 * Real.pi ^ 2) ≤
        ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩‖ ^ 2 := by
      calc 1 / (4 * Real.pi ^ 2)
          = ∫ x : Vec3, (u x) ^ 2 * (1 ^ 2 / (4 * Real.pi ^ 2)) := by
            rw [integral_mul_const, hu_norm]; ring
        _ = ∫ x : Vec3, ∑ μ : Fin 3,
              (u x) ^ 2 * ‖couplingVec (sharpCutoffData 1 one_pos) x μ‖ ^ 2 := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [← Finset.mul_sum, sum_norm_sq_couplingVec_sharpCutoffData 1 one_pos x]
        _ = ∑ μ : Fin 3, ∫ x : Vec3,
              (u x) ^ 2 * ‖couplingVec (sharpCutoffData 1 one_pos) x μ‖ ^ 2 :=
            integral_finsetSum Finset.univ fun μ _ => hint_u μ
        _ ≤ ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩‖ ^ 2 :=
            Finset.sum_le_sum fun μ _ => hterm_ge μ
    calc 1 / (8 * Real.pi ^ 2)
        = (1 / 2) * (1 / (4 * Real.pi ^ 2)) := by ring
      _ ≤ (1 / 2) * ∑ μ : Fin 3, ‖fullKinMap (sharpCutoffData 1 one_pos) (-1) μ ⟨Φ₀, hΦ₀_dom.1⟩‖ ^ 2 +
            1 ^ 2 * ((HfTensor 3).form (HfTensor_bddBelow 3)).eval ⟨Φ₀, hΦ₀_dom.2⟩ := by
          linarith [hsum_ge, hHf_nn]
  have hne : (pfFullHamiltonian 1 1 1 one_pos one_pos).toPMap ≠ 0 := by
    intro h0
    have hdom : Φ₀ ∈ (pfFullHamiltonian 1 1 1 one_pos one_pos).toPMap.domain :=
      (pfFullHamiltonian_hasCore 1 1 1 one_pos one_pos).le_domain hΦ₀_core
    have hform_eq := fullHamiltonian_form_eq (sharpCutoffData 1 one_pos) 1 (-1) 1 one_pos one_pos
    have hval_sa := (pfFullHamiltonian 1 1 1 one_pos one_pos).form_eval_domain
      (pfFullHamiltonian_bddBelow 1 1 1 one_pos one_pos) ⟨Φ₀, hdom⟩
    have happ0 : (pfFullHamiltonian 1 1 1 one_pos one_pos).toPMap ⟨Φ₀, hdom⟩ = 0 := by
      have aux : ∀ (S : PFFullHilbert →ₗ.[ℂ] PFFullHilbert), S = 0 →
          ∀ hx : Φ₀ ∈ S.domain, S ⟨Φ₀, hx⟩ = 0 := by
        rintro _ rfl _; rfl
      exact aux _ h0 hdom
    rw [happ0, inner_zero_right, Complex.zero_re] at hval_sa
    have hev_eq : ((pfFullHamiltonian 1 1 1 one_pos one_pos).form
        (pfFullHamiltonian_bddBelow 1 1 1 one_pos one_pos)).eval
        ⟨Φ₀, ((pfFullHamiltonian 1 1 1 one_pos one_pos).form_hasFormCore_domain _).le_domain hdom⟩ =
        (pfFullForm 1 1 1 one_pos one_pos).eval ⟨Φ₀, hΦ₀_dom⟩ := by
      have aux : ∀ {q₁ q₂ : SemiboundedForm PFFullHilbert} (hq : q₁ = q₂)
          (h1 : Φ₀ ∈ q₁.domain) (h2 : Φ₀ ∈ q₂.domain),
          q₁.eval ⟨Φ₀, h1⟩ = q₂.eval ⟨Φ₀, h2⟩ := by
        rintro q₁ _ rfl _ _; rfl
      exact aux hform_eq _ _
    have hpos : (0 : ℝ) < 1 / (8 * Real.pi ^ 2) := by positivity
    linarith
  have he1 : Real.sqrt (4 * Real.pi * (1 / (4 * Real.pi))) = 1 := by
    rw [mul_one_div_cancel (by positivity : (4 * Real.pi : ℝ) ≠ 0), Real.sqrt_one]
  have hELL_le : E_LL (1 / (4 * Real.pi)) 1 ≤
      (pfFullForm 1 1 1 one_pos one_pos).eval ⟨Φ₀, hΦ₀_dom⟩ := by
    rw [E_LL, he1, E_LL_full, dite_eq_left ⟨one_pos, one_pos⟩]
    have hbdd : BddBelow { r : ℝ | ∃ (φ : Lp ℂ 2 (volume : Measure Vec3)) (Ψ : PFFockSpace)
        (hmem : lpSmulVec φ Ψ ∈ (pfFullForm 1 1 1 one_pos one_pos).domain),
        ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧ r = (pfFullForm 1 1 1 one_pos one_pos).eval ⟨lpSmulVec φ Ψ, hmem⟩ } :=
      ⟨0, by rintro r ⟨φ, Ψ, hmem, _, _, rfl⟩; exact fullForm_eval_nonneg _ 1 (-1) 1 one_pos one_pos _⟩
    exact csInf_le hbdd ⟨φ₀, vacuum PFPhotonSpace, hΦ₀_dom, hφ₀_norm, norm_vacuum, rfl⟩
  exact ⟨Φ₀, hΦ₀_dom, hΦ₀_norm, hkin_ge, hne,
    E0_full_nonneg one_pos one_pos, E0_le_E_LL one_pos, hELL_le⟩

/-! ### 2. Premise Witnesses for All Paper I Main Theorems -/

/-- Witness for Paper I Theorem 1.1(a): `(α, Λ) = (1, 4 π²)` has `ℓ = 1 ≥ 1`. -/
theorem witness_paperI_1_1_a :
    ∃ α Λ : ℝ, 0 < α ∧ 0 < Λ ∧ 1 ≤ ell_I α Λ := by
  refine ⟨1, 4 * Real.pi ^ 2, one_pos, by positivity, ?_⟩
  unfold ell_I
  rw [mul_one, div_self (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0), Real.one_rpow]

/-- Witness for Paper I Theorem 1.1(b): for every `ℓ₀, Ξ₀, κ₀ > 0`, there exist `α > 0, Λ > 0`
satisfying all inner regime hypotheses (`ℓ ≥ ℓ₀`, `Ξ ≥ Ξ₀`, `log(2 + 4π α) ≤ κ₀ ℓ^{1/3}`). -/
theorem witness_paperI_1_1_b {ℓ₀ Ξ₀ κ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hΞ₀ : 0 < Ξ₀) (hκ₀ : 0 < κ₀) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 < Λ ∧
      ℓ₀ ≤ ell_I α Λ ∧ Ξ₀ ≤ Xi_I α Λ ∧
      Real.log (2 + 4 * Real.pi * α) ≤ κ₀ * (ell_I α Λ) ^ (1 / 3 : ℝ) := by
  let L : ℝ := max (max ℓ₀ 1)
    (max (Real.sqrt (Ξ₀ / (4 * Real.pi))) ((Real.log (2 + 4 * Real.pi) / κ₀) ^ (3 : ℕ)))
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨1, 4 * Real.pi ^ 2 * L ^ (7 : ℕ), one_pos, by positivity, ?_, ?_, ?_⟩
  · have hell : ell_I 1 (4 * Real.pi ^ 2 * L ^ (7 : ℕ)) = L := by
      unfold ell_I
      rw [mul_one, mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0),
        ← Real.rpow_natCast L 7, ← Real.rpow_mul hL_pos.le]
      norm_num
    rw [hell]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hell : ell_I 1 (4 * Real.pi ^ 2 * L ^ (7 : ℕ)) = L := by
      unfold ell_I
      rw [mul_one, mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0),
        ← Real.rpow_natCast L 7, ← Real.rpow_mul hL_pos.le]
      norm_num
    unfold Xi_I
    rw [hell, mul_one]
    have hL_ge : Real.sqrt (Ξ₀ / (4 * Real.pi)) ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hsq : Ξ₀ / (4 * Real.pi) ≤ L ^ 2 := by
      calc Ξ₀ / (4 * Real.pi) = (Real.sqrt (Ξ₀ / (4 * Real.pi))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL_ge 2
    exact (div_le_iff₀' (by positivity)).mp hsq
  · have hell : ell_I 1 (4 * Real.pi ^ 2 * L ^ (7 : ℕ)) = L := by
      unfold ell_I
      rw [mul_one, mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0),
        ← Real.rpow_natCast L 7, ← Real.rpow_mul hL_pos.le]
      norm_num
    rw [hell, mul_one]
    have hlog_nn : 0 ≤ Real.log (2 + 4 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hq_nn : 0 ≤ Real.log (2 + 4 * Real.pi) / κ₀ := div_nonneg hlog_nn hκ₀.le
    have hL_ge : (Real.log (2 + 4 * Real.pi) / κ₀) ^ (3 : ℕ) ≤ L :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hpow := Real.rpow_le_rpow (pow_nonneg hq_nn 3) hL_ge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq_nn] at hpow
    norm_num at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hκ₀.le
    rwa [mul_div_cancel₀ _ hκ₀.ne'] at hmul

/-- Witness for Paper I Corollary 1.2 (general filter + cases (i), (ii), (iii)):
`ι = ℕ`, `l = atTop` (with `NeBot`), `α n = 1`, `Λ n = n + 1`. -/
theorem witness_paperI_1_2 :
    (Filter.atTop : Filter ℕ).NeBot ∧
    (∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < 1 ∧ (0 : ℝ) < (n : ℝ) + 1) ∧
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 1) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) + 1)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto
      (fun n : ℕ => Real.log (2 + 1) / (((n : ℝ) + 1) / 1) ^ (1 / 21 : ℝ))
      Filter.atTop (nhds 0) ∧
    ((0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 2 / 5) ∧
    ((0 : ℝ) < 1) := by
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨inferInstance, Eventually.of_forall fun n => ⟨one_pos, by positivity⟩,
    by simpa using hnat, by simpa using hnat, ?_, ⟨by norm_num, by norm_num⟩, one_pos⟩
  have hpow : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / 1) ^ (1 / 21 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 21 by norm_num)).comp (by simpa using hnat)
  exact tendsto_const_nhds.div_atTop hpow

/-- Witness for Paper I Corollary 8.4 (`cor:virial`): `ι = ℕ`, `l = atTop`, `α n = 1`,
`Λ n = n + 1`, `e n = √(4π)`, `ε' n = 1 / (n + 1)` admits an explicit sequence `Ψ : ℕ → PFFullHilbert`
satisfying all hypotheses of `paperI_corollary_8_4`. -/
theorem witness_paperI_8_4 :
    ∃ Ψ : ℕ → PFFullHilbert,
      (Filter.atTop : Filter ℕ).NeBot ∧
      (∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < 1 ∧ (0 : ℝ) < (n : ℝ) + 1) ∧
      (∀ᶠ _n : ℕ in Filter.atTop, (Real.sqrt (4 * Real.pi)) ^ 2 = 4 * Real.pi * 1) ∧
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 1) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) + 1)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n : ℕ => Real.log (2 + 1) / (((n : ℝ) + 1) / 1) ^ (1 / 21 : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        Ψ n ∈ fullFormDomain 3 ∧
        ‖Ψ n‖ = 1 ∧
        pfFullEnergy 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) (Ψ n)
          ≤ (1 + 1 / ((n : ℝ) + 1)) * E0 1 ((n : ℝ) + 1)) := by
  have hw := witness_paperI_1_2
  have hcor := (PauliFierzUV.Statements.paperI_corollary_1_2 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1).1
  have hE_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < E0 1 ((n : ℝ) + 1) := by
    filter_upwards [hcor.eventually (lt_mem_nhds zero_lt_one)] with n hn
    have hD : 0 < c_alpha * (1 : ℝ) ^ (2 / 7 : ℝ) * ((n : ℝ) + 1) ^ (12 / 7 : ℝ) :=
      mul_pos (mul_pos c_alpha_pos (by positivity)) (by positivity)
    exact (div_pos_iff_of_pos_right hD).mp hn
  have hex_n : ∀ n : ℕ, 0 < E0 1 ((n : ℝ) + 1) →
      ∃ ψ : PFFullHilbert, ψ ∈ fullFormDomain 3 ∧ ‖ψ‖ = 1 ∧
        pfFullEnergy 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) ψ
          ≤ (1 + 1 / ((n : ℝ) + 1)) * E0 1 ((n : ℝ) + 1) := by
    intro n hEn
    have hΛ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : E0 1 ((n : ℝ) + 1) < (1 + 1 / ((n : ℝ) + 1)) * E0 1 ((n : ℝ) + 1) := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    have hEq : E0 1 ((n : ℝ) + 1) =
        (pfFullForm 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) one_pos hΛ).formInf := by
      rw [E0, mul_one, E0_full, dite_eq_left ⟨one_pos, hΛ⟩, infSpectrum_pfFullHamiltonian_eq_formInf]
    rw [hEq] at hlt
    have hne : { r : ℝ | ∃ x : (pfFullForm 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) one_pos hΛ).domain,
        ‖(x : PFFullHilbert)‖ = 1 ∧
        r = (pfFullForm 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) one_pos hΛ).eval x }.Nonempty := by
      obtain ⟨φ₀, hφ₀, hmem₀⟩ :=
        exists_normalized_prodState_mem_pfFullForm 1 (Real.sqrt (4 * Real.pi)) ((n : ℝ) + 1) one_pos hΛ
      exact ⟨_, ⟨lpSmulVec φ₀ (vacuum PFPhotonSpace), hmem₀⟩,
        by change ‖lpSmulVec φ₀ (vacuum PFPhotonSpace)‖ = 1; rw [norm_lpSmulVec, hφ₀, norm_vacuum, mul_one],
        rfl⟩
    obtain ⟨r, ⟨x, hxnorm, rfl⟩, hr_lt⟩ := (csInf_lt_iff
      ⟨0, by rintro s ⟨y, _, rfl⟩; exact fullForm_eval_nonneg _ 1 _ 1 one_pos one_pos y⟩ hne).mp hlt
    have hx_dom : x.1 ∈ fullFormDomain 3 := x.2.1
    refine ⟨x.1, hx_dom, hxnorm, ?_⟩
    rw [pfFullEnergy, dite_eq_left ⟨one_pos, hΛ, hx_dom⟩, hEq]
    exact hr_lt.le
  classical
  let Ψ : ℕ → PFFullHilbert := fun n =>
    if h : 0 < E0 1 ((n : ℝ) + 1) then (hex_n n h).choose else 0
  refine ⟨Ψ, hw.1, hw.2.1,
    Eventually.of_forall fun _ => by rw [Real.sq_sqrt (by positivity), mul_one],
    hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, ?_, ?_⟩
  · have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hnat
  · filter_upwards [hE_pos] with n hEn
    dsimp only [Ψ]
    rw [dite_eq_left hEn]
    exact (hex_n n hEn).choose_spec

/-! ### 3. Premise Witnesses for All Paper II Main Theorems -/

/-- Extended-valued `[1, ∞]` witness for Paper II Lemma 1.1(i): genuinely attains `⊤` on `(0, 1]`
and satisfies `h(λ) / λ ≥ 1` for all `λ > 0`, so `liminf_{λ→∞} h(λ)/λ > 0`. -/
def witnessHTopPos (l : ℝ) : ENNReal :=
  if l ≤ 1 then ⊤ else ENNReal.ofReal (l + 1)

theorem witness_paperII_1_1_i :
    witnessHTopPos 1 = ⊤ ∧
    (∀ l : ℝ, 0 < l → 1 ≤ witnessHTopPos l) ∧
    0 < liminfRatioENN witnessHTopPos := by
  refine ⟨by simp [witnessHTopPos], fun l hl => ?_, ?_⟩
  · unfold witnessHTopPos
    split_ifs with h1
    · exact le_top
    · have : (1 : ℝ) ≤ l + 1 := by linarith
      simpa using ENNReal.ofReal_le_ofReal this
  · rw [liminfRatioENN_pos_iff]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with l hl
    have hl0 : 0 < l := by linarith
    unfold witnessHTopPos
    simp only [not_le.mpr hl, ↓reduceIte]
    rw [← ENNReal.ofReal_div_of_pos hl0]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hl0]; linarith)

/-- Extended-valued `[1, ∞]` witness for Paper II Lemma 1.1(ii) & equivalence: `witnessHTop`
genuinely attains `⊤` on `(0, 1]`, is continuous on `(0, ∞)` into `[1, ∞]`, and satisfies
`liminf_{λ→∞} h(λ)/λ = 0`. -/
theorem witness_paperII_1_1_ii :
    witnessHTop 1 = ⊤ ∧
    (∀ l : ℝ, 0 < l → 1 ≤ witnessHTop l) ∧
    ContinuousOn witnessHTop (Set.Ioi 0) ∧
    liminfRatioENN witnessHTop = 0 :=
  ⟨witnessHTop_hit_top, fun l _ => witnessHTop_ge_one l, continuousOn_witnessHTop,
    liminfRatioENN_witnessHTop⟩

/-- Witness for Paper II Theorem 3.1 (both `e ≠ 0` and `e = 0`). -/
theorem witness_paperII_3_1 :
    (∃ m Λ e K : ℝ, 0 < m ∧ 0 < Λ ∧ 0 < K ∧ K ≤ Λ ∧ e ≠ 0) ∧
    (∃ m Λ K : ℝ, 0 < m ∧ 0 < Λ ∧ 0 < K ∧ K ≤ Λ) :=
  ⟨⟨1, 2, 1, 1, one_pos, by norm_num, one_pos, by norm_num, one_ne_zero⟩,
   ⟨1, 2, 1, one_pos, by norm_num, one_pos, by norm_num⟩⟩

/-- Witness for Paper II Theorem A (Corollaries 3.2 & 3.3) and Remark 3.4(ii). -/
theorem witness_paperII_A_and_3_4_ii :
    (∃ m Λ e : ℝ, 0 < m ∧ 0 < Λ ∧ 1 ≤ Λ / m ∧ e ≠ 0) ∧
    (∃ lam : ℝ, 0 < lam) :=
  ⟨⟨1, 1, 1, one_pos, one_pos, by norm_num, one_ne_zero⟩, ⟨1, one_pos⟩⟩

/-- Witness for Paper II Theorem B (`α = 1 > 0`, `ε = 1 / 14 > 0`). -/
theorem witness_paperII_B :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ 0 < (8 : ℝ) / 7 - ε :=
  ⟨1, 1 / 14, one_pos, by norm_num, by norm_num⟩

/-- Witness for Paper II Corollary C: at `α = 1 > 0`, since `0 < iotaPF 1`, there exists an
explicit pair `(Λ = 1, m_phys > 0)` in the no-solution region `m_phys / Λ < ι_PF(1)`. -/
theorem witness_paperII_C :
    ∃ Λ m_phys : ℝ, 0 < Λ ∧ 0 < m_phys ∧ ENNReal.ofReal (m_phys / Λ) < iotaPF 1 := by
  have hι : 0 < iotaPF 1 := (paperII_theorem_B one_pos).2.2.1
  obtain ⟨c, hc0, hclt⟩ := exists_ofReal_pos_lt hι
  exact ⟨1, c, one_pos, hc0, by simpa using hclt⟩

end PauliFierzUV.Statements
