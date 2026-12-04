import PauliFierzUV.Foundations.Gaussian.GroundStateExistence
import PauliFierzUV.PaperII.PartII.HeatStateBridge
import PauliFierzUV.Statements.Model

/-!
# Paper II, Section 2 & Appendices A–B: Unconditional Cited Facts on the Concrete Sharp-Cutoff Model

This module proves unconditionally—using strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`—every literature fact and cited field lemma of Paper II
(`arXiv:2610.34125`) directly on the canonical shared model objects
`PauliFierzUV.Statements.{pfFiberHamiltonian, pfFiberHamiltonianPol, pfFiberComp, pfFullHamiltonianII}`:

1. **Form identification and unconditional ground-state existence (`fact:gs`, `thm:facts(iii)`)**:
   - Exact coupling-vector coincidence `couplingVec (sharpCutoffData Λ hΛ) 0 μ = sharpCouplingVec hΛ μ`
     and quadratic-form evaluation coincidence `pfFiberForm = sharpFiberForm`.
   - `pfFiberHamiltonian_zero_exists_ground_state`: unconditional ground-state existence for
     `Statements.pfFiberHamiltonian m Λ e hm hΛ 0` for all `m > 0, Λ > 0, e ∈ ℝ`.
   - Unitary and computational-unit transfers: `pfFiberHamiltonianPol_zero_exists_ground_state`,
     `pfFiberComp_zero_exists_ground_state`, and `partI_pfFiberHamiltonian_zero_exists_ground_state`.
2. **Unconditional ground-state uniqueness, vacuum overlap, and canonical ground state (`fact:gs`)**:
   - `pfFiberHamiltonian_zero_ground_state_unique` and
     `pfFiberHamiltonian_zero_exists_unique_ground_state` (plus polarized-frame and
     computational-unit counterparts `pfFiberHamiltonianPol_zero_exists_unique_ground_state`,
     `pfFiberComp_zero_exists_unique_ground_state`).
   - Canonical normalized ground states `pfGroundState m Λ e hm hΛ` and
     `pfCompGroundState c Λ e hc hΛ` with positive vacuum overlap.
3. **Complete Paper II Theorem 2.1 (`thm:facts(i)–(iii)`) and Appendix A (`fact:domain`,
   `fact:diamagnetic`, `fact:rel-bound`)**:
   - `paperII_thm_facts_i`, `paperII_thm_facts_ii`, `paperII_thm_facts_iii`, `paperII_thm_facts`,
     and `paperII_fact_rel_bound`.
4. **Paper II Appendix B (`lem:subgauss`) and Lemma 6.7 (`lem:tail`) on concrete ground states**:
   - `paperII_lem_subgauss`, `paperII_lem_subgauss_comp`, `paperII_lem_tail_finite`,
     `paperII_lem_tail_countable`, `paperII_lem_tail_finite_comp`,
     `paperII_lem_tail_countable_comp`, and strict Q-space positivity
     `pfFiberHamiltonian_zero_strictlyPosQ_of_basis`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Statements

/-! ### 1. Exact Form Coincidence & Unconditional Ground-State Existence (`fact:gs`) -/

section GroundStateExistenceBridge

/-- Exact coincidence between the `MinimalCoupling` sharp-cutoff coupling vector at `x = 0` and
the `GroundStateExistence` coupling vector `sharpCouplingVec hΛ μ`. -/
theorem couplingVec_sharpCutoffData_zero_eq_sharpCouplingVec (Λ : ℝ) (hΛ : 0 < Λ) (μ : Fin 3) :
    couplingVec (sharpCutoffData Λ hΛ) 0 μ = sharpCouplingVec hΛ μ := by
  apply TransversePhotonSpace.ext_ae
  have h0_ae : ∀ᵐ k : Vec3 ∂(volume : Measure Vec3), k ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (0 : Vec3)
  filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) 0 μ,
    sharpCouplingVec_coeFn_ae hΛ μ, h0_ae] with k h1 h2 hk0
  rw [h1, h2]
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  unfold couplingVecFun sharpCouplingFun
  change (((Real.sqrt (2 * ‖k‖))⁻¹ : ℝ) : ℂ) •
      (sharpCutoffFormFactor Λ k * Complex.exp (-(Complex.I * (⟪k, (0 : Vec3)⟫_ℝ : ℂ)))) •
        vecToComplex 3 (transverseProj k (stdBasis μ)) =
    if 0 < ‖k‖ ∧ ‖k‖ ≤ Λ then
      (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
        vecToComplex 3 (transverseProj k (stdBasis μ))
    else 0
  rw [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  unfold sharpCutoffFormFactor
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, hk_pos, and_self, ↓reduceIte, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have hconst : (2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hconst, ← mul_inv, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ‖k‖)]
    congr 2
    ring
  · simp [hle]

/-- Exact form-domain coincidence `fiberFormDomain 3 = sharpFiberDomain`. -/
theorem fiberFormDomain_three_eq_sharpFiberDomain :
    fiberFormDomain 3 = sharpFiberDomain := by
  change (⨅ μ : Fin 3, (Pf 3 μ).toPMap.domain) ⊓ ((Hf 3).form (Hf_bddBelow 3)).domain =
    ((Hf 3).form (Hf_bddBelow 3)).domain ⊓ (⨅ μ : Fin 3, (Pf 3 μ).toPMap.domain)
  exact le_antisymm (le_inf inf_le_right inf_le_left) (le_inf inf_le_right inf_le_left)

private lemma fieldOp_eq_of_vec_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f₁ f₂ : ℌ} (hf : f₁ = f₂) {ψ : FockSpace ℌ}
    (h₁ : ψ ∈ createDomain f₁) (h₂ : ψ ∈ createDomain f₂) :
    fieldOp f₁ ⟨ψ, h₁⟩ = fieldOp f₂ ⟨ψ, h₂⟩ := by
  subst hf; rfl

/-- Pointwise quadratic-form coincidence between `Statements.pfFiberForm` and `sharpFiberForm`. -/
theorem pfFiberForm_eval_eq_sharpFiberForm_eval (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (P : Vec3)
    (ψ : sharpFiberDomain) :
    (pfFiberForm m Λ e hm hΛ P).eval
        ⟨ψ.1, by
          change ψ.1 ∈ fiberFormDomain 3
          rw [fiberFormDomain_three_eq_sharpFiberDomain]
          exact ψ.2⟩ =
      (sharpFiberForm hΛ hm e P).eval ψ := by
  have hLHS := fiberForm_eval (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P
    ⟨ψ.1, by
      change ψ.1 ∈ fiberFormDomain 3
      rw [fiberFormDomain_three_eq_sharpFiberDomain]
      exact ψ.2⟩
  have hRHS := sharpFiberForm_eval hΛ hm e P ψ
  refine Eq.trans hLHS (Eq.trans ?_ hRHS.symm)
  simp only [one_pow, one_mul]
  have hcoeff : 1 / m / 2 = (2 * m)⁻¹ := by field_simp [hm.ne']
  rw [hcoeff, add_comm]
  refine congrArg₂ (· + ·) rfl (congrArg ((2 * m)⁻¹ * ·)
    (Finset.sum_congr rfl fun μ _ => congrArg (fun v : PFFockSpace => ‖v‖ ^ 2) ?_))
  change ((P μ : ℝ) : ℂ) • ψ.1 - (Pf 3 μ).toPMap ⟨ψ.1, _⟩ -
      (e : ℂ) • fieldOp (couplingVec (sharpCutoffData Λ hΛ) 0 μ) ⟨ψ.1, _⟩ =
    ((P μ : ℝ) : ℂ) • ψ.1 - (Pf 3 μ).toPMap ⟨ψ.1, _⟩ -
      (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨ψ.1, _⟩
  exact congrArg₂ (· - ·) rfl (congrArg ((e : ℂ) • ·)
    (fieldOp_eq_of_vec_eq (couplingVec_sharpCutoffData_zero_eq_sharpCouplingVec Λ hΛ μ) _ _))

/-- Exact operator coincidence between computational-unit `Statements.pfFiberComp c Λ e` and
physical-unit `Statements.pfFiberHamiltonian (1 / c) Λ (-e)`. -/
theorem pfFiberComp_eq_pfFiberHamiltonian (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) (P : Vec3) :
    pfFiberComp c Λ e hc hΛ P =
      pfFiberHamiltonian (1 / c) Λ (-e) (by positivity) hΛ P := by
  unfold pfFiberComp pfFiberHamiltonian
  have hstep : ∀ (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂), c₁ = c₂ →
      fiberHamiltonian (sharpCutoffData Λ hΛ) c₁ (-e) 1 hc₁ one_pos P =
        fiberHamiltonian (sharpCutoffData Λ hΛ) c₂ (-e) 1 hc₂ one_pos P := by
    rintro _ _ _ _ rfl; rfl
  exact hstep c (1 / (1 / c)) hc (by positivity) (one_div_one_div c).symm

/-- **Unconditional Ground-State Existence (`fact:gs` / `thm:facts(iii)`)** for the canonical
3D sharp-cutoff zero-momentum fiber Hamiltonian `Statements.pfFiberHamiltonian m Λ e hm hΛ 0`:
holds for ALL `m > 0`, `Λ > 0`, and `e ∈ ℝ`. -/
theorem pfFiberHamiltonian_zero_exists_ground_state (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    ∃ ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
        (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace) := by
  have hB := pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0
  have hform : (pfFiberHamiltonian m Λ e hm hΛ 0).form hB = pfFiberForm m Λ e hm hΛ 0 :=
    fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
  have hdom : ((pfFiberHamiltonian m Λ e hm hΛ 0).form hB).domain = sharpFiberDomain :=
    (congrArg SemiboundedForm.domain hform).trans fiberFormDomain_three_eq_sharpFiberDomain
  refine exists_ground_state_of_fiberForm_eval_eq hΛ hm e (pfFiberHamiltonian m Λ e hm hΛ 0)
    hB hdom fun ψ => ?_
  have hstep : ∀ (q₁ q₂ : SemiboundedForm PFFockSpace) (hq : q₁ = q₂)
      (h1 : ψ.1 ∈ q₁.domain) (h2 : ψ.1 ∈ q₂.domain), q₁.eval ⟨ψ.1, h1⟩ = q₂.eval ⟨ψ.1, h2⟩ := by
    rintro _ _ rfl _ _; rfl
  exact (hstep _ _ hform _ _).trans (pfFiberForm_eval_eq_sharpFiberForm_eval m Λ e hm hΛ 0 ψ)

/-- Generic transport of ground-state existence, simplicity, and vacuum overlap across an exact
unitary operator conjugation `T₁.conjUnitary U = T₂`. -/
private lemma ground_state_transfer_of_conjUnitary
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ : SelfAdjointOperator H₁) (T₂ : SelfAdjointOperator H₂)
    (hU : SelfAdjointOperator.conjUnitary U T₁ = T₂) :
    infSpectrum T₁.toPMap = infSpectrum T₂.toPMap ∧
    (∀ ψ₂ : T₂.toPMap.domain,
      ∃ hmem : U.symm ψ₂.1 ∈ T₁.toPMap.domain,
        U (T₁.toPMap ⟨U.symm ψ₂.1, hmem⟩) = T₂.toPMap ψ₂) ∧
    (∀ ψ₁ : T₁.toPMap.domain,
      ∃ hmem : U ψ₁.1 ∈ T₂.toPMap.domain,
        T₂.toPMap ⟨U ψ₁.1, hmem⟩ = U (T₁.toPMap ψ₁)) := by
  have hinf : infSpectrum T₁.toPMap = infSpectrum T₂.toPMap := by
    rw [← hU]
    exact (infSpectrum_conjUnitary U T₁.toPMap).symm
  refine ⟨hinf, ?_, ?_⟩
  · intro ψ₂
    have hmem_c : ψ₂.1 ∈ (LinearPMap.conjUnitary U T₁.toPMap).domain := by
      change ψ₂.1 ∈ (T₁.conjUnitary U).toPMap.domain
      rw [hU]
      exact ψ₂.2
    have hmem : U.symm ψ₂.1 ∈ T₁.toPMap.domain := by
      rcases (Submodule.mem_map.mp hmem_c) with ⟨x, hx, hUx⟩
      have hx' : U.symm ψ₂.1 = x := by
        rw [← hUx]
        exact U.symm_apply_apply x
      exact hx'.symm ▸ hx
    refine ⟨hmem, ?_⟩
    have hstep : ∀ (S₁ S₂ : SelfAdjointOperator H₂) (_ : S₁ = S₂) (x : H₂)
        (h₁ : x ∈ S₁.toPMap.domain) (h₂ : x ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨x, h₁⟩ = S₂.toPMap ⟨x, h₂⟩ := by
      rintro _ _ rfl _ _ _; rfl
    have heq1 := hstep (T₁.conjUnitary U) T₂ hU ψ₂.1 hmem_c ψ₂.2
    have hsub : (⟨ψ₂.1, hmem_c⟩ : (LinearPMap.conjUnitary U T₁.toPMap).domain) =
        ⟨U (U.symm ψ₂.1), conjUnitary_mem U T₁.toPMap hmem⟩ :=
      Subtype.ext (U.apply_symm_apply ψ₂.1).symm
    calc U (T₁.toPMap ⟨U.symm ψ₂.1, hmem⟩)
        = (LinearPMap.conjUnitary U T₁.toPMap) ⟨U (U.symm ψ₂.1), conjUnitary_mem U T₁.toPMap hmem⟩ :=
          (conjUnitary_apply U T₁.toPMap ⟨U.symm ψ₂.1, hmem⟩).symm
      _ = (T₁.conjUnitary U).toPMap ⟨ψ₂.1, hmem_c⟩ := congrArg _ hsub.symm
      _ = T₂.toPMap ψ₂ := heq1
  · intro ψ₁
    have hmem_c : U ψ₁.1 ∈ (LinearPMap.conjUnitary U T₁.toPMap).domain :=
      conjUnitary_mem U T₁.toPMap ψ₁.2
    have hmem : U ψ₁.1 ∈ T₂.toPMap.domain := by
      rw [← hU]
      exact hmem_c
    refine ⟨hmem, ?_⟩
    have hstep : ∀ (S₁ S₂ : SelfAdjointOperator H₂) (_ : S₁ = S₂) (x : H₂)
        (h₁ : x ∈ S₁.toPMap.domain) (h₂ : x ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨x, h₁⟩ = S₂.toPMap ⟨x, h₂⟩ := by
      rintro _ _ rfl _ _ _; rfl
    calc T₂.toPMap ⟨U ψ₁.1, hmem⟩
        = (T₁.conjUnitary U).toPMap ⟨U ψ₁.1, hmem_c⟩ := (hstep _ _ hU _ hmem_c hmem).symm
      _ = U (T₁.toPMap ψ₁) := conjUnitary_apply U T₁.toPMap ψ₁

/-- Generic pullback of normalized ground-state existence, simplicity, and positive real
reference-vector overlap across a unitary conjugation `T₁.conjUnitary U = T₂`. -/
private lemma exists_unique_ground_state_of_conjUnitary
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (vac₁ : H₁) (vac₂ : H₂) (hU_vac : U vac₁ = vac₂)
    (T₁ : SelfAdjointOperator H₁) (T₂ : SelfAdjointOperator H₂)
    (hU : SelfAdjointOperator.conjUnitary U T₁ = T₂)
    (hT₂ : ∃ φ₀ : T₂.toPMap.domain,
      ‖(φ₀ : H₂)‖ = 1 ∧
      T₂.toPMap φ₀ = (infSpectrum T₂.toPMap : ℂ) • (φ₀ : H₂) ∧
      0 < (⟪vac₂, (φ₀ : H₂)⟫_ℂ).re ∧
      (⟪vac₂, (φ₀ : H₂)⟫_ℂ).im = 0 ∧
      (∀ φ : T₂.toPMap.domain, T₂.toPMap φ = (infSpectrum T₂.toPMap : ℂ) • (φ : H₂) →
        ∃ z : ℂ, (φ : H₂) = z • (φ₀ : H₂))) :
    ∃ ψ₀ : T₁.toPMap.domain,
      ‖(ψ₀ : H₁)‖ = 1 ∧
      T₁.toPMap ψ₀ = (infSpectrum T₁.toPMap : ℂ) • (ψ₀ : H₁) ∧
      0 < (⟪vac₁, (ψ₀ : H₁)⟫_ℂ).re ∧
      (⟪vac₁, (ψ₀ : H₁)⟫_ℂ).im = 0 ∧
      (∀ φ : T₁.toPMap.domain, T₁.toPMap φ = (infSpectrum T₁.toPMap : ℂ) • (φ : H₁) →
        ∃ z : ℂ, (φ : H₁) = z • (ψ₀ : H₁)) := by
  obtain ⟨hinf, hback, hfwd⟩ := ground_state_transfer_of_conjUnitary U T₁ T₂ hU
  obtain ⟨φ₀, hφ_norm, hφ_eig, hvac_re, hvac_im, hφ_uniq⟩ := hT₂
  obtain ⟨hmem, happ⟩ := hback φ₀
  let ψ₀ : T₁.toPMap.domain := ⟨U.symm φ₀.1, hmem⟩
  have hinner_vac : ⟪vac₁, (ψ₀ : H₁)⟫_ℂ = ⟪vac₂, (φ₀ : H₂)⟫_ℂ := by
    rw [← U.inner_map_map, hU_vac]
    change ⟪vac₂, U (U.symm φ₀.1)⟫_ℂ = _
    rw [U.apply_symm_apply]
  refine ⟨ψ₀, by change ‖U.symm φ₀.1‖ = 1; rw [U.symm.norm_map, hφ_norm], ?_,
    by rw [hinner_vac]; exact hvac_re, by rw [hinner_vac]; exact hvac_im, ?_⟩
  · apply U.injective
    rw [happ, hφ_eig, hinf, map_smul]
    change (infSpectrum T₂.toPMap : ℂ) • φ₀.1 = (infSpectrum T₂.toPMap : ℂ) • U (U.symm φ₀.1)
    rw [U.apply_symm_apply]
  · intro φ hφ_eig'
    obtain ⟨hmem_U, happ_U⟩ := hfwd φ
    have hUφ_eig : T₂.toPMap ⟨U φ.1, hmem_U⟩ = (infSpectrum T₂.toPMap : ℂ) • U φ.1 := by
      rw [happ_U, hφ_eig', hinf, map_smul]
    obtain ⟨z, hz⟩ := hφ_uniq ⟨U φ.1, hmem_U⟩ hUφ_eig
    change U φ.1 = z • φ₀.1 at hz
    refine ⟨z, U.injective ?_⟩
    rw [hz, map_smul]
    change z • φ₀.1 = z • U (U.symm φ₀.1)
    rw [U.apply_symm_apply]

/-- Unconditional ground-state existence in ANY measurable polarization frame `pol`
(`Statements.pfFiberHamiltonianPol pol m Λ e hm hΛ 0`). -/
theorem pfFiberHamiltonianPol_zero_exists_ground_state (pol : PolarizationFrame 3)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    ∃ ψ₀ : (pfFiberHamiltonianPol pol m Λ e hm hΛ 0).toPMap.domain,
      ‖(ψ₀ : PFFockSpacePol)‖ = 1 ∧
      (pfFiberHamiltonianPol pol m Λ e hm hΛ 0).toPMap ψ₀ =
        (infSpectrum (pfFiberHamiltonianPol pol m Λ e hm hΛ 0).toPMap : ℂ) •
          (ψ₀ : PFFockSpacePol) := by
  let U := secondQuantUnitary (polEquiv pol)
  obtain ⟨hinf, hback, _⟩ := ground_state_transfer_of_conjUnitary U
    (pfFiberHamiltonianPol pol m Λ e hm hΛ 0) (pfFiberHamiltonian m Λ e hm hΛ 0)
    (pfFiberHamiltonian_polEquiv pol m Λ e hm hΛ 0)
  obtain ⟨φ₀, hφ_norm, hφ_eig⟩ := pfFiberHamiltonian_zero_exists_ground_state m Λ e hm hΛ
  obtain ⟨hmem, happ⟩ := hback φ₀
  refine ⟨⟨U.symm φ₀.1, hmem⟩, by change ‖U.symm φ₀.1‖ = 1; rw [U.symm.norm_map, hφ_norm], ?_⟩
  apply U.injective
  rw [happ, hφ_eig, hinf, map_smul, U.apply_symm_apply]

/-- Unconditional ground-state existence for Paper II Part II computational-unit fiber Hamiltonian
`Statements.pfFiberComp c Λ e hc hΛ 0`. -/
theorem pfFiberComp_zero_exists_ground_state (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ ψ₀ : (pfFiberComp c Λ e hc hΛ 0).toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      (pfFiberComp c Λ e hc hΛ 0).toPMap ψ₀ =
        (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace) := by
  rw [pfFiberComp_eq_pfFiberHamiltonian c Λ e hc hΛ 0]
  exact pfFiberHamiltonian_zero_exists_ground_state (1 / c) Λ (-e) (by positivity) hΛ

/-- Unconditional ground-state existence for `PaperII.PartI.pfFiberHamiltonian m Λ e hm hΛ 0`. -/
theorem partI_pfFiberHamiltonian_zero_exists_ground_state (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    ∃ ψ₀ : (PauliFierzUV.PaperII.PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      (PauliFierzUV.PaperII.PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
        (infSpectrum (PauliFierzUV.PaperII.PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) •
          (ψ₀ : PFFockSpace) := by
  rw [← pfFiberHamiltonian_eq_partI m Λ e hm hΛ 0]
  exact pfFiberHamiltonian_zero_exists_ground_state m Λ e hm hΛ

end GroundStateExistenceBridge

/-! ### 2. Unconditional Ground-State Uniqueness, Positive Vacuum Overlap, & Canonical Ground State -/

section GroundStateUniquenessBridge

/-- **Unconditional Ground-State Uniqueness, Positive Vacuum Overlap, & Heat Convergence**
directly on `Statements.pfFiberHamiltonian m Λ e hm hΛ 0`. -/
theorem pfFiberHamiltonian_zero_ground_state_unique (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
    let hB := pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0
    let E₀ := infSpectrum H₀.toPMap
    (∀ (ψ₀ : H₀.toPMap.domain), H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) →
        (ψ₀ : PFFockSpace) ≠ 0 →
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          0 < (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
          (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
          (‖(ψ₀ : PFFockSpace)‖ = 1 →
            Tendsto (fun t : ℝ => heatApproxState H₀ hB (vacuum PFPhotonSpace) t)
              atTop (𝓝 (ζ • (ψ₀ : PFFockSpace))))) ∧
    (∀ (ψ₁ ψ₂ : H₀.toPMap.domain),
        H₀.toPMap ψ₁ = (E₀ : ℂ) • (ψ₁ : PFFockSpace) →
        H₀.toPMap ψ₂ = (E₀ : ℂ) • (ψ₂ : PFFockSpace) →
        (ψ₁ : PFFockSpace) ≠ 0 →
        ∃ z : ℂ, (ψ₂ : PFFockSpace) = z • (ψ₁ : PFFockSpace)) := by
  have heq := pfFiberHamiltonian_eq_partI m Λ e hm hΛ 0
  have hstep : ∀ (H₁ H₂ : SelfAdjointOperator PFFockSpace) (_ : H₁ = H₂)
      (hB₁ : H₁.toPMap.BddBelow) (hB₂ : H₂.toPMap.BddBelow),
      ((∀ (ψ₀ : H₂.toPMap.domain), H₂.toPMap ψ₀ = (infSpectrum H₂.toPMap : ℂ) • (ψ₀ : PFFockSpace) →
          (ψ₀ : PFFockSpace) ≠ 0 →
          ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
            0 < (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
            (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
            (‖(ψ₀ : PFFockSpace)‖ = 1 →
              Tendsto (fun t : ℝ => heatApproxState H₂ hB₂ (vacuum PFPhotonSpace) t)
                atTop (𝓝 (ζ • (ψ₀ : PFFockSpace))))) ∧
       (∀ (ψ₁ ψ₂ : H₂.toPMap.domain),
          H₂.toPMap ψ₁ = (infSpectrum H₂.toPMap : ℂ) • (ψ₁ : PFFockSpace) →
          H₂.toPMap ψ₂ = (infSpectrum H₂.toPMap : ℂ) • (ψ₂ : PFFockSpace) →
          (ψ₁ : PFFockSpace) ≠ 0 →
          ∃ z : ℂ, (ψ₂ : PFFockSpace) = z • (ψ₁ : PFFockSpace))) →
      ((∀ (ψ₀ : H₁.toPMap.domain), H₁.toPMap ψ₀ = (infSpectrum H₁.toPMap : ℂ) • (ψ₀ : PFFockSpace) →
          (ψ₀ : PFFockSpace) ≠ 0 →
          ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
            0 < (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
            (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
            (‖(ψ₀ : PFFockSpace)‖ = 1 →
              Tendsto (fun t : ℝ => heatApproxState H₁ hB₁ (vacuum PFPhotonSpace) t)
                atTop (𝓝 (ζ • (ψ₀ : PFFockSpace))))) ∧
       (∀ (ψ₁ ψ₂ : H₁.toPMap.domain),
          H₁.toPMap ψ₁ = (infSpectrum H₁.toPMap : ℂ) • (ψ₁ : PFFockSpace) →
          H₁.toPMap ψ₂ = (infSpectrum H₁.toPMap : ℂ) • (ψ₂ : PFFockSpace) →
          (ψ₁ : PFFockSpace) ≠ 0 →
          ∃ z : ℂ, (ψ₂ : PFFockSpace) = z • (ψ₁ : PFFockSpace))) := by
    rintro _ _ rfl _ _ h; exact h
  exact hstep _ _ heq _ _ (pfFiberHamiltonian_ground_state_unique hm hΛ e)

/-- **Combined Unconditional Ground-State Existence & Uniqueness (`fact:gs` / `thm:facts(iii)`)**
for `Statements.pfFiberHamiltonian m Λ e hm hΛ 0`: there exists a unit ground state `ψ₀` with
strictly positive real vacuum overlap `⟪Ω, ψ₀⟫ > 0`, unique up to scalar multiples, and attained as
the `t → ∞` norm limit of `heatApproxState H₀ hB Ω t`. -/
theorem pfFiberHamiltonian_zero_exists_unique_ground_state (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
    let hB := pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0
    let E₀ := infSpectrum H₀.toPMap
    ∃ ψ₀ : H₀.toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) ∧
      0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
      (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
      Tendsto (fun t : ℝ => heatApproxState H₀ hB (vacuum PFPhotonSpace) t)
        atTop (𝓝 (ψ₀ : PFFockSpace)) ∧
      (∀ φ : H₀.toPMap.domain, H₀.toPMap φ = (E₀ : ℂ) • (φ : PFFockSpace) →
        ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace)) := by
  intro H₀ hB E₀
  obtain ⟨φ₀, hφ_norm, hφ_eig⟩ := pfFiberHamiltonian_zero_exists_ground_state m Λ e hm hΛ
  have hφ_ne : (φ₀ : PFFockSpace) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφ_norm; norm_num at hφ_norm
  have huniq := pfFiberHamiltonian_zero_ground_state_unique m Λ e hm hΛ
  obtain ⟨ζ, hζ_norm, hvac_re, hvac_im, hheat⟩ := huniq.1 φ₀ hφ_eig hφ_ne
  let ψ₀ : H₀.toPMap.domain := ⟨ζ • (φ₀ : PFFockSpace), H₀.toPMap.domain.smul_mem ζ φ₀.2⟩
  have hψ_norm : ‖(ψ₀ : PFFockSpace)‖ = 1 := by
    change ‖ζ • (φ₀ : PFFockSpace)‖ = 1
    rw [norm_smul, hζ_norm, hφ_norm, one_mul]
  have hψ_ne : (ψ₀ : PFFockSpace) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hψ_norm; norm_num at hψ_norm
  have hψ_eig : H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) := by
    have hmap := H₀.toPMap.map_smul ζ φ₀
    change H₀.toPMap ψ₀ = ζ • H₀.toPMap φ₀ at hmap
    rw [hmap, hφ_eig, smul_comm]
  exact ⟨ψ₀, hψ_norm, hψ_eig, hvac_re, hvac_im, hheat hφ_norm, fun φ hφ => huniq.2 ψ₀ φ hψ_eig hφ hψ_ne⟩

/-- **Combined Unconditional Ground-State Existence & Uniqueness in ANY Measurable Polarization Frame**
(`Statements.pfFiberHamiltonianPol pol m Λ e hm hΛ 0`). -/
theorem pfFiberHamiltonianPol_zero_exists_unique_ground_state (pol : PolarizationFrame 3)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let H₀ := pfFiberHamiltonianPol pol m Λ e hm hΛ 0
    let E₀ := infSpectrum H₀.toPMap
    ∃ ψ₀ : H₀.toPMap.domain,
      ‖(ψ₀ : PFFockSpacePol)‖ = 1 ∧
      H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpacePol) ∧
      0 < (⟪vacuum (PhotonSpace 3), (ψ₀ : PFFockSpacePol)⟫_ℂ).re ∧
      (⟪vacuum (PhotonSpace 3), (ψ₀ : PFFockSpacePol)⟫_ℂ).im = 0 ∧
      (∀ φ : H₀.toPMap.domain, H₀.toPMap φ = (E₀ : ℂ) • (φ : PFFockSpacePol) →
        ∃ z : ℂ, (φ : PFFockSpacePol) = z • (ψ₀ : PFFockSpacePol)) := by
  obtain ⟨φ₀, h1, h2, h3, h4, _, h6⟩ :=
    pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ
  exact exists_unique_ground_state_of_conjUnitary
    (secondQuantUnitary (polEquiv pol)) (vacuum (PhotonSpace 3)) (vacuum PFPhotonSpace)
    (secondQuantUnitary_vacuum (polEquiv pol))
    (pfFiberHamiltonianPol pol m Λ e hm hΛ 0) (pfFiberHamiltonian m Λ e hm hΛ 0)
    (pfFiberHamiltonian_polEquiv pol m Λ e hm hΛ 0) ⟨φ₀, h1, h2, h3, h4, h6⟩

/-- **Combined Unconditional Ground-State Existence & Uniqueness in Computational Units**
(`Statements.pfFiberComp c Λ e hc hΛ 0`, used throughout Paper II Part II). -/
theorem pfFiberComp_zero_exists_unique_ground_state (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    let H₀ := pfFiberComp c Λ e hc hΛ 0
    let hB := fiberHamiltonian_bddBelow (sharpCutoffData Λ hΛ) c (-e) 1 hc one_pos 0
    let E₀ := infSpectrum H₀.toPMap
    ∃ ψ₀ : H₀.toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) ∧
      0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
      (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
      Tendsto (fun t : ℝ => heatApproxState H₀ hB (vacuum PFPhotonSpace) t)
        atTop (𝓝 (ψ₀ : PFFockSpace)) ∧
      (∀ φ : H₀.toPMap.domain, H₀.toPMap φ = (E₀ : ℂ) • (φ : PFFockSpace) →
        ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace)) := by
  have heq := pfFiberComp_eq_pfFiberHamiltonian c Λ e hc hΛ 0
  have hstep : ∀ (H₁ H₂ : SelfAdjointOperator PFFockSpace) (_ : H₁ = H₂)
      (hB₁ : H₁.toPMap.BddBelow) (hB₂ : H₂.toPMap.BddBelow),
      (∃ ψ₀ : H₂.toPMap.domain,
        ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
        H₂.toPMap ψ₀ = (infSpectrum H₂.toPMap : ℂ) • (ψ₀ : PFFockSpace) ∧
        0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
        (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
        Tendsto (fun t : ℝ => heatApproxState H₂ hB₂ (vacuum PFPhotonSpace) t)
          atTop (𝓝 (ψ₀ : PFFockSpace)) ∧
        (∀ φ : H₂.toPMap.domain, H₂.toPMap φ = (infSpectrum H₂.toPMap : ℂ) • (φ : PFFockSpace) →
          ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace))) →
      (∃ ψ₀ : H₁.toPMap.domain,
        ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
        H₁.toPMap ψ₀ = (infSpectrum H₁.toPMap : ℂ) • (ψ₀ : PFFockSpace) ∧
        0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
        (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
        Tendsto (fun t : ℝ => heatApproxState H₁ hB₁ (vacuum PFPhotonSpace) t)
          atTop (𝓝 (ψ₀ : PFFockSpace)) ∧
        (∀ φ : H₁.toPMap.domain, H₁.toPMap φ = (infSpectrum H₁.toPMap : ℂ) • (φ : PFFockSpace) →
          ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace))) := by
    rintro _ _ rfl _ _ h; exact h
  exact hstep _ _ heq _ _ (pfFiberHamiltonian_zero_exists_unique_ground_state (1 / c) Λ (-e) (by positivity) hΛ)

/-- Canonical normalized ground state of `Statements.pfFiberHamiltonian m Λ e hm hΛ 0` with
positive real vacuum overlap. -/
def pfGroundState (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain :=
  Classical.choose (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)

lemma pfGroundState_norm (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    ‖(pfGroundState m Λ e hm hΛ : PFFockSpace)‖ = 1 :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).1

lemma pfGroundState_eig (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap (pfGroundState m Λ e hm hΛ) =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) •
        (pfGroundState m Λ e hm hΛ : PFFockSpace) :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).2.1

lemma pfGroundState_vac_re_pos (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    0 < (⟪vacuum PFPhotonSpace, (pfGroundState m Λ e hm hΛ : PFFockSpace)⟫_ℂ).re :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).2.2.1

lemma pfGroundState_vac_im_zero (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (⟪vacuum PFPhotonSpace, (pfGroundState m Λ e hm hΛ : PFFockSpace)⟫_ℂ).im = 0 :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).2.2.2.1

lemma pfGroundState_tendsto_heatApprox (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    Tendsto
      (fun t : ℝ => heatApproxState (pfFiberHamiltonian m Λ e hm hΛ 0)
        (pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0) (vacuum PFPhotonSpace) t)
      atTop (𝓝 (pfGroundState m Λ e hm hΛ : PFFockSpace)) :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).2.2.2.2.1

lemma pfGroundState_unique (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (φ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hφ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (φ : PFFockSpace)) :
    ∃ z : ℂ, (φ : PFFockSpace) = z • (pfGroundState m Λ e hm hΛ : PFFockSpace) :=
  (Classical.choose_spec (pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ)).2.2.2.2.2 φ hφ

/-- Canonical normalized ground state of `Statements.pfFiberComp c Λ e hc hΛ 0` with
positive real vacuum overlap. -/
def pfCompGroundState (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFiberComp c Λ e hc hΛ 0).toPMap.domain :=
  Classical.choose (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)

lemma pfCompGroundState_norm (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    ‖(pfCompGroundState c Λ e hc hΛ : PFFockSpace)‖ = 1 :=
  (Classical.choose_spec (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)).1

lemma pfCompGroundState_eig (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (pfFiberComp c Λ e hc hΛ 0).toPMap (pfCompGroundState c Λ e hc hΛ) =
      (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) •
        (pfCompGroundState c Λ e hc hΛ : PFFockSpace) :=
  (Classical.choose_spec (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)).2.1

lemma pfCompGroundState_vac_re_pos (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    0 < (⟪vacuum PFPhotonSpace, (pfCompGroundState c Λ e hc hΛ : PFFockSpace)⟫_ℂ).re :=
  (Classical.choose_spec (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)).2.2.1

lemma pfCompGroundState_vac_im_zero (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    (⟪vacuum PFPhotonSpace, (pfCompGroundState c Λ e hc hΛ : PFFockSpace)⟫_ℂ).im = 0 :=
  (Classical.choose_spec (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)).2.2.2.1

lemma pfCompGroundState_unique (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (φ : (pfFiberComp c Λ e hc hΛ 0).toPMap.domain)
    (hφ : (pfFiberComp c Λ e hc hΛ 0).toPMap φ =
      (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) • (φ : PFFockSpace)) :
    ∃ z : ℂ, (φ : PFFockSpace) = z • (pfCompGroundState c Λ e hc hΛ : PFFockSpace) :=
  (Classical.choose_spec (pfFiberComp_zero_exists_unique_ground_state c Λ e hc hΛ)).2.2.2.2.2 φ hφ

end GroundStateUniquenessBridge

/-! ### 3. Paper II Theorem 2.1 (`thm:facts(i)–(iii)`) & Appendix A (`fact:domain`, `fact:diamagnetic`, `fact:rel-bound`) -/

section Theorem21AndAppendixA

/-- **Paper II, Theorem 2.1(i) & Fact A.3 (`thm:facts(i)`, `fact:domain`)**:
for all `m > 0`, `Λ > 0`, and `e ∈ ℝ`, every fiber `H_{m,Λ,e}(P)` is self-adjoint on the
`P, e`-independent domain `D(H_f) ∩ D(P_f²)` with common finite-particle core `ballCore 3`, and
the full-space Hamiltonian `H_{m,Λ,e}` satisfies the Lee–Low–Pines direct-integral decomposition
`H_{m,Λ,e} ≅ ∫^⊕ H_{m,Λ,e}(P) dP`. -/
theorem paperII_thm_facts_i (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (∀ P : Vec3, (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain =
      (Hf 3).toPMap.domain ⊓ (PfSq 3).toPMap.domain) ∧
    (∀ P : Vec3, (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.HasCore (ballCore 3)) ∧
    SelfAdjointOperator.conjUnitary (totalLLPUnitary 3) (pfFullHamiltonianII m e Λ hm hΛ) =
      directIntegralOp (volume : Measure Vec3) (pfFiberHamiltonian m Λ e hm hΛ)
        (fiberHamiltonian_isMeasurableOperatorFamily (sharpCutoffData Λ hΛ) (1 / m) e 1
          (by positivity) one_pos) :=
  ⟨fun P => pfFiberHamiltonian_domain_eq m Λ e hm hΛ P,
   fun P => pfFiberHamiltonian_hasCore_ballCore m Λ e hm hΛ P,
   pfFullHamiltonianII_fiber_decomposition m e Λ hm hΛ⟩

/-- **Paper II, Theorem 2.1(ii) & Fact A.2 (`thm:facts(ii)`, `fact:diamagnetic`)**:
for all `m > 0`, `Λ > 0`, and `e ∈ ℝ`, `0 ≤ E_{m,Λ,e}(0) ≤ E_{m,Λ,e}(P)` for all `P ∈ ℝ³`, and
`inf σ(H_{m,Λ,e}) = E_{m,Λ,e}(0)`. -/
theorem paperII_thm_facts_ii (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    0 ≤ fiberGroundEnergy m Λ e 0 ∧
    (∀ P : Vec3, fiberGroundEnergy m Λ e 0 ≤ fiberGroundEnergy m Λ e P) ∧
    infSpectrum (pfFullHamiltonianII m e Λ hm hΛ).toPMap = fiberGroundEnergy m Λ e 0 := by
  refine ⟨fiberGroundEnergy_nonneg hm hΛ 0, fun P => fiberGroundEnergy_diamagnetic hm hΛ P, ?_⟩
  rw [pfFullHamiltonianII_eq_pfFullHamiltonian_neg]
  have hE0 := E0_full_eq_fiberGroundEnergy_zero (m := m) (Λ := Λ) (e := e) hm hΛ
  rw [E0_full] at hE0
  have hcond : 0 < 1 / m ∧ 0 < Λ := ⟨by positivity, hΛ⟩
  split_ifs at hE0
  exact hE0

/-- **Paper II, Theorem 2.1(iii) & Fact A.1 (`thm:facts(iii)`, `fact:gs`)**:
for all `m > 0`, `Λ > 0`, and `e ∈ ℝ`, `H_{m,Λ,e}(0)` has a normalized ground state with strictly
positive real vacuum overlap, unique up to a phase. -/
theorem paperII_thm_facts_iii (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
    let E₀ := infSpectrum H₀.toPMap
    ∃ ψ₀ : H₀.toPMap.domain,
      ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
      H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) ∧
      0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
      (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
      (∀ φ : H₀.toPMap.domain, H₀.toPMap φ = (E₀ : ℂ) • (φ : PFFockSpace) →
        ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace)) := by
  obtain ⟨ψ₀, h1, h2, h3, h4, _, h6⟩ :=
    pfFiberHamiltonian_zero_exists_unique_ground_state m Λ e hm hΛ
  exact ⟨ψ₀, h1, h2, h3, h4, h6⟩

/-- **Complete Paper II, Theorem 2.1 (`thm:facts(i)–(iii)`)**: all three clauses bundled
unconditionally for all `m > 0`, `Λ > 0`, and `e ∈ ℝ`. -/
theorem paperII_thm_facts (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    ((∀ P : Vec3, (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain =
        (Hf 3).toPMap.domain ⊓ (PfSq 3).toPMap.domain) ∧
      (∀ P : Vec3, (pfFiberHamiltonian m Λ e hm hΛ P).toPMap.HasCore (ballCore 3)) ∧
      SelfAdjointOperator.conjUnitary (totalLLPUnitary 3) (pfFullHamiltonianII m e Λ hm hΛ) =
        directIntegralOp (volume : Measure Vec3) (pfFiberHamiltonian m Λ e hm hΛ)
          (fiberHamiltonian_isMeasurableOperatorFamily (sharpCutoffData Λ hΛ) (1 / m) e 1
            (by positivity) one_pos)) ∧
    (0 ≤ fiberGroundEnergy m Λ e 0 ∧
      (∀ P : Vec3, fiberGroundEnergy m Λ e 0 ≤ fiberGroundEnergy m Λ e P) ∧
      infSpectrum (pfFullHamiltonianII m e Λ hm hΛ).toPMap = fiberGroundEnergy m Λ e 0) ∧
    (let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
      let E₀ := infSpectrum H₀.toPMap
      ∃ ψ₀ : H₀.toPMap.domain,
        ‖(ψ₀ : PFFockSpace)‖ = 1 ∧
        H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : PFFockSpace) ∧
        0 < (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
        (⟪vacuum PFPhotonSpace, (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 ∧
        (∀ φ : H₀.toPMap.domain, H₀.toPMap φ = (E₀ : ℂ) • (φ : PFFockSpace) →
          ∃ z : ℂ, (φ : PFFockSpace) = z • (ψ₀ : PFFockSpace))) :=
  ⟨paperII_thm_facts_i m Λ e hm hΛ,
   paperII_thm_facts_ii m Λ e hm hΛ,
   paperII_thm_facts_iii m Λ e hm hΛ⟩

/-- **Paper II, Appendix A, Fact A.4 (`fact:rel-bound`, eq. `(2.2)`)**:
for any transverse photon vector `f` with `‖f(k)‖ ≤ √‖k‖ · ‖g(k)‖` a.e. (i.e. `g = f / √ω ∈ L²`),
`Q(H_f) ≤ createDomain f` and for every `ψ ∈ Q(H_f)`:
- `‖a(f) ψ‖ ≤ ‖g‖ · √(q_{H_f}[ψ])`,
- `‖a^*(f) ψ‖ ≤ ‖g‖ · √(q_{H_f}[ψ]) + ‖f‖ · ‖ψ‖`. -/
theorem paperII_fact_rel_bound (f g : PFPhotonSpace)
    (hfg : ∀ᵐ k ∂(volume : Measure Vec3), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖) :
    ∃ hdom : ((Hf 3).form (Hf_bddBelow 3)).domain ≤ createDomain f,
      ∀ ψ : ((Hf 3).form (Hf_bddBelow 3)).domain,
        ‖annihilate f ⟨ψ.1, hdom ψ.2⟩‖ ≤
          ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) ∧
        ‖create f ⟨ψ.1, hdom ψ.2⟩‖ ≤
          ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) + ‖f‖ * ‖ψ.1‖ := by
  have hdom_bd : ∀ x : (photonEnergyOp 3).toPMap.domain,
      ‖⟪f, (x : PFPhotonSpace)⟫_ℂ‖ ^ 2 ≤
        ‖g‖ ^ 2 * (⟪(x : PFPhotonSpace), (photonEnergyOp 3).toPMap x⟫_ℂ).re := fun x =>
    multOp_inner_sq_le (volume : Measure Vec3) (VecC 3) continuous_norm.measurable
      (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨x.1.toLp, x.2⟩
  have hdom : ((Hf 3).form (Hf_bddBelow 3)).domain ≤ createDomain f :=
    dGamma_form_domain_le_createDomain (photonEnergyOp 3)
      (photonEnergyOp_isSemiboundedBelow_zero 3) f hdom_bd
  refine ⟨hdom, fun ψ => ?_⟩
  have hHf_nn : 0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval ψ :=
    Foundations.Gaussian.Hf_form_eval_nonneg ψ
  have hann_sq : ‖annihilate f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 ≤
      ‖g‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval ψ :=
    norm_annihilate_sq_le_dGamma_form (photonEnergyOp 3)
      (photonEnergyOp_isSemiboundedBelow_zero 3) f hdom_bd ψ
  have hann : ‖annihilate f ⟨ψ.1, hdom ψ.2⟩‖ ≤
      ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) := by
    have hsq : ‖annihilate f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 ≤
        (‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hHf_nn]; exact hann_sq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcr : ‖create f ⟨ψ.1, hdom ψ.2⟩‖ ≤
      ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) + ‖f‖ * ‖ψ.1‖ := by
    have hcr_sq : ‖create f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 =
        ‖annihilate f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 :=
      norm_create_sq_eq f ⟨ψ.1, hdom ψ.2⟩
    have hsq : ‖create f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 ≤
        (‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) + ‖f‖ * ‖ψ.1‖) ^ 2 := by
      have h1 : ‖create f ⟨ψ.1, hdom ψ.2⟩‖ ^ 2 ≤
          (‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) ^ 2 + (‖f‖ * ‖ψ.1‖) ^ 2 := by
        rw [hcr_sq, mul_pow, mul_pow, Real.sq_sqrt hHf_nn]
        linarith
      have hcross : 0 ≤ 2 * (‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) * (‖f‖ * ‖ψ.1‖) := by
        positivity
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact ⟨hann, hcr⟩

end Theorem21AndAppendixA

/-! ### 4. Paper II Appendix B (`lem:subgauss`) & Lemma 6.7 (`lem:tail`) on Concrete Ground States -/

section SubGaussianAndTailsBridge

/-- **Paper II, Appendix B, Lemma `lem:subgauss`** directly on `Statements.pfFiberHamiltonian`
(polymorphic in ANY countable `reflectionConj 3`-real Hilbert basis `(ι, b, hb)` with zero
`createDomain` hypothesis on `b`): every normalized ground state `ψ₀` of
`Statements.pfFiberHamiltonian m Λ e hm hΛ 0` satisfies free-vacuum sub-Gaussian domination
`E_{P_{ψ₀}}[exp(s Φ_Q(h))] ≤ exp(s² ‖h‖² / 2)` for all `reflectionConj 3`-real `h` and all `s ∈ ℝ`. -/
theorem paperII_lem_subgauss {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace)) :
    IsSubGaussianState (reflectionConj 3) b hb (ψ₀ : PFFockSpace) := by
  have heq := pfFiberHamiltonian_eq_partI m Λ e hm hΛ 0
  have hstep : ∀ (H₁ H₂ : SelfAdjointOperator PFFockSpace) (_ : H₁ = H₂)
      (φ : H₁.toPMap.domain),
      ‖(φ : PFFockSpace)‖ = 1 →
      H₁.toPMap φ = (infSpectrum H₁.toPMap : ℂ) • (φ : PFFockSpace) →
      (∀ (ψ : H₂.toPMap.domain), ‖(ψ : PFFockSpace)‖ = 1 →
        H₂.toPMap ψ = (infSpectrum H₂.toPMap : ℂ) • (ψ : PFFockSpace) →
        IsSubGaussianState (reflectionConj 3) b hb (ψ : PFFockSpace)) →
      IsSubGaussianState (reflectionConj 3) b hb (φ : PFFockSpace) := by
    rintro _ _ rfl φ h1 h2 h; exact h φ h1 h2
  exact hstep _ _ heq ψ₀ hψ₀_norm hψ₀_eig
    (pfFiberHamiltonian_ground_state_subgaussian b hb hm hΛ e)

/-- **Paper II, Appendix B, Lemma `lem:subgauss` in Computational Units**
(`Statements.pfFiberComp c Λ e hc hΛ 0`). -/
theorem paperII_lem_subgauss_comp {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberComp c Λ e hc hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberComp c Λ e hc hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace)) :
    IsSubGaussianState (reflectionConj 3) b hb (ψ₀ : PFFockSpace) := by
  have heq := pfFiberComp_eq_pfFiberHamiltonian c Λ e hc hΛ 0
  have hstep : ∀ (H₁ H₂ : SelfAdjointOperator PFFockSpace) (_ : H₁ = H₂)
      (φ : H₁.toPMap.domain),
      ‖(φ : PFFockSpace)‖ = 1 →
      H₁.toPMap φ = (infSpectrum H₁.toPMap : ℂ) • (φ : PFFockSpace) →
      (∀ (ψ : H₂.toPMap.domain), ‖(ψ : PFFockSpace)‖ = 1 →
        H₂.toPMap ψ = (infSpectrum H₂.toPMap : ℂ) • (ψ : PFFockSpace) →
        IsSubGaussianState (reflectionConj 3) b hb (ψ : PFFockSpace)) →
      IsSubGaussianState (reflectionConj 3) b hb (φ : PFFockSpace) := by
    rintro _ _ rfl φ h1 h2 h; exact h φ h1 h2
  exact hstep _ _ heq ψ₀ hψ₀_norm hψ₀_eig
    (paperII_lem_subgauss b hb (1 / c) Λ (-e) (by positivity) hΛ)

/-- Sub-Gaussian domination for the canonical ground state `pfGroundState m Λ e hm hΛ`. -/
theorem pfGroundState_isSubGaussianState {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    IsSubGaussianState (reflectionConj 3) b hb (pfGroundState m Λ e hm hΛ : PFFockSpace) :=
  paperII_lem_subgauss b hb m Λ e hm hΛ (pfGroundState m Λ e hm hΛ)
    (pfGroundState_norm m Λ e hm hΛ) (pfGroundState_eig m Λ e hm hΛ)

/-- Sub-Gaussian domination for the canonical computational-unit ground state
`pfCompGroundState c Λ e hc hΛ`. -/
theorem pfCompGroundState_isSubGaussianState {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ) :
    IsSubGaussianState (reflectionConj 3) b hb (pfCompGroundState c Λ e hc hΛ : PFFockSpace) :=
  paperII_lem_subgauss_comp b hb c Λ e hc hΛ (pfCompGroundState c Λ e hc hΛ)
    (pfCompGroundState_norm c Λ e hc hΛ) (pfCompGroundState_eig c Λ e hc hΛ)

/-- **Paper II, Lemma 6.7 (`lem:tail`), finite-rank concrete ground-state form** directly on
`Statements.pfFiberHamiltonian m Λ e hm hΛ 0` (arbitrary countable `reflectionConj 3`-real basis). -/
theorem paperII_lem_tail_finite {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace))
    {M : ℕ} {h : Fin M → PFPhotonSpace} (hh : ∀ j, (reflectionConj 3).IsReal (h j))
    {N : ℝ} (hN : 0 < N)
    (hN_bound : ∀ ξ : Fin M → ℝ,
      ‖∑ j : Fin M, (ξ j : ℂ) • h j‖ ^ 2 ≤ N * ∑ j : Fin M, (ξ j) ^ 2) :
    let μ := stateMeasure (reflectionConj 3) b hb (ψ₀ : PFFockSpace)
    let W : QSpace ι → ℝ := fun q => ∑ j : Fin M, (qFieldReRep b (h j) q) ^ 2
    let T : ℝ := ∑ j : Fin M, ‖h j‖ ^ 2
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_finite_stateMeasure (reflectionConj 3) b hb hψ₀_norm
    (paperII_lem_subgauss b hb m Λ e hm hΛ ψ₀ hψ₀_norm hψ₀_eig) hh hN hN_bound

/-- **Paper II, Lemma 6.7 (`lem:tail`), countable concrete ground-state form** directly on
`Statements.pfFiberHamiltonian m Λ e hm hΛ 0` (arbitrary countable `reflectionConj 3`-real basis). -/
theorem paperII_lem_tail_countable {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace))
    {h : ℕ → PFPhotonSpace} (hh : ∀ j, (reflectionConj 3).IsReal (h j))
    {T N : ℝ} (hN : 0 < N)
    (hT_bound : ∀ M : ℕ, ∑ j : Fin M, ‖h j.1‖ ^ 2 ≤ T)
    (hN_bound : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ‖∑ j : Fin M, (ξ j : ℂ) • h j.1‖ ^ 2 ≤ N * ∑ j : Fin M, (ξ j) ^ 2) :
    let μ := stateMeasure (reflectionConj 3) b hb (ψ₀ : PFFockSpace)
    let W_enn : QSpace ι → ℝ≥0∞ := fun q => ∑' j : ℕ, ENNReal.ofReal ((qFieldReRep b (h j) q) ^ 2)
    let W : QSpace ι → ℝ := fun q => (W_enn q).toReal
    (∀ᵐ q ∂μ, W_enn q ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_countable_stateMeasure (reflectionConj 3) b hb hψ₀_norm
    (paperII_lem_subgauss b hb m Λ e hm hΛ ψ₀ hψ₀_norm hψ₀_eig) hh hN hT_bound hN_bound

/-- **Paper II, Lemma 6.7 (`lem:tail`), finite-rank computational-unit ground-state form**
on `Statements.pfFiberComp c Λ e hc hΛ 0`. -/
theorem paperII_lem_tail_finite_comp {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberComp c Λ e hc hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberComp c Λ e hc hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace))
    {M : ℕ} {h : Fin M → PFPhotonSpace} (hh : ∀ j, (reflectionConj 3).IsReal (h j))
    {N : ℝ} (hN : 0 < N)
    (hN_bound : ∀ ξ : Fin M → ℝ,
      ‖∑ j : Fin M, (ξ j : ℂ) • h j‖ ^ 2 ≤ N * ∑ j : Fin M, (ξ j) ^ 2) :
    let μ := stateMeasure (reflectionConj 3) b hb (ψ₀ : PFFockSpace)
    let W : QSpace ι → ℝ := fun q => ∑ j : Fin M, (qFieldReRep b (h j) q) ^ 2
    let T : ℝ := ∑ j : Fin M, ‖h j‖ ^ 2
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_finite_stateMeasure (reflectionConj 3) b hb hψ₀_norm
    (paperII_lem_subgauss_comp b hb c Λ e hc hΛ ψ₀ hψ₀_norm hψ₀_eig) hh hN hN_bound

/-- **Paper II, Lemma 6.7 (`lem:tail`), countable computational-unit ground-state form**
on `Statements.pfFiberComp c Λ e hc hΛ 0`. -/
theorem paperII_lem_tail_countable_comp {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (c Λ e : ℝ) (hc : 0 < c) (hΛ : 0 < Λ)
    (ψ₀ : (pfFiberComp c Λ e hc hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : PFFockSpace)‖ = 1)
    (hψ₀_eig : (pfFiberComp c Λ e hc hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberComp c Λ e hc hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace))
    {h : ℕ → PFPhotonSpace} (hh : ∀ j, (reflectionConj 3).IsReal (h j))
    {T N : ℝ} (hN : 0 < N)
    (hT_bound : ∀ M : ℕ, ∑ j : Fin M, ‖h j.1‖ ^ 2 ≤ T)
    (hN_bound : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ‖∑ j : Fin M, (ξ j : ℂ) • h j.1‖ ^ 2 ≤ N * ∑ j : Fin M, (ξ j) ^ 2) :
    let μ := stateMeasure (reflectionConj 3) b hb (ψ₀ : PFFockSpace)
    let W_enn : QSpace ι → ℝ≥0∞ := fun q => ∑' j : ℕ, ENNReal.ofReal ((qFieldReRep b (h j) q) ^ 2)
    let W : QSpace ι → ℝ := fun q => (W_enn q).toReal
    (∀ᵐ q ∂μ, W_enn q ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_countable_stateMeasure (reflectionConj 3) b hb hψ₀_norm
    (paperII_lem_subgauss_comp b hb c Λ e hc hΛ ψ₀ hψ₀_norm hψ₀_eig) hh hN hT_bound hN_bound

/-- Strictly positive Q-space ground-state representative of `Statements.pfFiberHamiltonian` in a
`reflectionConj 3`-real basis `(ι, b, hb)` satisfying `∀ i, H₀.domain ≤ createDomain (b i)`. -/
theorem pfFiberHamiltonian_zero_strictlyPosQ_of_basis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ PFPhotonSpace)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (hdom : ∀ i : ι, (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain ≤ createDomain (b i))
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : PFFockSpace))
    (hψ₀_ne : (ψ₀ : PFFockSpace) ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (∀ᵐ q ∂qMeasure ι,
        0 < ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ₀ : PFFockSpace)) :
              QSpace ι → ℂ) q).re ∧
        ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ₀ : PFFockSpace)) :
              QSpace ι → ℂ) q).im = 0) ∧
      0 < (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).re ∧
      (⟪vacuum PFPhotonSpace, ζ • (ψ₀ : PFFockSpace)⟫_ℂ).im = 0 := by
  have heq := pfFiberHamiltonian_eq_partI m Λ e hm hΛ 0
  have hstep : ∀ (H₁ H₂ : SelfAdjointOperator PFFockSpace) (_ : H₁ = H₂)
      (hdom₁ : ∀ i : ι, H₁.toPMap.domain ≤ createDomain (b i))
      (φ : H₁.toPMap.domain),
      H₁.toPMap φ = (infSpectrum H₁.toPMap : ℂ) • (φ : PFFockSpace) →
      (φ : PFFockSpace) ≠ 0 →
      ((∀ i : ι, H₂.toPMap.domain ≤ createDomain (b i)) →
        ∀ (ψ : H₂.toPMap.domain),
          H₂.toPMap ψ = (infSpectrum H₂.toPMap : ℂ) • (ψ : PFFockSpace) →
          (ψ : PFFockSpace) ≠ 0 →
          ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
            (∀ᵐ q ∂qMeasure ι,
              0 < ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ : PFFockSpace)) :
                    QSpace ι → ℂ) q).re ∧
              ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ : PFFockSpace)) :
                    QSpace ι → ℂ) q).im = 0) ∧
            0 < (⟪vacuum PFPhotonSpace, ζ • (ψ : PFFockSpace)⟫_ℂ).re ∧
            (⟪vacuum PFPhotonSpace, ζ • (ψ : PFFockSpace)⟫_ℂ).im = 0) →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        (∀ᵐ q ∂qMeasure ι,
          0 < ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (φ : PFFockSpace)) :
                QSpace ι → ℂ) q).re ∧
          ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (φ : PFFockSpace)) :
                QSpace ι → ℂ) q).im = 0) ∧
        0 < (⟪vacuum PFPhotonSpace, ζ • (φ : PFFockSpace)⟫_ℂ).re ∧
        (⟪vacuum PFPhotonSpace, ζ • (φ : PFFockSpace)⟫_ℂ).im = 0 := by
    rintro _ _ rfl hdom₁ φ h1 h2 h; exact h hdom₁ φ h1 h2
  exact hstep _ _ heq hdom ψ₀ hψ₀_eig hψ₀_ne
    (pfFiberHamiltonian_ground_state_strictlyPosQ_of_basis b hb hm hΛ e)

end SubGaussianAndTailsBridge

end PauliFierzUV.PaperII
