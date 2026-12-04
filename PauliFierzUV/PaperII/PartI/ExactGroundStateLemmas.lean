import PauliFierzUV.PaperII.Model.CitedFacts
import PauliFierzUV.PaperII.PartI.MainTheorem

/-!
# Paper II, Part I: Concrete Exact Ground-State Lemmas & Remark 3.4(i), (iii)

This module instantiates every Section 4, Section 5, and Appendix B exact ground-state statement of
Paper II (`arXiv:2610.34125`, Part I) directly on the canonical three-dimensional sharp-cutoff
Pauli–Fierz fiber Hamiltonian `Statements.pfFiberHamiltonian m Λ e hm hΛ P` and its unconditional
normalized ground state `PaperII.pfGroundState m Λ e hm hΛ`, together with the remaining numerical
and asymptotic consequences of Corollary 3.2 and Remark 3.4(i), (iii):

1. **Concrete ground-state bridge (`Section 1`)**:
   domain inclusions `pfGroundState ∈ D(H(0)) ⊆ D(H_f) ⊆ fiberFormDomain 3`, exact zero excess
   energy `D₀(ψ₀) = 0`, and exact agreement of `Statements.pfFiberForm` with
   `pfRealFiberSystem.toFiberFamily.qForm`.
2. **Concrete Section 4 lemmas on `Statements.pfFiberHamiltonian` (`Section 2`)**:
   - `paperII_lem_qV` (Lemma 4.2): velocity form lower bound and quadratic bound on `fiberFormDomain 3`.
   - `paperII_lem_velocity_zero` (Lemma 4.3): `⟪ψ₀, V_μ ψ₀⟫ = 0` and `φ_ε ⊥ ψ₀`.
   - `paperII_lem_sum_rule` (Lemma 4.4): `‖⟪φ_ε, χ⟫‖² ≤ (m / 2) ⟨χ, D₀ χ⟩` for all unit `ε` and
     `χ ∈ fiberFormDomain 3`.
   - `paperII_lem_shift` (Lemma 4.5): `t_τ(q) D₀(ψ) ≤ q_{-q}(ψ) - E₀ ‖ψ‖² + τ ‖ψ‖²`.
   - `paperII_cor_resolvent` (Corollary 4.6): `R_τ(q) = (H(-q) - E₀ + τ)⁻¹` has norm `≤ 1 / τ`,
     `⟪φ_ε, R_τ(q) φ_ε⟫ ≤ (m / 2) (1 + ‖q‖² / (2 m τ))`, and
     `‖R_τ(q) φ_ε‖² ≤ τ⁻¹ ⟪φ_ε, R_τ(q) φ_ε⟫`.
3. **Concrete Lemma 5.1 (`lem:rotation`, `Section 3`)**:
   full `O(3)` (hence `SO(3)`) covariance `U_R V U_R^* = R⁻¹ V`,
   `U_R H(P) U_R^* = H(R P)`, phase invariance `U_R ψ = χ(R) • ψ` (`‖χ(R)‖ = 1`) for every
   normalized ground state `ψ`, and exact invariance `U_R ψ₀ = ψ₀` for the positive-vacuum-overlap
   ground state `pfGroundState`.
4. **Concrete Appendix B (`fact:pullthrough`) & Lemma 5.2 (`lem:amplitude(i)–(iii)`, `Section 4`)**:
   - `paperII_fact_pullthrough_i` & `paperII_fact_pullthrough_ii` (+ polarization-vector form
     `paperII_fact_pullthrough_ii_pol`) directly on `pfGroundState`.
   - `paperII_lem_amplitude_i`: `⟪ψ₀, Φ(k_μ f_ε) ψ₀⟫ = 0` for every `μ : Fin 3` and `ε : Vec3`.
   - `paperII_lem_amplitude_ii`: `‖R_k φ_{ê}‖ ≤ β(k)` for every unit `ê` and `k ≠ 0`.
   - `paperII_lem_amplitude_iii`: `∑_μ ‖a(k_μ f_ε) ψ₀‖² ≤ 𝒜² ≤ a_K²` directly on `pfGroundState`.
5. **Concrete Lemma 5.3 (`lem:weyl`) on full `fiberFormDomain 3` & Lemma 5.4 (`lem:boost`) with
   exact `L = 0` (`Section 5`)**:
   - `paperII_lem_weyl_on_Qf`: `W(θ f)` maps `fiberFormDomain 3` onto `fiberFormDomain 3` and
     shifts both `V_μ` and `q_{H_f}` on all of `fiberFormDomain 3`.
   - `paperII_lem_boost`: exact polynomial identity, exact linear vanishing `L = 0`, exact
     variational boost inequality `E(p ε) - E₀ ≤ p² / (2 m) - 2 θ p e S / m + θ² Q`, and exact
     `Q` decoupling & upper bound `Q ≤ S (1 + 2 x + ρ(k₁))`.
6. **Corollary 3.2 numerical evaluation & Remark 3.4(i), (iii) (`Section 6`)**:
   - `paperII_corollary_3_2_fine_structure`: at `α = 1 / 137.036`, `h_ls ≥ 1.002446`.
   - `paperII_corollary_3_2_large_alpha_limit`: saturation limits `1 + 0.3441 / 0.1252 ∈ (3.748, 3.749)`
     and `1 + x_m / t_m ∈ (3.749, 3.750)` as `α → ∞`.
   - `paperII_remark_3_4_i_ratio`: small-`λ` asymptotic `2 x_Λ / ((4 α / (3 π)) λ) → 1` as `λ → 0⁺`.
   - `paperII_remark_3_4_ii_fixed_band_saturation` & `paperII_remark_3_4_ii_optimal_u`:
     `2 x_K / (1 + ρ_K) ≤ x_K / t_K` (independent of `α`) and optimality at `u = 1 / 2`.
   - `paperII_remark_3_4_iii_tLambda_asymp` & `paperII_remark_3_4_iii_bound_vanishes`:
     `t_Λ / (α λ² / log λ) → 3 π / 64` and `2 x_Λ / (1 + ρ_Λ) → 0` as `λ → ∞` at fixed `α > 0`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal Matrix

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Statements
open PauliFierzUV.PaperII

/-! ### 1. Concrete `pfGroundState` Bridge to `pfRealFiberSystem` & `fiberFormDomain 3` -/

section GroundStateBridge

private lemma nontrivial_Fock3_gs : Nontrivial Fock3 :=
  ⟨⟨vacuum Phot3, 0, fun h => by have := congrArg norm h; simp [norm_vacuum] at this⟩⟩

private lemma fieldOp_congr_gs {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {u v : ℌ} (huv : u = v) {x y : FockSpace ℌ} (hxy : x = y)
    (hx : x ∈ createDomain u) (hy : y ∈ createDomain v) :
    fieldOp u ⟨x, hx⟩ = fieldOp v ⟨y, hy⟩ := by
  subst huv; subst hxy; rfl

private lemma linearPMap_apply_congr_gs {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    {A B : ℋ →ₗ.[ℂ] ℋ} (h : A = B) {x : ℋ} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma form_eval_congr_gs {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {q₁ q₂ : SemiboundedForm ℋ} (hq : q₁ = q₂) {x : ℋ}
    (hx₁ : x ∈ q₁.domain) (hx₂ : x ∈ q₂.domain) :
    q₁.eval ⟨x, hx₁⟩ = q₂.eval ⟨x, hx₂⟩ := by
  subst hq; rfl

/-- Domain inclusion `D(H_f) ≤ fiberFormDomain 3`. -/
lemma Hf_domain_le_fiberFormDomain_gs : (Hf 3).toPMap.domain ≤ fiberFormDomain 3 := fun _ hψ =>
  ⟨(Submodule.mem_iInf _).mpr fun μ => Hf_domain_le_Pf_domain μ hψ,
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hψ⟩

/-- Public velocity linear map `V_{Λ, e, μ} = P_{f,μ} + e A_{Λ,μ}(0)` on the full fiber form domain
`fiberFormDomain 3`. -/
def pfFiberVelocity {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3) :
    fiberFormDomain 3 →ₗ[ℂ] Fock3 :=
  (pfRealFiberSystem one_pos hΛ e).V μ

/-- On `fiberFormDomain 3`, `pfFiberVelocity` agrees with `(pfRealFiberSystem hm hΛ e).V μ`. -/
lemma pfRealFiberSystem_V_eq {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    (ψ : fiberFormDomain 3) :
    (pfRealFiberSystem hm hΛ e).V μ ψ = pfFiberVelocity hΛ e μ ψ :=
  rfl

/-- Explicit formula for `pfFiberVelocity` on `fiberFormDomain 3`. -/
lemma pfFiberVelocity_apply {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3) (ψ : fiberFormDomain 3) :
    pfFiberVelocity hΛ e μ ψ =
      (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ +
        (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩ :=
  rfl

/-- On `D(H_f)`, `pfFiberVelocity` agrees with `pfVelocity hΛ e μ`. -/
lemma pfFiberVelocity_eq_pfVelocity {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    (ψ : (Hf 3).toPMap.domain) (hψ : ψ.1 ∈ fiberFormDomain 3) :
    pfFiberVelocity hΛ e μ ⟨ψ.1, hψ⟩ = pfVelocity hΛ e μ ψ :=
  congrArg₂ (· + ·)
    (congrArg (Pf 3 μ).toPMap (Subtype.ext rfl))
    (congrArg ((e : ℂ) • ·) (fieldOp_congr_gs (couplingVec_pfSharpCutoffData_zero hΛ μ) rfl _ _))

/-- Exact evaluation coincidence between `Statements.pfFiberForm` and
`(pfRealFiberSystem hm hΛ e).toFiberFamily.qForm`. -/
lemma statements_pfFiberForm_eval_eq_realFiberSystem [Nontrivial Fock3] {m Λ : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) (P : Vec3)
    (ψ : (pfRealFiberSystem hm hΛ e).toFiberFamily.Qf) :
    (Statements.pfFiberForm m Λ e hm hΛ P).eval ψ =
      (pfRealFiberSystem hm hΛ e).toFiberFamily.qForm P.ofLp ψ := by
  rw [(pfRealFiberSystem hm hΛ e).toFiberFamily_qForm_eq P.ofLp ψ]
  have hSA : Statements.pfFiberHamiltonian m Λ e hm hΛ P =
      PartI.pfFiberHamiltonian m Λ e hm hΛ P :=
    Statements.pfFiberHamiltonian_eq_partI m Λ e hm hΛ P
  have hF1 : (Statements.pfFiberHamiltonian m Λ e hm hΛ P).form
        (Statements.pfFiberHamiltonian_bddBelow m Λ e hm hΛ P) =
      Statements.pfFiberForm m Λ e hm hΛ P :=
    fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos P
  have hF_eq : (Statements.pfFiberHamiltonian m Λ e hm hΛ P).form
        (Statements.pfFiberHamiltonian_bddBelow m Λ e hm hΛ P) =
      (PartI.pfFiberHamiltonian m Λ e hm hΛ P).form
        ((pfRealFiberSystem hm hΛ e).hB P.ofLp) := by
    have haux : ∀ (T₁ T₂ : SelfAdjointOperator Fock3) (_ : T₁ = T₂)
        (hB₁ : T₁.toPMap.BddBelow) (hB₂ : T₂.toPMap.BddBelow),
        T₁.form hB₁ = T₂.form hB₂ := by
      rintro _ _ rfl _ _; rfl
    exact haux _ _ hSA _ _
  change (Statements.pfFiberForm m Λ e hm hΛ P).eval ψ =
    ((PartI.pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 P.ofLp)).form
      ((pfRealFiberSystem hm hΛ e).hB P.ofLp)).eval ⟨ψ.1, _⟩
  exact form_eval_congr_gs (hF1.symm.trans hF_eq) ψ.2 _

private lemma pfRealFiberSystem_toFiberFamily_V_apply [Nontrivial Fock3] {m Λ : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3)
    (ψ : (pfRealFiberSystem hm hΛ e).toFiberFamily.Qf) :
    (pfRealFiberSystem hm hΛ e).toFiberFamily.V μ ψ = pfFiberVelocity hΛ e μ ψ :=
  rfl

private lemma pfRealFiberSystem_D0_eq [Nontrivial Fock3] {m Λ : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (ψ : (pfRealFiberSystem hm hΛ e).toFiberFamily.Qf) :
    (pfRealFiberSystem hm hΛ e).toFiberFamily.D₀ ψ =
      (Statements.pfFiberForm m Λ e hm hΛ 0).eval ψ -
        fiberGroundEnergy m Λ e 0 * ‖(ψ : Fock3)‖ ^ 2 := by
  have hq0 : ((pfRealFiberSystem hm hΛ e).toFiberFamily.q₀ ψ ψ).re =
      (pfRealFiberSystem hm hΛ e).toFiberFamily.qForm (0 : Vec3).ofLp ψ := by
    unfold FiberFamily.qForm; simp
  have hE0 : (pfRealFiberSystem hm hΛ e).toFiberFamily.E₀ = fiberGroundEnergy m Λ e 0 := by
    rw [Statements.fiberGroundEnergy_eq_partI, pfFiberEnergy_eq hm hΛ 0]; rfl
  dsimp only [FiberFamily.D₀]
  rw [hq0, ← statements_pfFiberForm_eval_eq_realFiberSystem hm hΛ e 0 ψ, hE0]

/-- Any vector in `D(Statements.pfFiberHamiltonian m Λ e hm hΛ P)` belongs to `D(H_f)`. -/
lemma statements_pfFiberHamiltonian_domain_le_Hf {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (P : Vec3) :
    (Statements.pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain ≤ (Hf 3).toPMap.domain := fun _ hψ => by
  rw [Statements.pfFiberHamiltonian_domain_eq m Λ e hm hΛ P] at hψ
  exact hψ.1

/-- Any vector in `D(Statements.pfFiberHamiltonian m Λ e hm hΛ 0)` belongs to
`D(PartI.pfFiberHamiltonian m Λ e hm hΛ 0)`. -/
lemma statements_mem_partI_domain {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) (P : Vec3)
    {ψ : Fock3} (hψ : ψ ∈ (Statements.pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain) :
    ψ ∈ (PartI.pfFiberHamiltonian m Λ e hm hΛ P).toPMap.domain := by
  rwa [← Statements.pfFiberHamiltonian_eq_partI m Λ e hm hΛ P]

/-- Domain inclusion `pfGroundState ∈ D(H_f)`. -/
lemma pfGroundState_mem_Hf_domain (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfGroundState m Λ e hm hΛ : Fock3) ∈ (Hf 3).toPMap.domain :=
  statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 (pfGroundState m Λ e hm hΛ).2

/-- Domain inclusion `pfGroundState ∈ fiberFormDomain 3`. -/
lemma pfGroundState_mem_fiberFormDomain (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfGroundState m Λ e hm hΛ : Fock3) ∈ fiberFormDomain 3 :=
  Hf_domain_le_fiberFormDomain_gs (pfGroundState_mem_Hf_domain m Λ e hm hΛ)

/-- Domain inclusion `pfGroundState ∈ D(PartI.pfFiberHamiltonian m Λ e hm hΛ 0)`. -/
lemma pfGroundState_mem_partI_domain (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfGroundState m Λ e hm hΛ : Fock3) ∈
      (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain :=
  statements_mem_partI_domain hm hΛ e 0 (pfGroundState m Λ e hm hΛ).2

/-- Exact eigenvalue equation of `pfGroundState` for `PartI.pfFiberHamiltonian m Λ e hm hΛ 0`. -/
lemma pfGroundState_partI_eig (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
        ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_partI_domain m Λ e hm hΛ⟩ =
      (infSpectrum (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) •
        (pfGroundState m Λ e hm hΛ : Fock3) := by
  have heq := Statements.pfFiberHamiltonian_eq_partI m Λ e hm hΛ 0
  rw [← linearPMap_apply_congr_gs (congrArg SelfAdjointOperator.toPMap heq)
    (pfGroundState m Λ e hm hΛ).2 (pfGroundState_mem_partI_domain m Λ e hm hΛ)]
  have hinf : infSpectrum (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap =
      infSpectrum (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap :=
    congrArg (fun S : SelfAdjointOperator Fock3 => infSpectrum S.toPMap) heq
  rw [← hinf]
  exact pfGroundState_eig m Λ e hm hΛ

/-- Any ground state `ψ₀` of `Statements.pfFiberHamiltonian m Λ e hm hΛ 0` has exact zero excess
energy `D₀(ψ₀) = 0`. -/
theorem pfRealFiberSystem_D0_eq_zero_of_eig [Nontrivial Fock3] {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (ψ₀ : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (heig : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : Fock3)) :
    (pfRealFiberSystem hm hΛ e).toFiberFamily.D₀
      ⟨ψ₀.1, Hf_domain_le_fiberFormDomain_gs
        (statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2)⟩ = 0 := by
  let ψ_Qf : (pfRealFiberSystem hm hΛ e).toFiberFamily.Qf :=
    ⟨ψ₀.1, Hf_domain_le_fiberFormDomain_gs
      (statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2)⟩
  change (pfRealFiberSystem hm hΛ e).toFiberFamily.D₀ ψ_Qf = 0
  rw [pfRealFiberSystem_D0_eq hm hΛ e ψ_Qf]
  have hF := fiberHamiltonian_form_eq (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
  have hfe := (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).form_eval_domain
    (Statements.pfFiberHamiltonian_bddBelow m Λ e hm hΛ 0) ψ₀
  have heval : (Statements.pfFiberForm m Λ e hm hΛ 0).eval ψ_Qf =
      (⟪(ψ₀ : Fock3), (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀⟫_ℂ).re :=
    (form_eval_congr_gs hF.symm ψ_Qf.2 _).trans hfe
  have hE0 : fiberGroundEnergy m Λ e 0 =
      infSpectrum (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap := by
    unfold fiberGroundEnergy; simp only [hm, hΛ, and_self, ↓reduceDIte]
  rw [heval, heig, hE0, re_inner_ofReal_smul_self, sub_self]

/-- Exact zero excess energy `D₀(pfGroundState) = 0`. -/
lemma pfGroundState_D0_eq_zero [Nontrivial Fock3] (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (pfRealFiberSystem hm hΛ e).toFiberFamily.D₀
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ = 0 :=
  pfRealFiberSystem_D0_eq_zero_of_eig hm hΛ (pfGroundState m Λ e hm hΛ)
    (pfGroundState_eig m Λ e hm hΛ)

/-- Directional velocity `φ_ε = ∑_μ ε_μ V_μ ψ₀` for the canonical ground state `pfGroundState`. -/
def pfGroundStateVelDir (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (ε : Vec3) : Fock3 :=
  ∑ μ : Fin 3, (ε μ : ℂ) • pfVelocity hΛ e μ
    ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩

lemma pfGroundStateVelDir_eq_V_dir [Nontrivial Fock3] (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) (ε : Vec3) :
    pfGroundStateVelDir m Λ e hm hΛ ε =
      (pfRealFiberSystem hm hΛ e).toFiberFamily.V_dir ε.ofLp
        ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ := by
  unfold pfGroundStateVelDir FiberFamily.V_dir
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hV : (pfRealFiberSystem hm hΛ e).toFiberFamily.V μ
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ =
      pfVelocity hΛ e μ
        ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩ :=
    pfFiberVelocity_eq_pfVelocity hΛ e μ
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
      (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ)
  exact congrArg ((ε.ofLp μ : ℂ) • ·) hV.symm

end GroundStateBridge

/-! ### 2. Concrete Section 4 Lemmas (`lem:qV`, `lem:velocity-zero`, `lem:sum-rule`, `lem:shift`, `cor:resolvent`) -/

section ConcreteSection4

/-- **Paper II, Lemma 4.2 (`lem:qV`) on the concrete sharp-cutoff Pauli–Fierz model**:
for all `m > 0`, `Λ > 0`, `e ∈ ℝ`, `q, ε ∈ ℝ³`, `t > 0`, and `ψ ∈ fiberFormDomain 3`:
1. `-(1 / t) D₀(ψ) - t ‖q‖² / (2 m) ‖ψ‖² ≤ Re ⟪ψ, (q · V) ψ⟫ / m`,
2. `(Re ⟪ψ, (ε · V) ψ⟫)² ≤ 2 m ‖ε‖² ‖ψ‖² D₀(ψ)`. -/
theorem paperII_lem_qV {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (q ε : Vec3) {t : ℝ} (ht : 0 < t) (ψ : fiberFormDomain 3) :
    let E₀ := fiberGroundEnergy m Λ e 0
    let D₀ := (Statements.pfFiberForm m Λ e hm hΛ 0).eval ψ - E₀ * ‖(ψ : Fock3)‖ ^ 2
    (-(1 / t) * D₀ - t * ‖q‖ ^ 2 / (2 * m) * ‖(ψ : Fock3)‖ ^ 2 ≤
      (⟪(ψ : Fock3), ∑ μ : Fin 3, (q μ : ℂ) • pfFiberVelocity hΛ e μ ψ⟫_ℂ).re / m) ∧
    ((⟪(ψ : Fock3), ∑ μ : Fin 3, (ε μ : ℂ) • pfFiberVelocity hΛ e μ ψ⟫_ℂ).re) ^ 2 ≤
      2 * m * ‖ε‖ ^ 2 * ‖(ψ : Fock3)‖ ^ 2 * D₀ := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  have hD₀ := pfRealFiberSystem_D0_eq hm hΛ e ψ
  have hq2 : ∑ μ : Fin 3, (q.ofLp μ) ^ 2 = ‖q‖ ^ 2 := (norm_sq_vec q).symm
  have hε2 : ∑ μ : Fin 3, (ε.ofLp μ) ^ 2 = ‖ε‖ ^ 2 := (norm_sq_vec ε).symm
  constructor
  · have h := (pfRealFiberSystem hm hΛ e).toFiberFamily.fiber_velocity_form_lower q.ofLp ht ψ
    rw [hD₀, hq2] at h
    exact h
  · have h := (pfRealFiberSystem hm hΛ e).toFiberFamily.fiber_velocity_sq_le ε.ofLp ψ
    rw [hD₀, hε2] at h
    exact h

/-- **Paper II, Lemma 4.3 (`lem:velocity-zero`) on any ground state of `Statements.pfFiberHamiltonian`**:
if `H(0) ψ₀ = E₀ ψ₀`, then `⟪ψ₀, V_μ ψ₀⟫ = 0` for all `μ : Fin 3`, and in particular
`⟪ψ₀, (ε · V) ψ₀⟫ = 0` for all `ε ∈ ℝ³`. -/
theorem paperII_lem_velocity_zero_of_eig {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (ψ₀ : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (heig : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : Fock3)) :
    (∀ μ : Fin 3, ⟪(ψ₀ : Fock3), pfVelocity hΛ e μ
        ⟨ψ₀.1, statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2⟩⟫_ℂ = 0) ∧
    (∀ ε : Vec3, ⟪(ψ₀ : Fock3), ∑ μ : Fin 3, (ε μ : ℂ) • pfVelocity hΛ e μ
        ⟨ψ₀.1, statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2⟩⟫_ℂ = 0) := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  have hgs := pfRealFiberSystem_D0_eq_zero_of_eig hm hΛ ψ₀ heig
  have hμ : ∀ μ : Fin 3, ⟪(ψ₀ : Fock3), pfVelocity hΛ e μ
      ⟨ψ₀.1, statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2⟩⟫_ℂ = 0 := fun μ => by
    have h := (pfRealFiberSystem hm hΛ e).toFiberFamily.groundState_velocity_zero hgs μ
    have hV : (pfRealFiberSystem hm hΛ e).toFiberFamily.V μ
        ⟨ψ₀.1, Hf_domain_le_fiberFormDomain_gs
          (statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2)⟩ =
        pfVelocity hΛ e μ ⟨ψ₀.1, statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2⟩ :=
      pfFiberVelocity_eq_pfVelocity hΛ e μ
        ⟨ψ₀.1, statements_pfFiberHamiltonian_domain_le_Hf hm hΛ e 0 ψ₀.2⟩ _
    exact (congrArg (inner ℂ (ψ₀ : Fock3)) hV.symm).trans h
  refine ⟨hμ, fun ε => ?_⟩
  rw [inner_sum]
  exact Finset.sum_eq_zero fun μ _ => by rw [inner_smul_right, hμ μ, mul_zero]

/-- **Paper II, Lemma 4.3 (`lem:velocity-zero`) on the canonical ground state `pfGroundState`**:
`⟪ψ₀, V_μ ψ₀⟫ = 0` for every `μ : Fin 3`, and `⟪ψ₀, φ_ε⟫ = 0` (`φ_ε ⊥ ψ₀`) for every `ε : Vec3`. -/
theorem paperII_lem_velocity_zero (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (∀ μ : Fin 3, ⟪(pfGroundState m Λ e hm hΛ : Fock3),
        pfVelocity hΛ e μ ⟨(pfGroundState m Λ e hm hΛ : Fock3),
          pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩⟫_ℂ = 0) ∧
    (∀ ε : Vec3, ⟪(pfGroundState m Λ e hm hΛ : Fock3),
        pfGroundStateVelDir m Λ e hm hΛ ε⟫_ℂ = 0) :=
  paperII_lem_velocity_zero_of_eig hm hΛ e (pfGroundState m Λ e hm hΛ)
    (pfGroundState_eig m Λ e hm hΛ)

/-- **Paper II, Lemma 4.4 (`lem:sum-rule`) on the canonical ground state `pfGroundState`**:
for every real unit vector `ε` (`‖ε‖ = 1`) and every `χ ∈ fiberFormDomain 3`,
`‖⟪φ_ε, χ⟫‖² ≤ (m / 2) (q₀(χ) - E₀ ‖χ‖²)`. -/
theorem paperII_lem_sum_rule (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    {ε : Vec3} (hε : ‖ε‖ = 1) (χ : fiberFormDomain 3) :
    ‖⟪pfGroundStateVelDir m Λ e hm hΛ ε, (χ : Fock3)⟫_ℂ‖ ^ 2 ≤
      (m / 2) * ((Statements.pfFiberForm m Λ e hm hΛ 0).eval χ -
        fiberGroundEnergy m Λ e 0 * ‖(χ : Fock3)‖ ^ 2) := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  let F := (pfRealFiberSystem hm hΛ e).toFiberFamily
  let ψ₀_Qf : F.Qf :=
    ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩
  have hnorm_Qf : ‖(ψ₀_Qf : Fock3)‖ = 1 := pfGroundState_norm m Λ e hm hΛ
  have hD0_Qf : F.D₀ ψ₀_Qf = 0 := pfGroundState_D0_eq_zero m Λ e hm hΛ
  have hε_sq : ∑ μ : Fin 3, (ε.ofLp μ) ^ 2 = 1 := by
    rw [← norm_sq_vec ε, hε, one_pow]
  have h := F.groundState_sum_rule (ψ₀ := ψ₀_Qf) hε_sq hnorm_Qf hD0_Qf χ
  have hV : pfGroundStateVelDir m Λ e hm hΛ ε = F.V_dir ε.ofLp ψ₀_Qf :=
    pfGroundStateVelDir_eq_V_dir m Λ e hm hΛ ε
  have hD₀ : F.D₀ χ = (Statements.pfFiberForm m Λ e hm hΛ 0).eval χ -
      fiberGroundEnergy m Λ e 0 * ‖(χ : Fock3)‖ ^ 2 :=
    pfRealFiberSystem_D0_eq hm hΛ e χ
  rw [← hV, hD₀] at h
  exact h

/-- **Paper II, Lemma 4.5 (`lem:shift`) on `Statements.pfFiberForm`**:
for all `q ∈ ℝ³`, `τ > 0`, and `ψ ∈ fiberFormDomain 3`:
`(2 m τ / (2 m τ + ‖q‖²)) (q₀(ψ) - E₀ ‖ψ‖²) ≤ q_{-q}(ψ) - E₀ ‖ψ‖² + τ ‖ψ‖²`. -/
theorem paperII_lem_shift (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (q : Vec3) {τ : ℝ} (hτ : 0 < τ) (ψ : fiberFormDomain 3) :
    FiberFamily.shiftCoeff m τ (‖q‖ ^ 2) *
        ((Statements.pfFiberForm m Λ e hm hΛ 0).eval ψ -
          fiberGroundEnergy m Λ e 0 * ‖(ψ : Fock3)‖ ^ 2) ≤
      (Statements.pfFiberForm m Λ e hm hΛ (-q)).eval ψ -
        fiberGroundEnergy m Λ e 0 * ‖(ψ : Fock3)‖ ^ 2 + τ * ‖(ψ : Fock3)‖ ^ 2 := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  have h := (pfRealFiberSystem hm hΛ e).toFiberFamily.shifted_fiber_form_ge q.ofLp hτ ψ
  have hq2 : ∑ μ : Fin 3, (q.ofLp μ) ^ 2 = ‖q‖ ^ 2 := (norm_sq_vec q).symm
  have hE0 : (pfRealFiberSystem hm hΛ e).toFiberFamily.E₀ = fiberGroundEnergy m Λ e 0 := by
    rw [Statements.fiberGroundEnergy_eq_partI, pfFiberEnergy_eq hm hΛ 0]; rfl
  have hqneg : (pfRealFiberSystem hm hΛ e).toFiberFamily.qForm (-q.ofLp) ψ =
      (Statements.pfFiberForm m Λ e hm hΛ (-q)).eval ψ :=
    (statements_pfFiberForm_eval_eq_realFiberSystem hm hΛ e (-q) ψ).symm
  rw [hq2, pfRealFiberSystem_D0_eq hm hΛ e ψ, hqneg, hE0] at h
  exact h

/-- **Paper II, Corollary 4.6 (`cor:resolvent`) on `Statements.pfFiberHamiltonian` and
`pfGroundState`**:
for all `q ∈ ℝ³`, `τ > 0`, and unit `ε` (`‖ε‖ = 1`), letting
`E₀ = fiberGroundEnergy m Λ e 0`,
`R = resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-q)).toPMap ((E₀ - τ : ℝ) : ℂ)`,
and `φ_ε = pfGroundStateVelDir m Λ e hm hΛ ε`:
1. `(E₀ - τ : ℂ) ∈ operatorResolventSet (H(-q))`,
2. `‖R‖ ≤ τ⁻¹`,
3. `0 ≤ Re ⟪φ_ε, R φ_ε⟫` and `Im ⟪φ_ε, R φ_ε⟫ = 0`,
4. `Re ⟪φ_ε, R φ_ε⟫ ≤ (m / 2) (1 + ‖q‖² / (2 m τ))`,
5. `‖R φ_ε‖² ≤ (1 / τ) Re ⟪φ_ε, R φ_ε⟫`,
6. `‖R φ_ε‖ ≤ √((m / (2 τ)) (1 + ‖q‖² / (2 m τ)))`. -/
theorem paperII_cor_resolvent (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (q : Vec3) {τ : ℝ} (hτ : 0 < τ) {ε : Vec3} (hε : ‖ε‖ = 1) :
    let E₀ := fiberGroundEnergy m Λ e 0
    let Hq := Statements.pfFiberHamiltonian m Λ e hm hΛ (-q)
    let R := resolvent Hq.toPMap ((E₀ - τ : ℝ) : ℂ)
    let φ := pfGroundStateVelDir m Λ e hm hΛ ε
    ((E₀ - τ : ℝ) : ℂ) ∈ operatorResolventSet Hq.toPMap ∧
    ‖R‖ ≤ τ⁻¹ ∧
    0 ≤ (⟪φ, R φ⟫_ℂ).re ∧
    (⟪φ, R φ⟫_ℂ).im = 0 ∧
    (⟪φ, R φ⟫_ℂ).re ≤ (m / 2) * (1 + ‖q‖ ^ 2 / (2 * m * τ)) ∧
    ‖R φ‖ ^ 2 ≤ (1 / τ) * (⟪φ, R φ⟫_ℂ).re ∧
    ‖R φ‖ ≤ Real.sqrt ((m / (2 * τ)) * (1 + ‖q‖ ^ 2 / (2 * m * τ))) := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  intro E₀ Hq R φ
  have hE0_eq : E₀ = (pfRealFiberSystem hm hΛ e).E 0 := by
    dsimp only [E₀, RealFiberSystem.E]
    rw [Statements.fiberGroundEnergy_eq_partI, pfFiberEnergy_eq hm hΛ 0]; rfl
  have hHq_eq : Hq = (pfRealFiberSystem hm hΛ e).H (-q.ofLp) :=
    Statements.pfFiberHamiltonian_eq_partI m Λ e hm hΛ (-q)
  have hR_eq : R = (pfRealFiberSystem hm hΛ e).shiftedFiberResolvent q.ofLp τ := by
    dsimp only [R, RealFiberSystem.shiftedFiberResolvent]
    rw [hHq_eq, hE0_eq]
  have hz : ((E₀ - τ : ℝ) : ℂ) ∈ operatorResolventSet Hq.toPMap := by
    rw [hHq_eq, hE0_eq]
    exact (pfRealFiberSystem hm hΛ e).mem_resolventSet_shiftedFiber q.ofLp hτ
  have hRnorm : ‖R‖ ≤ τ⁻¹ := by
    have hS := isSemiboundedBelow_infSpectrum Hq.isSelfAdjoint
      (Statements.pfFiberHamiltonian_bddBelow m Λ e hm hΛ (-q))
    have hdiam : E₀ ≤ infSpectrum Hq.toPMap := by
      have hd := Statements.fiberGroundEnergy_diamagnetic (m := m) (Λ := Λ) (e := e) hm hΛ (-q)
      have hEq : fiberGroundEnergy m Λ e (-q) = infSpectrum Hq.toPMap := by
        unfold fiberGroundEnergy; simp only [hm, hΛ, and_self, ↓reduceDIte]; rfl
      exact hd.trans_eq hEq
    have hlt : E₀ - τ < infSpectrum Hq.toPMap := by linarith
    have h2 := (mem_operatorResolventSet_of_lt_lowerBound Hq.isSelfAdjoint hS hlt).2
    exact h2.trans (inv_anti₀ hτ (by linarith))
  have hε_sq : ∑ μ : Fin 3, (ε.ofLp μ) ^ 2 = 1 := by
    rw [← norm_sq_vec ε, hε, one_pow]
  let F := (pfRealFiberSystem hm hΛ e).toFiberFamily
  let ψ₀_Qf : F.Qf :=
    ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩
  have hnorm_Qf : ‖(ψ₀_Qf : Fock3)‖ = 1 := pfGroundState_norm m Λ e hm hΛ
  have hD0_Qf : F.D₀ ψ₀_Qf = 0 := pfGroundState_D0_eq_zero m Λ e hm hΛ
  have hφ_eq : φ = F.V_dir ε.ofLp ψ₀_Qf := pfGroundStateVelDir_eq_V_dir m Λ e hm hΛ ε
  let χ : F.Qf :=
    ⟨(pfRealFiberSystem hm hΛ e).shiftedFiberResolvent q.ofLp τ φ,
      (pfRealFiberSystem hm hΛ e).shiftedFiberResolvent_mem_Qf q.ofLp hτ φ⟩
  have hχ_eq : (χ : Fock3) = R φ := by rw [hR_eq]
  obtain ⟨hform, hnorm⟩ := (pfRealFiberSystem hm hΛ e).shiftedFiberResolvent_form_eq q.ofLp hτ φ
  have hR_sa : R.adjoint = R := resolvent_real_isSelfAdjoint Hq.isSelfAdjoint hz
  have him : (⟪φ, R φ⟫_ℂ).im = 0 := by
    have hsym : ⟪R φ, φ⟫_ℂ = ⟪φ, R φ⟫_ℂ := by
      have h := ContinuousLinearMap.adjoint_inner_right R φ φ
      rw [hR_sa] at h
      exact h.symm
    have hconj : starRingEnd ℂ ⟪φ, R φ⟫_ℂ = ⟪φ, R φ⟫_ℂ := by
      rw [inner_conj_symm, hsym]
    exact Complex.conj_eq_iff_im.mp hconj
  have hre_nn : 0 ≤ (⟪φ, R φ⟫_ℂ).re := by
    rw [← hχ_eq]
    exact le_trans (by positivity) hnorm
  have hform' : F.qForm (-q.ofLp) χ - F.E₀ * ‖(χ : Fock3)‖ ^ 2 + τ * ‖(χ : Fock3)‖ ^ 2 =
      (⟪F.V_dir ε.ofLp ψ₀_Qf, (χ : Fock3)⟫_ℂ).re := by
    rw [← hφ_eq]; exact hform
  have hnorm' : τ * ‖(χ : Fock3)‖ ^ 2 ≤ (⟪F.V_dir ε.ofLp ψ₀_Qf, (χ : Fock3)⟫_ℂ).re := by
    rw [← hφ_eq]; exact hnorm
  have hcomp := F.resolvent_comparison_groundState (ψ₀ := ψ₀_Qf) hε_sq hnorm_Qf hD0_Qf
    q.ofLp hτ χ hform' hnorm'
  rw [← hφ_eq, hχ_eq, ← norm_sq_vec q] at hcomp
  have hsqrt : ‖R φ‖ ≤ Real.sqrt ((m / (2 * τ)) * (1 + ‖q‖ ^ 2 / (2 * m * τ))) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖R φ‖ ^ 2 ≤ (1 / τ) * (⟪φ, R φ⟫_ℂ).re := hcomp.2
      _ ≤ (1 / τ) * ((m / 2) * (1 + ‖q‖ ^ 2 / (2 * m * τ))) :=
          mul_le_mul_of_nonneg_left hcomp.1 (by positivity)
      _ = (m / (2 * τ)) * (1 + ‖q‖ ^ 2 / (2 * m * τ)) := by ring
  exact ⟨hz, hRnorm, hre_nn, him, hcomp.1, hcomp.2, hsqrt⟩

end ConcreteSection4

/-! ### 3. Concrete Lemma 5.1 (`lem:rotation`): Full `O(3)` / `SO(3)` Covariance & Ground-State Invariance -/

section ConcreteRotation

/-- **Paper II, Lemma 5.1 (`lem:rotation`, velocity & Hamiltonian `O(3)` covariance)**:
for EVERY `R ∈ O(3)` (hence every `R ∈ SO(3)`), `U_R := Γ(u_R)` satisfies
`U_R V_μ U_R^* = ∑_ν R_{νμ} V_ν = (R⁻¹ V)_μ` on `D(H_f)` and
`U_R H(P) U_R^* = H(R P)` on `Statements.pfFiberHamiltonian`. -/
theorem paperII_lem_rotation_ops (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    let U := secondQuantUnitary (rotUnitary R)
    (∀ (μ : Fin 3) (ψ : (Hf 3).toPMap.domain),
      ∃ hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain,
        U (pfVelocity hΛ e μ ψ) =
          ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) • pfVelocity hΛ e ν ⟨U ψ.1, hUψ⟩) ∧
    (∀ P : Vec3,
      SelfAdjointOperator.conjUnitary U (Statements.pfFiberHamiltonian m Λ e hm hΛ P) =
        Statements.pfFiberHamiltonian m Λ e hm hΛ (orthVecEquiv R P)) := by
  intro U
  refine ⟨fun μ ψ => ⟨?_, velocity_rotUnitary_on_Hf_domain R hΛ e μ ψ⟩, fun P => ?_⟩
  · have hmem : U ψ.1 ∈ (SelfAdjointOperator.conjUnitary U (Hf 3)).toPMap.domain :=
      conjUnitary_mem U (Hf 3).toPMap ψ.2
    rwa [Hf_rotUnitary R] at hmem
  · exact Statements.pfFiberHamiltonian_rotUnitary m Λ e hm hΛ P R

/-- **Paper II, Lemma 5.1 (`lem:rotation`, exact invariance of `pfGroundState`)**:
for EVERY `R ∈ O(3)` (in particular every `R ∈ SO(3)`), the canonical positive-vacuum-overlap
ground state `pfGroundState m Λ e hm hΛ` is strictly fixed by `U_R`:
`secondQuantUnitary (rotUnitary R) ψ₀ = ψ₀`. -/
theorem paperII_lem_rotation_pfGroundState_fixed (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    secondQuantUnitary (rotUnitary R) (pfGroundState m Λ e hm hΛ : Fock3) =
      (pfGroundState m Λ e hm hΛ : Fock3) := by
  let U := secondQuantUnitary (rotUnitary R)
  let H₀ := Statements.pfFiberHamiltonian m Λ e hm hΛ 0
  let ψ₀ := pfGroundState m Λ e hm hΛ
  have hconj : SelfAdjointOperator.conjUnitary U H₀ = H₀ := by
    have h := Statements.pfFiberHamiltonian_rotUnitary m Λ e hm hΛ 0 R
    rwa [map_zero] at h
  have hmem_c : U ψ₀.1 ∈ (H₀.toPMap.conjUnitary U).domain := conjUnitary_mem U H₀.toPMap ψ₀.2
  have hmem : U ψ₀.1 ∈ H₀.toPMap.domain := by
    change U ψ₀.1 ∈ (SelfAdjointOperator.conjUnitary U H₀).toPMap.domain at hmem_c
    rwa [hconj] at hmem_c
  have heig_U : H₀.toPMap ⟨U ψ₀.1, hmem⟩ = (infSpectrum H₀.toPMap : ℂ) • U ψ₀.1 := by
    have happ : H₀.toPMap ⟨U ψ₀.1, hmem⟩ = (H₀.toPMap.conjUnitary U) ⟨U ψ₀.1, hmem_c⟩ :=
      linearPMap_apply_congr_gs (congrArg SelfAdjointOperator.toPMap hconj).symm hmem hmem_c
    rw [happ, conjUnitary_apply U H₀.toPMap ψ₀, pfGroundState_eig m Λ e hm hΛ, map_smul]
  obtain ⟨χ, hχ⟩ := pfGroundState_unique m Λ e hm hΛ ⟨U ψ₀.1, hmem⟩ heig_U
  dsimp only at hχ
  have hvac_eq : ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ =
      χ * ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ := by
    calc ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ
        = ⟪U (vacuum PFPhotonSpace), U (ψ₀ : Fock3)⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪vacuum PFPhotonSpace, χ • (ψ₀ : Fock3)⟫_ℂ := by
          rw [secondQuantUnitary_vacuum (rotUnitary R), hχ]
      _ = χ * ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ := inner_smul_right _ _ _
  have hvac_ne : ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ ≠ 0 := fun h0 => by
    have hre := pfGroundState_vac_re_pos m Λ e hm hΛ
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hχ1 : χ = 1 := by
    have hmul : (χ - 1) * ⟪vacuum PFPhotonSpace, (ψ₀ : Fock3)⟫_ℂ = 0 := by linear_combination -hvac_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hvac_ne)
  rw [hχ, hχ1, one_smul]

/-- **Paper II, Lemma 5.1 (`lem:rotation`, general unit ground state phase)**:
for ANY normalized ground state `ψ` of `Statements.pfFiberHamiltonian m Λ e hm hΛ 0` and ANY
`R ∈ O(3)`, there exists `χ : ℂ` with `‖χ‖ = 1` such that `U_R ψ = χ • ψ` (indeed `χ = 1`!). -/
theorem paperII_lem_rotation_groundState_phase (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (ψ : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (_hψ_norm : ‖(ψ : Fock3)‖ = 1)
    (hψ_eig : (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ =
      (infSpectrum (Statements.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ : Fock3))
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ χ : ℂ, ‖χ‖ = 1 ∧ secondQuantUnitary (rotUnitary R) (ψ : Fock3) = χ • (ψ : Fock3) := by
  obtain ⟨z, hz⟩ := pfGroundState_unique m Λ e hm hΛ ψ hψ_eig
  refine ⟨1, norm_one, ?_⟩
  rw [one_smul, hz, map_smul, paperII_lem_rotation_pfGroundState_fixed m Λ e hm hΛ R]

end ConcreteRotation

/-! ### 4. Concrete Appendix B (`fact:pullthrough`) & Lemma 5.2 (`lem:amplitude(i)–(iii)`) -/

section ConcretePullThroughAndAmplitude

private lemma pfFinCore_le_partI_domain {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    pfFinCore ≤ (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain :=
  pfFinCore_eq_ballCore ▸
    (fiberHamiltonian_hasCore_ballCore (pfSharpCutoffData Λ hΛ) (1 / m) e 1
      (by positivity) one_pos 0).le_domain

private lemma pfFiberHamiltonian_shift_gs {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (k : Vec3) (φ : (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain) :
    (PartI.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap
        ⟨φ.1, by
          dsimp only [PartI.pfFiberHamiltonian]
          rw [fiberHamiltonian_domain_eq]
          exact fiberHamiltonian_mem_inter φ.2⟩ =
      (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ +
        ((1 / m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) •
          pfVelocity hΛ e ν ⟨φ.1, (fiberHamiltonian_mem_inter φ.2).1⟩) +
        ((‖k‖ ^ 2 / (2 * m) : ℝ) : ℂ) • φ.1 := by
  have hmem : φ.1 ∈ (Hf 3).toPMap.domain ⊓ (PfSq 3).toPMap.domain := fiberHamiltonian_mem_inter φ.2
  have h1 := fiberHamiltonian_apply_eq_sum (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos (-k)
    ⟨φ.1, by rw [fiberHamiltonian_domain_eq]; exact hmem⟩
  have h0 := fiberHamiltonian_apply_eq_sum (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0 φ
  have hsub := fiberSumOp_sub (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (-k) 0 ⟨φ.1, hmem⟩
  have hdiff : (PartI.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap
        ⟨φ.1, by dsimp only [PartI.pfFiberHamiltonian]; rw [fiberHamiltonian_domain_eq]; exact hmem⟩ -
      (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ =
      (((1 / m / 2) * ‖-k - 0‖ ^ 2 : ℝ) : ℂ) • φ.1 +
      ((1 / m : ℝ) : ℂ) • ∑ ν : Fin 3, ((((-k) ν - (0 : Vec3) ν : ℝ) : ℂ) •
        (shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
            ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩)) :=
    (congrArg₂ (· - ·) h1 h0).trans hsub
  have hterm : ∀ ν : Fin 3,
      ((((-k) ν - (0 : Vec3) ν : ℝ) : ℂ) •
        (shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
            ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩)) =
      (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hmem.1⟩ := fun ν => by
    have hk_neg : ((-k) ν - (0 : Vec3) ν : ℝ) = -(k ν) := by simp
    have hsh : shiftedPfMap 0 ν ⟨φ.1, hmem.2.1⟩ = -(Pf 3 ν).toPMap ⟨φ.1, Hf_domain_le_Pf_domain ν hmem.1⟩ := by
      dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub]
    have hA : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 ν)
          ⟨φ.1, Hf_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 ν hmem.1⟩ =
        fieldOp (pfCouplingVec hΛ ν) ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ ν hmem.1⟩ :=
      fieldOp_congr_gs (couplingVec_pfSharpCutoffData_zero hΛ ν) rfl _ _
    rw [hk_neg, hsh, hA]
    unfold pfVelocity
    rw [Complex.ofReal_neg, neg_smul, smul_sub, smul_neg, neg_sub, sub_neg_eq_add, add_comm,
      ← smul_add]
  have hnorm : (1 / m / 2) * ‖-k - (0 : Vec3)‖ ^ 2 = ‖k‖ ^ 2 / (2 * m) := by
    rw [sub_zero, norm_neg]; ring
  rw [hnorm] at hdiff
  simp_rw [hterm] at hdiff
  rw [eq_add_of_sub_eq hdiff]
  abel

private lemma pfFiberHamiltonian_zero_apply_pfFinCore_gs {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (χ : Fock3) (hχ : χ ∈ pfFinCore) :
    (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
        ⟨χ, pfFinCore_le_partI_domain hm hΛ e hχ⟩ =
      ((1 / (2 * m) : ℝ) : ℂ) • (∑ ν : Fin 3,
        pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
      (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩ := by
  set lhs : Fock3 := (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
    ⟨χ, pfFinCore_le_partI_domain hm hΛ e hχ⟩
  set rhs : Fock3 :=
    ((1 / (2 * m) : ℝ) : ℂ) • (∑ ν : Fin 3,
      pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
        pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩) +
    (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩
  have hinner : ∀ φ : (Hf 3).toPMap.domain, ⟪φ.1, lhs - rhs⟫_ℂ = 0 := fun φ => by
    rw [inner_sub_right, sub_eq_zero]
    have hφ_q : φ.1 ∈ (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).domain :=
      Hf_domain_le_fiberFormDomain_gs φ.2
    have hχ_q : χ ∈ (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).domain :=
      Hf_domain_le_fiberFormDomain_gs (pfFinCore_le_Hf_domain hχ)
    have h1 : ⟪φ.1, lhs⟫_ℂ =
        (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).toSesq
          ⟨φ.1, hφ_q⟩ ⟨χ, hχ_q⟩ :=
      SemiboundedForm.associatedPMap_inner
        (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0)
        (fiberForm_dense_domain (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0)
        ⟨χ, pfFinCore_le_partI_domain hm hΛ e hχ⟩ ⟨φ.1, hφ_q⟩
    have h2 : (fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0).toSesq
          ⟨φ.1, hφ_q⟩ ⟨χ, hχ_q⟩ =
        ((1 / m / 2 : ℝ) : ℂ) * (∑ ν : Fin 3,
          ⟪fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨φ.1, hφ_q⟩,
            fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨χ, hχ_q⟩⟫_ℂ) +
        ((1 ^ 2 : ℝ) : ℂ) * ((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨φ.1, hφ_q.2⟩ ⟨χ, hχ_q.2⟩ := rfl
    have hHf_eq : ((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨φ.1, hφ_q.2⟩ ⟨χ, hχ_q.2⟩ =
        ⟪φ.1, (Hf 3).toPMap ⟨χ, pfFinCore_le_Hf_domain hχ⟩⟫_ℂ :=
      selfAdjoint_form_toSesq_eq_inner (Hf_bddBelow 3) ⟨φ.1, hφ_q.2⟩ ⟨χ, pfFinCore_le_Hf_domain hχ⟩
    have hkin_term : ∀ ν : Fin 3,
        ⟪fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨φ.1, hφ_q⟩,
          fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨χ, hχ_q⟩⟫_ℂ =
        ⟪φ.1, pfVelocity hΛ e ν ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩⟫_ℂ := fun ν => by
      have hkm : ∀ (u : (Hf 3).toPMap.domain) (hu : u.1 ∈ fiberFormDomain 3),
          fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨u.1, hu⟩ = -(pfVelocity hΛ e ν u) := fun u hu => by
        have hsub : fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν ⟨u.1, hu⟩ =
            ((0 : ℝ) : ℂ) • u.1 - pfFiberVelocity hΛ e ν ⟨u.1, hu⟩ := by
          change ((0 : ℝ) : ℂ) • u.1 - (Pf 3 ν).toPMap _ - (e : ℂ) • fieldOp _ _ =
            ((0 : ℝ) : ℂ) • u.1 - ((Pf 3 ν).toPMap _ + (e : ℂ) • fieldOp _ _)
          abel
        rw [hsub, Complex.ofReal_zero, zero_smul, zero_sub, pfFiberVelocity_eq_pfVelocity hΛ e ν u hu]
      rw [hkm φ hφ_q, hkm ⟨χ, pfFinCore_le_Hf_domain hχ⟩ hχ_q, inner_neg_left, inner_neg_right, neg_neg]
      exact pfVelocity_isFormalAdjoint hΛ e ν φ
        ⟨pfVelocity hΛ e ν ⟨χ, pfFinCore_le_Hf_domain hχ⟩,
          pfFinCore_le_Hf_domain (pfVelocity_mem_pfFinCore hΛ e ν hχ)⟩
    rw [h1, h2, hHf_eq]
    simp_rw [hkin_term]
    dsimp only [rhs]
    rw [inner_add_right, inner_smul_right, inner_sum]
    have hdiv : (1 / m / 2 : ℝ) = 1 / (2 * m) := by ring
    rw [hdiv]
    simp only [one_pow, Complex.ofReal_one, one_mul]
  have horth : lhs - rhs ∈ ((Hf 3).toPMap.domain)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro φ hφ; exact hinner ⟨φ, hφ⟩
  have hbot : ((Hf 3).toPMap.domain)ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure,
      Submodule.dense_iff_topologicalClosure_eq_top.mp (Hf 3).isSelfAdjoint.dense_domain,
      Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at horth
  exact sub_eq_zero.mp horth

private lemma exists_countable_graph_dense_pfFinCore_gs {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    ∃ Φ : ℕ → pfFinCore,
      ∀ φ : (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain,
        (φ.1, (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ) ∈
          closure (Set.range fun n : ℕ =>
            ((Φ n).1, (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
              ⟨(Φ n).1, pfFinCore_le_partI_domain hm hΛ e (Φ n).2⟩)) := by
  let T := PartI.pfFiberHamiltonian m Λ e hm hΛ 0
  have hcore_dom : pfFinCore ≤ T.toPMap.domain := pfFinCore_le_partI_domain hm hΛ e
  have hcore : T.toPMap.HasCore pfFinCore :=
    pfFinCore_eq_ballCore ▸
      fiberHamiltonian_hasCore_ballCore (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
  let G : Set (Fock3 × Fock3) :=
    Set.range fun χ : pfFinCore => (χ.1, T.toPMap ⟨χ.1, hcore_dom χ.2⟩)
  have : SecondCountableTopology Fock3 := UniformSpace.secondCountable_of_separable Fock3
  have : SecondCountableTopology (Fock3 × Fock3) := inferInstance
  have : TopologicalSpace.SeparableSpace (↥G) := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥G)
  have hG_ne : G.Nonempty := ⟨((0 : Fock3), T.toPMap ⟨0, hcore_dom pfFinCore.zero_mem⟩), ⟨0, rfl⟩⟩
  have hD_ne : D.Nonempty := by
    have : Nonempty (↥G) := hG_ne.to_subtype
    exact hD_dense.nonempty
  have : Countable (↥D) := hD_count.to_subtype
  have : Nonempty (↥D) := hD_ne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat (↥D)
  have hex : ∀ n : ℕ, ∃ χ : pfFinCore, (χ.1, T.toPMap ⟨χ.1, hcore_dom χ.2⟩) = ((enum n : ↥G) : Fock3 × Fock3) :=
    fun n => (enum n).1.2
  choose Φ hΦ using hex
  refine ⟨Φ, fun φ => ?_⟩
  have hmem : (φ.1, T.toPMap φ) ∈ (T.toPMap.domRestrict pfFinCore).closure.graph := by
    rw [hcore.closure_eq]; exact T.toPMap.mem_graph φ
  have hcl : (T.toPMap.domRestrict pfFinCore).IsClosable :=
    T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  rw [← hcl.graph_closure_eq_closure_graph] at hmem
  have hG_eq : ((T.toPMap.domRestrict pfFinCore).graph : Set (Fock3 × Fock3)) = G := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, G, Set.mem_range]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨⟨x.1, x.2.1⟩, Prod.ext rfl (congrArg T.toPMap (Subtype.ext rfl)).symm⟩
    · rintro ⟨χ, hχ⟩
      rcases Prod.mk.inj hχ with ⟨rfl, rfl⟩
      exact ⟨⟨χ.1, χ.2, hcore_dom χ.2⟩, rfl, congrArg T.toPMap (Subtype.ext rfl)⟩
  change (φ.1, T.toPMap φ) ∈ closure ((T.toPMap.domRestrict pfFinCore).graph : Set (Fock3 × Fock3)) at hmem
  rw [hG_eq] at hmem
  have hsub : G ⊆ closure (Set.range fun n : ℕ => ((Φ n).1, T.toPMap ⟨(Φ n).1, hcore_dom (Φ n).2⟩)) := by
    intro y hy
    have him := image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, hD_dense ⟨y, hy⟩, rfl⟩
    refine closure_mono ?_ him
    rintro z ⟨⟨w, hw⟩, hwD, rfl⟩
    obtain ⟨n, hn⟩ := henum ⟨⟨w, hw⟩, hwD⟩
    exact ⟨n, by dsimp only; rw [hΦ n, hn]⟩
  exact (closure_minimal hsub isClosed_closure) hmem

private lemma integrableOn_indicator_Icc_Ioi_gs {k1 K : ℝ} (hk1 : 0 < k1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc k1 K)) :
    IntegrableOn ((Icc k1 K).indicator g) (Ioi (0 : ℝ)) := by
  have hsub : Icc k1 K ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hk1 hr.1
  unfold IntegrableOn
  rw [integrable_indicator_iff measurableSet_Icc]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
  exact hg.integrableOn_Icc

private lemma setIntegral_indicator_Icc_Ioi_gs {k1 K : ℝ} (hk1 : 0 < k1) (hK : k1 < K)
    (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), (Icc k1 K).indicator g r = ∫ r in k1..K, g r := by
  have hsub : Icc k1 K ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hk1 hr.1
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hK.le]

private lemma pfFiberHamiltonian_velocity_bound_gs {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (φ : (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain) :
    (1 / (2 * m)) * ∑ ν : Fin 3,
        ‖pfVelocity hΛ e ν ⟨φ.1, (fiberHamiltonian_mem_inter φ.2).1⟩‖ ^ 2 ≤
      (⟪(φ : Fock3), (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ⟫_ℂ).re := by
  have hHf : φ.1 ∈ (Hf 3).toPMap.domain := (fiberHamiltonian_mem_inter φ.2).1
  have hQf : φ.1 ∈ fiberFormDomain 3 := Hf_domain_le_fiberFormDomain_gs hHf
  let φ_Qf : fiberFormDomain 3 := ⟨φ.1, hQf⟩
  have hfq : (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).form
        (fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0) =
      fiberForm (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0 :=
    fiberHamiltonian_form_eq (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
  have hfe := (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).form_eval_domain
    (fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0) φ
  have heval : (⟪(φ : Fock3), (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap φ⟫_ℂ).re =
      (1 / (2 * m)) * (∑ ν : Fin 3, ‖pfVelocity hΛ e ν ⟨φ.1, hHf⟩‖ ^ 2) +
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨φ.1, hQf.2⟩ := by
    rw [← hfe, form_eval_congr_gs hfq _ hQf, fiberForm_eval]
    simp only [one_pow, one_mul]
    have hdiv : 1 / m / 2 = 1 / (2 * m) := by ring
    rw [hdiv]
    refine congrArg (fun s => 1 / (2 * m) * s + ((Hf 3).form (Hf_bddBelow 3)).eval ⟨φ.1, hQf.2⟩) ?_
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hkm : fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν φ_Qf = -(pfVelocity hΛ e ν ⟨φ.1, hHf⟩) := by
      have h1 : fiberKinMap (pfSharpCutoffData Λ hΛ) e 0 ν φ_Qf =
          ((0 : ℝ) : ℂ) • φ.1 - pfFiberVelocity hΛ e ν φ_Qf := by
        change ((0 : ℝ) : ℂ) • φ.1 - (Pf 3 ν).toPMap _ - (e : ℂ) • fieldOp _ _ =
          ((0 : ℝ) : ℂ) • φ.1 - ((Pf 3 ν).toPMap _ + (e : ℂ) • fieldOp _ _)
        abel
      rw [h1, Complex.ofReal_zero, zero_smul, zero_sub,
        pfFiberVelocity_eq_pfVelocity hΛ e ν ⟨φ.1, hHf⟩ hQf]
    exact (congrArg (fun v => ‖v‖ ^ 2) hkm).trans (by rw [norm_neg])
  have hHf_nn : 0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval ⟨φ.1, hQf.2⟩ := by
    rw [(Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨φ.1, hHf⟩]
    simpa using (Hf_isSemiboundedBelow_zero 3).2 ⟨φ.1, hHf⟩
  linarith

/-- **Paper II, Fact B.1(i) (`fact:pullthrough(i)`) on `pfGroundState`**:
for `ψ₀ = pfGroundState m Λ e hm hΛ` (`ψ₀ ∈ D(a_{√ω})`):
1. For every `δ > 0`, `∫_{‖k‖ ≥ δ} ∑_μ ‖a_μ(k) ψ₀‖² dk ≤ δ⁻¹ Re ⟪ψ₀, H_f ψ₀⟫`.
2. For every `ζ : Phot3` vanishing a.e. on `{‖k‖ < δ}` (`δ > 0`), `ψ₀ ∈ createDomain ζ`,
   `k ↦ ∑_μ conj(ζ(k)_μ) • a_μ(k) ψ₀` is Bochner integrable, and
   `a(ζ) ψ₀ = ∫ ∑_μ conj(ζ(k)_μ) • a_μ(k) ψ₀ dk`. -/
theorem paperII_fact_pullthrough_i (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let ψ₀_Hf : (Hf 3).toPMap.domain :=
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
    let ψ₀_a : (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ₀_Hf.1, (Hf_domain_le_weightedAnnihilate_sqrt ψ₀_Hf).1⟩
    (∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun k : Vec3 => ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ₀_a k μ‖ ^ 2)
        {k : Vec3 | δ ≤ ‖k‖} volume ∧
      ∫ k in {k : Vec3 | δ ≤ ‖k‖}, (∑ μ : Fin 3, ‖pointwiseAnnihilate ψ₀_a k μ‖ ^ 2) ≤
        δ⁻¹ * (⟪(ψ₀_Hf : Fock3), (Hf 3).toPMap ψ₀_Hf⟫_ℂ).re) ∧
    (∀ {δ : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → ζ.toLp k = 0) →
      ∃ hcr : ψ₀_Hf.1 ∈ createDomain ζ,
        Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) • pointwiseAnnihilate ψ₀_a k μ) volume ∧
        annihilate ζ ⟨ψ₀_Hf.1, hcr⟩ =
          ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) • pointwiseAnnihilate ψ₀_a k μ) := by
  intro ψ₀_Hf ψ₀_a
  refine ⟨fun {δ} hδ => ?_, fun {δ} hδ ζ hsupp => ?_⟩
  · obtain ⟨hint, hle⟩ := fact_pullthrough_i_ir_bound ψ₀_a hδ
    rw [(Hf_domain_le_weightedAnnihilate_sqrt ψ₀_Hf).2] at hle
    exact ⟨hint, hle⟩
  · obtain ⟨φ, hφ⟩ := exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff hδ hsupp
    exact fact_pullthrough_i_bochner ψ₀_a φ hφ

/-- **Paper II, Fact B.1(ii) (`fact:pullthrough(ii)`, coordinate-free form) on `pfGroundState`**:
for `volume`-a.e. `k ≠ 0` and all `μ : Fin 3`,
`a_μ(k) ψ₀ = -(e / m) R_k (∑_ν u_{Λ,0,ν}(k)_μ • V_ν ψ₀)`
where `R_k = resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)) (E₀ - ‖k‖)`, and
for `volume`-a.e. `‖k‖ > Λ`, `a_μ(k) ψ₀ = 0`. -/
theorem paperII_fact_pullthrough_ii (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    let ψ₀_Hf : (Hf 3).toPMap.domain :=
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
    let ψ₀_a : (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ₀_Hf.1, (Hf_domain_le_weightedAnnihilate_sqrt ψ₀_Hf).1⟩
    let E₀ := fiberGroundEnergy m Λ e 0
    (∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ₀_a k μ =
        -((e / m : ℝ) : ℂ) •
          resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap ((E₀ - ‖k‖ : ℝ) : ℂ)
            (∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ψ₀_Hf)) ∧
    (∀ᵐ k ∂(volume : Measure Vec3), Λ < ‖k‖ → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ₀_a k μ = 0) := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  intro ψ₀_Hf ψ₀_a E₀
  let S := pfRealFiberSystem hm hΛ e
  have hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain :=
    fun P _ hψ => (fiberHamiltonian_mem_inter hψ).1
  have hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain := fun k => by
    change (PartI.pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 (-k))).toPMap.domain =
      (PartI.pfFiberHamiltonian m Λ e hm hΛ (WithLp.toLp 2 0)).toPMap.domain
    dsimp only [PartI.pfFiberHamiltonian]
    rw [fiberHamiltonian_domain_eq, fiberHamiltonian_domain_eq]
  have hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1 := fun k φ =>
    pfFiberHamiltonian_shift_gs hm hΛ e k φ
  have hV_bound : ∀ φ : (S.H 0).toPMap.domain,
      (1 / (2 * S.m)) * ∑ ν : Fin 3, ‖pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 ≤
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re := fun φ =>
    pfFiberHamiltonian_velocity_bound_gs hm hΛ e φ
  obtain ⟨Φ, hΦ_dense⟩ := exists_countable_graph_dense_pfFinCore_gs hm hΛ e
  let ψ₀_S : (S.H 0).toPMap.domain := ⟨ψ₀_Hf.1, pfGroundState_mem_partI_domain m Λ e hm hΛ⟩
  have hzero_a : ∀ᵐ k ∂(volume : Measure Vec3), ∀ μ : Fin 3,
      pointwiseAnnihilate (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp).domain) k μ = 0 := by
    have h0 : Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(0 : (Hf 3).toPMap.domain).1,
          (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ = 0 :=
      LinearPMap.map_zero _
    have h0_iso : phot3TensorIso (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(0 : (Hf 3).toPMap.domain).1,
          (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩) = 0 := by
      rw [h0, map_zero]
    filter_upwards [EventuallyEq.of_eq (congrArg (fun u : L2Fock3Vec => (u : Vec3 → Fock3Vec)) h0_iso),
      Lp.coeFn_zero Fock3Vec 2 (volume : Measure Vec3)] with k h1 h2 μ
    unfold pointwiseAnnihilate
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, h1, h2, Pi.zero_apply, PiLp.zero_apply, smul_zero]
  have hr_eq : (0 : (Hf 3).toPMap.domain).1 = (S.H 0).toPMap ψ₀_S - (S.E 0 : ℂ) • ψ₀_S.1 := by
    change (0 : Fock3) =
      (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap
        ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_partI_domain m Λ e hm hΛ⟩ -
      (infSpectrum (PartI.pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) •
        (pfGroundState m Λ e hm hΛ : Fock3)
    rw [pfGroundState_partI_eig m Λ e hm hΛ, sub_self]
  have hpt := fact_pullthrough_ii_exact S hΛ e hdom_Hf hdom_eq hH_shift hV_bound
    (fun n => ⟨(Φ n).1, pfFinCore_le_partI_domain hm hΛ e (Φ n).2⟩) hΦ_dense ψ₀_S
    (fun n {δ R} hδ ζ hsupp => by
      have hw := pullthrough_weak_of_pfFinCore S hΛ e hdom_Hf hdom_eq hH_shift
        (pfFinCore_le_partI_domain hm hΛ e) (pfFiberHamiltonian_zero_apply_pfFinCore_gs hm hΛ e)
        (Φ n).1 (Φ n).2 ψ₀_S (0 : (Hf 3).toPMap.domain) hr_eq hδ ζ hsupp
      dsimp only at hw ⊢
      rw [hw]
      refine integral_congr_ae ?_
      filter_upwards [hzero_a] with k hk
      refine Finset.sum_congr rfl fun μ _ => by rw [hk μ, zero_sub])
  have hE0_eq : E₀ = S.E 0 := by
    dsimp only [E₀, S, RealFiberSystem.E]
    rw [Statements.fiberGroundEnergy_eq_partI, pfFiberEnergy_eq hm hΛ 0]; rfl
  refine ⟨?_, hpt.2⟩
  filter_upwards [hpt.1] with k hk hk0 μ
  have hres_eq : S.shiftedFiberResolvent k.ofLp ‖k‖ =
      resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap ((E₀ - ‖k‖ : ℝ) : ℂ) := by
    dsimp only [RealFiberSystem.shiftedFiberResolvent]
    rw [hE0_eq, Statements.pfFiberHamiltonian_eq_partI m Λ e hm hΛ (-k)]
    rfl
  rw [← hres_eq]
  exact hk hk0 μ

/-- **Paper II, Equation (5.3) (`eq:PT` / `fact:pullthrough(ii)`, polarization-vector form)**:
contracting the coordinate-free pointwise annihilation `a_μ(k) ψ₀` with any polarization vector
`p(k)` orthogonal to `k` (`⟪k, p k⟫ = 0`) recovers, for `volume`-a.e. `k` with `0 < ‖k‖ ≤ Λ`:
`∑_μ p(k)_μ a_μ(k) ψ₀ = -(e ϰ_k / m) R_k (p(k) · V ψ₀)`. -/
theorem paperII_fact_pullthrough_ii_pol (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    (p : Vec3 → Vec3) (hp_orth : ∀ k : Vec3, ⟪k, p k⟫_ℝ = 0) :
    let ψ₀_Hf : (Hf 3).toPMap.domain :=
      ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
    let ψ₀_a : (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ₀_Hf.1, (Hf_domain_le_weightedAnnihilate_sqrt ψ₀_Hf).1⟩
    let E₀ := fiberGroundEnergy m Λ e 0
    ∀ᵐ k ∂(volume : Measure Vec3), 0 < ‖k‖ → ‖k‖ ≤ Λ →
      ∑ μ : Fin 3, (p k μ : ℂ) • pointwiseAnnihilate ψ₀_a k μ =
        -((e * pfCouplingRad Λ ‖k‖ / m : ℝ) : ℂ) •
          resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap ((E₀ - ‖k‖ : ℝ) : ℂ)
            (∑ ν : Fin 3, (p k ν : ℂ) • pfVelocity hΛ e ν ψ₀_Hf) := by
  intro ψ₀_Hf ψ₀_a E₀
  have hpf_ae : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
      (pfCouplingVec hΛ ν).toLp k =
        (pfCouplingRad Λ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k (stdBasis ν)) := fun ν =>
    transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis ν)
      (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)
  filter_upwards [(paperII_fact_pullthrough_ii m Λ e hm hΛ).1, ae_all_iff.mpr hpf_ae]
    with k hpt hpf hkpos hkΛ
  have hk0 : k ≠ 0 := norm_ne_zero_iff.mp hkpos.ne'
  let Rk := resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap ((E₀ - ‖k‖ : ℝ) : ℂ)
  have hsum : ∑ μ : Fin 3, (p k μ : ℂ) • pointwiseAnnihilate ψ₀_a k μ =
      -((e / m : ℝ) : ℂ) • Rk (∑ ν : Fin 3,
        (∑ μ : Fin 3, (p k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ) • pfVelocity hΛ e ν ψ₀_Hf) := by
    have hterm : ∀ μ : Fin 3, (p k μ : ℂ) • pointwiseAnnihilate ψ₀_a k μ =
        -((e / m : ℝ) : ℂ) • Rk (∑ ν : Fin 3,
          ((p k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ) • pfVelocity hΛ e ν ψ₀_Hf) := fun μ => by
      rw [hpt hk0 μ, smul_comm ((p k μ : ℂ)) (-((e / m : ℝ) : ℂ)), ← map_smul, Finset.smul_sum]
      congr 2; refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]
    simp_rw [hterm, ← Finset.smul_sum, ← map_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_smul.symm
  have hcoef : ∀ ν : Fin 3,
      ∑ μ : Fin 3, (p k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ =
        (pfCouplingRad Λ ‖k‖ : ℂ) * (p k ν : ℂ) := fun ν => by
    simp_rw [hpf ν, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
    have hpull : ∑ μ : Fin 3, (p k μ : ℂ) *
          ((pfCouplingRad Λ ‖k‖ : ℂ) * (transverseProj k (stdBasis ν) μ : ℂ)) =
        (pfCouplingRad Λ ‖k‖ : ℂ) *
          ((⟪p k, transverseProj k (stdBasis ν)⟫_ℝ : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring
    rw [hpull]
    congr 2
    have htr : ⟪p k, transverseProj k (stdBasis ν)⟫_ℝ = p k ν := by
      unfold transverseProj
      simp only [hk0, ↓reduceIte, inner_sub_right, inner_smul_right, inner_stdBasis_right]
      have hkp : ⟪p k, k⟫_ℝ = 0 := by rw [real_inner_comm]; exact hp_orth k
      rw [hkp, mul_zero, sub_zero]
    exact htr
  rw [hsum]
  simp_rw [hcoef]
  have hpull2 : ∑ ν : Fin 3, ((pfCouplingRad Λ ‖k‖ : ℂ) * (p k ν : ℂ)) • pfVelocity hΛ e ν ψ₀_Hf =
      (pfCouplingRad Λ ‖k‖ : ℂ) • ∑ ν : Fin 3, (p k ν : ℂ) • pfVelocity hΛ e ν ψ₀_Hf := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]
  rw [hpull2, map_smul, smul_smul]
  congr 1
  push_cast; ring

/-- **Paper II, Lemma 5.2(i) (`lem:amplitude(i)`) on `pfGroundState`**:
for every `0 < k₁`, `K : ℝ`, `ε : Vec3`, and `μ : Fin 3`:
`ψ₀ ∈ createDomain (k_μ f_ε)` and `⟪ψ₀, Φ(k_μ f_ε) ψ₀⟫ = 0`. -/
theorem paperII_lem_amplitude_i (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    {k₁ K : ℝ} (hk₁ : 0 < k₁) (ε : Vec3) (μ : Fin 3) :
    ∃ hcr : (pfGroundState m Λ e hm hΛ : Fock3) ∈
        createDomain (partITrialVecK μ ε hm hk₁ (K := K)),
      ⟪(pfGroundState m Λ e hm hΛ : Fock3),
        fieldOp (partITrialVecK μ ε hm hk₁ (K := K))
          ⟨(pfGroundState m Λ e hm hΛ : Fock3), hcr⟩⟫_ℂ = 0 := by
  let ψ₀_Hf : (Hf 3).toPMap.domain :=
    ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
  let kf := partITrialVecK μ ε hm hk₁ (K := K)
  have hcr : ψ₀_Hf.1 ∈ createDomain kf :=
    dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
      kf (photonEnergyOp_inner_sq_le _ _ (partITrialVecK_le_sqrt_omega_mul μ ε hm hk₁ (K := K))) ψ₀_Hf.2
  refine ⟨hcr, ?_⟩
  -- Imaginary part vanishes by formal self-adjointness of `fieldOp`.
  have him : (⟪ψ₀_Hf.1, fieldOp kf ⟨ψ₀_Hf.1, hcr⟩⟫_ℂ).im = 0 := by
    have hcr' : ψ₀_Hf.1 ∈ (fieldOp kf).domain := hcr
    have hsym : ⟪fieldOp kf ⟨ψ₀_Hf.1, hcr'⟩, ψ₀_Hf.1⟫_ℂ =
        ⟪ψ₀_Hf.1, fieldOp kf ⟨ψ₀_Hf.1, hcr'⟩⟫_ℂ :=
      fieldOp_isFormalAdjoint kf ⟨ψ₀_Hf.1, hcr'⟩ ⟨ψ₀_Hf.1, hcr'⟩
    have hconj : starRingEnd ℂ ⟪ψ₀_Hf.1, fieldOp kf ⟨ψ₀_Hf.1, hcr'⟩⟫_ℂ =
        ⟪ψ₀_Hf.1, fieldOp kf ⟨ψ₀_Hf.1, hcr'⟩⟫_ℂ := by
      rw [inner_conj_symm, hsym]
    exact Complex.conj_eq_iff_im.mp hconj
  -- Real part vanishes by `partITrialVecK_eq_zero_of_oct_invariant` + `O(3)` invariance of `ψ₀`.
  let mCut : Vec3 → ℝ := fun k => if k₁ ≤ ‖k‖ then 1 else 0
  have hmCut : Measurable mCut :=
    Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
      measurable_const measurable_const
  have hM : ∀ k : Vec3, |mCut k| ≤ 1 := fun k => by dsimp only [mCut]; split_ifs <;> norm_num
  let P : Phot3 →L[ℂ] Phot3 := transverseBoundedMultOp hmCut zero_le_one hM
  let T : Phot3 →ₗ[ℝ] ℝ :=
    (irCutoffFieldExpectation ψ₀_Hf hk₁).comp (P.toLinearMap.restrictScalars ℝ)
  have hP_supp : ∀ ζ : Phot3, ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k₁ → (P ζ).toLp k = 0 := fun ζ => by
    filter_upwards [transverseBoundedMultOp_coeFn_ae hmCut zero_le_one hM ζ] with k hk hlt
    rw [hk]; simp [mCut, not_le.2 hlt]
  have hP_dom : ∀ ζ : Phot3, ψ₀_Hf.1 ∈ createDomain (P ζ) := fun ζ => by
    have hle : ∀ᵐ k ∂(volume : Measure Vec3),
        ‖(P ζ).toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • P ζ).toLp k‖ := by
      filter_upwards [ir_cutoff_le_sqrt_omega_mul hk₁ (P ζ) (hP_supp ζ),
        Lp.coeFn_smul (((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) (P ζ).toLp] with k h1 h2
      change ‖(P ζ).toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • (P ζ).toLp) k‖
      rwa [h2, Pi.smul_apply]
    exact dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
      (P ζ) (photonEnergyOp_inner_sq_le (P ζ) _ hle) ψ₀_Hf.2
  have hT_eval : ∀ ζ : Phot3,
      T ζ = (⟪ψ₀_Hf.1, fieldOp (P ζ) ⟨ψ₀_Hf.1, hP_dom ζ⟩⟫_ℂ).re := fun ζ =>
    irCutoffFieldExpectation_apply_of_supp ψ₀_Hf hk₁ (hP_supp ζ) (hP_dom ζ)
  have hT_inv : ∀ (g : OctElem) (ζ : Phot3), T (octRotUnitary g ζ) = T ζ := fun g ζ => by
    have hfix : secondQuantUnitary (octRotUnitary g) ψ₀_Hf.1 = ψ₀_Hf.1 :=
      paperII_lem_rotation_pfGroundState_fixed m Λ e hm hΛ (octOrth g)
    have hcomm : P (octRotUnitary g ζ) = octRotUnitary g (P ζ) := by
      apply TransversePhotonSpace.ext_ae
      have hqmp := (orthVecEquiv (octOrth g)⁻¹).measurePreserving.quasiMeasurePreserving
      filter_upwards [transverseBoundedMultOp_coeFn_ae hmCut zero_le_one hM (octRotUnitary g ζ),
        rotUnitary_coeFn_ae (octOrth g) ζ,
        rotUnitary_coeFn_ae (octOrth g) (P ζ),
        hqmp.ae_eq_comp (transverseBoundedMultOp_coeFn_ae hmCut zero_le_one hM ζ)] with k h1 h2 h3 h4
      dsimp only [octRotUnitary] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      simp only [Function.comp_apply] at h4
      rw [h4, map_smul]
      dsimp only [mCut]
      rw [(orthVecEquiv (octOrth g)⁻¹).norm_map]
    rw [hT_eval (octRotUnitary g ζ), hT_eval ζ]
    have hdom_rot := secondQuantUnitary_mem_createDomain (octRotUnitary g) (P ζ) (hP_dom ζ)
    have hsq := secondQuantUnitary_fieldOp (octRotUnitary g) (P ζ) ⟨ψ₀_Hf.1, hP_dom ζ⟩
    have h1 : (⟪ψ₀_Hf.1, fieldOp (P (octRotUnitary g ζ)) ⟨ψ₀_Hf.1, hP_dom (octRotUnitary g ζ)⟩⟫_ℂ).re =
        (⟪secondQuantUnitary (octRotUnitary g) ψ₀_Hf.1,
          fieldOp (octRotUnitary g (P ζ)) ⟨secondQuantUnitary (octRotUnitary g) ψ₀_Hf.1, hdom_rot⟩⟫_ℂ).re :=
      congrArg Complex.re (congrArg₂ (inner ℂ) hfix.symm (fieldOp_congr_gs hcomm hfix.symm _ _))
    have h2 : (⟪secondQuantUnitary (octRotUnitary g) ψ₀_Hf.1,
          fieldOp (octRotUnitary g (P ζ)) ⟨secondQuantUnitary (octRotUnitary g) ψ₀_Hf.1, hdom_rot⟩⟫_ℂ).re =
        (⟪ψ₀_Hf.1, fieldOp (P ζ) ⟨ψ₀_Hf.1, hP_dom ζ⟩⟫_ℂ).re :=
      (congrArg Complex.re (congrArg (inner ℂ _) hsq.symm)).trans
        (congrArg Complex.re ((secondQuantUnitary (octRotUnitary g)).inner_map_map _ _))
    exact h1.trans h2
  have hP_kf : P kf = kf := by
    apply TransversePhotonSpace.ext_ae
    filter_upwards [transverseBoundedMultOp_coeFn_ae hmCut zero_le_one hM kf,
      mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k₁ K) ε
        (measurable_partIRadProfile 0 m k₁ K) (integrable_partIRadProfile_sq 0 2 hm hk₁)] with k h1 h2
    rw [h1]
    dsimp only [mCut]
    by_cases hle : k₁ ≤ ‖k‖
    · simp [hle]
    · have hnot : ‖k‖ ∉ Icc k₁ K := fun h => hle h.1
      have hkf0 : kf.toLp k = 0 := by
        rw [show kf = partITrialVecK μ ε hm hk₁ (K := K) from rfl, partITrialVecK, h2]
        simp [partIRadProfile, Set.indicator_of_notMem hnot]
      simp [hle, hkf0]
  have hre : (⟪ψ₀_Hf.1, fieldOp kf ⟨ψ₀_Hf.1, hcr⟩⟫_ℂ).re = 0 := by
    have h0 := partITrialVecK_eq_zero_of_oct_invariant T hT_inv μ ε hm hk₁ (K := K)
    rw [hT_eval kf] at h0
    have heq : fieldOp (P kf) ⟨ψ₀_Hf.1, hP_dom kf⟩ = fieldOp kf ⟨ψ₀_Hf.1, hcr⟩ :=
      fieldOp_congr_gs hP_kf rfl _ _
    rwa [heq] at h0
  exact Complex.ext hre him

/-- **Paper II, Lemma 5.2(ii) (`lem:amplitude(ii)`) on `pfGroundState`**:
for every real unit vector `eHat` (`‖eHat‖ = 1`) and every `k ≠ 0`,
`‖R_k φ_{eHat}‖ ≤ β(k) = √((m / (2 ‖k‖)) (1 + ‖k‖ / (2 m)))`. -/
theorem paperII_lem_amplitude_ii (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    {eHat : Vec3} (heHat : ‖eHat‖ = 1) {k : Vec3} (hk : k ≠ 0) :
    let E₀ := fiberGroundEnergy m Λ e 0
    ‖resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap ((E₀ - ‖k‖ : ℝ) : ℂ)
        (pfGroundStateVelDir m Λ e hm hΛ eHat)‖ ≤ betaAmp m ‖k‖ := by
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hcor := (paperII_cor_resolvent m Λ e hm hΛ k hkpos heHat).2.2.2.2.2.2
  refine hcor.trans_eq ?_
  unfold betaAmp
  congr 1
  field_simp [hm.ne', hkpos.ne']

/-- **Paper II, Lemma 5.2(iii) (`lem:amplitude(iii)`) on `pfGroundState`**:
for `0 < k₁ < K ≤ Λ` and unit `ε` (`‖ε‖ = 1`),
`∑_μ ‖a(k_μ f_ε) ψ₀‖² ≤ 𝒜²` where `𝒜 = (|e| / (16 π m)) ∫_{k₁}^K (k² / Ω_k) β(k) dk`,
and `𝒜 ≤ a_K = (|e| m / (8 π)) L(K / (2 m))`, hence `∑_μ ‖a(k_μ f_ε) ψ₀‖² ≤ a_K²`. -/
theorem paperII_lem_amplitude_iii (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    {k₁ K : ℝ} (hk₁ : 0 < k₁) (hK : k₁ < K) (hKΛ : K ≤ Λ)
    {ε : Vec3} (hε : ‖ε‖ = 1) :
    let A_int : ℝ := |e| / (16 * π * m) * ∫ k in k₁..K, k ^ 2 / omegaDisp m k * betaAmp m k
    ∃ hcr : ∀ μ : Fin 3, (pfGroundState m Λ e hm hΛ : Fock3) ∈
        createDomain (partITrialVecK μ ε hm hk₁ (K := K)),
      (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
          ⟨(pfGroundState m Λ e hm hΛ : Fock3), hcr μ⟩‖ ^ 2 ≤ A_int ^ 2) ∧
      A_int ≤ partIa e m K ∧
      (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
          ⟨(pfGroundState m Λ e hm hΛ : Fock3), hcr μ⟩‖ ^ 2 ≤ (partIa e m K) ^ 2) := by
  intro A_int
  let ψ₀_Hf : (Hf 3).toPMap.domain :=
    ⟨(pfGroundState m Λ e hm hΛ : Fock3), pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
  let ψ₀_a : (Foundations.Gaussian.weightedAnnihilate sqrtPhotonEnergyOp).domain :=
    ⟨ψ₀_Hf.1, (Hf_domain_le_weightedAnnihilate_sqrt ψ₀_Hf).1⟩
  let f := partITrialVec ε hm hk₁ (K := K)
  let v : Vec3 → Fock3 := fun k =>
    ∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ₀_a k μ
  have hkf_supp : ∀ μ : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
      ‖k‖ < k₁ → (partITrialVecK μ ε hm hk₁ (K := K)).toLp k = 0 := fun μ => by
    filter_upwards [mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k₁ K) ε
      (measurable_partIRadProfile 0 m k₁ K) (integrable_partIRadProfile_sq 0 2 hm hk₁)] with k hk hlt
    rw [partITrialVecK, hk]
    have hnot : ‖k‖ ∉ Icc k₁ K := fun h => not_lt_of_ge h.1 hlt
    simp [partIRadProfile, Set.indicator_of_notMem hnot]
  have hkf_boch : ∀ μ : Fin 3,
      ∃ (hcr : ψ₀_Hf.1 ∈ createDomain (partITrialVecK μ ε hm hk₁ (K := K))),
        Integrable (fun k : Vec3 => (k μ : ℂ) • v k) volume ∧
        annihilate (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀_Hf.1, hcr⟩ =
          ∫ k : Vec3, (k μ : ℂ) • v k := fun μ => by
    obtain ⟨hcr, hint, heq⟩ := (paperII_fact_pullthrough_i m Λ e hm hΛ).2 hk₁ _ (hkf_supp μ)
    have hae : (fun k : Vec3 =>
          ∑ ν : Fin 3, conj ((partITrialVecK μ ε hm hk₁ (K := K)).toLp k ν) •
            pointwiseAnnihilate ψ₀_a k ν) =ᵐ[volume]
        fun k : Vec3 => (k μ : ℂ) • v k := by
      filter_upwards [
        mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k₁ K) ε
          (measurable_partIRadProfile 0 m k₁ K) (integrable_partIRadProfile_sq 0 2 hm hk₁),
        transverseOfRealRad_coeFn_ae (partIRadProfile 0 m k₁ K) ε
          (measurable_partIRadProfile 0 m k₁ K) (by simpa using integrable_partIRadProfile_sq 0 0 hm hk₁)]
        with k hk1 hk2
      dsimp only [v, f, partITrialVec, partITrialVecK]
      rw [hk1, hk2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, smul_smul]
      congr 1; push_cast; ring
    exact ⟨hcr, hint.congr hae, heq.trans (integral_congr_ae hae)⟩
  let domFn : Vec3 → ℝ := fun k =>
    (|e| / m) * (‖k‖ * varkappaSq k *
      ((Icc k₁ K).indicator (fun t => (omegaDisp m t)⁻¹ * betaAmp m t) ‖k‖) *
      ‖transverseProj k ε‖)
  -- Pointwise bound `‖k‖ * ‖v k‖ ≤ domFn k` via exact pull-through + Lemma 5.2(ii)
  have hpt_bd : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ * ‖v k‖ ≤ domFn k := by
    filter_upwards [(paperII_fact_pullthrough_ii m Λ e hm hΛ).1,
      transverseOfRealRad_coeFn_ae (partIRadProfile 0 m k₁ K) ε
        (measurable_partIRadProfile 0 m k₁ K) (by simpa using integrable_partIRadProfile_sq 0 0 hm hk₁),
      sum_transverseProj_pfCouplingVec hΛ ε] with k hpt_k hf_k hsum_u
    by_cases hmem : ‖k‖ ∈ Icc k₁ K
    · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk₁ hmem.1
      have hk0 : k ≠ 0 := norm_ne_zero_iff.mp hkpos.ne'
      let Rk := resolvent (Statements.pfFiberHamiltonian m Λ e hm hΛ (-k)).toPMap
        ((fiberGroundEnergy m Λ e 0 - ‖k‖ : ℝ) : ℂ)
      have hv_eq : v k =
          -((e / m * partIRadProfile 0 m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
            Rk (∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) • pfVelocity hΛ e ν ψ₀_Hf) := by
        dsimp only [v]
        have hstep1 : ∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ₀_a k μ =
            -((e / m : ℝ) : ℂ) • Rk (∑ ν : Fin 3,
              (∑ μ : Fin 3, conj (f.toLp k μ) * (pfCouplingVec hΛ ν).toLp k μ) •
                pfVelocity hΛ e ν ψ₀_Hf) := by
          have hsub : ∀ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ₀_a k μ =
              -((e / m : ℝ) : ℂ) • Rk (∑ ν : Fin 3,
                (conj (f.toLp k μ) * (pfCouplingVec hΛ ν).toLp k μ) • pfVelocity hΛ e ν ψ₀_Hf) := fun μ => by
            rw [hpt_k hk0 μ, smul_comm (conj (f.toLp k μ)) (-((e / m : ℝ) : ℂ)), ← map_smul, Finset.smul_sum]
            congr 2; refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]
          simp_rw [hsub, ← Finset.smul_sum, ← map_sum]
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_smul.symm
        rw [hstep1]
        have hcoef_sum : ∀ ν : Fin 3,
            ∑ μ : Fin 3, conj (f.toLp k μ) * (pfCouplingVec hΛ ν).toLp k μ =
              ((partIRadProfile 0 m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) *
                ((transverseProj k ε ν : ℝ) : ℂ) := fun ν => by
          have hfk : ∀ μ : Fin 3, conj (f.toLp k μ) =
              (partIRadProfile 0 m k₁ K ‖k‖ : ℂ) * vecToComplex 3 (transverseProj k ε) μ := fun μ => by
            dsimp only [f, partITrialVec]
            rw [hf_k, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
              vecToComplex_apply, Complex.conj_ofReal]
          simp_rw [hfk, mul_assoc, ← Finset.mul_sum, hsum_u ν, ← mul_assoc, ← Complex.ofReal_mul]
        simp_rw [hcoef_sum]
        have hpull : ∑ ν : Fin 3, (((partIRadProfile 0 m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) *
              ((transverseProj k ε ν : ℝ) : ℂ)) • pfVelocity hΛ e ν ψ₀_Hf =
            ((partIRadProfile 0 m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
              ∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) • pfVelocity hΛ e ν ψ₀_Hf := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]
        rw [hpull, map_smul, smul_smul]
        congr 1; push_cast; ring
      have hrad : |partIRadProfile 0 m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖| =
          varkappaSq k * (omegaDisp m ‖k‖)⁻¹ := by
        have hkΛ : ‖k‖ ≤ Λ := hmem.2.trans hKΛ
        unfold partIRadProfile pfCouplingRad varkappaSq
        simp only [Set.indicator_of_mem hmem, pow_zero, one_mul, hkΛ, ↓reduceIte]
        have hω : 0 < omegaDisp m ‖k‖ := omegaDisp_pos hm hkpos
        rw [abs_of_nonneg (by positivity)]
        calc Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ *
              Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))
            = (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) * (omegaDisp m ‖k‖)⁻¹ := by ring
          _ = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ := by
              rw [Real.mul_self_sqrt (by positivity)]
      rw [hv_eq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc (e / m),
        abs_mul, abs_div, abs_of_pos hm, hrad]
      by_cases hproj0 : transverseProj k ε = 0
      · simp [hproj0, domFn]
      · have hpn_pos : 0 < ‖transverseProj k ε‖ := norm_pos_iff.2 hproj0
        let eHat : Vec3 := ‖transverseProj k ε‖⁻¹ • transverseProj k ε
        have heHat : ‖eHat‖ = 1 := by
          dsimp only [eHat]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpn_pos.le), inv_mul_cancel₀ hpn_pos.ne']
        have hV_eq : ∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) • pfVelocity hΛ e ν ψ₀_Hf =
            (‖transverseProj k ε‖ : ℂ) • pfGroundStateVelDir m Λ e hm hΛ eHat := by
          unfold pfGroundStateVelDir
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          dsimp only [eHat]
          simp only [PiLp.smul_apply, smul_eq_mul]
          field_simp [hpn_pos.ne']
        rw [hV_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpn_pos.le]
        have hamp := paperII_lem_amplitude_ii m Λ e hm hΛ heHat hk0
        have hpref_nn : 0 ≤ ‖k‖ * (|e| / m * (varkappaSq k * (omegaDisp m ‖k‖)⁻¹) * ‖transverseProj k ε‖) :=
          mul_nonneg hkpos.le (mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (varkappaSq_nonneg k) (inv_nonneg.2 (omegaDisp_pos hm hkpos).le))) hpn_pos.le)
        calc ‖k‖ * (|e| / m * (varkappaSq k * (omegaDisp m ‖k‖)⁻¹) *
                (‖transverseProj k ε‖ * ‖Rk (pfGroundStateVelDir m Λ e hm hΛ eHat)‖))
            = (‖k‖ * (|e| / m * (varkappaSq k * (omegaDisp m ‖k‖)⁻¹) * ‖transverseProj k ε‖)) *
                ‖Rk (pfGroundStateVelDir m Λ e hm hΛ eHat)‖ := by ring
          _ ≤ (‖k‖ * (|e| / m * (varkappaSq k * (omegaDisp m ‖k‖)⁻¹) * ‖transverseProj k ε‖)) *
                betaAmp m ‖k‖ := mul_le_mul_of_nonneg_left hamp hpref_nn
          _ = domFn k := by dsimp only [domFn]; simp only [Set.indicator_of_mem hmem]; ring
    · have hf0 : f.toLp k = 0 := by
        dsimp only [f, partITrialVec]; rw [hf_k]; simp [partIRadProfile, Set.indicator_of_notMem hmem]
      have hv0 : v k = 0 := by dsimp only [v]; rw [hf0]; simp
      rw [hv0, norm_zero, mul_zero]
      dsimp only [domFn]; simp [Set.indicator_of_notMem hmem]
  -- Exact evaluation `∫ domFn = A_int`
  let Φ : ℝ → ℝ := (Icc k₁ K).indicator (fun r => r * ((omegaDisp m r)⁻¹ * betaAmp m r))
  have hΦ_m : Measurable Φ := by
    have hβ : Measurable (betaAmp m) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_const.div (measurable_const.mul measurable_id)).mul
          (measurable_const.add (measurable_id.div_const (2 * m))))
    exact (measurable_id.mul
      (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).mul hβ)).indicator
      measurableSet_Icc
  have hmul_eq : (fun r => r * Φ r) =
      (Icc k₁ K).indicator (fun r => r ^ 2 / omegaDisp m r * betaAmp m r) := by
    ext r; by_cases hr : r ∈ Icc k₁ K
    · simp only [Φ, Set.indicator_of_mem hr, div_eq_mul_inv]; ring
    · simp [Φ, Set.indicator_of_notMem hr]
  have hcont : ContinuousOn (fun r => r ^ 2 / omegaDisp m r * betaAmp m r) (Icc k₁ K) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hk₁ hr.1
    have hω : omegaDisp m r ≠ 0 := (omegaDisp_pos hm hr0).ne'
    have hβ : ContinuousAt (betaAmp m) r :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero two_ne_zero hr0.ne')).mul
          (continuousAt_const.add (continuousAt_id.div_const (2 * m))))
    exact (((continuousAt_id.pow 2).div
      (continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))) hω).mul hβ).continuousWithinAt
  have hΦ_int : IntegrableOn (fun r => r * Φ r) (Ioi 0) := by
    rw [hmul_eq]; exact integrableOn_indicator_Icc_Ioi_gs hk₁ hcont
  have hdom_int : Integrable domFn volume := by
    let Φ2 : ℝ → ℝ := (Icc k₁ K).indicator (fun t => t * (1 / ((2 * π) ^ 3 * (2 * t))) *
      ((omegaDisp m t)⁻¹ * betaAmp m t))
    have hΦ2_m : Measurable Φ2 := by
      have hβ : Measurable (betaAmp m) :=
        Real.continuous_sqrt.measurable.comp
          ((measurable_const.div (measurable_const.mul measurable_id)).mul
            (measurable_const.add (measurable_id.div_const (2 * m))))
      exact ((measurable_id.mul
        (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))).mul
        (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).mul hβ)).indicator
        measurableSet_Icc
    have hΦ2_int : IntegrableOn (fun t => t ^ 2 * Φ2 t) (Ioi 0) := by
      have heq : (fun t => t ^ 2 * Φ2 t) = (Icc k₁ K).indicator
          (fun t => t ^ 2 * (t * (1 / ((2 * π) ^ 3 * (2 * t))) *
            ((omegaDisp m t)⁻¹ * betaAmp m t))) := by
        ext t; by_cases ht : t ∈ Icc k₁ K <;> simp [Φ2, Set.indicator, ht]
      rw [heq]
      refine integrableOn_indicator_Icc_Ioi_gs hk₁ fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le hk₁ ht.1
      have hω : omegaDisp m t ≠ 0 := (omegaDisp_pos hm ht0).ne'
      have hden : (2 * π) ^ 3 * (2 * t) ≠ 0 := by positivity
      have hβ : ContinuousAt (betaAmp m) t :=
        Real.continuous_sqrt.continuousAt.comp
          ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_ne_zero two_ne_zero ht0.ne')).mul
            (continuousAt_const.add (continuousAt_id.div_const (2 * m))))
      exact ((continuousAt_id.pow 2).mul
        ((continuousAt_id.mul
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)) hden)).mul
          (((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * m))).inv₀ hω).mul hβ))).continuousWithinAt
    have hΨ_m : Measurable (fun c : ℝ => Real.sqrt (max (1 - c ^ 2) 0)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_const.sub (measurable_id.pow_const 2)).max measurable_const)
    have hΨ_int : IntegrableOn (fun θ => Real.sin θ * Real.sqrt (max (1 - Real.cos θ ^ 2) 0)) (Ioo 0 π) := by
      refine ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun θ hθ => ?_) measurableSet_Ioo
      have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, max_eq_left (sq_nonneg _), Real.sqrt_sq hsin_nn, sq]; rfl
    have hbase := (integrable_vec3_spherical hε Φ2 (fun c => Real.sqrt (max (1 - c ^ 2) 0))
      hΦ2_m hΨ_m hΦ2_int hΨ_int).const_mul (|e| / m)
    refine hbase.congr ?_
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with k hk
    have hsq := norm_sq_transverseProj_unit hε hk
    have hnn : 0 ≤ 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by rw [← hsq]; positivity
    rw [max_eq_left hnn, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [Φ2, domFn, varkappaSq]
    by_cases hmem : ‖k‖ ∈ Icc k₁ K
    · simp only [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hdom_eval : ∫ k : Vec3, domFn k = A_int := by
    have hrew : (fun k : Vec3 => ‖k‖ * varkappaSq k *
          ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ * betaAmp m r) ‖k‖) *
          ‖transverseProj k ε‖) =
        fun k : Vec3 => varkappaSq k * ‖transverseProj k ε‖ * Φ ‖k‖ := by
      ext k; dsimp only [Φ]
      by_cases hk : ‖k‖ ∈ Icc k₁ K
      · simp only [Set.indicator_of_mem hk]; ring
      · simp [Set.indicator_of_notMem hk]
    dsimp only [domFn, A_int]
    rw [integral_const_mul, hrew, integral_varkappa_transverse_norm hε Φ hΦ_m hΦ_int, hmul_eq,
      setIntegral_indicator_Icc_Ioi_gs hk₁ hK]
    ring
  have hv_norm_int : Integrable (fun k : Vec3 => ‖k‖ * ‖v k‖) volume := by
    have hmeas_v : AEStronglyMeasurable v volume := by
      have hmeas_c : ∀ μ : Fin 3, AEStronglyMeasurable (fun k : Vec3 => (k μ : ℂ) • v k) volume :=
        fun μ => (hkf_boch μ).2.1.aestronglyMeasurable
      have hmeas_v' : AEStronglyMeasurable
          (fun k : Vec3 => ((‖k‖ ^ 2 : ℝ) : ℂ)⁻¹ • ∑ μ : Fin 3, (k μ : ℂ) • ((k μ : ℂ) • v k))
          volume :=
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.inv.aestronglyMeasurable).smul
          (Finset.aestronglyMeasurable_sum Finset.univ fun μ _ =>
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).aestronglyMeasurable.smul
              (hmeas_c μ))
      refine hmeas_v'.congr ?_
      have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
      filter_upwards [h0] with k hk
      have hkn : (‖k‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
      have hsum : ∑ μ : Fin 3, (k μ : ℂ) • ((k μ : ℂ) • v k) = ((‖k‖ ^ 2 : ℝ) : ℂ) • v k := by
        have h1 : ∀ μ : Fin 3, (k μ : ℂ) • ((k μ : ℂ) • v k) = ((k μ ^ 2 : ℝ) : ℂ) • v k := fun μ => by
          rw [smul_smul]; congr 1; push_cast; ring
        simp_rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum, ← norm_sq_vec k]
      rw [hsum, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hkn), one_smul]
    refine hdom_int.mono' (continuous_norm.aestronglyMeasurable.mul hmeas_v.norm) ?_
    filter_upwards [hpt_bd] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg k) (norm_nonneg (v k)))]
    exact hk
  have hmink := bochner_l2_minkowski_vec3 (fun μ => (hkf_boch μ).2.1) hv_norm_int
  have hsqrt_le : Real.sqrt (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
        ⟨ψ₀_Hf.1, (hkf_boch μ).1⟩‖ ^ 2) ≤ A_int := by
    have heq : ∀ μ : Fin 3,
        ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀_Hf.1, (hkf_boch μ).1⟩‖ =
          ‖∫ k : Vec3, (k μ : ℂ) • v k‖ := fun μ => congrArg norm (hkf_boch μ).2.2
    simp_rw [heq]
    exact hmink.trans ((integral_mono_ae hv_norm_int hdom_int hpt_bd).trans_eq hdom_eval)
  have hA_le : A_int ≤ partIa e m K := integral_amplitude_bound hm hk₁ hK
  have hA_nn : 0 ≤ A_int := le_trans (Real.sqrt_nonneg _) hsqrt_le
  have hsum_nn : 0 ≤ ∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
      ⟨ψ₀_Hf.1, (hkf_boch μ).1⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq1 : ∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
      ⟨ψ₀_Hf.1, (hkf_boch μ).1⟩‖ ^ 2 ≤ A_int ^ 2 := by
    rw [← Real.sq_sqrt hsum_nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hsq2 : ∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K))
      ⟨ψ₀_Hf.1, (hkf_boch μ).1⟩‖ ^ 2 ≤ (partIa e m K) ^ 2 :=
    hsq1.trans (pow_le_pow_left₀ hA_nn hA_le 2)
  exact ⟨fun μ => (hkf_boch μ).1, hsq1, hA_le, hsq2⟩

end ConcretePullThroughAndAmplitude

/-! ### 5. Concrete Lemma 5.3 (`lem:weyl`) on `fiberFormDomain 3` & Lemma 5.4 (`lem:boost`) with Exact `L = 0` -/

section ConcreteWeylAndBoost

/-- Closure of `lem_weyl_Pf_partI` from `D(H_f)` to ALL of `fiberFormDomain 3`:
for every `ψ ∈ fiberFormDomain 3`, `W(θ f) ψ ∈ D(P_{f,μ})` and
`P_{f,μ} (W(θ f) ψ) = W(θ f) (P_{f,μ} ψ + θ Φ(k_μ f) ψ)`. -/
theorem lem_weyl_Pf_partI_on_Qf (μ : Fin 3) (θ : ℝ) (ε : Vec3) {m k₁ K : ℝ}
    (hm : 0 < m) (hk₁ : 0 < k₁) (ψ : fiberFormDomain 3) :
    let f := partITrialVec ε hm hk₁ (K := K)
    let kf := partITrialVecK μ ε hm hk₁ (K := K)
    ∃ (hmem : weylOp ((θ : ℂ) • f) ψ.1 ∈ (Pf 3 μ).toPMap.domain)
      (hcr : ψ.1 ∈ createDomain kf),
      (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) ψ.1, hmem⟩ =
        weylOp ((θ : ℂ) • f)
          ((Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ +
            (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr⟩) := by
  intro f kf
  -- Relative bound `kf / √ω ∈ L²` on `Q(H_f)`
  have hkf_bd := photonEnergyOp_inner_sq_le kf ((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • kf)
    (partITrialVecK_le_sqrt_omega_mul μ ε hm hk₁ (K := K))
  have hcr_all : ∀ φ : ((Hf 3).form (Hf_bddBelow 3)).domain, φ.1 ∈ createDomain kf := fun φ =>
    dGamma_form_domain_le_createDomain (photonEnergyOp 3)
      (photonEnergyOp_isSemiboundedBelow_zero 3) kf hkf_bd φ.2
  have hcr_ψ : ψ.1 ∈ createDomain kf := hcr_all ⟨ψ.1, ψ.2.2⟩
  -- Use the free fiber Hamiltonian `T₀ = H_{1, 1, 0}(0)` whose form is
  -- `(1/2) ∑_ν ‖P_{f,ν} φ‖² + q_{H_f}(φ)` on `fiberFormDomain 3` and whose domain `D(T₀) ⊆ D(H_f)`
  -- is a form core of `T₀.form` with coercive shift `γ = 1`.
  let data₁ := pfSharpCutoffData 1 one_pos
  let T₀ := fiberHamiltonian data₁ 1 0 1 one_pos one_pos 0
  have hB₀ := fiberHamiltonian_bddBelow data₁ 1 0 1 one_pos one_pos 0
  have hfq₀ : T₀.form hB₀ = fiberForm data₁ 1 0 1 one_pos one_pos 0 :=
    fiberHamiltonian_form_eq data₁ 1 0 1 one_pos one_pos 0
  have hmem_T0 : ∀ x : Fock3, x ∈ (T₀.form hB₀).domain ↔ x ∈ fiberFormDomain 3 := fun x => by
    rw [hfq₀]; rfl
  have hcore := T₀.form_hasFormCore_domain hB₀
  have hdom_T₀ : T₀.toPMap.domain ≤ (Hf 3).toPMap.domain := fun _ hx =>
    (fiberHamiltonian_mem_inter hx).1
  have hT₀_eval : ∀ φ : (T₀.form hB₀).domain,
      (T₀.form hB₀).eval φ =
        (1 / 2 : ℝ) * (∑ ν : Fin 3, ‖(Pf 3 ν).toPMap
          ⟨φ.1, (Submodule.mem_iInf _).mp ((hmem_T0 φ.1).mp φ.2).1 ν⟩‖ ^ 2) +
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨φ.1, ((hmem_T0 φ.1).mp φ.2).2⟩ := fun φ => by
    have hφ' : φ.1 ∈ (fiberForm data₁ 1 0 1 one_pos one_pos 0).domain := (hmem_T0 φ.1).mp φ.2
    rw [form_eval_congr_gs hfq₀ φ.2 hφ', fiberForm_eval]
    simp only [one_pow, one_mul]
    refine congrArg (fun s => (1 / 2 : ℝ) * s + ((Hf 3).form (Hf_bddBelow 3)).eval ⟨φ.1, hφ'.2⟩) ?_
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hkm : fiberKinMap data₁ 0 0 ν ⟨φ.1, hφ'⟩ =
        -(Pf 3 ν).toPMap ⟨φ.1, (Submodule.mem_iInf _).mp hφ'.1 ν⟩ := by
      change ((0 : ℝ) : ℂ) • φ.1 - (Pf 3 ν).toPMap _ - ((0 : ℝ) : ℂ) • fieldOp _ _ = _
      simp only [Complex.ofReal_zero, zero_smul, zero_sub, sub_zero]
    rw [hkm, norm_neg]
  have hγ₁ : (T₀.form hB₀).IsCoerciveShift 1 := fun φ => by
    have hnn : 0 ≤ (T₀.form hB₀).eval φ := by
      have hφ' : φ.1 ∈ (fiberForm data₁ 1 0 1 one_pos one_pos 0).domain := (hmem_T0 φ.1).mp φ.2
      rw [form_eval_congr_gs hfq₀ φ.2 hφ']
      exact fiberForm_eval_nonneg data₁ 1 0 1 one_pos one_pos 0 ⟨φ.1, hφ'⟩
    linarith
  have hψ_T₀ : ψ.1 ∈ (T₀.form hB₀).domain := (hmem_T0 ψ.1).mpr ψ.2
  let zψ : SemiboundedForm.FormSpace (T₀.form hB₀) 1 hγ₁ := ⟨⟨ψ.1, hψ_T₀⟩⟩
  have hcl : zψ ∈ closure {y : SemiboundedForm.FormSpace (T₀.form hB₀) 1 hγ₁ |
      (y.val : Fock3) ∈ T₀.toPMap.domain} := hcore.2 1 hγ₁ zψ
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  have hnorm_tend : Tendsto (fun n => ‖seq n - zψ‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hseq_tend).pow 2
    simpa using h
  -- Extract component convergences `u_n → ψ`, `P_{f,μ} u_n → P_{f,μ} ψ`, `q_{H_f}(u_n - ψ) → 0`
  have hsub_qf : ∀ n : ℕ, (seq n).val.1 - ψ.1 ∈ fiberFormDomain 3 := fun n =>
    (hmem_T0 _).mp (seq n - zψ).val.2
  have hcomp_bound : ∀ n : ℕ,
      ‖(seq n).val.1 - ψ.1‖ ^ 2 ≤ ‖seq n - zψ‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖(Pf 3 μ).toPMap ⟨(seq n).val.1 - ψ.1,
          (Submodule.mem_iInf _).mp (hsub_qf n).1 μ⟩‖ ^ 2 ≤ ‖seq n - zψ‖ ^ 2 ∧
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨(seq n).val.1 - ψ.1, (hsub_qf n).2⟩ ≤
        ‖seq n - zψ‖ ^ 2 := fun n => by
    let w : SemiboundedForm.FormSpace (T₀.form hB₀) 1 hγ₁ := seq n - zψ
    have hnw : ‖seq n - zψ‖ ^ 2 =
        (1 / 2 : ℝ) * (∑ ν : Fin 3, ‖(Pf 3 ν).toPMap
          ⟨(seq n).val.1 - ψ.1, (Submodule.mem_iInf _).mp (hsub_qf n).1 ν⟩‖ ^ 2) +
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨(seq n).val.1 - ψ.1, (hsub_qf n).2⟩ +
        ‖(seq n).val.1 - ψ.1‖ ^ 2 := by
      have h := SemiboundedForm.FormSpace.norm_sq_eq w
      rw [one_mul, hT₀_eval w.val] at h
      exact h
    have hHf_nn : 0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨(seq n).val.1 - ψ.1, (hsub_qf n).2⟩ :=
      Foundations.Gaussian.Hf_form_eval_nonneg ⟨(seq n).val.1 - ψ.1, (hsub_qf n).2⟩
    have hsum_ge : ‖(Pf 3 μ).toPMap ⟨(seq n).val.1 - ψ.1,
          (Submodule.mem_iInf _).mp (hsub_qf n).1 μ⟩‖ ^ 2 ≤
        ∑ ν : Fin 3, ‖(Pf 3 ν).toPMap ⟨(seq n).val.1 - ψ.1,
          (Submodule.mem_iInf _).mp (hsub_qf n).1 ν⟩‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 =>
        ‖(Pf 3 ν).toPMap ⟨(seq n).val.1 - ψ.1, (Submodule.mem_iInf _).mp (hsub_qf n).1 ν⟩‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have hsum_nn : 0 ≤ ∑ ν : Fin 3, ‖(Pf 3 ν).toPMap ⟨(seq n).val.1 - ψ.1,
        (Submodule.mem_iInf _).mp (hsub_qf n).1 ν⟩‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_nn : 0 ≤ ‖(seq n).val.1 - ψ.1‖ ^ 2 := sq_nonneg _
    refine ⟨by linarith, by linarith, by linarith⟩
  have ht_vec : Tendsto (fun n => (seq n).val.1) atTop (𝓝 ψ.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq := squeeze_zero (fun _ => sq_nonneg _) (fun n => (hcomp_bound n).1) hnorm_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have ht_Pf : Tendsto (fun n => (Pf 3 μ).toPMap
      ⟨(seq n).val.1, Hf_domain_le_Pf_domain μ (hdom_T₀ (hseq_mem n))⟩) atTop
      (𝓝 ((Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n => ‖(Pf 3 μ).toPMap
          ⟨(seq n).val.1, Hf_domain_le_Pf_domain μ (hdom_T₀ (hseq_mem n))⟩ -
        (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) (by simpa using hnorm_tend.const_mul 2)
      have hsub : (Pf 3 μ).toPMap ⟨(seq n).val.1, Hf_domain_le_Pf_domain μ (hdom_T₀ (hseq_mem n))⟩ -
            (Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ =
          (Pf 3 μ).toPMap ⟨(seq n).val.1 - ψ.1, (Submodule.mem_iInf _).mp (hsub_qf n).1 μ⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      rw [hsub]
      linarith [(hcomp_bound n).2.1]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have ht_field : Tendsto (fun n => fieldOp kf ⟨(seq n).val.1,
      hcr_all ⟨(seq n).val.1, (Hf_domain_le_fiberFormDomain_gs (hdom_T₀ (hseq_mem n))).2⟩⟩) atTop
      (𝓝 (fieldOp kf ⟨ψ.1, hcr_ψ⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let g : Phot3 := (((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • kf
    have hrel := paperII_fact_rel_bound kf g (by
      filter_upwards [partITrialVecK_le_sqrt_omega_mul μ ε hm hk₁ (K := K)] with k hk
      exact hk)
    obtain ⟨hdom_rel, hbd_rel⟩ := hrel
    have hbd_n : ∀ n : ℕ,
        ‖fieldOp kf ⟨(seq n).val.1,
            hcr_all ⟨(seq n).val.1, (Hf_domain_le_fiberFormDomain_gs (hdom_T₀ (hseq_mem n))).2⟩⟩ -
          fieldOp kf ⟨ψ.1, hcr_ψ⟩‖ ≤
          (2 * ‖g‖ + ‖kf‖) * ‖seq n - zψ‖ := fun n => by
      let δ_Hf : ((Hf 3).form (Hf_bddBelow 3)).domain := ⟨(seq n).val.1 - ψ.1, (hsub_qf n).2⟩
      have hdiff : fieldOp kf ⟨(seq n).val.1,
              hcr_all ⟨(seq n).val.1, (Hf_domain_le_fiberFormDomain_gs (hdom_T₀ (hseq_mem n))).2⟩⟩ -
            fieldOp kf ⟨ψ.1, hcr_ψ⟩ =
          fieldOp kf ⟨δ_Hf.1, hdom_rel δ_Hf.2⟩ := by
        rw [← LinearPMap.map_sub]; exact fieldOp_congr_gs rfl rfl _ _
      rw [hdiff]
      obtain ⟨hann, hcr⟩ := hbd_rel δ_Hf
      have htri : ‖fieldOp kf ⟨δ_Hf.1, hdom_rel δ_Hf.2⟩‖ ≤
          ‖create kf ⟨δ_Hf.1, hdom_rel δ_Hf.2⟩‖ + ‖annihilate kf ⟨δ_Hf.1, hdom_rel δ_Hf.2⟩‖ :=
        norm_add_le _ _
      have hsqrt_Hf : Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval δ_Hf) ≤ ‖seq n - zψ‖ := by
        calc Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval δ_Hf)
            ≤ Real.sqrt (‖seq n - zψ‖ ^ 2) := Real.sqrt_le_sqrt (hcomp_bound n).2.2
          _ = ‖seq n - zψ‖ := Real.sqrt_sq (norm_nonneg _)
      have hnorm_δ : ‖δ_Hf.1‖ ≤ ‖seq n - zψ‖ := by
        calc ‖δ_Hf.1‖ = Real.sqrt (‖δ_Hf.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖seq n - zψ‖ ^ 2) := Real.sqrt_le_sqrt (hcomp_bound n).1
          _ = ‖seq n - zψ‖ := Real.sqrt_sq (norm_nonneg _)
      have h1 : ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval δ_Hf) ≤ ‖g‖ * ‖seq n - zψ‖ :=
        mul_le_mul_of_nonneg_left hsqrt_Hf (norm_nonneg g)
      have h2 : ‖kf‖ * ‖δ_Hf.1‖ ≤ ‖kf‖ * ‖seq n - zψ‖ :=
        mul_le_mul_of_nonneg_left hnorm_δ (norm_nonneg kf)
      linarith
    have ht_rhs : Tendsto (fun n => (2 * ‖g‖ + ‖kf‖) * ‖seq n - zψ‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hseq_tend).const_mul (2 * ‖g‖ + ‖kf‖)
    exact squeeze_zero (fun _ => norm_nonneg _) hbd_n ht_rhs
  -- Apply `lem_weyl_Pf_partI` on `seq n ∈ D(T₀) ⊆ D(H_f)` and pass to the limit using closedness of `Pf 3 μ`.
  have hstep_n : ∀ n : ℕ, ∃ hmem_n : weylOp ((θ : ℂ) • f) (seq n).val.1 ∈ (Pf 3 μ).toPMap.domain,
      (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) (seq n).val.1, hmem_n⟩ =
        weylOp ((θ : ℂ) • f)
          ((Pf 3 μ).toPMap ⟨(seq n).val.1, Hf_domain_le_Pf_domain μ (hdom_T₀ (hseq_mem n))⟩ +
            (θ : ℂ) • fieldOp kf ⟨(seq n).val.1,
              hcr_all ⟨(seq n).val.1, (Hf_domain_le_fiberFormDomain_gs (hdom_T₀ (hseq_mem n))).2⟩⟩) :=
    fun n => by
      obtain ⟨hmem_n, hcr_n, heq_n⟩ := lem_weyl_Pf_partI μ θ ε hm hk₁ (K := K)
        ⟨(seq n).val.1, hdom_T₀ (hseq_mem n)⟩
      exact ⟨hmem_n, heq_n⟩
  let target : Fock3 :=
    weylOp ((θ : ℂ) • f)
      ((Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ + (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr_ψ⟩)
  have ht_lhs : Tendsto (fun n => weylOp ((θ : ℂ) • f) (seq n).val.1) atTop
      (𝓝 (weylOp ((θ : ℂ) • f) ψ.1)) :=
    ((weylOp ((θ : ℂ) • f)).continuous.tendsto ψ.1).comp ht_vec
  have ht_rhs : Tendsto (fun n => (Pf 3 μ).toPMap
      ⟨weylOp ((θ : ℂ) • f) (seq n).val.1, (hstep_n n).choose⟩) atTop (𝓝 target) := by
    have heq : ∀ n, (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) (seq n).val.1, (hstep_n n).choose⟩ =
        weylOp ((θ : ℂ) • f)
          ((Pf 3 μ).toPMap ⟨(seq n).val.1, Hf_domain_le_Pf_domain μ (hdom_T₀ (hseq_mem n))⟩ +
            (θ : ℂ) • fieldOp kf ⟨(seq n).val.1,
              hcr_all ⟨(seq n).val.1, (Hf_domain_le_fiberFormDomain_gs (hdom_T₀ (hseq_mem n))).2⟩⟩) :=
      fun n => (hstep_n n).choose_spec
    simp_rw [heq]
    exact ((weylOp ((θ : ℂ) • f)).continuous.tendsto _).comp (ht_Pf.add (ht_field.const_smul (θ : ℂ)))
  have hmem_graph : (weylOp ((θ : ℂ) • f) ψ.1, target) ∈ (Pf 3 μ).toPMap.graph :=
    (Pf 3 μ).isClosed.mem_of_tendsto (ht_lhs.prodMk_nhds ht_rhs)
      (Eventually.of_forall fun n =>
        (Pf 3 μ).toPMap.mem_graph ⟨weylOp ((θ : ℂ) • f) (seq n).val.1, (hstep_n n).choose⟩)
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨w, hw1, hw2⟩ := hmem_graph
  have hw1' : w.1 = weylOp ((θ : ℂ) • f) ψ.1 := hw1
  refine ⟨hw1' ▸ w.2, hcr_ψ, ?_⟩
  have hweq : (⟨weylOp ((θ : ℂ) • f) ψ.1, hw1' ▸ w.2⟩ : (Pf 3 μ).toPMap.domain) = w :=
    Subtype.ext hw1'.symm
  rw [hweq, hw2]

/-- **Paper II, Lemma 5.3 (`lem:weyl`, complete statement on the full form domain `Q_f = fiberFormDomain 3`)**:
for `0 < k₁ < K ≤ Λ`, `θ, e : ℝ`, and `ε : Vec3`:
1. `W(θ f)` maps `fiberFormDomain 3` **onto** `fiberFormDomain 3` (`W(θ f) ψ ∈ Qf ↔ ψ ∈ Qf`),
2. For EVERY `ψ ∈ fiberFormDomain 3` and `μ : Fin 3`:
   `V_μ (W(θ f) ψ) = W(θ f) (V_μ ψ + θ (Φ(k_μ f) ψ + (2 e ε_μ S) • ψ))`,
3. For EVERY `ψ ∈ fiberFormDomain 3`:
   `q_{H_f}(W(θ f) ψ) = q_{H_f}(ψ) + θ Re ⟪ψ, Φ(ω f) ψ⟫ + θ² Re ⟪f, ω f⟫ ‖ψ‖²`. -/
theorem paperII_lem_weyl {Λ m k₁ K : ℝ} (hΛ : 0 < Λ) (hm : 0 < m)
    (hk₁ : 0 < k₁) (hK : k₁ < K) (hKΛ : K ≤ Λ) (θ e : ℝ) (ε : Vec3) :
    let f := partITrialVec ε hm hk₁ (K := K)
    (∀ ψ : Fock3, weylOp ((θ : ℂ) • f) ψ ∈ fiberFormDomain 3 ↔ ψ ∈ fiberFormDomain 3) ∧
    (∀ (ψ : fiberFormDomain 3) (μ : Fin 3),
      ∃ (hW : weylOp ((θ : ℂ) • f) ψ.1 ∈ fiberFormDomain 3)
        (hcr : ψ.1 ∈ createDomain (partITrialVecK μ ε hm hk₁ (K := K))),
        pfFiberVelocity hΛ e μ ⟨weylOp ((θ : ℂ) • f) ψ.1, hW⟩ =
          weylOp ((θ : ℂ) • f)
            (pfFiberVelocity hΛ e μ ψ +
              (θ : ℂ) • (fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ.1, hcr⟩ +
                ((2 * e * ε μ * partIS m k₁ K : ℝ) : ℂ) • ψ.1))) ∧
    (∀ ψ : fiberFormDomain 3,
      ∃ (hW : weylOp ((θ : ℂ) • f) ψ.1 ∈ fiberFormDomain 3)
        (hcr_ω : ψ.1 ∈ createDomain (partITrialVecOmega ε hm hk₁ (K := K))),
        ((Hf 3).form (Hf_bddBelow 3)).eval ⟨weylOp ((θ : ℂ) • f) ψ.1, hW.2⟩ =
          ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, ψ.2.2⟩ +
            θ * (⟪(ψ : Fock3), fieldOp (partITrialVecOmega ε hm hk₁ (K := K)) ⟨ψ.1, hcr_ω⟩⟫_ℂ).re +
            θ ^ 2 * (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re * ‖(ψ : Fock3)‖ ^ 2) := by
  intro f
  have hmaps : ∀ (t : ℝ) (ψ : fiberFormDomain 3), weylOp ((t : ℂ) • f) ψ.1 ∈ fiberFormDomain 3 := by
    intro t ψ
    refine ⟨(Submodule.mem_iInf _).mpr fun μ => (lem_weyl_Pf_partI_on_Qf μ t ε hm hk₁ (K := K) ψ).1,
      (lem_weyl_Hf_form t ε hm hk₁ (K := K) ⟨ψ.1, ψ.2.2⟩).1⟩
  have hiff : ∀ ψ : Fock3, weylOp ((θ : ℂ) • f) ψ ∈ fiberFormDomain 3 ↔ ψ ∈ fiberFormDomain 3 := by
    intro ψ
    refine ⟨fun hW => ?_, fun hψ => hmaps θ ⟨ψ, hψ⟩⟩
    have hback := hmaps (-θ) ⟨weylOp ((θ : ℂ) • f) ψ, hW⟩
    have hcancel : weylOp (((-θ : ℝ) : ℂ) • f) (weylOp ((θ : ℂ) • f) ψ) = ψ := by
      rw [Complex.ofReal_neg, neg_smul, ← weylOp_symm]
      exact (weylOp ((θ : ℂ) • f)).symm_apply_apply ψ
    rwa [hcancel] at hback
  refine ⟨hiff, fun ψ μ => ?_, fun ψ => ?_⟩
  · have hW : weylOp ((θ : ℂ) • f) ψ.1 ∈ fiberFormDomain 3 := hmaps θ ψ
    obtain ⟨hPf_mem, hcr, hPf⟩ := lem_weyl_Pf_partI_on_Qf μ θ ε hm hk₁ (K := K) ψ
    have hA_dom : ψ.1 ∈ createDomain (pfCouplingVec hΛ μ) := by
      rw [← couplingVec_pfSharpCutoffData_zero hΛ μ]
      exact Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2
    have hA := lem_weyl_vectorPotential hΛ hm hk₁ hK hKΛ θ e ε μ ⟨ψ.1, hA_dom⟩
    refine ⟨hW, hcr, ?_⟩
    rw [pfFiberVelocity_apply, pfFiberVelocity_apply]
    have hA1 : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨weylOp ((θ : ℂ) • f) ψ.1,
            Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ hW.2⟩ =
        fieldOp (pfCouplingVec hΛ μ)
          ⟨weylOp ((θ : ℂ) • f) ψ.1, weylOp_mem_createDomain ((θ : ℂ) • f) _ hA_dom⟩ :=
      fieldOp_congr_gs (couplingVec_pfSharpCutoffData_zero hΛ μ) rfl _ _
    have hA2 : fieldOp (couplingVec (pfSharpCutoffData Λ hΛ) 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ ψ.2.2⟩ =
        fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, hA_dom⟩ :=
      fieldOp_congr_gs (couplingVec_pfSharpCutoffData_zero hΛ μ) rfl _ _
    rw [hA1, hA2, hA]
    have hPf' : (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) ψ.1, (Submodule.mem_iInf _).mp hW.1 μ⟩ =
        weylOp ((θ : ℂ) • f)
          ((Pf 3 μ).toPMap ⟨ψ.1, (Submodule.mem_iInf _).mp ψ.2.1 μ⟩ +
            (θ : ℂ) • fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ.1, hcr⟩) := hPf
    rw [hPf', ← map_add]
    congr 1
    rw [smul_add, smul_smul]
    have hcoef : (θ : ℂ) * ((2 * e * ε μ * partIS m k₁ K : ℝ) : ℂ) =
        ((2 * θ * e * ε μ * partIS m k₁ K : ℝ) : ℂ) := by push_cast; ring
    rw [hcoef]
    dsimp only
    exact add_add_add_comm _ _ _ _
  · have hW : weylOp ((θ : ℂ) • f) ψ.1 ∈ fiberFormDomain 3 := hmaps θ ψ
    obtain ⟨hmem_q, hcr_ω, hform⟩ := lem_weyl_Hf_form θ ε hm hk₁ (K := K) ⟨ψ.1, ψ.2.2⟩
    exact ⟨hW, hcr_ω, hform⟩

private lemma pfGroundState_q0_decomp_gs (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    (1 / (2 * m)) * (∑ μ : Fin 3,
        ‖pfVelocity hΛ e μ ⟨(pfGroundState m Λ e hm hΛ : Fock3),
          pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩‖ ^ 2) +
      ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨(pfGroundState m Λ e hm hΛ : Fock3), (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ).2⟩ =
      fiberGroundEnergy m Λ e 0 := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  let ψ₀ := pfGroundState m Λ e hm hΛ
  let ψ₀_Hf : (Hf 3).toPMap.domain := ⟨ψ₀.1, pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
  have hD := pfGroundState_D0_eq_zero m Λ e hm hΛ
  rw [pfRealFiberSystem_D0_eq hm hΛ e ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩,
    pfGroundState_norm m Λ e hm hΛ, one_pow, mul_one] at hD
  have hD' : (Statements.pfFiberForm m Λ e hm hΛ 0).eval
      ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ = fiberGroundEnergy m Λ e 0 :=
    sub_eq_zero.mp hD
  rw [← hD']
  have hfe := fiberForm_eval (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
    ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩
  refine Eq.trans ?_ hfe.symm
  simp only [one_pow, one_mul]
  have hdiv : 1 / (2 * m) = 1 / m / 2 := by ring
  rw [hdiv]
  refine congrArg (fun s => 1 / m / 2 * s +
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀.1, (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ).2⟩) ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hcv : couplingVec (sharpCutoffData Λ hΛ) 0 μ = pfCouplingVec hΛ μ := by
    rw [← couplingVec_pfSharpCutoffData_zero hΛ μ]
    apply TransversePhotonSpace.ext_ae
    filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) 0 μ,
      couplingVec_coeFn_ae (pfSharpCutoffData Λ hΛ) 0 μ] with k h1 h2
    rw [h1, h2]
    unfold couplingVecFun
    rw [Statements.sharpCutoffData_formFactor_eq_partI Λ hΛ k, one_mul]
  have hkm : fiberKinMap (sharpCutoffData Λ hΛ) e 0 μ
      ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ = -(pfVelocity hΛ e μ ψ₀_Hf) := by
    change ((0 : ℝ) : ℂ) • ψ₀.1 - (Pf 3 μ).toPMap _ - (e : ℂ) • fieldOp _ _ =
      -((Pf 3 μ).toPMap _ + (e : ℂ) • fieldOp _ _)
    rw [Complex.ofReal_zero, zero_smul, zero_sub,
      fieldOp_congr_gs hcv rfl _ (Hf_domain_le_createDomain_pfCoupling hΛ μ ψ₀_Hf.2)]
    rw [neg_add, sub_eq_add_neg]
  exact ((congrArg (fun v => ‖v‖ ^ 2) hkm).trans (by rw [norm_neg])).symm

private lemma partITrialVec_omega_inner_pos_gs {m k₁ K : ℝ} (hm : 0 < m)
    (hk₁ : 0 < k₁) (hK : k₁ < K) {ε : Vec3} (hε : ‖ε‖ = 1) :
    0 < (⟪partITrialVec ε hm hk₁ (K := K), partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re := by
  let f := partITrialVec ε hm hk₁ (K := K)
  have hf_sum := partITrialVec_energy_sum_eq hε hm hk₁ hK
  have hkf_le : (1 / (2 * m)) * ∑ μ : Fin 3, ‖partITrialVecK μ ε hm hk₁ (K := K)‖ ^ 2 ≤
      (K / (2 * m)) * (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re := by
    have h1 := sum_norm_sq_partITrialVecK_eq (ε := ε) hm hk₁ (K := K)
    have h2 : (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re =
        ∫ k : Vec3, ‖k‖ * varkappaSq k *
          ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 := by
      dsimp only [f]
      unfold partITrialVec partITrialVecOmega
      rw [inner_transverseOfRealRad, Complex.ofReal_re]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      unfold partIRadProfile varkappaSq
      by_cases hmem : ‖k‖ ∈ Icc k₁ K
      · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk₁ hmem.1
        simp only [Set.indicator_of_mem hmem, pow_zero, pow_one, one_mul]
        have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
            Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) :=
          Real.mul_self_sqrt (by positivity)
        calc Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ *
              (‖k‖ * Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹) *
              ‖transverseProj k ε‖ ^ 2
            = ‖k‖ * (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) *
                (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by ring
          _ = ‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 := by rw [hsq]
      · simp [Set.indicator_of_notMem hmem]
    have hm1 : Measurable varkappaSq :=
      measurable_const.div (measurable_const.mul (measurable_const.mul continuous_norm.measurable))
    have hm2 : Measurable (fun k : Vec3 => (Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) :=
      ((((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * m))).inv).pow_const 2).indicator
        measurableSet_Icc).comp continuous_norm.measurable
    have hm3 : Measurable (fun k : Vec3 => ‖transverseProj k ε‖ ^ 2) := by
      have hreal : Measurable (fun k : Vec3 => transverseProj k ε) := by
        unfold transverseProj
        refine Measurable.ite (measurableSet_singleton (0 : Vec3)) measurable_const ?_
        exact measurable_const.sub
          (((continuous_id.inner continuous_const).measurable.div
            (continuous_norm.measurable.pow_const 2)).smul measurable_id)
      exact hreal.norm.pow_const 2
    have hint_1 : Integrable (fun k : Vec3 => ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2) volume := by
      have h3 := integrable_partIRadProfile_sq 0 1 hm hk₁ (K := K)
      refine (h3.const_mul (‖ε‖ ^ 2)).mono'
        ((((continuous_norm.measurable.mul hm1).mul hm2).mul hm3).aestronglyMeasurable)
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg]
      · by_cases hmem : ‖k‖ ∈ Icc k₁ K
        · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk₁ hmem.1
          have hk0 : k ≠ 0 := norm_ne_zero_iff.mp hkpos.ne'
          have hproj : ‖transverseProj k ε‖ ^ 2 ≤ ‖ε‖ ^ 2 := by
            rw [norm_sq_transverseProj k ε hk0]; linarith [sq_nonneg (⟪ε, k⟫_ℝ / ‖k‖)]
          unfold partIRadProfile varkappaSq
          simp only [Set.indicator_of_mem hmem, pow_zero, pow_one, one_mul]
          rw [mul_pow (Real.sqrt _),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / ((2 * π) ^ 3 * (2 * ‖k‖)))]
          have hmid : 0 ≤ ‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ ^ 2 := by positivity
          calc ‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2
              ≤ ‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖ε‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hproj hmid
            _ = ‖ε‖ ^ 2 * (‖k‖ * (1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp m ‖k‖)⁻¹ ^ 2)) := by ring
        · simp [partIRadProfile, Set.indicator_of_notMem hmem]
      · by_cases hmem : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hmem]
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (varkappaSq_nonneg k))
            (sq_nonneg _)) (sq_nonneg _)
        · simp [Set.indicator_of_notMem hmem]
    have hint_2 : Integrable (fun k : Vec3 => ‖k‖ ^ 2 * varkappaSq k *
        ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
        ‖transverseProj k ε‖ ^ 2) volume := by
      refine (hint_1.const_mul K).mono'
        (((((continuous_norm.measurable.pow_const 2).mul hm1).mul hm2).mul hm3).aestronglyMeasurable)
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg]
      · by_cases hmem : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hmem]
          have hmid : 0 ≤ ‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (varkappaSq_nonneg k))
              (sq_nonneg _)) (sq_nonneg _)
          calc ‖k‖ ^ 2 * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2
              = ‖k‖ * (‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2) := by ring
            _ ≤ K * (‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hmem.2 hmid
        · simp [Set.indicator_of_notMem hmem]
      · by_cases hmem : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hmem]
          exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (varkappaSq_nonneg k))
            (sq_nonneg _)) (sq_nonneg _)
        · simp [Set.indicator_of_notMem hmem]
    rw [h1, h2]
    have hint_le : ∫ k : Vec3, ‖k‖ ^ 2 * varkappaSq k *
          ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 ≤
        K * ∫ k : Vec3, ‖k‖ * varkappaSq k *
          ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono hint_2 (hint_1.const_mul K) fun k => ?_
      by_cases hmem : ‖k‖ ∈ Icc k₁ K
      · simp only [Set.indicator_of_mem hmem]
        have hmid : 0 ≤ ‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (varkappaSq_nonneg k))
            (sq_nonneg _)) (sq_nonneg _)
        calc ‖k‖ ^ 2 * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2
            = ‖k‖ * (‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2) := by ring
          _ ≤ K * (‖k‖ * varkappaSq k * (omegaDisp m ‖k‖)⁻¹ ^ 2 * ‖transverseProj k ε‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hmem.2 hmid
      · simp [Set.indicator_of_notMem hmem]
    have hmul := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ 1 / (2 * m) by positivity)
    calc 1 / (2 * m) * ∫ k : Vec3, ‖k‖ ^ 2 * varkappaSq k *
          ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
          ‖transverseProj k ε‖ ^ 2
        ≤ 1 / (2 * m) * (K * ∫ k : Vec3, ‖k‖ * varkappaSq k *
            ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
            ‖transverseProj k ε‖ ^ 2) := hmul
      _ = K / (2 * m) * ∫ k : Vec3, ‖k‖ * varkappaSq k *
            ((Icc k₁ K).indicator (fun r => (omegaDisp m r)⁻¹ ^ 2) ‖k‖) *
            ‖transverseProj k ε‖ ^ 2 := by ring
  have hS_pos : 0 < partIS m k₁ K := partIS_pos hm hk₁ hK
  have h1K : 0 < 1 + K / (2 * m) := by have := hk₁.trans hK; positivity
  nlinarith

/-- **Paper II, Lemma 5.4 (`lem:boost`) and Section 5.4 `Q` bound directly on `pfGroundState`**:
for `0 < k₁ < K ≤ Λ`, real unit `ε` (`‖ε‖ = 1`), `ψ₀ = pfGroundState m Λ e hm hΛ`,
`f = partITrialVec ε hm hk₁ (K := K)`, and `C_μ ψ₀ = Φ(k_μ f) ψ₀ + (2 e ε_μ S) • ψ₀`:
1. Exact polynomial identity (`eq:boost-poly`):
   `q_{p ε}(W_θ ψ₀) - E₀ = p² / (2 m) - 2 θ p e S / m + θ L + θ² Q`,
2. **Exact vanishing of the linear term `L = 0`** (from `p = 0` ground-state minimality,
   without computing any commutator!),
3. **Exact Lemma 5.4 variational inequality**:
   `∀ p θ : ℝ, fiberGroundEnergy m Λ e (p • ε) - fiberGroundEnergy m Λ e 0 ≤ p² / (2 m) - 2 θ p e S / m + θ² Q`,
4. **Exact `Q` decoupling & upper bound (`part1_proof.tex:112-116`)**:
   - `∑_μ ‖C_μ ψ₀‖² = ∑_μ ‖Φ(k_μ f) ψ₀‖² + 4 e² S²`,
   - `0 < Q`,
   - `Q ≤ S (1 + 2 (e² S / m) + ρ(k₁))`. -/
theorem paperII_lem_boost (m Λ e : ℝ) (hm : 0 < m) (hΛ : 0 < Λ)
    {k₁ K : ℝ} (hk₁ : 0 < k₁) (hK : k₁ < K) (hKΛ : K ≤ Λ)
    {ε : Vec3} (hε : ‖ε‖ = 1) :
    let f := partITrialVec ε hm hk₁ (K := K)
    let ψ₀ := pfGroundState m Λ e hm hΛ
    let ψ₀_Hf : (Hf 3).toPMap.domain := ⟨ψ₀.1, pfGroundState_mem_Hf_domain m Λ e hm hΛ⟩
    let E₀ := fiberGroundEnergy m Λ e 0
    let S := partIS m k₁ K
    ∃ (hW : ∀ θ : ℝ, weylOp ((θ : ℂ) • f) ψ₀.1 ∈ fiberFormDomain 3)
      (hcr_K : ∀ μ : Fin 3, ψ₀.1 ∈ createDomain (partITrialVecK μ ε hm hk₁ (K := K)))
      (hcr_ω : ψ₀.1 ∈ createDomain (partITrialVecOmega ε hm hk₁ (K := K))),
      let C : Fin 3 → Fock3 := fun μ =>
        fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩ +
          ((2 * e * ε μ * S : ℝ) : ℂ) • ψ₀.1
      let L : ℝ := (1 / m) * (∑ μ : Fin 3, (⟪pfVelocity hΛ e μ ψ₀_Hf, C μ⟫_ℂ).re) +
        (⟪(ψ₀ : Fock3), fieldOp (partITrialVecOmega ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_ω⟩⟫_ℂ).re
      let Q : ℝ := (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re +
        (1 / (2 * m)) * (∑ μ : Fin 3, ‖C μ‖ ^ 2)
      (∀ p θ : ℝ, (Statements.pfFiberForm m Λ e hm hΛ (p • ε)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ - E₀ =
        p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L + θ ^ 2 * Q) ∧
      L = 0 ∧
      (∀ p θ : ℝ, fiberGroundEnergy m Λ e (p • ε) - E₀ ≤
        p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ ^ 2 * Q) ∧
      (∑ μ : Fin 3, ‖C μ‖ ^ 2 =
        (∑ μ : Fin 3, ‖fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2) +
          4 * e ^ 2 * S ^ 2) ∧
      0 < Q ∧
      Q ≤ S * (1 + 2 * (e ^ 2 * S / m) + partIRho e m k₁ K) := by
  have : Nontrivial Fock3 := nontrivial_Fock3_gs
  intro f ψ₀ ψ₀_Hf E₀ S
  have hψ₀_norm : ‖(ψ₀ : Fock3)‖ = 1 := pfGroundState_norm m Λ e hm hΛ
  have hε_sq : ∑ μ : Fin 3, (ε μ) ^ 2 = 1 := by rw [← norm_sq_vec ε, hε, one_pow]
  have hweyl := paperII_lem_weyl hΛ hm hk₁ hK hKΛ
  have hW : ∀ θ : ℝ, weylOp ((θ : ℂ) • f) ψ₀.1 ∈ fiberFormDomain 3 := fun θ =>
    ((hweyl θ e ε).1 ψ₀.1).mpr (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ)
  have hcr_K : ∀ μ : Fin 3, ψ₀.1 ∈ createDomain (partITrialVecK μ ε hm hk₁ (K := K)) := fun μ =>
    (paperII_lem_amplitude_i m Λ e hm hΛ hk₁ ε μ).1
  obtain ⟨_, hcr_ω, _⟩ := (hweyl 0 e ε).2.2 ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩
  refine ⟨hW, hcr_K, hcr_ω, ?_⟩
  intro C L Q
  have hq0_eq := pfGroundState_q0_decomp_gs m Λ e hm hΛ
  have hpoly : ∀ p θ : ℝ,
      (Statements.pfFiberForm m Λ e hm hΛ (p • ε)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ - E₀ =
        p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L + θ ^ 2 * Q := fun p θ => by
    have hfe := fiberForm_eval (sharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos (p • ε)
      ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩
    have hkin : ∀ μ : Fin 3,
        ‖fiberKinMap (sharpCutoffData Λ hΛ) e (p • ε) μ ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩‖ ^ 2 =
          ‖((p * ε μ : ℝ) : ℂ) • ψ₀.1 - pfVelocity hΛ e μ ψ₀_Hf - (θ : ℂ) • C μ‖ ^ 2 := fun μ => by
      obtain ⟨hW', hcr', hV_W⟩ := (hweyl θ e ε).2.1 ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩ μ
      have hcv : couplingVec (sharpCutoffData Λ hΛ) 0 μ = couplingVec (pfSharpCutoffData Λ hΛ) 0 μ := by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [couplingVec_coeFn_ae (sharpCutoffData Λ hΛ) 0 μ,
          couplingVec_coeFn_ae (pfSharpCutoffData Λ hΛ) 0 μ] with k h1 h2
        rw [h1, h2]
        unfold couplingVecFun
        rw [Statements.sharpCutoffData_formFactor_eq_partI Λ hΛ k, one_mul]
      have hkm : fiberKinMap (sharpCutoffData Λ hΛ) e (p • ε) μ ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ =
          (((p • ε) μ : ℝ) : ℂ) • weylOp ((θ : ℂ) • f) ψ₀.1 -
            pfFiberVelocity hΛ e μ ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW'⟩ := by
        change (((p • ε) μ : ℝ) : ℂ) • _ - (Pf 3 μ).toPMap _ - (e : ℂ) • fieldOp _ _ =
          (((p • ε) μ : ℝ) : ℂ) • _ - ((Pf 3 μ).toPMap _ + (e : ℂ) • fieldOp _ _)
        rw [fieldOp_congr_gs hcv rfl _
          (Hf_form_domain_le_createDomain_couplingVec (pfSharpCutoffData Λ hΛ) 0 μ hW'.2)]
        rw [sub_add_eq_sub_sub]
      rw [hkm, hV_W, pfFiberVelocity_eq_pfVelocity hΛ e μ ψ₀_Hf _]
      have hp_eq : (((p • ε) μ : ℝ) : ℂ) = ((p * ε μ : ℝ) : ℂ) := by simp [PiLp.smul_apply]
      rw [hp_eq, ← map_smul, ← map_sub, (weylOp ((θ : ℂ) • f)).norm_map]
      have hsub_C : fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr'⟩ +
          ((2 * e * ε μ * partIS m k₁ K : ℝ) : ℂ) • ψ₀.1 = C μ := rfl
      rw [hsub_C, sub_add_eq_sub_sub]
    obtain ⟨hW_Hf, hcr_ω', hHf_W⟩ := (hweyl θ e ε).2.2 ⟨ψ₀.1, pfGroundState_mem_fiberFormDomain m Λ e hm hΛ⟩
    have hform_eq : (Statements.pfFiberForm m Λ e hm hΛ (p • ε)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ =
        (1 / (2 * m)) * (∑ μ : Fin 3,
            ‖((p * ε μ : ℝ) : ℂ) • ψ₀.1 - pfVelocity hΛ e μ ψ₀_Hf - (θ : ℂ) • C μ‖ ^ 2) +
          (((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀.1, (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ).2⟩ +
            θ * (⟪(ψ₀ : Fock3), fieldOp (partITrialVecOmega ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_ω⟩⟫_ℂ).re +
            θ ^ 2 * (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re) := by
      refine hfe.trans ?_
      simp only [one_pow, one_mul]
      have hdiv : 1 / m / 2 = 1 / (2 * m) := by ring
      rw [hdiv]
      have hsum_k : ∑ μ : Fin 3,
            ‖fiberKinMap (sharpCutoffData Λ hΛ) e (p • ε) μ ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩‖ ^ 2 =
          ∑ μ : Fin 3, ‖((p * ε μ : ℝ) : ℂ) • ψ₀.1 - pfVelocity hΛ e μ ψ₀_Hf - (θ : ℂ) • C μ‖ ^ 2 :=
        Finset.sum_congr rfl fun μ _ => hkin μ
      rw [hsum_k]
      refine congrArg (fun x => (1 / (2 * m)) * (∑ μ : Fin 3,
          ‖((p * ε μ : ℝ) : ℂ) • ψ₀.1 - pfVelocity hΛ e μ ψ₀_Hf - (θ : ℂ) • C μ‖ ^ 2) + x) ?_
      have hHf' : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, (hW θ).2⟩ =
          ((Hf 3).form (Hf_bddBelow 3)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW_Hf.2⟩ := rfl
      rw [hHf', hHf_W, hψ₀_norm, one_pow, mul_one]
    rw [hform_eq]
    have hexp := coherent_boost_poly_expansion hm hε_sq hψ₀_norm
      (fun μ => pfVelocity hΛ e μ ψ₀_Hf)
      (fun μ => fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩) p θ
      (e := e) (S := S) (E₀ := E₀)
      (qf := ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀.1, (pfGroundState_mem_fiberFormDomain m Λ e hm hΛ).2⟩)
      (a_ω := (⟪(ψ₀ : Fock3), fieldOp (partITrialVecOmega ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_ω⟩⟫_ℂ).re)
      (ω_f := (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re)
    have hV0 : ∑ μ : Fin 3, ε μ * (⟪(ψ₀ : Fock3), pfVelocity hΛ e μ ψ₀_Hf⟫_ℂ).re = 0 :=
      Finset.sum_eq_zero fun μ _ => by rw [(paperII_lem_velocity_zero m Λ e hm hΛ).1 μ, Complex.zero_re, mul_zero]
    have hA0 : ∑ μ : Fin 3, ε μ *
        (⟪(ψ₀ : Fock3), fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩⟫_ℂ).re = 0 :=
      Finset.sum_eq_zero fun μ _ => by
        rw [(paperII_lem_amplitude_i m Λ e hm hΛ hk₁ ε μ).2, Complex.zero_re, mul_zero]
    dsimp only at hexp
    rw [hq0_eq, sub_self, zero_add, hV0, mul_zero, sub_zero, hA0, add_zero] at hexp
    change _ = p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L + θ ^ 2 * Q
    have hrew : θ * p / m * (2 * e * S) = 2 * θ * p * e * S / m := by ring
    rw [hrew] at hexp
    exact hexp
  -- Variational lower bound `E(p • ε) ≤ pfFiberForm (p • ε) (W_θ ψ₀)`
  have hvar : ∀ p θ : ℝ,
      fiberGroundEnergy m Λ e (p • ε) ≤
        (Statements.pfFiberForm m Λ e hm hΛ (p • ε)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ := by
    intro p θ
    have hW_norm : ‖weylOp ((θ : ℂ) • f) ψ₀.1‖ = 1 := by rw [(weylOp _).norm_map, hψ₀_norm]
    have hv := (pfRealFiberSystem hm hΛ e).energy_le_qForm (p • ε).ofLp
      (ψ := ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩) hW_norm
    have hq_eq : (pfRealFiberSystem hm hΛ e).toFiberFamily.qForm (p • ε).ofLp
        ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ =
        (Statements.pfFiberForm m Λ e hm hΛ (p • ε)).eval ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩ :=
      (statements_pfFiberForm_eval_eq_realFiberSystem hm hΛ e (p • ε)
        ⟨weylOp ((θ : ℂ) • f) ψ₀.1, hW θ⟩).symm
    have hEp : (pfRealFiberSystem hm hΛ e).E (p • ε).ofLp = fiberGroundEnergy m Λ e (p • ε) := by
      dsimp only [RealFiberSystem.E]
      rw [Statements.fiberGroundEnergy_eq_partI, pfFiberEnergy_eq hm hΛ (p • ε)]; rfl
    exact (hEp.symm.trans_le hv).trans_eq hq_eq
  -- Exact vanishing `L = 0` from `p = 0`: `0 ≤ θ * L + θ² * Q` for all `θ : ℝ`
  have hL0 : L = 0 := by
    have hnn : ∀ θ : ℝ, 0 ≤ θ * L + θ ^ 2 * Q := fun θ => by
      have hv := hvar 0 θ
      have hp := hpoly 0 θ
      simp only [zero_smul, zero_pow two_ne_zero, zero_div, mul_zero, zero_mul, sub_zero, zero_add] at hv hp
      linarith
    by_contra hne
    by_cases hQ0 : Q ≤ 0
    · have hbad := hnn (-1 / L)
      have hmul : (-1 / L) * L = -1 := by field_simp [hne]
      rw [hmul] at hbad
      nlinarith [sq_nonneg (-1 / L)]
    · push Not at hQ0
      have hbad := hnn (-L / (2 * Q))
      have hcalc : (-L / (2 * Q)) * L + (-L / (2 * Q)) ^ 2 * Q = -(L ^ 2 / (4 * Q)) := by
        field_simp [hQ0.ne']; ring
      rw [hcalc] at hbad
      have hpos : 0 < L ^ 2 / (4 * Q) := div_pos (sq_pos_of_ne_zero hne) (by positivity)
      linarith
  have hboost : ∀ p θ : ℝ, fiberGroundEnergy m Λ e (p • ε) - E₀ ≤
      p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ ^ 2 * Q := fun p θ => by
    have hv := hvar p θ
    have hp := hpoly p θ
    rw [hL0, mul_zero, add_zero] at hp
    linarith
  -- Exact `∑ ‖C μ‖² = ∑ ‖Φ(k_μ f) ψ₀‖² + 4 e² S²` decoupling by Lemma 5.2(i)
  have hC_dec : ∑ μ : Fin 3, ‖C μ‖ ^ 2 =
      (∑ μ : Fin 3, ‖fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2) +
        4 * e ^ 2 * S ^ 2 := by
    have hpt : ∀ μ : Fin 3, ‖C μ‖ ^ 2 =
        ‖fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2 +
          4 * e ^ 2 * S ^ 2 * (ε μ) ^ 2 := fun μ => by
      dsimp only [C]
      rw [@norm_add_sq ℂ Fock3, RCLike.re_to_complex, inner_smul_right, Complex.re_ofReal_mul,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ₀_norm, mul_one, sq_abs]
      have hconj : (⟪fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩, (ψ₀ : Fock3)⟫_ℂ).re = 0 := by
        rw [← inner_conj_symm, Complex.conj_re, (paperII_lem_amplitude_i m Λ e hm hΛ hk₁ ε μ).2,
          Complex.zero_re]
      rw [hconj]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hε_sq, mul_one]
  -- Positivity `0 < Q`: `Q ≥ Re ⟪f, ω f⟫ > 0`
  have hQ_pos : 0 < Q := by
    have hf_ω_pos : 0 < (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re :=
      partITrialVec_omega_inner_pos_gs hm hk₁ hK hε
    have hsum_nn : 0 ≤ (1 / (2 * m)) * ∑ μ : Fin 3, ‖C μ‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [Q]
    linarith
  -- Upper bound `Q ≤ S (1 + 2 e² S / m + partIRho e m k₁ K)` via `sum_norm_fieldOp_sq_le` + Lemma 5.2(iii)
  have hQ_le : Q ≤ S * (1 + 2 * (e ^ 2 * S / m) + partIRho e m k₁ K) := by
    obtain ⟨hcr_a, _, _, hamp_sq⟩ := paperII_lem_amplitude_iii m Λ e hm hΛ hk₁ hK hKΛ hε
    have hfield_le := sum_norm_fieldOp_sq_le
      (fun μ => partITrialVecK μ ε hm hk₁ (K := K)) hψ₀_norm hcr_K
    have hsqrt_a : Real.sqrt (∑ μ : Fin 3,
          ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2) ≤
        partIa e m K := by
      have heq : ∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2 =
          ∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_a μ⟩‖ ^ 2 := rfl
      rw [heq]
      exact (Real.sqrt_le_sqrt hamp_sq).trans_eq (Real.sqrt_sq (partIa_nonneg hm (hk₁.trans hK)))
    have hA_le : ∑ μ : Fin 3,
          ‖fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2 ≤
        (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε hm hk₁ (K := K)‖ ^ 2) +
          2 * partIa e m K) ^ 2 :=
      hfield_le.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hQ_mid := octahedral_Q_avg_le (e := e) (S := S)
      (ω_f := (⟪f, partITrialVecOmega ε hm hk₁ (K := K)⟫_ℂ).re)
      (Q_avg := Q)
      (A_norm_avg := ∑ μ : Fin 3, ‖fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨ψ₀.1, hcr_K μ⟩‖ ^ 2)
      hm
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sum_norm_sq_partITrialVecK_le hε hm hk₁ hK)
      (partIa_nonneg hm (hk₁.trans hK))
      (by
        have h := partITrialVec_energy_sum_eq hε hm hk₁ hK
        rw [one_div_mul_eq_div] at h
        exact h)
      (by dsimp only [Q]; rw [hC_dec])
      hA_le
    refine hQ_mid.trans_eq ?_
    have hS0 : partIS m k₁ K ≠ 0 := (partIS_pos hm hk₁ hK).ne'
    dsimp only [S]
    unfold partIRho
    field_simp [hm.ne', hS0]
    ring
  exact ⟨hpoly, hL0, hboost, hC_dec, hQ_pos, hQ_le⟩

end ConcreteWeylAndBoost

/-! ### 6. Corollary 3.2 Numerical Evaluation & Remark 3.4(i), (ii), (iii) -/

section ConcreteRemarksAndNumerics

/-- **Paper II, Corollary 3.2 numerical note (`part1_result.tex:47`)**:
at the physical fine-structure constant `α = 1 / 137.036`,
`0.3441 α / (1 + 0.2985 √α + 0.1252 α) ≥ 0.002446`. -/
theorem paperII_corollary_3_2_fine_structure_arith :
    (0.002446 : ℝ) ≤
      0.3441 * (1 / 137.036) /
        (1 + 0.2985 * Real.sqrt (1 / 137.036) + 0.1252 * (1 / 137.036)) := by
  have hsqrt : Real.sqrt (1 / 137.036 : ℝ) ≤ 0.08543 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hden_pos : 0 < 1 + 0.2985 * Real.sqrt (1 / 137.036 : ℝ) + 0.1252 * (1 / 137.036) := by
    positivity
  have hden_le : 1 + 0.2985 * Real.sqrt (1 / 137.036 : ℝ) + 0.1252 * (1 / 137.036) ≤
      1 + 0.2985 * 0.08543 + 0.1252 * (1 / 137.036) := by
    nlinarith
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- **Paper II, Corollary 3.2 at `α = 1 / 137.036` on concrete `Statements.h_ls`**:
when `Λ / m ≥ 1` and `e² / (4 π) = 1 / 137.036`, `h_ls(m, Λ, e) ≥ 1.002446`. -/
theorem paperII_corollary_3_2_fine_structure {m Λ e : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (hlam : 1 ≤ Λ / m) (hα : e ^ 2 / (4 * Real.pi) = 1 / 137.036) :
    ENNReal.ofReal 1.002446 ≤ Statements.h_ls m Λ e := by
  have hcor := paperII_corollary_3_2 (e := e) hm hΛ hlam
  rw [Statements.h_ls, show Statements.fiberGroundEnergy m Λ e = pfFiberEnergy m Λ e from
    funext (Statements.fiberGroundEnergy_eq_partI m Λ e)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hcor
  rw [hα]
  linarith [paperII_corollary_3_2_fine_structure_arith]

/-- **Paper II, Corollary 3.2 large-`α` saturation note (`part1_result.tex:47`)**:
as `α → ∞`, `1 + 0.3441 α / (1 + 0.2985 √α + 0.1252 α) → 1 + 0.3441 / 0.1252 ∈ (3.748, 3.749)`. -/
theorem paperII_corollary_3_2_large_alpha_limit :
    Tendsto (fun α : ℝ => 1 + 0.3441 * α / (1 + 0.2985 * Real.sqrt α + 0.1252 * α))
      atTop (𝓝 (1 + 0.3441 / 0.1252)) ∧
    (3.748 : ℝ) < 1 + 0.3441 / 0.1252 ∧
    (1 + 0.3441 / 0.1252 : ℝ) < 3.749 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hinv : Tendsto (fun α : ℝ => (1 : ℝ) / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv_sqrt : Tendsto (fun α : ℝ => (1 : ℝ) / Real.sqrt α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun x => by
      rw [← Real.sqrt_eq_rpow])
  have hden : Tendsto (fun α : ℝ => (1 : ℝ) / α + 0.2985 * (1 / Real.sqrt α) + 0.1252)
      atTop (𝓝 0.1252) := by
    have h := (hinv.add (hinv_sqrt.const_mul 0.2985)).add (tendsto_const_nhds (x := (0.1252 : ℝ)))
    simpa using h
  have hquot : Tendsto (fun α : ℝ => 1 + 0.3441 / ((1 : ℝ) / α + 0.2985 * (1 / Real.sqrt α) + 0.1252))
      atTop (𝓝 (1 + 0.3441 / 0.1252)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div hden (by norm_num))
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hsq : Real.sqrt α / α = 1 / Real.sqrt α := by
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
    rw [div_eq_div_iff hα.ne' hs.ne', one_mul, Real.mul_self_sqrt hα.le]
  have hden1 : 1 + 0.2985 * Real.sqrt α + 0.1252 * α ≠ 0 := by positivity
  have hden2 : (1 : ℝ) / α + 0.2985 * (1 / Real.sqrt α) + 0.1252 ≠ 0 := by positivity
  congr 1
  rw [div_eq_div_iff hden2 hden1]
  have hsq2 : 1 / Real.sqrt α * α = Real.sqrt α := by
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
    rw [one_div, inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hα.le]
  calc 0.3441 * (1 + 0.2985 * Real.sqrt α + 0.1252 * α)
      = 0.3441 * α * (1 / α + 0.2985 * (1 / Real.sqrt α) + 0.1252) := by
        rw [mul_add, mul_add, mul_add, mul_add]
        have h1 : 0.3441 * α * (1 / α) = 0.3441 := by field_simp [hα.ne']
        have h2 : 0.3441 * α * (0.2985 * (1 / Real.sqrt α)) = 0.3441 * (0.2985 * Real.sqrt α) := by
          calc 0.3441 * α * (0.2985 * (1 / Real.sqrt α))
              = 0.3441 * 0.2985 * (1 / Real.sqrt α * α) := by ring
            _ = 0.3441 * 0.2985 * Real.sqrt α := by rw [hsq2]
            _ = 0.3441 * (0.2985 * Real.sqrt α) := by ring
        rw [h1, h2]; ring
    _ = 0.3441 * α * ((1 : ℝ) / α + 0.2985 * (1 / Real.sqrt α) + 0.1252) := rfl

/-- **Paper II, Remark 3.4(i) (`rem:partI-values(i)`, ratio form)**:
for `α ≠ 0`, as `λ → 0⁺` with `K = Λ` (`σ = λ / 2`),
`2 x_Λ / ((4 α / (3 π)) λ) → 1`. -/
theorem paperII_remark_3_4_i_ratio {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun lam : ℝ => (2 * xK α (lam / 2)) / ((4 * α / (3 * π)) * lam))
      (𝓝[>] 0) (𝓝 1) := by
  have h1 := (partI_small_lambda_asymp α).div_const (4 * α / (3 * π))
  have hc : (4 * α / (3 * π)) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hα) (by positivity)
  rw [div_self hc] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  ring

/-- **Paper II, Remark 3.4(ii) parenthetical saturation remark (`part1_result.tex:74`)**:
for every fixed `σ > 0`:
1. `2 x_K / (1 + ρ_K) ≤ x_K / t_K = x_K(1, σ) / t_K(1, σ)` for all `α > 0`,
2. `partIBound α σ → 1 + xK 1 σ / tK 1 σ` as `α → ∞`. -/
theorem paperII_remark_3_4_ii_fixed_band_saturation {σ : ℝ} (hσ : 0 < σ) :
    (∀ α : ℝ, 0 < α →
      2 * xK α σ / (1 + ρK α σ) ≤ xK α σ / tK α σ ∧
      xK α σ / tK α σ = xK 1 σ / tK 1 σ) ∧
    Tendsto (fun α : ℝ => partIBound α σ) atTop (𝓝 (1 + xK 1 σ / tK 1 σ)) := by
  have hL_pos : 0 < Lfun σ := by
    rw [← integral_Lfun hσ]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_Lintegrand hσ.le) (fun t ht => Real.sqrt_pos.2 (div_pos ht.1 (by linarith [ht.1]))) hσ
  have ht1_pos : 0 < tK 1 σ := by
    unfold tK
    have hlog : 0 < log (1 + σ) := Real.log_pos (by linarith)
    positivity
  have hq_nn : 0 ≤ qK σ := by
    unfold qK
    have hlog_pos : 0 < log (1 + σ) := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + σ)⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have h2 : (1 + σ)⁻¹ - 1 = -(σ / (1 + σ)) := by field_simp [(by linarith : 1 + σ ≠ 0)]; ring
    have hsub : 0 ≤ log (1 + σ) - σ / (1 + σ) := by linarith
    positivity
  constructor
  · intro α hα
    have ht_pos : 0 < tK α σ := by rw [tK_eq]; exact mul_pos hα ht1_pos
    have hx_nn : 0 ≤ xK α σ := by
      unfold xK; have := Real.log_pos (by linarith : 1 < 1 + σ); positivity
    have hden_ge : 2 * tK α σ ≤ 1 + ρK α σ := by
      unfold ρK
      have := Real.sqrt_nonneg (qK σ * tK α σ)
      linarith
    refine ⟨?_, ?_⟩
    · calc 2 * xK α σ / (1 + ρK α σ)
          ≤ 2 * xK α σ / (2 * tK α σ) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_ge
        _ = xK α σ / tK α σ := by field_simp [ht_pos.ne']
    · rw [xK_eq α σ, tK_eq α σ]; field_simp [hα.ne', ht1_pos.ne']
  · have hinv : Tendsto (fun α : ℝ => (1 : ℝ) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv_sqrt : Tendsto (fun α : ℝ => (1 : ℝ) / Real.sqrt α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun x => by
        rw [← Real.sqrt_eq_rpow])
    have hden : Tendsto (fun α : ℝ =>
        (1 : ℝ) / α + 2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α) + 2 * tK 1 σ)
        atTop (𝓝 (2 * tK 1 σ)) := by
      have h := (hinv.add (hinv_sqrt.const_mul (2 * Real.sqrt (qK σ * tK 1 σ)))).add
        (tendsto_const_nhds (x := 2 * tK 1 σ))
      simpa using h
    have hlim : Tendsto (fun α : ℝ =>
        1 + (2 * xK 1 σ) / ((1 : ℝ) / α + 2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α) + 2 * tK 1 σ))
        atTop (𝓝 (1 + 2 * xK 1 σ / (2 * tK 1 σ))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div hden (by positivity))
    have hsimp : 1 + 2 * xK 1 σ / (2 * tK 1 σ) = 1 + xK 1 σ / tK 1 σ := by
      congr 1; field_simp [ht1_pos.ne']
    rw [hsimp] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    unfold partIBound ρK
    rw [xK_eq α σ, tK_eq α σ]
    have hsq_split : Real.sqrt (qK σ * (α * tK 1 σ)) = Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α := by
      rw [show qK σ * (α * tK 1 σ) = (qK σ * tK 1 σ) * α by ring, Real.sqrt_mul (by positivity)]
    rw [hsq_split]
    have hden1 : 1 + (2 * (Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α) + 2 * (α * tK 1 σ)) ≠ 0 := by
      positivity
    have hden2 : (1 : ℝ) / α + 2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α) + 2 * tK 1 σ ≠ 0 := by
      positivity
    congr 1
    rw [div_eq_div_iff hden2 hden1]
    have hsq2 : 1 / Real.sqrt α * α = Real.sqrt α := by
      have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
      rw [one_div, inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hα.le]
    calc 2 * xK 1 σ * (1 + (2 * (Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α) + 2 * (α * tK 1 σ)))
        = 2 * (α * xK 1 σ) * ((1 : ℝ) / α + 2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α) + 2 * tK 1 σ) := by
          have h1 : 2 * (α * xK 1 σ) * ((1 : ℝ) / α) = 2 * xK 1 σ := by field_simp [hα.ne']
          have h2 : 2 * (α * xK 1 σ) * (2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α)) =
              2 * xK 1 σ * (2 * (Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α)) := by
            calc 2 * (α * xK 1 σ) * (2 * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α))
                = 4 * xK 1 σ * Real.sqrt (qK σ * tK 1 σ) * (1 / Real.sqrt α * α) := by ring
              _ = 4 * xK 1 σ * Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α := by rw [hsq2]
              _ = 2 * xK 1 σ * (2 * (Real.sqrt (qK σ * tK 1 σ) * Real.sqrt α)) := by ring
          conv_rhs => rw [mul_add, mul_add, h1, h2]
          ring

/-- **Paper II, Remark 3.4(ii) optimality note (`part1_result.tex:74`)**:
for all `u > 0`, `√u / (1 + 2 u) ≤ 1 / (2 √2)`, with equality at `u = 1 / 2`. -/
theorem paperII_remark_3_4_ii_optimal_u :
    (∀ u : ℝ, 0 < u → Real.sqrt u / (1 + 2 * u) ≤ 1 / (2 * Real.sqrt 2)) ∧
    Real.sqrt (1 / 2 : ℝ) / (1 + 2 * (1 / 2)) = 1 / (2 * Real.sqrt 2) := by
  constructor
  · intro u hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 0 ≤ (1 - Real.sqrt (2 * u)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt u * Real.sqrt 2 = Real.sqrt (2 * u) := by
      rw [← Real.sqrt_mul hu.le, mul_comm]
    have h2u : Real.sqrt (2 * u) ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
    nlinarith
  · have h2 : (1 + 2 * (1 / 2 : ℝ)) = 2 := by norm_num
    rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

/-- Helper: `Lfun σ / σ → 1` as `σ → ∞`. -/
lemma tendsto_Lfun_div_self_atTop :
    Tendsto (fun σ : ℝ => Lfun σ / σ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun σ : ℝ => Real.sqrt (1 + 1 / σ)) atTop (𝓝 1) := by
    have harg : Tendsto (fun σ : ℝ => 1 + (1 : ℝ) / σ) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp harg
    simpa [Function.comp_def] using hcomp
  have h2 : Tendsto (fun σ : ℝ => Real.arsinh (Real.sqrt σ) / σ) atTop (𝓝 0) := by
    have hup : Tendsto (fun σ : ℝ => (log 3 + Real.sqrt σ) / σ) atTop (𝓝 0) := by
      have ha : Tendsto (fun σ : ℝ => log 3 / σ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hb : Tendsto (fun σ : ℝ => (1 : ℝ) / Real.sqrt σ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun x => by
            rw [← Real.sqrt_eq_rpow])
      refine (by simpa using ha.add hb : Tendsto (fun σ : ℝ => log 3 / σ + 1 / Real.sqrt σ) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      have hsq : Real.sqrt σ / σ = 1 / Real.sqrt σ := by
        have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
        rw [div_eq_div_iff hσ.ne' hs.ne', one_mul, Real.mul_self_sqrt hσ.le]
      rw [add_div, hsq]
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
      have hars : 0 ≤ Real.arsinh (Real.sqrt σ) := by
        rw [Real.arsinh]
        refine Real.log_nonneg ?_
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + Real.sqrt σ ^ 2) := by
          rw [Real.sq_sqrt (by linarith)]; exact Real.le_sqrt_of_sq_le (by linarith)
        linarith [Real.sqrt_nonneg σ]
      exact div_nonneg hars (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
      have hσ0 : 0 < σ := by linarith
      have hs0 : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ0
      have hars_le : Real.arsinh (Real.sqrt σ) ≤ log 3 + Real.sqrt σ := by
        rw [Real.arsinh, Real.sq_sqrt hσ0.le]
        have hsum : Real.sqrt σ + Real.sqrt (1 + σ) ≤ 3 * Real.sqrt σ := by
          have hle : Real.sqrt (1 + σ) ≤ 2 * Real.sqrt σ := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hσ0.le]
            linarith
          linarith
        have hlog1 : log (Real.sqrt σ + Real.sqrt (1 + σ)) ≤ log (3 * Real.sqrt σ) :=
          Real.log_le_log (by positivity) hsum
        rw [Real.log_mul (by norm_num) hs0.ne'] at hlog1
        have hlog2 : log (Real.sqrt σ) ≤ Real.sqrt σ := by
          linarith [Real.log_le_sub_one_of_pos hs0]
        linarith
      exact div_le_div_of_nonneg_right hars_le hσ0.le
  refine (by simpa using h1.sub h2 : Tendsto (fun σ : ℝ =>
      Real.sqrt (1 + 1 / σ) - Real.arsinh (Real.sqrt σ) / σ) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  unfold Lfun
  rw [sub_div]
  congr 1
  have hsq : Real.sqrt (σ * (1 + σ)) / σ = Real.sqrt (1 + 1 / σ) := by
    have hL : 0 ≤ Real.sqrt (σ * (1 + σ)) / σ := by positivity
    have hR : 0 ≤ Real.sqrt (1 + 1 / σ) := Real.sqrt_nonneg _
    have hsq_eq : (Real.sqrt (σ * (1 + σ)) / σ) ^ 2 = (Real.sqrt (1 + 1 / σ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hσ.ne']
      ring
    nlinarith
  exact hsq.symm

/-- Helper: `log (1 + σ) / σ → 0` as `σ → ∞`. -/
lemma tendsto_log_one_add_div_self_atTop :
    Tendsto (fun σ : ℝ => log (1 + σ) / σ) atTop (𝓝 0) := by
  have hup : Tendsto (fun σ : ℝ => 2 * Real.sqrt (1 / σ ^ 2 + 1 / σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ => (1 : ℝ) / σ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h2 : Tendsto (fun σ : ℝ => (1 : ℝ) / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := ((Real.continuous_sqrt.tendsto 0).comp (by simpa using h1.add h2)).const_mul 2
    simpa using h
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact div_nonneg (Real.log_nonneg (by linarith)) hσ.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hlog : log (1 + σ) ≤ 2 * Real.sqrt (1 + σ) := by
      have hsq : (Real.sqrt (1 + σ)) ^ 2 = 1 + σ := Real.sq_sqrt (by positivity)
      have h1 : log (1 + σ) = 2 * log (Real.sqrt (1 + σ)) := by
        rw [← hsq, Real.log_pow]; norm_num
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < 1 + σ))
      linarith
    have hrew : 2 * Real.sqrt (1 + σ) / σ = 2 * Real.sqrt (1 / σ ^ 2 + 1 / σ) := by
      have hsq_eq : (Real.sqrt (1 + σ) / σ) ^ 2 = (Real.sqrt (1 / σ ^ 2 + 1 / σ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hσ.ne']
      have hL : 0 ≤ Real.sqrt (1 + σ) / σ := by positivity
      have hR : 0 ≤ Real.sqrt (1 / σ ^ 2 + 1 / σ) := Real.sqrt_nonneg _
      have heq : Real.sqrt (1 + σ) / σ = Real.sqrt (1 / σ ^ 2 + 1 / σ) := by nlinarith
      rw [mul_div_assoc, heq]
    calc log (1 + σ) / σ ≤ 2 * Real.sqrt (1 + σ) / σ := div_le_div_of_nonneg_right hlog hσ.le
      _ = 2 * Real.sqrt (1 / σ ^ 2 + 1 / σ) := hrew

/-- **Paper II, Remark 3.4(iii) (`rem:partI-values(iii)`, exact `t_Λ` growth rate)**:
for every `α ≠ 0`, taking `K = Λ` (`σ = λ / 2`), `t_Λ` grows like `(3 π / 64) α λ² / log λ`:
1. `tK α (lam / 2) / (α * lam ^ 2 / log (1 + lam / 2)) → 3 π / 64` as `lam → ∞`,
2. `tK α (lam / 2) / (α * lam ^ 2 / log lam) → 3 π / 64` as `lam → ∞`. -/
theorem paperII_remark_3_4_iii_tLambda_asymp {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun lam : ℝ => tK α (lam / 2) / (α * lam ^ 2 / log (1 + lam / 2)))
      atTop (𝓝 (3 * π / 64)) ∧
    Tendsto (fun lam : ℝ => tK α (lam / 2) / (α * lam ^ 2 / log lam))
      atTop (𝓝 (3 * π / 64)) := by
  have hhalf : Tendsto (fun lam : ℝ => lam / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hL : Tendsto (fun lam : ℝ => Lfun (lam / 2) / (lam / 2)) atTop (𝓝 1) :=
    tendsto_Lfun_div_self_atTop.comp hhalf
  have h1 : Tendsto (fun lam : ℝ => tK α (lam / 2) / (α * lam ^ 2 / log (1 + lam / 2)))
      atTop (𝓝 (3 * π / 64)) := by
    have hsq := (hL.pow 2).const_mul (3 * π / 64)
    rw [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlog : log (1 + lam / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold tK
    set L1 := log (1 + lam / 2)
    set F1 := Lfun (lam / 2)
    field_simp [hα, hlam.ne', hlog]
    ring
  have hlog_ratio : Tendsto (fun lam : ℝ => log lam / log (1 + lam / 2)) atTop (𝓝 1) := by
    have hinv_ratio : Tendsto (fun lam : ℝ => log (1 + lam / 2) / log lam) atTop (𝓝 1) := by
      have harg : Tendsto (fun lam : ℝ => (1 : ℝ) / lam + (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
          (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      have hlog_arg : Tendsto (fun lam : ℝ => log (1 / lam + 1 / 2)) atTop (𝓝 (log (1 / 2))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp harg
      have hquot : Tendsto (fun lam : ℝ => 1 + log (1 / lam + 1 / 2) / log lam) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (hlog_arg.div_atTop Real.tendsto_log_atTop)
      refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
      have hlog0 : log lam ≠ 0 := (Real.log_pos hlam).ne'
      have hmul : 1 + lam / 2 = lam * (1 / lam + 1 / 2) := by field_simp [hlam.ne']
      rw [hmul, Real.log_mul (by linarith) (by positivity), add_div, div_self hlog0]
    simpa using hinv_ratio.inv₀ one_ne_zero
  have h2 : Tendsto (fun lam : ℝ => tK α (lam / 2) / (α * lam ^ 2 / log lam))
      atTop (𝓝 (3 * π / 64)) := by
    have hprod := h1.mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    have hlog1 : log (1 + lam / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog2 : log lam ≠ 0 := (Real.log_pos hlam).ne'
    set L1 := log (1 + lam / 2)
    set L2 := log lam
    set T1 := tK α (lam / 2)
    field_simp [hα, hlam.ne', hlog1, hlog2]
  exact ⟨h1, h2⟩

/-- **Paper II, Remark 3.4(iii) deterioration of the `K = Λ` bound as `λ → ∞` (`part1_result.tex:76`)**:
for any fixed `α > 0`, as `λ → ∞`, `2 x_Λ / (1 + ρ_Λ) → 0` (i.e. `partIBound α (λ / 2) → 1`). -/
theorem paperII_remark_3_4_iii_bound_vanishes {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ => 2 * xK α (lam / 2) / (1 + ρK α (lam / 2))) atTop (𝓝 0) ∧
    Tendsto (fun lam : ℝ => partIBound α (lam / 2)) atTop (𝓝 1) := by
  have hhalf : Tendsto (fun lam : ℝ => lam / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hlog : Tendsto (fun lam : ℝ => log (1 + lam / 2) / (lam / 2)) atTop (𝓝 0) :=
    tendsto_log_one_add_div_self_atTop.comp hhalf
  have hL : Tendsto (fun lam : ℝ => Lfun (lam / 2) / (lam / 2)) atTop (𝓝 1) :=
    tendsto_Lfun_div_self_atTop.comp hhalf
  have hquot : Tendsto (fun lam : ℝ => xK α (lam / 2) / tK α (lam / 2)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun lam : ℝ =>
        (64 / (9 * π ^ 2)) * ((log (1 + lam / 2) / (lam / 2)) / (Lfun (lam / 2) / (lam / 2))) ^ 2)
        atTop (𝓝 0) := by
      have h := ((hlog.div hL one_ne_zero).pow 2).const_mul (64 / (9 * π ^ 2))
      simpa using h
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hσ : 0 < lam / 2 := by linarith
    have hLpos : 0 < Lfun (lam / 2) := by
      rw [← integral_Lfun hσ]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_Lintegrand hσ.le)
        (fun t ht => Real.sqrt_pos.2 (div_pos ht.1 (by linarith [ht.1]))) hσ
    have hlog_pos : 0 < log (1 + lam / 2) := Real.log_pos (by linarith)
    unfold xK tK
    field_simp [hα.ne', hlam.ne', hLpos.ne', hlog_pos.ne', Real.pi_pos.ne']
    ring
  have hvan : Tendsto (fun lam : ℝ => 2 * xK α (lam / 2) / (1 + ρK α (lam / 2))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hquot
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hσ : 0 < lam / 2 := by linarith
      have hx : 0 ≤ xK α (lam / 2) := by
        unfold xK; have := Real.log_pos (by linarith : 1 < 1 + lam / 2); positivity
      have hρ := ρK_nonneg hα.le hσ
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact ((paperII_remark_3_4_ii_fixed_band_saturation (by linarith : 0 < lam / 2)).1 α hα).1
  refine ⟨hvan, ?_⟩
  unfold partIBound
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hvan

end ConcreteRemarksAndNumerics

end PauliFierzUV.PaperII.PartI

