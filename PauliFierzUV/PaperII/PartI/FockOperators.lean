import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.PaperII.PartI.PhotonTrialVectors
import PauliFierzUV.PaperII.PartI.CoherentBoost

/-!
# Paper II, Part I: Concrete Fock-Space Operators, Relative Bounds, Weyl Shifts, and Symmetries

This module develops the concrete bosonic Fock-space operator layer for Paper II
(`arXiv:2610.34125`, Sections 2.2, 5, and Appendix A) on `FockSpace (TransversePhotonSpace 3)`
using `Foundations.Fock.SecondQuant`, `PaperII.PartI.PhotonTrialVectors`, and
`PaperII.PartI.CoherentBoost`:

1. **Bounded transverse multiplication operators & momentum-energy domination**:
   - `transverseBoundedMultOp`: bounded real multiplication operators on `TransversePhotonSpace 3`
     with exact self-adjointness, multiplicativity, additivity, and cutoff convergence.
   - `norm_dGammaSectorBounded_sub_le_add`: elementary tensor-product inequality
     `‖dΓ_n(A² - B²) u‖ ≤ ‖dΓ_n(A² + B²) u‖` for commuting bounded self-adjoint `A, B`.
   - `Hf_domain_le_Pf_domain` and `norm_Pf_le_norm_Hf`:
     `D(H_f) ≤ D(P_{f,μ})` and `‖P_{f,μ} ψ‖ ≤ ‖H_f ψ‖` for EVERY `ψ ∈ D(H_f)`.
2. **Fact A.4 (`fact:rel-bound`, Appendix A) on `Q(H_f)` and `D(H_f)`**:
   - Sharp energy-relative bounds for `a(f)`, `a*(f)`, and `Φ(f)` on `Q(H_f)` for any
     `f, g : TransversePhotonSpace 3` with `‖f(k)‖ ≤ √‖k‖ · ‖g(k)‖` a.e.
   - Explicit `f / √ω` witnesses for `pfCouplingVec Λ μ`, `partITrialVec`, `partITrialVecK`,
     and `partITrialVecOmega`.
3. **Concrete Lemma 5.3 (`lem:weyl`, Section 5.3)**:
   - `lem_weyl_Hf_form`: exact quadratic form shift of `H_f` on ALL `ψ ∈ Q(H_f)`.
   - `Pf_weylOp_of_Hf_domain` and `lem_weyl_Pf_partI`: exact momentum shift
     `P_{f,μ} (W(θ f_ε) ψ) = W(θ f_ε) (P_{f,μ} ψ + θ Φ(k_μ f_ε) ψ)` on ALL `ψ ∈ D(H_f)`.
   - `lem_weyl_vectorPotential` and `lem_weyl_velocity_partI`: exact velocity shift
     `V_μ (W(θ f_ε) ψ) = W(θ f_ε) (V_μ ψ + θ (Φ(k_μ f_ε) ψ + 2 e ε_μ S ψ))` on ALL `ψ ∈ D(H_f)`.
4. **Concrete Symmetries — Lemma 5.1 (`lem:rotation`), Lemma 2.3 (`lem:scaling`), and charge sign**:
   - `fieldOp_rotUnitary_pfCouplingVec`, `Pf_rotUnitary_on_Hf_domain`, `velocity_rotUnitary_on_Hf_domain`,
     and `fiberForm_rotUnitary_eq`: exact `O(3)` covariance `q_P(Γ(U_R) ψ) = q_{R⁻¹ P}(ψ)` on `D(H_f)`.
   - `fieldOp_dilateUnitary_pfCouplingVec`, `velocity_dilateUnitary_on_Hf_domain`, and
     `fiberForm_dilateUnitary_eq`: exact dilation scaling
     `q_{P, m, Λ, e}(Γ(D_a)⁻¹ ψ) = a • q_{P / a, m / a, Λ / a, e}(ψ)` on `D(H_f)`.
   - `fiberForm_charge_neg_eq`: exact charge-sign invariance under photon-number parity `Γ(-1)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal Matrix

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

/-- Abbreviations for the 3D transverse one-photon space and its bosonic Fock space. -/
abbrev Phot3 := TransversePhotonSpace 3
abbrev Fock3 := FockSpace Phot3

/-! ### 0. Helper Lemmas for Unbounded Operator Domains and Creation/Field Linearity -/

section Helpers

private lemma mem_domain_of_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    {A B : H →ₗ.[ℂ] H} (h : A = B) {x : H} (hx : x ∈ A.domain) : x ∈ B.domain :=
  h ▸ hx

private lemma linearPMap_eq_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    {A B : H →ₗ.[ℂ] H} (h : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma sa_conjUnitary_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (T : SelfAdjointOperator H) (x : T.toPMap.domain) :
    (SelfAdjointOperator.conjUnitary U T).toPMap
      ⟨U x.1, conjUnitary_mem U T.toPMap x.2⟩ = U (T.toPMap x) :=
  conjUnitary_apply U T.toPMap x

private lemma fock_summable_norm_sq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (ψ : FockSpace ℌ) : Summable fun n : ℕ => ‖ψ n‖ ^ 2 := by
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  exact ((lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
    fun n => by rw [hr, Real.rpow_two]

private lemma createDomain_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} {ψ : FockSpace ℌ} (h1 : ψ ∈ createDomain f₁) (h2 : ψ ∈ createDomain f₂) :
    ψ ∈ createDomain (f₁ + f₂) := by
  rw [mem_createDomain_iff] at h1 h2 ⊢
  have heq : (fun n : ℕ => annihilateSector n (f₁ + f₂) (ψ (n + 1))) =
      (fun n : ℕ => annihilateSector n f₁ (ψ (n + 1))) +
      (fun n : ℕ => annihilateSector n f₂ (ψ (n + 1))) := by
    funext n; simp [annihilateSector_add]
  rw [heq]
  exact h1.add h2

private lemma createDomain_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (c : ℂ) {f : ℌ} {ψ : FockSpace ℌ} (h : ψ ∈ createDomain f) :
    ψ ∈ createDomain (c • f) := by
  rw [mem_createDomain_iff] at h ⊢
  have heq : (fun n : ℕ => annihilateSector n (c • f) (ψ (n + 1))) =
      (starRingEnd ℂ c) • (fun n : ℕ => annihilateSector n f (ψ (n + 1))) := by
    funext n; simp [annihilateSector_smul]
  rw [heq]
  exact h.const_smul (starRingEnd ℂ c)

private lemma create_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} {ψ : FockSpace ℌ} (h1 : ψ ∈ createDomain f₁) (h2 : ψ ∈ createDomain f₂) :
    create (f₁ + f₂) ⟨ψ, createDomain_add h1 h2⟩ = create f₁ ⟨ψ, h1⟩ + create f₂ ⟨ψ, h2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_add, Pi.add_apply]
  cases n with
  | zero => change (0 : SymHilbert 0 ℌ) = 0 + 0; simp
  | succ k =>
    change createSector k (f₁ + f₂) (ψ k) = createSector k f₁ (ψ k) + createSector k f₂ (ψ k)
    simp [createSector_add]

private lemma annihilate_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} {ψ : FockSpace ℌ} (h1 : ψ ∈ createDomain f₁) (h2 : ψ ∈ createDomain f₂) :
    annihilate (f₁ + f₂) ⟨ψ, createDomain_add h1 h2⟩ =
      annihilate f₁ ⟨ψ, h1⟩ + annihilate f₂ ⟨ψ, h2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_add, Pi.add_apply]
  change annihilateSector n (f₁ + f₂) (ψ (n + 1)) =
    annihilateSector n f₁ (ψ (n + 1)) + annihilateSector n f₂ (ψ (n + 1))
  simp [annihilateSector_add]

private lemma fieldOp_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f₁ f₂ : ℌ} {ψ : FockSpace ℌ} (h1 : ψ ∈ createDomain f₁) (h2 : ψ ∈ createDomain f₂) :
    fieldOp (f₁ + f₂) ⟨ψ, createDomain_add h1 h2⟩ =
      fieldOp f₁ ⟨ψ, h1⟩ + fieldOp f₂ ⟨ψ, h2⟩ := by
  change create (f₁ + f₂) ⟨ψ, createDomain_add h1 h2⟩ +
      annihilate (f₁ + f₂) ⟨ψ, createDomain_add h1 h2⟩ =
    (create f₁ ⟨ψ, h1⟩ + annihilate f₁ ⟨ψ, h1⟩) + (create f₂ ⟨ψ, h2⟩ + annihilate f₂ ⟨ψ, h2⟩)
  rw [create_add h1 h2, annihilate_add h1 h2]
  abel

private lemma create_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (c : ℂ) {f : ℌ} (ψ : createDomain f) :
    create (c • f) ⟨ψ.1, createDomain_smul c ψ.2⟩ = c • create f ψ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  cases n with
  | zero => change (0 : SymHilbert 0 ℌ) = c • (0 : SymHilbert 0 ℌ); simp
  | succ k =>
    change createSector k (c • f) (ψ.1 k) = c • createSector k f (ψ.1 k)
    simp [createSector_smul]

private lemma annihilate_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (c : ℂ) {f : ℌ} (ψ : createDomain f) :
    annihilate (c • f) ⟨ψ.1, createDomain_smul c ψ.2⟩ = (starRingEnd ℂ c) • annihilate f ψ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  change annihilateSector n (c • f) (ψ.1 (n + 1)) =
    (starRingEnd ℂ c) • annihilateSector n f (ψ.1 (n + 1))
  simp [annihilateSector_smul]

private lemma fieldOp_smul_real {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (r : ℝ) (f : ℌ) (ψ : createDomain f) :
    fieldOp ((r : ℂ) • f) ⟨ψ.1, createDomain_smul (r : ℂ) ψ.2⟩ = (r : ℂ) • fieldOp f ψ := by
  change create ((r : ℂ) • f) ⟨ψ.1, createDomain_smul (r : ℂ) ψ.2⟩ +
      annihilate ((r : ℂ) • f) ⟨ψ.1, createDomain_smul (r : ℂ) ψ.2⟩ =
    (r : ℂ) • (create f ψ + annihilate f ψ)
  rw [create_smul (r : ℂ) ψ, annihilate_smul (r : ℂ) ψ, Complex.conj_ofReal, smul_add]

private lemma annihilate_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f g : ℌ} (h : f = g) {ψ : FockSpace ℌ} (hf : ψ ∈ createDomain f) (hg : ψ ∈ createDomain g) :
    annihilate f ⟨ψ, hf⟩ = annihilate g ⟨ψ, hg⟩ := by
  subst h; rfl

private lemma fieldOp_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f g : ℌ} (h : f = g) {ψ : FockSpace ℌ} (hf : ψ ∈ createDomain f) (hg : ψ ∈ createDomain g) :
    fieldOp f ⟨ψ, hf⟩ = fieldOp g ⟨ψ, hg⟩ := by
  subst h; rfl

private lemma create_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {f g : ℌ} (h : f = g) {ψ : FockSpace ℌ} (hf : ψ ∈ createDomain f) (hg : ψ ∈ createDomain g) :
    create f ⟨ψ, hf⟩ = create g ⟨ψ, hg⟩ := by
  subst h; rfl

end Helpers

/-! ### 1. Bounded Transverse Multiplication Operators and `‖P_{f,μ} ψ‖ ≤ ‖H_f ψ‖` -/

section MomentumEnergyDomination

private lemma memLp_bounded_real_mul {m : Vec3 → ℝ} (hm : Measurable m) {M : ℝ}
    (hM : ∀ k : Vec3, |m k| ≤ M) (f : Phot3) :
    MemLp (fun k : Vec3 => (m k : ℂ) • f.toLp k) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => (m k : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  refine ((Lp.memLp f.toLp).const_smul (M : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
  have hM0 : 0 ≤ M := (abs_nonneg (m k)).trans (hM k)
  rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hM0]
  exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)

/-- Bounded real multiplication operator `f ↦ (k ↦ m(k) f(k))` on `TransversePhotonSpace 3`. -/
def transverseBoundedMultOp {m : Vec3 → ℝ} (hm : Measurable m) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : Vec3, |m k| ≤ M) : Phot3 →L[ℂ] Phot3 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨(memLp_bounded_real_mul hm hM f).toLp (fun k => (m k : ℂ) • f.toLp k), by
          change ∀ᵐ k ∂(volume : Measure Vec3), ∑ μ : Fin 3,
            (k μ : ℂ) * ((memLp_bounded_real_mul hm hM f).toLp _ k) μ = 0
          filter_upwards [(memLp_bounded_real_mul hm hM f).coeFn_toLp, f.2] with k hk htr
          change ∑ μ : Fin 3, (k μ : ℂ) * (f.toLp k) μ = 0 at htr
          rw [hk]
          have hpull : ∑ μ : Fin 3, (k μ : ℂ) * ((m k : ℂ) • f.toLp k) μ =
              (m k : ℂ) * ∑ μ : Fin 3, (k μ : ℂ) * f.toLp k μ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
          rw [hpull, htr, mul_zero]⟩
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_bounded_real_mul hm hM (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bounded_real_mul hm hM f).toLp _)
            ((memLp_bounded_real_mul hm hM g).toLp _),
          (memLp_bounded_real_mul hm hM f).coeFn_toLp,
          (memLp_bounded_real_mul hm hM g).coeFn_toLp,
          Lp.coeFn_add f.toLp g.toLp] with k h1 h2 h3 h4 h5
        change ((memLp_bounded_real_mul hm hM (f + g)).toLp _) k =
          ((memLp_bounded_real_mul hm hM f).toLp _ + (memLp_bounded_real_mul hm hM g).toLp _) k
        rw [h1, h2, Pi.add_apply, h3, h4]
        change (m k : ℂ) • (f.toLp + g.toLp) k = _
        rw [h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_bounded_real_mul hm hM (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bounded_real_mul hm hM f).toLp _),
          (memLp_bounded_real_mul hm hM f).coeFn_toLp,
          Lp.coeFn_smul c f.toLp] with k h1 h2 h3 h4
        rw [RingHom.id_apply]
        change ((memLp_bounded_real_mul hm hM (c • f)).toLp _) k =
          (c • (memLp_bounded_real_mul hm hM f).toLp _) k
        rw [h1, h2, Pi.smul_apply, h3]
        change (m k : ℂ) • (c • f.toLp) k = _
        rw [h4, Pi.smul_apply, smul_comm] }
    M (fun f => by
      change ‖(memLp_bounded_real_mul hm hM f).toLp (fun k => (m k : ℂ) • f.toLp k)‖ ≤ M * ‖f.toLp‖
      rw [Lp.norm_def, Lp.norm_def]
      have hnormM : ‖(M : ℂ)‖ₑ = ENNReal.ofReal M := by
        simp [enorm, Complex.nnnorm_real, Real.nnnorm_of_nonneg hM0, ENNReal.ofReal_eq_coe_nnreal hM0]
      have heq : ENNReal.ofReal M * eLpNorm f.toLp 2 volume =
          eLpNorm (fun k : Vec3 => (M : ℂ) • f.toLp k) 2 volume := by
        have hfn : (fun k : Vec3 => (M : ℂ) • f.toLp k) = (M : ℂ) • (f.toLp : Vec3 → Vec3C) := rfl
        rw [hfn, eLpNorm_const_smul, hnormM]
      have hel : eLpNorm ((memLp_bounded_real_mul hm hM f).toLp (fun k => (m k : ℂ) • f.toLp k)) 2 volume ≤
          ENNReal.ofReal M * eLpNorm f.toLp 2 volume := by
        rw [eLpNorm_congr_ae (memLp_bounded_real_mul hm hM f).coeFn_toLp, heq]
        exact eLpNorm_mono_ae (memLp_bounded_real_mul hm hM f).aestronglyMeasurable
          (Eventually.of_forall fun k => by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
      calc (eLpNorm ((memLp_bounded_real_mul hm hM f).toLp (fun k => (m k : ℂ) • f.toLp k)) 2 volume).toReal
          ≤ (ENNReal.ofReal M * eLpNorm f.toLp 2 volume).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f.toLp).eLpNorm_ne_top) hel
        _ = M * (eLpNorm f.toLp 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0])

lemma transverseBoundedMultOp_coeFn_ae {m : Vec3 → ℝ} (hm : Measurable m) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : Vec3, |m k| ≤ M) (f : Phot3) :
    ((transverseBoundedMultOp hm hM0 hM f).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => (m k : ℂ) • f.toLp k :=
  (memLp_bounded_real_mul hm hM f).coeFn_toLp

lemma transverseBoundedMultOp_adjoint {m : Vec3 → ℝ} (hm : Measurable m) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : Vec3, |m k| ≤ M) :
    ContinuousLinearMap.adjoint (transverseBoundedMultOp hm hM0 hM) =
      transverseBoundedMultOp hm hM0 hM := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  change ⟪(transverseBoundedMultOp hm hM0 hM f).toLp, g.toLp⟫_ℂ =
    ⟪f.toLp, (transverseBoundedMultOp hm hM0 hM g).toLp⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [transverseBoundedMultOp_coeFn_ae hm hM0 hM f,
    transverseBoundedMultOp_coeFn_ae hm hM0 hM g] with k hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

lemma transverseBoundedMultOp_comp {m₁ m₂ : Vec3 → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ k, |m₁ k| ≤ M₁) (hM₂ : ∀ k, |m₂ k| ≤ M₂) :
    (transverseBoundedMultOp hm₁ hM₁0 hM₁).comp (transverseBoundedMultOp hm₂ hM₂0 hM₂) =
      transverseBoundedMultOp (hm₁.mul hm₂) (mul_nonneg hM₁0 hM₂0)
        (fun k => by rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hM₁ k) (hM₂ k) (abs_nonneg _) hM₁0) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseBoundedMultOp_coeFn_ae hm₁ hM₁0 hM₁
      (transverseBoundedMultOp hm₂ hM₂0 hM₂ f),
    transverseBoundedMultOp_coeFn_ae hm₂ hM₂0 hM₂ f,
    transverseBoundedMultOp_coeFn_ae (hm₁.mul hm₂) (mul_nonneg hM₁0 hM₂0)
      (fun k => by rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hM₁ k) (hM₂ k) (abs_nonneg _) hM₁0) f]
    with k h1 h2 h3
  change ((transverseBoundedMultOp hm₁ hM₁0 hM₁ (transverseBoundedMultOp hm₂ hM₂0 hM₂ f)).toLp) k = _
  rw [h1, h2, h3, Pi.mul_apply, smul_smul, Complex.ofReal_mul]

lemma transverseBoundedMultOp_add {m₁ m₂ : Vec3 → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ k, |m₁ k| ≤ M₁) (hM₂ : ∀ k, |m₂ k| ≤ M₂) :
    transverseBoundedMultOp hm₁ hM₁0 hM₁ + transverseBoundedMultOp hm₂ hM₂0 hM₂ =
      transverseBoundedMultOp (hm₁.add hm₂) (add_nonneg hM₁0 hM₂0)
        (fun k => by rw [Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hM₁ k) (hM₂ k))) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [Lp.coeFn_add (transverseBoundedMultOp hm₁ hM₁0 hM₁ f).toLp
      (transverseBoundedMultOp hm₂ hM₂0 hM₂ f).toLp,
    transverseBoundedMultOp_coeFn_ae hm₁ hM₁0 hM₁ f,
    transverseBoundedMultOp_coeFn_ae hm₂ hM₂0 hM₂ f,
    transverseBoundedMultOp_coeFn_ae (hm₁.add hm₂) (add_nonneg hM₁0 hM₂0)
      (fun k => by rw [Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hM₁ k) (hM₂ k))) f] with k hadd h1 h2 h3
  change ((transverseBoundedMultOp hm₁ hM₁0 hM₁ f).toLp +
    (transverseBoundedMultOp hm₂ hM₂0 hM₂ f).toLp) k = _
  rw [hadd, Pi.add_apply, h1, h2, h3, Pi.add_apply, Complex.ofReal_add, add_smul]

lemma transverseBoundedMultOp_sub {m₁ m₂ : Vec3 → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ k, |m₁ k| ≤ M₁) (hM₂ : ∀ k, |m₂ k| ≤ M₂) :
    transverseBoundedMultOp hm₁ hM₁0 hM₁ - transverseBoundedMultOp hm₂ hM₂0 hM₂ =
      transverseBoundedMultOp (hm₁.sub hm₂) (add_nonneg hM₁0 hM₂0)
        (fun k => by rw [Pi.sub_apply]; exact (abs_sub _ _).trans (add_le_add (hM₁ k) (hM₂ k))) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [Lp.coeFn_sub (transverseBoundedMultOp hm₁ hM₁0 hM₁ f).toLp
      (transverseBoundedMultOp hm₂ hM₂0 hM₂ f).toLp,
    transverseBoundedMultOp_coeFn_ae hm₁ hM₁0 hM₁ f,
    transverseBoundedMultOp_coeFn_ae hm₂ hM₂0 hM₂ f,
    transverseBoundedMultOp_coeFn_ae (hm₁.sub hm₂) (add_nonneg hM₁0 hM₂0)
      (fun k => by rw [Pi.sub_apply]; exact (abs_sub _ _).trans (add_le_add (hM₁ k) (hM₂ k))) f] with k hsub h1 h2 h3
  change ((transverseBoundedMultOp hm₁ hM₁0 hM₁ f).toLp -
    (transverseBoundedMultOp hm₂ hM₂0 hM₂ f).toLp) k = _
  rw [hsub, Pi.sub_apply, h1, h2, h3, Pi.sub_apply, Complex.ofReal_sub, sub_smul]

lemma transverseBoundedMultOp_congr {m₁ m₂ : Vec3 → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ k, |m₁ k| ≤ M₁) (hM₂ : ∀ k, |m₂ k| ≤ M₂) (heq : ∀ k, m₁ k = m₂ k) :
    transverseBoundedMultOp hm₁ hM₁0 hM₁ = transverseBoundedMultOp hm₂ hM₂0 hM₂ := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseBoundedMultOp_coeFn_ae hm₁ hM₁0 hM₁ f,
    transverseBoundedMultOp_coeFn_ae hm₂ hM₂0 hM₂ f] with k h1 h2
  rw [h1, h2, heq k]

private lemma slotOp_comp_slotOp_same {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (j : Fin n) (A B : ℌ →L[ℂ] ℌ) :
    (TensorPowerHilbert.slotOp n j A).comp (TensorPowerHilbert.slotOp n j B) =
      TensorPowerHilbert.slotOp n j (A.comp B) := by
  refine TensorPowerHilbert.ext_tprodH fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, TensorPowerHilbert.slotOp_tprodH,
    Function.update_self, Function.update_idem]

private lemma slotOp_comm {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (i j : Fin n) {A B : ℌ →L[ℂ] ℌ} (hcomm : A.comp B = B.comp A) :
    (TensorPowerHilbert.slotOp n i A).comp (TensorPowerHilbert.slotOp n j B) =
      (TensorPowerHilbert.slotOp n j B).comp (TensorPowerHilbert.slotOp n i A) := by
  by_cases hij : i = j
  · subst hij
    rw [slotOp_comp_slotOp_same, slotOp_comp_slotOp_same, hcomm]
  · refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, TensorPowerHilbert.slotOp_tprodH]
    congr 1
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]

/-- **Commuting Positive-Squares Sector Inequality**:
if `A, B : ℌ →L[ℂ] ℌ` are bounded self-adjoint and commute (`A ∘ B = B ∘ A`), then for
`P = A²`, `Q = B²`, every `n : ℕ`, and every `u : SymHilbert n ℌ`,
`‖dΓ_n(P - Q) u‖ ≤ ‖dΓ_n(P + Q) u‖`. -/
theorem norm_dGammaSectorBounded_sub_le_add {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {A B : ℌ →L[ℂ] ℌ} (hA : ContinuousLinearMap.adjoint A = A)
    (hB : ContinuousLinearMap.adjoint B = B) (hcomm : A.comp B = B.comp A)
    (n : ℕ) (u : SymHilbert n ℌ) :
    ‖dGammaSectorBounded n (A.comp A - B.comp B) u‖ ≤
      ‖dGammaSectorBounded n (A.comp A + B.comp B) u‖ := by
  let P := A.comp A
  let Q := B.comp B
  let w : TensorPowerHilbert n ℌ := SymHilbert.toTensor n u
  have hadd : TensorPowerHilbert.dGammaBounded n (P + Q) =
      TensorPowerHilbert.dGammaBounded n P + TensorPowerHilbert.dGammaBounded n Q := by
    refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp only [TensorPowerHilbert.dGammaBounded, FunLike.coe_add, FunLike.coe_sum,
      Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorPowerHilbert.slotOp, TensorPowerHilbert.slotOp, TensorPowerHilbert.slotOp,
      TensorPowerHilbert.mapPi_update_add, add_apply]
  have hsub : TensorPowerHilbert.dGammaBounded n (P - Q) =
      TensorPowerHilbert.dGammaBounded n P - TensorPowerHilbert.dGammaBounded n Q := by
    refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp only [TensorPowerHilbert.dGammaBounded, FunLike.coe_sub, FunLike.coe_sum,
      Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorPowerHilbert.slotOp, TensorPowerHilbert.slotOp, TensorPowerHilbert.slotOp,
      TensorPowerHilbert.mapPi_update_sub, sub_apply]
  -- Show `Re ⟪dΓ_n(P) w, dΓ_n(Q) w⟫ ≥ 0` term-by-term.
  have hcross : 0 ≤ (⟪TensorPowerHilbert.dGammaBounded n P w,
      TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re := by
    simp only [TensorPowerHilbert.dGammaBounded, FunLike.coe_sum, Finset.sum_apply]
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    let Ai := TensorPowerHilbert.slotOp n i A
    let Bj := TensorPowerHilbert.slotOp n j B
    have hAi_adj : ContinuousLinearMap.adjoint Ai = Ai := by
      dsimp only [Ai]; rw [TensorPowerHilbert.slotOp_adjoint, hA]
    have hBj_adj : ContinuousLinearMap.adjoint Bj = Bj := by
      dsimp only [Bj]; rw [TensorPowerHilbert.slotOp_adjoint, hB]
    have hAiBj : Ai.comp Bj = Bj.comp Ai := slotOp_comm n i j hcomm
    have hPi : TensorPowerHilbert.slotOp n i P w = Ai (Ai w) := by
      change TensorPowerHilbert.slotOp n i (A.comp A) w = (Ai.comp Ai) w
      rw [slotOp_comp_slotOp_same]
    have hQj : TensorPowerHilbert.slotOp n j Q w = Bj (Bj w) := by
      change TensorPowerHilbert.slotOp n j (B.comp B) w = (Bj.comp Bj) w
      rw [slotOp_comp_slotOp_same]
    have hinner : ⟪TensorPowerHilbert.slotOp n i P w, TensorPowerHilbert.slotOp n j Q w⟫_ℂ =
        ⟪Ai (Bj w), Ai (Bj w)⟫_ℂ := by
      rw [hPi, hQj]
      calc ⟪Ai (Ai w), Bj (Bj w)⟫_ℂ
          = ⟪Ai w, ContinuousLinearMap.adjoint Ai (Bj (Bj w))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right Ai (Ai w) (Bj (Bj w))).symm
        _ = ⟪Ai w, Ai (Bj (Bj w))⟫_ℂ := by rw [hAi_adj]
        _ = ⟪Ai w, Bj (Ai (Bj w))⟫_ℂ := by
              have hc := congrArg (fun f => f (Bj w)) hAiBj
              simp only [ContinuousLinearMap.comp_apply] at hc
              rw [hc]
        _ = ⟪ContinuousLinearMap.adjoint Bj (Ai w), Ai (Bj w)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left Bj (Ai (Bj w)) (Ai w)).symm
        _ = ⟪Bj (Ai w), Ai (Bj w)⟫_ℂ := by rw [hBj_adj]
        _ = ⟪Ai (Bj w), Ai (Bj w)⟫_ℂ := by
              have hc := congrArg (fun f => f w) hAiBj.symm
              simp only [ContinuousLinearMap.comp_apply] at hc
              rw [hc]
    rw [hinner, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  -- Deduce `‖(P - Q) w‖² ≤ ‖(P + Q) w‖²` and pass back via `SymHilbert.toTensor`.
  have hsq : ‖dGammaSectorBounded n (P - Q) u‖ ^ 2 ≤ ‖dGammaSectorBounded n (P + Q) u‖ ^ 2 := by
    rw [← (SymHilbert.toTensor n).norm_map, ← (SymHilbert.toTensor n).norm_map,
      toTensor_dGammaSectorBounded, toTensor_dGammaSectorBounded, hadd, hsub, add_apply, sub_apply]
    have hnorm_add : ‖TensorPowerHilbert.dGammaBounded n P w + TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 =
        ‖TensorPowerHilbert.dGammaBounded n P w‖ ^ 2 + ‖TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 +
          2 * (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
        inner_add_left, inner_add_right, inner_add_right,
        Complex.add_re, Complex.add_re, Complex.add_re]
      have hP : (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n P w⟫_ℂ).re =
          ‖TensorPowerHilbert.dGammaBounded n P w‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hQ : (⟪TensorPowerHilbert.dGammaBounded n Q w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re =
          ‖TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hconj : (⟪TensorPowerHilbert.dGammaBounded n Q w, TensorPowerHilbert.dGammaBounded n P w⟫_ℂ).re =
          (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      linarith
    have hnorm_sub : ‖TensorPowerHilbert.dGammaBounded n P w - TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 =
        ‖TensorPowerHilbert.dGammaBounded n P w‖ ^ 2 + ‖TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 -
          2 * (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
        inner_sub_left, inner_sub_right, inner_sub_right,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hP : (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n P w⟫_ℂ).re =
          ‖TensorPowerHilbert.dGammaBounded n P w‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hQ : (⟪TensorPowerHilbert.dGammaBounded n Q w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re =
          ‖TensorPowerHilbert.dGammaBounded n Q w‖ ^ 2 := by
        rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hconj : (⟪TensorPowerHilbert.dGammaBounded n Q w, TensorPowerHilbert.dGammaBounded n P w⟫_ℂ).re =
          (⟪TensorPowerHilbert.dGammaBounded n P w, TensorPowerHilbert.dGammaBounded n Q w⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      linarith
    linarith
  nlinarith [norm_nonneg (dGammaSectorBounded n (P - Q) u),
    norm_nonneg (dGammaSectorBounded n (P + Q) u)]

/-- `D(photonEnergyOp 3) ≤ D(photonMomentumOp 3 μ)` since `|k_μ| ≤ ‖k‖`. -/
lemma photonEnergyOp_domain_le_photonMomentumOp_domain (μ : Fin 3) :
    (photonEnergyOp 3).toPMap.domain ≤ (photonMomentumOp 3 μ).toPMap.domain := by
  intro f hf
  change MemLp (fun k : Vec3 => (k μ : ℂ) • f.toLp k) 2 volume
  have hf' : MemLp (fun k : Vec3 => (‖k‖ : ℂ) • f.toLp k) 2 volume := hf
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => (k μ : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).measurable.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  refine hf'.mono hmeas (Eventually.of_forall fun k => ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (norm_nonneg k)]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k μ) (norm_nonneg _)

/-- Cutoff multiplication `1_{‖k‖ ≤ R} m(k) f` converges to `M_m f` in `Phot3` as `R → ∞`
for any `f ∈ D(M_m)`. -/
private lemma tendsto_transverseBoundedMultOp_cutoff {m : Vec3 → ℝ} (hm : Measurable m)
    (hbound : ∀ (R : ℕ) (k : Vec3), ‖k‖ ≤ (R : ℝ) → |m k| ≤ (R : ℝ))
    (f : (transverseMultOp 3 hm).toPMap.domain) :
    let mR : ℕ → Vec3 → ℝ := fun R k => if ‖k‖ ≤ (R : ℝ) then m k else 0
    have hmR : ∀ R : ℕ, Measurable (mR R) := fun R =>
      Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet hm measurable_const
    have hbdR : ∀ (R : ℕ) (k : Vec3), |mR R k| ≤ (R : ℝ) := fun R k => by
      dsimp only [mR]
      by_cases h : ‖k‖ ≤ (R : ℝ)
      · simp only [h, ↓reduceIte]; exact hbound R k h
      · simp [h]
    Tendsto (fun R : ℕ => transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1)
      atTop (𝓝 ((transverseMultOp 3 hm).toPMap f)) := by
  intro mR hmR hbdR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : Phot3 := (transverseMultOp 3 hm).toPMap f
  have hsq : Tendsto (fun R : ℕ =>
      ‖transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1 - g‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_eq : ∀ R : ℕ,
        ‖transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1 - g‖ ^ 2 =
          ∫ k : Vec3, {k : Vec3 | (R : ℝ) < ‖k‖}.indicator (fun k => ‖g.toLp k‖ ^ 2) k := fun R => by
      change ‖(transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1).toLp - g.toLp‖ ^ 2 = _
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
        ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1).toLp
          g.toLp,
        transverseBoundedMultOp_coeFn_ae (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1,
        transverseMultOp_coeFn_ae 3 hm f] with k hsub h1 h2
      change (⟪((transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1).toLp - g.toLp) k,
        ((transverseBoundedMultOp (hmR R) (Nat.cast_nonneg R) (hbdR R) f.1).toLp - g.toLp) k⟫_ℂ).re = _
      rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), hsub, Pi.sub_apply, h1]
      by_cases hle : ‖k‖ ≤ (R : ℝ)
      · have hnot : k ∉ {k : Vec3 | (R : ℝ) < ‖k‖} := by simp [not_lt.2 hle]
        rw [h2, Set.indicator_of_notMem hnot]
        simp [mR, hle]
      · have hgt : k ∈ {k : Vec3 | (R : ℝ) < ‖k‖} := lt_of_not_ge hle
        rw [Set.indicator_of_mem hgt]
        simp [mR, hle]
    simp_rw [hnorm_eq]
    have hg_sq : Integrable (fun k : Vec3 => ‖g.toLp k‖ ^ 2) volume :=
      (Lp.memLp g.toLp).norm.integrable_sq
    have ht := tendsto_integral_of_dominated_convergence (fun k => ‖g.toLp k‖ ^ 2)
      (F := fun (R : ℕ) (k : Vec3) => {k : Vec3 | (R : ℝ) < ‖k‖}.indicator (fun k => ‖g.toLp k‖ ^ 2) k)
      (f := fun _ : Vec3 => (0 : ℝ))
      (fun R => hg_sq.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet)
      hg_sq
      (fun R => Eventually.of_forall fun k => by
        by_cases h : k ∈ {k : Vec3 | (R : ℝ) < ‖k‖}
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun k => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖k‖
        refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR => ?_
        have hnot : k ∉ {k : Vec3 | (R : ℝ) < ‖k‖} := by
          simp only [mem_ofPred_eq, not_lt]
          exact hR₀.trans (Nat.cast_le.2 hR)
        exact Set.indicator_of_notMem hnot _)
    simpa using ht
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma continuous_symTprod_update {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) (x : Fin n → ℌ) (j : Fin n) :
    Continuous (fun y : ℌ => SymHilbert.symTprod (Function.update x j y)) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let C : ℝ := ∏ i ∈ Finset.univ.erase j, ‖x i‖
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨ε / (C + 1), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hdiff : SymHilbert.symTprod (Function.update x j y) -
      SymHilbert.symTprod (Function.update x j y₀) =
      SymHilbert.symTprod (Function.update x j (y - y₀)) := by
    apply (SymHilbert.toTensor n).injective
    rw [map_sub]
    change symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j y)) -
      symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j y₀)) =
      symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j (y - y₀)))
    rw [← map_sub]
    congr 1
    change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x j y)) -
      TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x j y₀)) =
      TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x j (y - y₀)))
    rw [← (TensorPowerHilbert.ofPre n).map_sub]
    congr 1
    exact (MultilinearMap.map_update_sub _ x j y y₀).symm
  rw [hdiff]
  have hnorm : ‖SymHilbert.symTprod (Function.update x j (y - y₀))‖ ≤ C * ‖y - y₀‖ := by
    rw [← (SymHilbert.toTensor n).norm_map]
    change ‖symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j (y - y₀)))‖ ≤ _
    have hproj : ‖symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j (y - y₀)))‖ ≤
        ‖TensorPowerHilbert.tprodH (Function.update x j (y - y₀))‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_symProj_le n))
    refine hproj.trans_eq ?_
    rw [TensorPowerHilbert.norm_tprodH, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  calc ‖SymHilbert.symTprod (Function.update x j (y - y₀))‖
      ≤ C * ‖y - y₀‖ := hnorm
    _ ≤ (C + 1) * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Sector momentum-energy bound on `symCore n (D(ω))`:
`‖dΓ_n(k_μ) u‖ ≤ ‖dΓ_n(ω) u‖`. -/
lemma norm_dGammaSectorPre_Pf_le_Hf (n : ℕ) (μ : Fin 3)
    (u : (dGammaSectorPre n (photonEnergyOp 3).toPMap).domain) :
    ‖dGammaSectorPre n (photonMomentumOp 3 μ).toPMap
        ⟨u.1, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) u.2⟩‖ ≤
      ‖dGammaSectorPre n (photonEnergyOp 3).toPMap u‖ := by
  let aR : ℕ → Vec3 → ℝ := fun R k =>
    if ‖k‖ ≤ (R : ℝ) then Real.sqrt ((‖k‖ + k μ) / 2) else 0
  let bR : ℕ → Vec3 → ℝ := fun R k =>
    if ‖k‖ ≤ (R : ℝ) then Real.sqrt ((‖k‖ - k μ) / 2) else 0
  have haR_m : ∀ R : ℕ, Measurable (aR R) := fun R =>
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      (Real.continuous_sqrt.measurable.comp
        ((continuous_norm.add (PiLp.continuous_apply 2 _ μ)).div_const 2).measurable)
      measurable_const
  have hbR_m : ∀ R : ℕ, Measurable (bR R) := fun R =>
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      (Real.continuous_sqrt.measurable.comp
        ((continuous_norm.sub (PiLp.continuous_apply 2 _ μ)).div_const 2).measurable)
      measurable_const
  have haR_bd : ∀ (R : ℕ) (k : Vec3), |aR R k| ≤ Real.sqrt (R : ℝ) := fun R k => by
    dsimp only [aR]
    by_cases h : ‖k‖ ≤ (R : ℝ)
    · simp only [h, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcoord : k μ ≤ ‖k‖ := (le_abs_self _).trans (PiLp.norm_apply_le k μ)
      exact Real.sqrt_le_sqrt (by linarith)
    · simp [h]
  have hbR_bd : ∀ (R : ℕ) (k : Vec3), |bR R k| ≤ Real.sqrt (R : ℝ) := fun R k => by
    dsimp only [bR]
    by_cases h : ‖k‖ ≤ (R : ℝ)
    · simp only [h, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcoord : -(k μ) ≤ ‖k‖ := (neg_le_abs _).trans (PiLp.norm_apply_le k μ)
      exact Real.sqrt_le_sqrt (by linarith)
    · simp [h]
  let AR : ℕ → Phot3 →L[ℂ] Phot3 := fun R =>
    transverseBoundedMultOp (haR_m R) (Real.sqrt_nonneg R) (haR_bd R)
  let BR : ℕ → Phot3 →L[ℂ] Phot3 := fun R =>
    transverseBoundedMultOp (hbR_m R) (Real.sqrt_nonneg R) (hbR_bd R)
  have hR_le : ∀ R : ℕ,
      ‖dGammaSectorBounded n ((AR R).comp (AR R) - (BR R).comp (BR R)) u.1‖ ≤
        ‖dGammaSectorBounded n ((AR R).comp (AR R) + (BR R).comp (BR R)) u.1‖ := fun R => by
    refine norm_dGammaSectorBounded_sub_le_add
      (transverseBoundedMultOp_adjoint _ _ _) (transverseBoundedMultOp_adjoint _ _ _) ?_ n u.1
    rw [transverseBoundedMultOp_comp, transverseBoundedMultOp_comp]
    exact transverseBoundedMultOp_congr _ _ _ _ _ _ fun k => mul_comm _ _
  -- Identify `AR² + BR² = 1_{≤ R} ‖k‖` and `AR² - BR² = 1_{≤ R} k_μ`.
  let ωR : ℕ → Vec3 → ℝ := fun R k => if ‖k‖ ≤ (R : ℝ) then ‖k‖ else 0
  let kR : ℕ → Vec3 → ℝ := fun R k => if ‖k‖ ≤ (R : ℝ) then k μ else 0
  have hωR_m : ∀ R : ℕ, Measurable (ωR R) := fun R =>
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      continuous_norm.measurable measurable_const
  have hkR_m : ∀ R : ℕ, Measurable (kR R) := fun R =>
    Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable measurable_const
  have hωR_bd : ∀ (R : ℕ) (k : Vec3), |ωR R k| ≤ (R : ℝ) := fun R k => by
    dsimp only [ωR]; by_cases h : ‖k‖ ≤ (R : ℝ) <;> simp [h]
  have hkR_bd : ∀ (R : ℕ) (k : Vec3), |kR R k| ≤ (R : ℝ) := fun R k => by
    dsimp only [kR]
    by_cases h : ‖k‖ ≤ (R : ℝ)
    · simp only [h, ↓reduceIte]; exact (PiLp.norm_apply_le k μ).trans h
    · simp [h]
  have hadd_eq : ∀ R : ℕ, (AR R).comp (AR R) + (BR R).comp (BR R) =
      transverseBoundedMultOp (hωR_m R) (Nat.cast_nonneg R) (hωR_bd R) := fun R => by
    dsimp only [AR, BR]
    rw [transverseBoundedMultOp_comp, transverseBoundedMultOp_comp, transverseBoundedMultOp_add]
    refine transverseBoundedMultOp_congr _ _ _ _ _ _ fun k => ?_
    simp only [Pi.add_apply, Pi.mul_apply, aR, bR, ωR]
    by_cases h : ‖k‖ ≤ (R : ℝ)
    · simp only [h, ↓reduceIte]
      have hcoord : |k μ| ≤ ‖k‖ := PiLp.norm_apply_le k μ
      have h1 : 0 ≤ (‖k‖ + k μ) / 2 := by linarith [(abs_le.1 hcoord).1]
      have h2 : 0 ≤ (‖k‖ - k μ) / 2 := by linarith [(abs_le.1 hcoord).2]
      rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]; ring
    · simp [h]
  have hsub_eq : ∀ R : ℕ, (AR R).comp (AR R) - (BR R).comp (BR R) =
      transverseBoundedMultOp (hkR_m R) (Nat.cast_nonneg R) (hkR_bd R) := fun R => by
    dsimp only [AR, BR]
    rw [transverseBoundedMultOp_comp, transverseBoundedMultOp_comp, transverseBoundedMultOp_sub]
    refine transverseBoundedMultOp_congr _ _ _ _ _ _ fun k => ?_
    simp only [Pi.sub_apply, Pi.mul_apply, aR, bR, kR]
    by_cases h : ‖k‖ ≤ (R : ℝ)
    · simp only [h, ↓reduceIte]
      have hcoord : |k μ| ≤ ‖k‖ := PiLp.norm_apply_le k μ
      have h1 : 0 ≤ (‖k‖ + k μ) / 2 := by linarith [(abs_le.1 hcoord).1]
      have h2 : 0 ≤ (‖k‖ - k μ) / 2 := by linarith [(abs_le.1 hcoord).2]
      rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]; ring
    · simp [h]
  -- Pass `R → ∞` on `u ∈ symCore n (D(photonEnergyOp 3))` by `Submodule.span_induction`.
  have htend_both : ∀ (v : SymHilbert n Phot3) (hv : v ∈ symCore n (photonEnergyOp 3).toPMap.domain),
      Tendsto (fun R : ℕ =>
          dGammaSectorBounded n (transverseBoundedMultOp (hkR_m R) (Nat.cast_nonneg R) (hkR_bd R)) v)
        atTop (𝓝 (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap
          ⟨v, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hv⟩)) ∧
      Tendsto (fun R : ℕ =>
          dGammaSectorBounded n (transverseBoundedMultOp (hωR_m R) (Nat.cast_nonneg R) (hωR_bd R)) v)
        atTop (𝓝 (dGammaSectorPre n (photonEnergyOp 3).toPMap ⟨v, hv⟩)) := fun v hv => by
    refine Submodule.span_induction (p := fun v hv =>
        Tendsto (fun R : ℕ =>
            dGammaSectorBounded n (transverseBoundedMultOp (hkR_m R) (Nat.cast_nonneg R) (hkR_bd R)) v)
          atTop (𝓝 (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap
            ⟨v, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hv⟩)) ∧
        Tendsto (fun R : ℕ =>
            dGammaSectorBounded n (transverseBoundedMultOp (hωR_m R) (Nat.cast_nonneg R) (hωR_bd R)) v)
          atTop (𝓝 (dGammaSectorPre n (photonEnergyOp 3).toPMap ⟨v, hv⟩))) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩
      let xω : Fin n → (photonEnergyOp 3).toPMap.domain := fun i => ⟨x i, hx i⟩
      let xk : Fin n → (photonMomentumOp 3 μ).toPMap.domain :=
        fun i => ⟨x i, photonEnergyOp_domain_le_photonMomentumOp_domain μ (hx i)⟩
      constructor
      · have hpre := dGammaSectorPre_symTprod n (photonMomentumOp 3 μ).toPMap xk
        change Tendsto _ atTop (𝓝 (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap
          ⟨SymHilbert.symTprod (fun i => (xk i : Phot3)), symTprod_mem_symCore xk⟩))
        rw [hpre]
        simp_rw [dGammaSectorBounded_symTprod]
        refine tendsto_finsetSum Finset.univ fun j _ => ?_
        have hj := tendsto_transverseBoundedMultOp_cutoff
          (m := fun k : Vec3 => k μ) (PiLp.continuous_apply 2 _ μ).measurable
          (fun R k hle => (PiLp.norm_apply_le k μ).trans hle) (xk j)
        exact ((continuous_symTprod_update n x j).tendsto _).comp hj
      · have hpre := dGammaSectorPre_symTprod n (photonEnergyOp 3).toPMap xω
        change Tendsto _ atTop (𝓝 (dGammaSectorPre n (photonEnergyOp 3).toPMap
          ⟨SymHilbert.symTprod (fun i => (xω i : Phot3)), symTprod_mem_symCore xω⟩))
        rw [hpre]
        simp_rw [dGammaSectorBounded_symTprod]
        refine tendsto_finsetSum Finset.univ fun j _ => ?_
        have hj := tendsto_transverseBoundedMultOp_cutoff
          (m := fun k : Vec3 => ‖k‖) continuous_norm.measurable
          (fun R k hle => by rw [abs_of_nonneg (norm_nonneg k)]; exact hle) (xω j)
        exact ((continuous_symTprod_update n x j).tendsto _).comp hj
    · constructor
      · have h0 : (⟨0, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ)
              (Submodule.zero_mem _)⟩ :
            (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap).domain) = 0 := rfl
        rw [h0, LinearPMap.map_zero]
        simp only [map_zero]
        exact tendsto_const_nhds
      · have h0 : (⟨0, Submodule.zero_mem _⟩ :
            (dGammaSectorPre n (photonEnergyOp 3).toPMap).domain) = 0 := rfl
        rw [h0, LinearPMap.map_zero]
        simp only [map_zero]
        exact tendsto_const_nhds
    · intro v₁ v₂ hv₁ hv₂ ih₁ ih₂
      constructor
      · have h1 : (⟨v₁ + v₂, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ)
              (Submodule.add_mem _ hv₁ hv₂)⟩ : (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap).domain) =
            ⟨v₁, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hv₁⟩ +
            ⟨v₂, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hv₂⟩ := rfl
        rw [h1, LinearPMap.map_add]
        simpa [map_add] using ih₁.1.add ih₂.1
      · have h2 : (⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂⟩ :
              (dGammaSectorPre n (photonEnergyOp 3).toPMap).domain) =
            ⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩ := rfl
        rw [h2, LinearPMap.map_add]
        simpa [map_add] using ih₁.2.add ih₂.2
    · intro c v₁ hv₁ ih₁
      constructor
      · have h1 : (⟨c • v₁, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ)
              (Submodule.smul_mem _ c hv₁)⟩ : (dGammaSectorPre n (photonMomentumOp 3 μ).toPMap).domain) =
            c • ⟨v₁, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hv₁⟩ := rfl
        rw [h1, LinearPMap.map_smul]
        simpa [map_smul] using ih₁.1.const_smul c
      · have h2 : (⟨c • v₁, Submodule.smul_mem _ c hv₁⟩ :
              (dGammaSectorPre n (photonEnergyOp 3).toPMap).domain) =
            c • ⟨v₁, hv₁⟩ := rfl
        rw [h2, LinearPMap.map_smul]
        simpa [map_smul] using ih₁.2.const_smul c
  obtain ⟨ht_k, ht_ω⟩ := htend_both u.1 u.2
  refine le_of_tendsto_of_tendsto ht_k.norm ht_ω.norm (Eventually.of_forall fun R => ?_)
  simpa only [hadd_eq R, hsub_eq R] using hR_le R

/-- **Full Fock-Space Momentum-Energy Domination**:
`D(H_f) ≤ D(P_{f,μ})` and `‖P_{f,μ} ψ‖ ≤ ‖H_f ψ‖` for EVERY `ψ ∈ D(H_f)` and `μ : Fin 3`. -/
theorem Hf_domain_le_Pf_domain_and_bound (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    ∃ hmem : ψ.1 ∈ (Pf 3 μ).toPMap.domain,
      ‖(Pf 3 μ).toPMap ⟨ψ.1, hmem⟩‖ ≤ ‖(Hf 3).toPMap ψ‖ := by
  let D : Submodule ℂ Fock3 := finiteParticleCore (photonEnergyOp 3).toPMap.domain
  have hD_Hf : D ≤ (Hf 3).toPMap.domain := finiteParticleCore_le_dGamma_domain (photonEnergyOp 3)
  have hD_Pf : D ≤ (Pf 3 μ).toPMap.domain :=
    (finiteParticleCore_mono (photonEnergyOp_domain_le_photonMomentumOp_domain μ)).trans
      (finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ))
  -- First prove `‖P_{f,μ} φ‖ ≤ ‖H_f φ‖` on `D = finiteParticleCore (D(ω))`.
  have hcore_le : ∀ φ : D,
      ‖(Pf 3 μ).toPMap ⟨φ.1, hD_Pf φ.2⟩‖ ≤ ‖(Hf 3).toPMap ⟨φ.1, hD_Hf φ.2⟩‖ := fun φ => by
    have hsq : ‖(Pf 3 μ).toPMap ⟨φ.1, hD_Pf φ.2⟩‖ ^ 2 ≤
        ‖(Hf 3).toPMap ⟨φ.1, hD_Hf φ.2⟩‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (fock_summable_norm_sq _) (fock_summable_norm_sq _)
      have hφn : φ.1 n ∈ symCore n (photonEnergyOp 3).toPMap.domain :=
        mem_finiteParticleCore_coord φ.2 n
      have h1 : ((Pf 3 μ).toPMap ⟨φ.1, hD_Pf φ.2⟩) n =
          dGammaSectorPre n (photonMomentumOp 3 μ).toPMap
            ⟨φ.1 n, symCore_mono n (photonEnergyOp_domain_le_photonMomentumOp_domain μ) hφn⟩ := by
        change ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨φ.1, hD_Pf φ.2⟩) n = _
        rw [dGamma_apply]
        exact ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).2 rfl).symm
      have h2 : ((Hf 3).toPMap ⟨φ.1, hD_Hf φ.2⟩) n =
          dGammaSectorPre n (photonEnergyOp 3).toPMap ⟨φ.1 n, hφn⟩ := by
        change ((dGamma (photonEnergyOp 3)).toPMap ⟨φ.1, hD_Hf φ.2⟩) n = _
        rw [dGamma_apply]
        exact ((dGammaSectorPre_le_dGammaSector n (photonEnergyOp 3)).2 rfl).symm
      rw [h1, h2]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_dGammaSectorPre_Pf_le_Hf n μ ⟨φ.1 n, hφn⟩) 2
    nlinarith [norm_nonneg ((Pf 3 μ).toPMap ⟨φ.1, hD_Pf φ.2⟩),
      norm_nonneg ((Hf 3).toPMap ⟨φ.1, hD_Hf φ.2⟩)]
  -- Close from the core `D` of `Hf 3` to all `ψ ∈ D(Hf 3)` via closedness of `Pf 3 μ`.
  have hcore_eq : ((Hf 3).toPMap.domRestrict D).closure = (Hf 3).toPMap :=
    LinearPMap.hasCore_def (dGamma_hasCore_finiteParticleCore (photonEnergyOp 3))
  have hcl_S : ((Hf 3).toPMap.domRestrict D).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨(Hf 3).toPMap, (Hf 3).isClosed, LinearPMap.domRestrict_le⟩
  have hgraph : (ψ.1, (Hf 3).toPMap ψ) ∈
      ((Hf 3).toPMap.domRestrict D).graph.topologicalClosure := by
    rw [hcl_S.graph_closure_eq_closure_graph, hcore_eq]
    exact (Hf 3).toPMap.mem_graph ψ
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hseq_D : ∀ k, (seq k).1 ∈ D := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict D).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, _⟩ := hmk
    exact hw1 ▸ w.2.1
  have hseq_val : ∀ k, (seq k).2 = (Hf 3).toPMap ⟨(seq k).1, hD_Hf (hseq_D k)⟩ := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict D).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    have hw_eq : (⟨(seq k).1, hD_Hf (hseq_D k)⟩ : (Hf 3).toPMap.domain) = ⟨w.1, w.2.2⟩ :=
      Subtype.ext hw1.symm
    rw [← hw2, hw_eq]; rfl
  have ht1 : Tendsto (fun k => (seq k).1) atTop (𝓝 ψ.1) :=
    (continuous_fst.tendsto _).comp hseq_tend
  have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((Hf 3).toPMap ψ)) :=
    (continuous_snd.tendsto _).comp hseq_tend
  have hcauchy_Pf : CauchySeq (fun k => (Pf 3 μ).toPMap ⟨(seq k).1, hD_Pf (hseq_D k)⟩) := by
    have hc2 := ht2.cauchySeq
    rw [Metric.cauchySeq_iff] at hc2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc2 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsub_Pf : (Pf 3 μ).toPMap ⟨(seq m).1, hD_Pf (hseq_D m)⟩ -
        (Pf 3 μ).toPMap ⟨(seq n).1, hD_Pf (hseq_D n)⟩ =
        (Pf 3 μ).toPMap ⟨(seq m).1 - (seq n).1, hD_Pf (Submodule.sub_mem _ (hseq_D m) (hseq_D n))⟩ := by
      rw [← LinearPMap.map_sub]; rfl
    have hsub_Hf : (seq m).2 - (seq n).2 =
        (Hf 3).toPMap ⟨(seq m).1 - (seq n).1, hD_Hf (Submodule.sub_mem _ (hseq_D m) (hseq_D n))⟩ := by
      rw [hseq_val m, hseq_val n, ← LinearPMap.map_sub]; rfl
    rw [hsub_Pf]
    exact (hcore_le ⟨(seq m).1 - (seq n).1, Submodule.sub_mem _ (hseq_D m) (hseq_D n)⟩).trans_lt
      (by rwa [← hsub_Hf])
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_Pf
  have hmem_graph : (ψ.1, y) ∈ (Pf 3 μ).toPMap.graph :=
    (Pf 3 μ).isClosed.mem_of_tendsto (ht1.prodMk_nhds hy)
      (Eventually.of_forall fun k => (Pf 3 μ).toPMap.mem_graph ⟨(seq k).1, hD_Pf (hseq_D k)⟩)
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨w, hw1, hw2⟩ := hmem_graph
  have hw1' : w.1 = ψ.1 := hw1
  refine ⟨hw1' ▸ w.2, ?_⟩
  have hweq : (Pf 3 μ).toPMap ⟨ψ.1, hw1' ▸ w.2⟩ = y := by
    have hsub : (⟨ψ.1, hw1' ▸ w.2⟩ : (Pf 3 μ).toPMap.domain) = w := Subtype.ext hw1'.symm
    rw [hsub, hw2]
  rw [hweq]
  exact le_of_tendsto_of_tendsto hy.norm ht2.norm (Eventually.of_forall fun k => by
    dsimp only; rw [hseq_val k]; exact hcore_le ⟨(seq k).1, hseq_D k⟩)

lemma Hf_domain_le_Pf_domain (μ : Fin 3) :
    (Hf 3).toPMap.domain ≤ (Pf 3 μ).toPMap.domain :=
  fun ψ hψ => (Hf_domain_le_Pf_domain_and_bound μ ⟨ψ, hψ⟩).1

theorem norm_Pf_le_norm_Hf (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    ‖(Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩‖ ≤ ‖(Hf 3).toPMap ψ‖ :=
  (Hf_domain_le_Pf_domain_and_bound μ ψ).2

end MomentumEnergyDomination

/-! ### 2. Fact A.4 (`fact:rel-bound`, Appendix A) on `Q(H_f)` and Concrete Witnesses -/

section RelativeBounds

/-- One-particle energy bound for `photonEnergyOp 3`: if `‖f(k)‖ ≤ √‖k‖ · ‖g(k)‖` a.e., then
`‖⟪f, x⟫‖² ≤ ‖g‖² Re ⟪x, ω x⟫` for every `x ∈ D(ω)`. -/
lemma photonEnergyOp_inner_sq_le (f g : Phot3)
    (hfg : ∀ᵐ k ∂(volume : Measure Vec3), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖)
    (x : (photonEnergyOp 3).toPMap.domain) :
    ‖⟪f, (x : Phot3)⟫_ℂ‖ ^ 2 ≤
      ‖g‖ ^ 2 * (⟪(x : Phot3), (photonEnergyOp 3).toPMap x⟫_ℂ).re :=
  multOp_inner_sq_le (volume : Measure Vec3) Vec3C continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨x.1.toLp, x.2⟩

/-- **Paper II, Fact A.4 (`fact:rel-bound`, annihilation on full form domain `Q(H_f)`)**:
if `‖f(k)‖ ≤ √‖k‖ · ‖g(k)‖` a.e. (`g = f / √ω`), then `Q(H_f) ≤ createDomain f` and
`‖a(f) ψ‖ ≤ ‖g‖ · √(q_{H_f}[ψ])` for ALL `ψ ∈ Q(H_f)`. -/
theorem fact_rel_bound_annihilate_form (f g : Phot3)
    (hfg : ∀ᵐ k ∂(volume : Measure Vec3), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖)
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ∃ hmem : ψ.1 ∈ createDomain f,
      ‖annihilate f ⟨ψ.1, hmem⟩‖ ≤
        ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) := by
  have hdom_bd := photonEnergyOp_inner_sq_le f g hfg
  have hmem := dGamma_form_domain_le_createDomain (photonEnergyOp 3)
    (photonEnergyOp_isSemiboundedBelow_zero 3) f hdom_bd ψ.2
  have hsq := norm_annihilate_sq_le_dGamma_form (photonEnergyOp 3)
    (photonEnergyOp_isSemiboundedBelow_zero 3) f hdom_bd ψ
  have hq0 : 0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval ψ := by
    by_cases hg0 : ‖g‖ = 0
    · have hcl := (Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)
      obtain ⟨γ, hγ⟩ := ((Hf 3).form (Hf_bddBelow 3)).exists_coerciveShift
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hcl.2 γ hγ ⟨ψ⟩)
      have hHlim : Tendsto (fun k => ((u k).val : Fock3)) atTop (𝓝 ψ.1) :=
        ((SemiboundedForm.FormSpace.toHilbert _ γ hγ).continuous.tendsto ⟨ψ⟩).comp hlim
      have hqlim : Tendsto (fun k => ((Hf 3).form (Hf_bddBelow 3)).eval (u k).val) atTop
          (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) := by
        have h1 := hlim.norm.pow 2
        have h2 := (hHlim.norm.pow 2).const_mul γ
        have heq1 : ∀ k, ‖u k‖ ^ 2 - γ * ‖((u k).val : Fock3)‖ ^ 2 =
            ((Hf 3).form (Hf_bddBelow 3)).eval (u k).val := fun k => by
          rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
        have heq2 : ‖(⟨ψ⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) γ hγ)‖ ^ 2 -
            γ * ‖(ψ : Fock3)‖ ^ 2 = ((Hf 3).form (Hf_bddBelow 3)).eval ψ := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
        simpa only [heq1, heq2] using h1.sub h2
      exact ge_of_tendsto hqlim (Eventually.of_forall fun k => by
        have hev := (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨(u k).val.1, hu k⟩
        have hnn := (Hf_isSemiboundedBelow_zero 3).2 ⟨(u k).val.1, hu k⟩
        rw [zero_mul] at hnn
        have hsub : (u k).val = ⟨(u k).val.1, hcl.le_domain (hu k)⟩ := rfl
        rw [hsub, hev]; exact hnn)
    · have hgpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0))
      change ‖annihilate f ⟨ψ.1, hmem⟩‖ ^ 2 ≤
        ‖g‖ ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval ψ at hsq
      nlinarith [sq_nonneg ‖annihilate f ⟨ψ.1, hmem⟩‖]
  refine ⟨hmem, ?_⟩
  have hsq' : ‖annihilate f ⟨ψ.1, hmem⟩‖ ^ 2 ≤
      (‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0]; exact hsq
  nlinarith [norm_nonneg (annihilate f ⟨ψ.1, hmem⟩),
    mul_nonneg (norm_nonneg g) (Real.sqrt_nonneg (((Hf 3).form (Hf_bddBelow 3)).eval ψ))]

/-- **Paper II, Fact A.4 (`fact:rel-bound`, creation on full form domain `Q(H_f)`)**:
`‖a*(f) ψ‖ ≤ ‖g‖ · √(q_{H_f}[ψ]) + ‖f‖ · ‖ψ‖` (exact Paper II Eq. (A.1)). -/
theorem fact_rel_bound_create_form (f g : Phot3)
    (hfg : ∀ᵐ k ∂(volume : Measure Vec3), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖)
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ∃ hmem : ψ.1 ∈ createDomain f,
      ‖create f ⟨ψ.1, hmem⟩‖ ≤
        ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) + ‖f‖ * ‖(ψ : Fock3)‖ := by
  obtain ⟨hmem, hann⟩ := fact_rel_bound_annihilate_form f g hfg ψ
  refine ⟨hmem, ?_⟩
  have hcr : ‖create f ⟨ψ.1, hmem⟩‖ ^ 2 =
      ‖annihilate f ⟨ψ.1, hmem⟩‖ ^ 2 + ‖f‖ ^ 2 * ‖(ψ : Fock3)‖ ^ 2 :=
    norm_create_sq_eq f ⟨ψ.1, hmem⟩
  have hlin : ‖create f ⟨ψ.1, hmem⟩‖ ≤ ‖annihilate f ⟨ψ.1, hmem⟩‖ + ‖f‖ * ‖(ψ : Fock3)‖ := by
    have hsq : ‖create f ⟨ψ.1, hmem⟩‖ ^ 2 ≤
        (‖annihilate f ⟨ψ.1, hmem⟩‖ + ‖f‖ * ‖(ψ : Fock3)‖) ^ 2 := by
      rw [hcr]
      nlinarith [mul_nonneg (norm_nonneg (annihilate f ⟨ψ.1, hmem⟩))
        (mul_nonneg (norm_nonneg f) (norm_nonneg (ψ : Fock3)))]
    nlinarith [norm_nonneg (create f ⟨ψ.1, hmem⟩), norm_nonneg (annihilate f ⟨ψ.1, hmem⟩),
      mul_nonneg (norm_nonneg f) (norm_nonneg (ψ : Fock3))]
  linarith

/-- **Paper II, Fact A.4 (`fact:rel-bound`, field operator on full form domain `Q(H_f)`)**:
`‖Φ(f) ψ‖ ≤ 2 ‖g‖ · √(q_{H_f}[ψ]) + ‖f‖ · ‖ψ‖`. -/
theorem fact_rel_bound_fieldOp_form (f g : Phot3)
    (hfg : ∀ᵐ k ∂(volume : Measure Vec3), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖)
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ∃ hmem : ψ.1 ∈ createDomain f,
      ‖fieldOp f ⟨ψ.1, hmem⟩‖ ≤
        2 * ‖g‖ * Real.sqrt (((Hf 3).form (Hf_bddBelow 3)).eval ψ) + ‖f‖ * ‖(ψ : Fock3)‖ := by
  obtain ⟨hmem, hann⟩ := fact_rel_bound_annihilate_form f g hfg ψ
  refine ⟨hmem, ?_⟩
  have hfl : ‖fieldOp f ⟨ψ.1, hmem⟩‖ ≤ 2 * ‖annihilate f ⟨ψ.1, hmem⟩‖ + ‖f‖ * ‖(ψ : Fock3)‖ :=
    norm_fieldOp_le_annihilate f ⟨ψ.1, hmem⟩
  linarith

/-- Explicit `u_{Λ,0,μ} / √ω` witness in `TransversePhotonSpace 3` (`Λ > 0`), showing
`Q(H_f) ≤ createDomain (pfCouplingVec hΛ μ)`. -/
def pfCouplingDivSqrtRad (Λ : ℝ) (r : ℝ) : ℝ :=
  if r ≤ Λ then 1 / (Real.sqrt ((2 * π) ^ 3 * 2) * r) else 0

lemma integrable_pfCouplingDivSqrtRad_sq {Λ : ℝ} (_hΛ : 0 < Λ) :
    Integrable (fun k : Vec3 => (pfCouplingDivSqrtRad Λ ‖k‖) ^ 2) volume := by
  let Φ : ℝ → ℝ := (Ioc 0 Λ).indicator (fun r => 1 / (16 * π ^ 3 * r ^ 2))
  have hΦ_m : Measurable Φ :=
    (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))).indicator
      measurableSet_Ioc
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    have heq : (fun r => r ^ 2 * Φ r) = (Ioc 0 Λ).indicator (fun _ => 1 / (16 * π ^ 3)) := by
      ext r
      by_cases hr : r ∈ Ioc (0 : ℝ) Λ
      · simp only [Φ, Set.indicator_of_mem hr]
        have hr0 : r ≠ 0 := hr.1.ne'
        field_simp [hr0, Real.pi_pos.ne']
      · simp [Φ, Set.indicator_of_notMem hr]
    rw [heq]
    have hsub : Ioc (0 : ℝ) Λ ⊆ Ioi 0 := fun _ hr => hr.1
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub]
    exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbase := integrable_vec3_spherical (norm_stdBasis 2) Φ (fun _ => 1) hΦ_m measurable_const
    hΦ_int (by simpa using Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine hbase.congr ?_
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  filter_upwards [h0] with k hk
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
  simp only [mul_one, pfCouplingDivSqrtRad, Φ]
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte, Set.indicator_of_mem (show ‖k‖ ∈ Ioc 0 Λ from ⟨hkpos, hle⟩)]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · simp [hle]

lemma measurable_pfCouplingDivSqrtRad (Λ : ℝ) : Measurable (pfCouplingDivSqrtRad Λ) :=
  Measurable.ite measurableSet_Iic
    (measurable_const.div (measurable_const.mul measurable_id)) measurable_const

/-- The `f / √ω` partner of `pfCouplingVec hΛ μ` inside `TransversePhotonSpace 3`. -/
def pfCouplingVecDivSqrtOmega {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) : Phot3 :=
  transverseOfRealRad (pfCouplingDivSqrtRad Λ) (stdBasis μ)
    (measurable_pfCouplingDivSqrtRad Λ) (integrable_pfCouplingDivSqrtRad_sq hΛ)

lemma pfCouplingVec_le_sqrt_omega_mul {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      ‖(pfCouplingVec hΛ μ).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖(pfCouplingVecDivSqrtOmega hΛ μ).toLp k‖ := by
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  filter_upwards [h0,
    transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis μ)
      (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ),
    transverseOfRealRad_coeFn_ae (pfCouplingDivSqrtRad Λ) (stdBasis μ)
      (measurable_pfCouplingDivSqrtRad Λ) (integrable_pfCouplingDivSqrtRad_sq hΛ)] with k hk h1 h2
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
  unfold pfCouplingVec pfCouplingVecDivSqrtOmega
  rw [h1, h2, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  unfold pfCouplingRad pfCouplingDivSqrtRad
  by_cases hle : ‖k‖ ≤ Λ
  · simp only [hle, ↓reduceIte]
    have hpos1 : 0 ≤ Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ 1 / (Real.sqrt ((2 * π) ^ 3 * 2) * ‖k‖) := by positivity
    rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
    conv_rhs => rw [← mul_assoc]
    refine le_of_eq (congrArg (· * ‖vecToComplex 3 (transverseProj k (stdBasis μ))‖) ?_)
    have hsq : Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) =
        Real.sqrt ‖k‖ * (1 / (Real.sqrt ((2 * π) ^ 3 * 2) * ‖k‖)) := by
      have hrhs_nn : 0 ≤ Real.sqrt ‖k‖ * (1 / (Real.sqrt ((2 * π) ^ 3 * 2) * ‖k‖)) := by positivity
      rw [← Real.sqrt_sq hrhs_nn]
      congr 1
      conv_rhs =>
        rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hkpos.le, Real.sq_sqrt (by positivity)]
      field_simp [hkpos.ne', Real.pi_pos.ne']
    exact hsq
  · simp [hle]

lemma Hf_form_domain_le_createDomain_pfCoupling {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    ((Hf 3).form (Hf_bddBelow 3)).domain ≤ createDomain (pfCouplingVec hΛ μ) :=
  dGamma_form_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
    (pfCouplingVec hΛ μ) (photonEnergyOp_inner_sq_le _ _ (pfCouplingVec_le_sqrt_omega_mul hΛ μ))

lemma Hf_domain_le_createDomain_pfCoupling {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    (Hf 3).toPMap.domain ≤ createDomain (pfCouplingVec hΛ μ) :=
  dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
    (pfCouplingVec hΛ μ) (photonEnergyOp_inner_sq_le _ _ (pfCouplingVec_le_sqrt_omega_mul hΛ μ))

/-- Generic infrared-cutoff `f / √ω` witness: if `f : Phot3` vanishes a.e. on `{‖k‖ < k1}`
(`k1 > 0`), then `‖f(k)‖ ≤ √‖k‖ · ‖(k1^{-1/2} • f)(k)‖` a.e. -/
lemma ir_cutoff_le_sqrt_omega_mul {k1 : ℝ} (hk1 : 0 < k1) (f : Phot3)
    (hsupp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k1 → f.toLp k = 0) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖(((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • f.toLp k‖ := by
  filter_upwards [hsupp] with k hk
  by_cases hlt : ‖k‖ < k1
  · rw [hk hlt, smul_zero, norm_zero, mul_zero]
  · have hge : k1 ≤ ‖k‖ := not_lt.1 hlt
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      ← mul_assoc]
    have h1 : 1 ≤ Real.sqrt ‖k‖ * (Real.sqrt k1)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 hk1)]
      exact Real.sqrt_le_sqrt hge
    nlinarith [norm_nonneg (f.toLp k)]

lemma partITrialVecK_le_sqrt_omega_mul (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      ‖(partITrialVecK μ ε hm hk1 (K := K)).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • partITrialVecK μ ε hm hk1 (K := K)).toLp k‖ := by
  have hsupp : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖k‖ < k1 → (partITrialVecK μ ε hm hk1 (K := K)).toLp k = 0 := by
    filter_upwards [mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k1 K) ε
      (measurable_partIRadProfile 0 m k1 K) (integrable_partIRadProfile_sq 0 2 hm hk1)] with k hk hlt
    rw [partITrialVecK, hk]
    have hnot : ‖k‖ ∉ Icc k1 K := fun hmem => not_lt_of_ge hmem.1 hlt
    simp [partIRadProfile, Set.indicator_of_notMem hnot]
  filter_upwards [ir_cutoff_le_sqrt_omega_mul hk1 (partITrialVecK μ ε hm hk1 (K := K)) hsupp,
    Lp.coeFn_smul (((Real.sqrt k1)⁻¹ : ℝ) : ℂ) (partITrialVecK μ ε hm hk1 (K := K)).toLp] with k h1 h2
  change ‖(partITrialVecK μ ε hm hk1 (K := K)).toLp k‖ ≤
    Real.sqrt ‖k‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • (partITrialVecK μ ε hm hk1 (K := K)).toLp) k‖
  rwa [h2, Pi.smul_apply]

end RelativeBounds

/-! ### 3. Concrete Lemma 5.3 (`lem:weyl`, Coherent Translation on `Fock3`) -/

section ConcreteWeylShift

/-- `partITrialVec` lies in `D(photonEnergyOp 3)` and satisfies `ω f_ε = partITrialVecOmega`. -/
lemma partITrialVec_mem_photonEnergyOp_domain (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    ∃ hmem : partITrialVec ε hm hk1 (K := K) ∈ (photonEnergyOp 3).toPMap.domain,
      (photonEnergyOp 3).toPMap ⟨partITrialVec ε hm hk1 (K := K), hmem⟩ =
        partITrialVecOmega ε hm hk1 (K := K) := by
  have hae : (fun k : Vec3 => (‖k‖ : ℂ) • (partITrialVec ε hm hk1 (K := K)).toLp k) =ᵐ[volume]
      (partITrialVecOmega ε hm hk1 (K := K)).toLp := by
    filter_upwards [transverseOfRealRad_coeFn_ae (partIRadProfile 0 m k1 K) ε
        (measurable_partIRadProfile 0 m k1 K) (by simpa using integrable_partIRadProfile_sq 0 0 hm hk1),
      transverseOfRealRad_coeFn_ae (partIRadProfile 1 m k1 K) ε
        (measurable_partIRadProfile 1 m k1 K) (by simpa using integrable_partIRadProfile_sq 1 0 hm hk1)]
      with k h0 h1
    rw [partITrialVec, partITrialVecOmega, h0, h1, smul_smul, ← Complex.ofReal_mul]
    congr 2
    unfold partIRadProfile
    by_cases hmem : ‖k‖ ∈ Icc k1 K
    · simp [Set.indicator_of_mem hmem]; ring
    · simp [Set.indicator_of_notMem hmem]
  have hmem : partITrialVec ε hm hk1 (K := K) ∈ (photonEnergyOp 3).toPMap.domain :=
    (Lp.memLp (partITrialVecOmega ε hm hk1 (K := K)).toLp).ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 continuous_norm.measurable ⟨_, hmem⟩).trans hae

/-- `partITrialVec` lies in `D(photonMomentumOp 3 μ)` and satisfies `k_μ f_ε = partITrialVecK`. -/
lemma partITrialVec_mem_photonMomentumOp_domain (μ : Fin 3) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) :
    ∃ hmem : partITrialVec ε hm hk1 (K := K) ∈ (photonMomentumOp 3 μ).toPMap.domain,
      (photonMomentumOp 3 μ).toPMap ⟨partITrialVec ε hm hk1 (K := K), hmem⟩ =
        partITrialVecK μ ε hm hk1 (K := K) := by
  have hae : (fun k : Vec3 => (k μ : ℂ) • (partITrialVec ε hm hk1 (K := K)).toLp k) =ᵐ[volume]
      (partITrialVecK μ ε hm hk1 (K := K)).toLp := by
    filter_upwards [transverseOfRealRad_coeFn_ae (partIRadProfile 0 m k1 K) ε
        (measurable_partIRadProfile 0 m k1 K) (by simpa using integrable_partIRadProfile_sq 0 0 hm hk1),
      mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k1 K) ε
        (measurable_partIRadProfile 0 m k1 K) (integrable_partIRadProfile_sq 0 2 hm hk1)]
      with k h0 h1
    change (k μ : ℂ) • (partITrialVec ε hm hk1 (K := K)).toLp k =
      (partITrialVecK μ ε hm hk1 (K := K)).toLp k
    rw [partITrialVec, partITrialVecK, h0, h1, smul_smul, ← Complex.ofReal_mul]
  have hmem : partITrialVec ε hm hk1 (K := K) ∈ (photonMomentumOp 3 μ).toPMap.domain :=
    (Lp.memLp (partITrialVecK μ ε hm hk1 (K := K)).toLp).ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 _ μ).measurable ⟨_, hmem⟩).trans hae

/-- **Paper II, Lemma 5.3 (`lem:weyl`, field-energy quadratic form shift on ALL `ψ ∈ Q(H_f)`)**:
for any `θ : ℝ` and `ψ ∈ Q(H_f)`, `W(θ f_ε) ψ ∈ Q(H_f)` and
`q_{H_f}[W(θ f_ε) ψ] = q_{H_f}[ψ] + θ Re ⟪ψ, Φ(ω f_ε) ψ⟫ + θ² Re ⟪f_ε, ω f_ε⟫ ‖ψ‖²`. -/
theorem lem_weyl_Hf_form (θ : ℝ) (ε : Vec3) {m k1 K : ℝ} (hm : 0 < m) (hk1 : 0 < k1)
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    let f := partITrialVec ε hm hk1 (K := K)
    let ωf := partITrialVecOmega ε hm hk1 (K := K)
    ∃ (hmem : weylOp ((θ : ℂ) • f) ψ.1 ∈ ((Hf 3).form (Hf_bddBelow 3)).domain)
      (hcr : ψ.1 ∈ createDomain ωf),
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨weylOp ((θ : ℂ) • f) ψ.1, hmem⟩ =
        ((Hf 3).form (Hf_bddBelow 3)).eval ψ +
          θ * (⟪(ψ : Fock3), fieldOp ωf ⟨ψ.1, hcr⟩⟫_ℂ).re +
          θ ^ 2 * (⟪f, ωf⟫_ℂ).re * ‖(ψ : Fock3)‖ ^ 2 := by
  intro f ωf
  obtain ⟨hf_dom, hω_eq⟩ := partITrialVec_mem_photonEnergyOp_domain ε hm hk1 (K := K)
  let g : (photonEnergyOp 3).toPMap.domain := (θ : ℂ) • ⟨f, hf_dom⟩
  have hTg : (photonEnergyOp 3).toPMap g = (θ : ℂ) • ωf := by
    change (photonEnergyOp 3).toPMap ((θ : ℂ) • ⟨f, hf_dom⟩) = _
    rw [LinearPMap.map_smul, hω_eq]
  obtain ⟨hmem, hform⟩ := dGamma_form_weylOp (photonEnergyOp 3)
    (photonEnergyOp_isSemiboundedBelow_zero 3) g ψ
  have hωf_supp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k1 → ωf.toLp k = 0 := by
    filter_upwards [transverseOfRealRad_coeFn_ae (partIRadProfile 1 m k1 K) ε
      (measurable_partIRadProfile 1 m k1 K) (by simpa using integrable_partIRadProfile_sq 1 0 hm hk1)]
      with k hk hlt
    change (partITrialVecOmega ε hm hk1 (K := K)).toLp k = 0
    rw [partITrialVecOmega, hk]
    have hnot : ‖k‖ ∉ Icc k1 K := fun hmem => not_lt_of_ge hmem.1 hlt
    simp [partIRadProfile, Set.indicator_of_notMem hnot]
  have hωf_bd : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖ωf.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • ωf).toLp k‖ := by
    filter_upwards [ir_cutoff_le_sqrt_omega_mul hk1 ωf hωf_supp,
      Lp.coeFn_smul (((Real.sqrt k1)⁻¹ : ℝ) : ℂ) ωf.toLp] with k h1 h2
    change ‖ωf.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • ωf.toLp) k‖
    rwa [h2, Pi.smul_apply]
  have hcr : ψ.1 ∈ createDomain ωf :=
    dGamma_form_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
      ωf (photonEnergyOp_inner_sq_le _ _ hωf_bd) ψ.2
  refine ⟨hmem, hcr, ?_⟩
  change ((dGamma (photonEnergyOp 3)).form
      (dGamma_bddBelow_of_nonneg (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3))).eval
      ⟨weylOp (g : Phot3) ψ.1, hmem⟩ = _
  rw [hform]
  have hfield_re : (⟪(ψ : Fock3), fieldOp ωf ⟨ψ.1, hcr⟩⟫_ℂ).re =
      2 * (⟪(ψ : Fock3), annihilate ωf ⟨ψ.1, hcr⟩⟫_ℂ).re := by
    change (⟪(ψ : Fock3), create ωf ⟨ψ.1, hcr⟩ + annihilate ωf ⟨ψ.1, hcr⟩⟫_ℂ).re = _
    rw [inner_add_right, Complex.add_re]
    have hcr_re : (⟪(ψ : Fock3), create ωf ⟨ψ.1, hcr⟩⟫_ℂ).re =
        (⟪(ψ : Fock3), annihilate ωf ⟨ψ.1, hcr⟩⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
      exact congrArg Complex.re (inner_create_eq_inner_annihilate ωf ⟨ψ.1, hcr⟩ ⟨ψ.1, hcr⟩)
    linarith
  have hann_smul : ∀ (hTg_dom : ψ.1 ∈ createDomain ((photonEnergyOp 3).toPMap g)),
      2 * (⟪(ψ : Fock3), annihilate ((photonEnergyOp 3).toPMap g) ⟨ψ.1, hTg_dom⟩⟫_ℂ).re =
        θ * (⟪(ψ : Fock3), fieldOp ωf ⟨ψ.1, hcr⟩⟫_ℂ).re := fun hTg_dom => by
    have ha_eq : annihilate ((photonEnergyOp 3).toPMap g) ⟨ψ.1, hTg_dom⟩ =
        (θ : ℂ) • annihilate ωf ⟨ψ.1, hcr⟩ := by
      rw [annihilate_eq_of_eq hTg hTg_dom (createDomain_smul (θ : ℂ) hcr),
        annihilate_smul (θ : ℂ) ⟨ψ.1, hcr⟩, Complex.conj_ofReal]
      rfl
    rw [ha_eq, inner_smul_right, Complex.re_ofReal_mul, hfield_re]; ring
  have hgg_re : (⟪(g : Phot3), (photonEnergyOp 3).toPMap g⟫_ℂ).re = θ ^ 2 * (⟪f, ωf⟫_ℂ).re := by
    change (⟪(θ : ℂ) • f, (photonEnergyOp 3).toPMap g⟫_ℂ).re = _
    rw [hTg, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [hann_smul, hgg_re]; rfl

/-- **Exact Weyl shift of `P_{f,μ}` on ALL `ψ ∈ D(H_f)`**:
for any `g ∈ D(ω)` whose `k_μ g` satisfies the energy bound `‖(k_μ g)(k)‖ ≤ √‖k‖ · ‖h(k)‖` a.e.,
and any `ψ ∈ D(H_f)`, we have `W(g) ψ ∈ D(P_{f,μ})` and
`P_{f,μ} (W(g) ψ) = W(g) (P_{f,μ} ψ + Φ(k_μ g) ψ + ⟪g, k_μ g⟫ • ψ)`. -/
theorem Pf_weylOp_of_Hf_domain (μ : Fin 3) (g : (photonEnergyOp 3).toPMap.domain)
    (h : Phot3)
    (hbd : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖((photonMomentumOp 3 μ).toPMap
        ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖h.toLp k‖)
    (ψ : (Hf 3).toPMap.domain) :
    let kg : Phot3 := (photonMomentumOp 3 μ).toPMap
      ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩
    let hkg_dom : ψ.1 ∈ createDomain kg :=
      dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
        kg (photonEnergyOp_inner_sq_le kg h hbd) ψ.2
    ∃ hmem : weylOp g.1 ψ.1 ∈ (Pf 3 μ).toPMap.domain,
      (Pf 3 μ).toPMap ⟨weylOp g.1 ψ.1, hmem⟩ =
        weylOp g.1
          ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ +
            fieldOp kg ⟨ψ.1, hkg_dom⟩ +
            ⟪g.1, kg⟫_ℂ • ψ.1) := by
  intro kg hkg_dom
  have hkg_bd := photonEnergyOp_inner_sq_le kg h hbd
  let gd : (photonMomentumOp 3 μ).toPMap.domain :=
    ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩
  let E : Submodule ℂ Fock3 :=
    Submodule.span ℂ {φ : Fock3 | ∃ f : (photonEnergyOp 3).toPMap.domain, φ = expVec f.1}
  have hE_Hf : E ≤ (Hf 3).toPMap.domain := (dGamma_hasCore_expVec (photonEnergyOp 3)).le_domain
  -- Establish the Weyl shift identity on the exponential core `E` of `Hf 3`.
  have hspan : ∀ (φ : Fock3) (hφ : φ ∈ E),
      ∃ hmem : weylOp g.1 φ ∈ (Pf 3 μ).toPMap.domain,
        (Pf 3 μ).toPMap ⟨weylOp g.1 φ, hmem⟩ =
          weylOp g.1
            ((Pf 3 μ).toPMap ⟨φ, Hf_domain_le_Pf_domain μ (hE_Hf hφ)⟩ +
              fieldOp kg ⟨φ, dGamma_domain_le_createDomain (photonEnergyOp 3)
                (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf hφ)⟩ +
              ⟪g.1, kg⟫_ℂ • φ) := fun φ hφ => by
    refine Submodule.span_induction (p := fun φ hφ =>
        ∃ hmem : weylOp g.1 φ ∈ (Pf 3 μ).toPMap.domain,
          (Pf 3 μ).toPMap ⟨weylOp g.1 φ, hmem⟩ =
            weylOp g.1
              ((Pf 3 μ).toPMap ⟨φ, Hf_domain_le_Pf_domain μ (hE_Hf hφ)⟩ +
                fieldOp kg ⟨φ, dGamma_domain_le_createDomain (photonEnergyOp 3)
                  (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf hφ)⟩ +
                ⟪g.1, kg⟫_ℂ • φ)) ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩
      let fd : (photonMomentumOp 3 μ).toPMap.domain :=
        ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩
      exact dGamma_weylOp_expVec (photonMomentumOp 3 μ) gd fd
    · refine ⟨by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
      have h0a : (⟨weylOp g.1 0, by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          (Pf 3 μ).toPMap.domain) = 0 := Subtype.ext (map_zero _)
      have h0b : (⟨0, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.zero_mem E))⟩ :
          (Pf 3 μ).toPMap.domain) = 0 := rfl
      have h0c : (⟨0, dGamma_domain_le_createDomain (photonEnergyOp 3)
          (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd
          (hE_Hf (Submodule.zero_mem E))⟩ : (fieldOp kg).domain) = 0 := rfl
      rw [h0a, h0b, h0c, LinearPMap.map_zero, LinearPMap.map_zero, smul_zero,
        add_zero, add_zero, map_zero]
    · intro φ₁ φ₂ hφ₁ hφ₂ ⟨hm₁, heq₁⟩ ⟨hm₂, heq₂⟩
      have hm : weylOp g.1 (φ₁ + φ₂) ∈ (Pf 3 μ).toPMap.domain := by
        rw [map_add]; exact Submodule.add_mem _ hm₁ hm₂
      refine ⟨hm, ?_⟩
      have ha1 : (⟨weylOp g.1 (φ₁ + φ₂), hm⟩ : (Pf 3 μ).toPMap.domain) =
          ⟨weylOp g.1 φ₁, hm₁⟩ + ⟨weylOp g.1 φ₂, hm₂⟩ := Subtype.ext (map_add _ _ _)
      have ha2 : (⟨φ₁ + φ₂, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.add_mem _ hφ₁ hφ₂))⟩ :
          (Pf 3 μ).toPMap.domain) =
          ⟨φ₁, Hf_domain_le_Pf_domain μ (hE_Hf hφ₁)⟩ +
          ⟨φ₂, Hf_domain_le_Pf_domain μ (hE_Hf hφ₂)⟩ := rfl
      have ha3 : (⟨φ₁ + φ₂, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd
            (hE_Hf (Submodule.add_mem _ hφ₁ hφ₂))⟩ : (fieldOp kg).domain) =
          ⟨φ₁, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf hφ₁)⟩ +
          ⟨φ₂, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf hφ₂)⟩ := rfl
      rw [ha1, ha2, ha3, LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_add,
        heq₁, heq₂, ← map_add, smul_add]
      congr 1; abel
    · intro c φ₁ hφ₁ ⟨hm₁, heq₁⟩
      have hm : weylOp g.1 (c • φ₁) ∈ (Pf 3 μ).toPMap.domain := by
        rw [map_smul]; exact Submodule.smul_mem _ c hm₁
      refine ⟨hm, ?_⟩
      have hs1 : (⟨weylOp g.1 (c • φ₁), hm⟩ : (Pf 3 μ).toPMap.domain) =
          c • ⟨weylOp g.1 φ₁, hm₁⟩ := Subtype.ext (map_smul _ _ _)
      have hs2 : (⟨c • φ₁, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.smul_mem _ c hφ₁))⟩ :
          (Pf 3 μ).toPMap.domain) =
          c • ⟨φ₁, Hf_domain_le_Pf_domain μ (hE_Hf hφ₁)⟩ := rfl
      have hs3 : (⟨c • φ₁, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd
            (hE_Hf (Submodule.smul_mem _ c hφ₁))⟩ : (fieldOp kg).domain) =
          c • ⟨φ₁, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf hφ₁)⟩ := rfl
      rw [hs1, hs2, hs3, LinearPMap.map_smul, LinearPMap.map_smul, LinearPMap.map_smul,
        heq₁, ← map_smul, smul_add, smul_add, smul_comm c]
  -- Close from `E` to ALL `ψ ∈ D(Hf 3)` using `norm_Pf_le_norm_Hf` and `norm_fieldOp_sq_le_dGamma`.
  have hcore_eq : ((Hf 3).toPMap.domRestrict E).closure = (Hf 3).toPMap :=
    LinearPMap.hasCore_def (dGamma_hasCore_expVec (photonEnergyOp 3))
  have hcl_S : ((Hf 3).toPMap.domRestrict E).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨(Hf 3).toPMap, (Hf 3).isClosed, LinearPMap.domRestrict_le⟩
  have hgraph : (ψ.1, (Hf 3).toPMap ψ) ∈
      ((Hf 3).toPMap.domRestrict E).graph.topologicalClosure := by
    rw [hcl_S.graph_closure_eq_closure_graph, hcore_eq]
    exact (Hf 3).toPMap.mem_graph ψ
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hseq_E : ∀ k, (seq k).1 ∈ E := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, _⟩ := hmk
    exact hw1 ▸ w.2.1
  have hseq_val : ∀ k, (seq k).2 = (Hf 3).toPMap ⟨(seq k).1, hE_Hf (hseq_E k)⟩ := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    have hw_eq : (⟨(seq k).1, hE_Hf (hseq_E k)⟩ : (Hf 3).toPMap.domain) = ⟨w.1, w.2.2⟩ :=
      Subtype.ext hw1.symm
    rw [← hw2, hw_eq]; rfl
  have ht1 : Tendsto (fun k => (seq k).1) atTop (𝓝 ψ.1) :=
    (continuous_fst.tendsto _).comp hseq_tend
  have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((Hf 3).toPMap ψ)) :=
    (continuous_snd.tendsto _).comp hseq_tend
  have ht_Pf : Tendsto (fun k => (Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩)
      atTop (𝓝 ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 ht2)
    let δ : (Hf 3).toPMap.domain := ⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ
    have h1 : (Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩ -
        (Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ =
        (Pf 3 μ).toPMap ⟨δ.1, Hf_domain_le_Pf_domain μ δ.2⟩ := by
      rw [← LinearPMap.map_sub]; rfl
    have h2 : (seq k).2 - (Hf 3).toPMap ψ = (Hf 3).toPMap δ := by
      change (seq k).2 - (Hf 3).toPMap ψ = (Hf 3).toPMap (⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ)
      rw [LinearPMap.map_sub, ← hseq_val k]
    rw [h1, h2]
    exact norm_Pf_le_norm_Hf μ δ
  have ht_field : Tendsto (fun k =>
      fieldOp kg ⟨(seq k).1, dGamma_domain_le_createDomain (photonEnergyOp 3)
        (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf (hseq_E k))⟩)
      atTop (𝓝 (fieldOp kg ⟨ψ.1, hkg_dom⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun k =>
        4 * ‖h‖ ^ 2 * (‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (Hf 3).toPMap ψ‖) +
          2 * ‖kg‖ ^ 2 * ‖(seq k).1 - ψ.1‖ ^ 2) atTop (𝓝 0) := by
      have h10 := tendsto_iff_norm_sub_tendsto_zero.1 ht1
      have h20 := tendsto_iff_norm_sub_tendsto_zero.1 ht2
      simpa using ((h10.mul h20).const_mul (4 * ‖h‖ ^ 2)).add
        ((h10.pow 2).const_mul (2 * ‖kg‖ ^ 2))
    have hsq_le : ∀ k,
        ‖fieldOp kg ⟨(seq k).1, dGamma_domain_le_createDomain (photonEnergyOp 3)
              (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf (hseq_E k))⟩ -
            fieldOp kg ⟨ψ.1, hkg_dom⟩‖ ^ 2 ≤
          4 * ‖h‖ ^ 2 * (‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (Hf 3).toPMap ψ‖) +
            2 * ‖kg‖ ^ 2 * ‖(seq k).1 - ψ.1‖ ^ 2 := fun k => by
      let δ : (Hf 3).toPMap.domain := ⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ
      have hdiff : fieldOp kg ⟨(seq k).1, dGamma_domain_le_createDomain (photonEnergyOp 3)
              (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf (hseq_E k))⟩ -
            fieldOp kg ⟨ψ.1, hkg_dom⟩ =
          fieldOp kg ⟨δ.1, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd δ.2⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      rw [hdiff]
      refine (norm_fieldOp_sq_le_dGamma (photonEnergyOp 3)
        (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd δ).trans ?_
      have hδ1 : (δ : Fock3) = (seq k).1 - ψ.1 := rfl
      have hδ2 : (Hf 3).toPMap δ = (seq k).2 - (Hf 3).toPMap ψ := by
        change (Hf 3).toPMap (⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ) = _
        rw [LinearPMap.map_sub, ← hseq_val k]
      have hre : (⟪(δ : Fock3), (dGamma (photonEnergyOp 3)).toPMap δ⟫_ℂ).re ≤
          ‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (Hf 3).toPMap ψ‖ := by
        calc (⟪(δ : Fock3), (dGamma (photonEnergyOp 3)).toPMap δ⟫_ℂ).re
            ≤ ‖(δ : Fock3)‖ * ‖(Hf 3).toPMap δ‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ = ‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (Hf 3).toPMap ψ‖ := by rw [hδ1, hδ2]
      rw [hδ1] at hre ⊢
      gcongr
    have hsq0 := squeeze_zero (fun _ => sq_nonneg _) hsq_le hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  let target : Fock3 :=
    weylOp g.1 ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ +
      fieldOp kg ⟨ψ.1, hkg_dom⟩ + ⟪g.1, kg⟫_ℂ • ψ.1)
  have ht_lhs : Tendsto (fun k => weylOp g.1 (seq k).1) atTop (𝓝 (weylOp g.1 ψ.1)) :=
    ((weylOp g.1).continuous.tendsto ψ.1).comp ht1
  have ht_rhs : Tendsto (fun k =>
      (Pf 3 μ).toPMap ⟨weylOp g.1 (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩)
      atTop (𝓝 target) := by
    have heq_k : ∀ k, (Pf 3 μ).toPMap ⟨weylOp g.1 (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩ =
        weylOp g.1 ((Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩ +
          fieldOp kg ⟨(seq k).1, dGamma_domain_le_createDomain (photonEnergyOp 3)
            (photonEnergyOp_isSemiboundedBelow_zero 3) kg hkg_bd (hE_Hf (hseq_E k))⟩ +
          ⟪g.1, kg⟫_ℂ • (seq k).1) := fun k => (hspan (seq k).1 (hseq_E k)).2
    simp_rw [heq_k]
    exact ((weylOp g.1).continuous.tendsto _).comp
      ((ht_Pf.add ht_field).add (tendsto_const_nhds.smul ht1))
  have hmem_graph : (weylOp g.1 ψ.1, target) ∈ (Pf 3 μ).toPMap.graph :=
    (Pf 3 μ).isClosed.mem_of_tendsto (ht_lhs.prodMk_nhds ht_rhs)
      (Eventually.of_forall fun k =>
        (Pf 3 μ).toPMap.mem_graph ⟨weylOp g.1 (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩)
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨w, hw1, hw2⟩ := hmem_graph
  have hw1' : w.1 = weylOp g.1 ψ.1 := hw1
  refine ⟨hw1' ▸ w.2, ?_⟩
  have hweq : (⟨weylOp g.1 ψ.1, hw1' ▸ w.2⟩ : (Pf 3 μ).toPMap.domain) = w := Subtype.ext hw1'.symm
  rw [hweq, hw2]

/-- **Paper II, Lemma 5.3 (`lem:weyl`, field momentum shift for the Part I trial vector `f_ε`)**:
for any `θ : ℝ` and `ψ ∈ D(H_f)`, `W(θ f_ε) ψ ∈ D(P_{f,μ})` and
`P_{f,μ} (W(θ f_ε) ψ) = W(θ f_ε) (P_{f,μ} ψ + θ • Φ(k_μ f_ε) ψ)` (using `⟪f_ε, k_μ f_ε⟫ = 0`). -/
theorem lem_weyl_Pf_partI (μ : Fin 3) (θ : ℝ) (ε : Vec3) {m k1 K : ℝ}
    (hm : 0 < m) (hk1 : 0 < k1) (ψ : (Hf 3).toPMap.domain) :
    let f := partITrialVec ε hm hk1 (K := K)
    let kf := partITrialVecK μ ε hm hk1 (K := K)
    ∃ (hmem : weylOp ((θ : ℂ) • f) ψ.1 ∈ (Pf 3 μ).toPMap.domain)
      (hcr : ψ.1 ∈ createDomain kf),
      (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) ψ.1, hmem⟩ =
        weylOp ((θ : ℂ) • f)
          ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ +
            (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr⟩) := by
  intro f kf
  obtain ⟨hf_ω, _⟩ := partITrialVec_mem_photonEnergyOp_domain ε hm hk1 (K := K)
  obtain ⟨hf_k, hk_eq⟩ := partITrialVec_mem_photonMomentumOp_domain μ ε hm hk1 (K := K)
  let g : (photonEnergyOp 3).toPMap.domain := (θ : ℂ) • ⟨f, hf_ω⟩
  have hkg_eq : (photonMomentumOp 3 μ).toPMap
      ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩ = (θ : ℂ) • kf := by
    have hsub : (⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩ :
        (photonMomentumOp 3 μ).toPMap.domain) = (θ : ℂ) • ⟨f, hf_k⟩ := rfl
    rw [hsub, LinearPMap.map_smul, hk_eq]
  let h : Phot3 := (θ : ℂ) • ((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • kf)
  have hbd : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖((photonMomentumOp 3 μ).toPMap
        ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩).toLp k‖ ≤
        Real.sqrt ‖k‖ * ‖h.toLp k‖ := by
    rw [hkg_eq]
    filter_upwards [partITrialVecK_le_sqrt_omega_mul μ ε hm hk1 (K := K),
      Lp.coeFn_smul (θ : ℂ) kf.toLp,
      Lp.coeFn_smul (θ : ℂ) ((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • kf).toLp] with k hk h1 h2
    change ‖((θ : ℂ) • kf.toLp) k‖ ≤
      Real.sqrt ‖k‖ * ‖((θ : ℂ) • ((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • kf).toLp) k‖
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul]
    calc ‖(θ : ℂ)‖ * ‖kf.toLp k‖
        ≤ ‖(θ : ℂ)‖ * (Real.sqrt ‖k‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • kf).toLp k‖) :=
          mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = Real.sqrt ‖k‖ * (‖(θ : ℂ)‖ * ‖((((Real.sqrt k1)⁻¹ : ℝ) : ℂ) • kf).toLp k‖) := by ring
  obtain ⟨hmem, hshift⟩ := Pf_weylOp_of_Hf_domain μ g h hbd ψ
  have hcr : ψ.1 ∈ createDomain kf :=
    dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
      kf (photonEnergyOp_inner_sq_le _ _ (partITrialVecK_le_sqrt_omega_mul μ ε hm hk1 (K := K))) ψ.2
  refine ⟨hmem, hcr, ?_⟩
  change (Pf 3 μ).toPMap ⟨weylOp g.1 ψ.1, hmem⟩ = _
  rw [hshift]
  congr 1
  have hinner0 : ⟪g.1, (photonMomentumOp 3 μ).toPMap
      ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩⟫_ℂ = 0 := by
    rw [hkg_eq]
    change ⟪(θ : ℂ) • f, (θ : ℂ) • kf⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, partITrialVec_inner_k_eq_zero μ ε hm hk1, mul_zero,
      mul_zero]
  have hf_smul : ∀ (hdom : ψ.1 ∈ createDomain ((photonMomentumOp 3 μ).toPMap
      ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩)),
      fieldOp ((photonMomentumOp 3 μ).toPMap
        ⟨g.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ g.2⟩) ⟨ψ.1, hdom⟩ =
        (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr⟩ := fun hdom => by
    rw [fieldOp_eq_of_eq hkg_eq hdom (createDomain_smul (θ : ℂ) hcr),
      fieldOp_smul_real θ kf ⟨ψ.1, hcr⟩]
    rfl
  rw [hinner0, zero_smul, add_zero, hf_smul]

/-- **Paper II, Lemma 5.3 (`lem:weyl`, vector potential shift for `pfCouplingVec`)**:
for `0 < k1 < K ≤ Λ`, `θ, e : ℝ`, and `ψ ∈ createDomain (pfCouplingVec hΛ μ)`,
`e • Φ(u_{Λ,0,μ}) (W(θ f_ε) ψ) = W(θ f_ε) (e • Φ(u_{Λ,0,μ}) ψ + (2 θ e ε_μ S) • ψ)`. -/
theorem lem_weyl_vectorPotential {Λ m k1 K : ℝ} (hΛ : 0 < Λ) (hm : 0 < m)
    (hk1 : 0 < k1) (hK : k1 < K) (hKΛ : K ≤ Λ) (θ e : ℝ) (ε : Vec3) (μ : Fin 3)
    (ψ : createDomain (pfCouplingVec hΛ μ)) :
    let f := partITrialVec ε hm hk1 (K := K)
    (e : ℂ) • fieldOp (pfCouplingVec hΛ μ)
        ⟨weylOp ((θ : ℂ) • f) ψ.1, weylOp_mem_createDomain ((θ : ℂ) • f) _ ψ.2⟩ =
      weylOp ((θ : ℂ) • f)
        ((e : ℂ) • fieldOp (pfCouplingVec hΛ μ) ψ +
          ((2 * θ * e * ε μ * partIS m k1 K : ℝ) : ℂ) • ψ.1) := by
  intro f
  have hshift := vectorPotential_weyl_shift θ e f (pfCouplingVec hΛ μ) ψ
  have hinner : (⟪pfCouplingVec hΛ μ, f⟫_ℂ).re = ε μ * partIS m k1 K := by
    rw [pfCouplingVec_inner_partITrialVec μ ε hm hk1 hK hKΛ, Complex.ofReal_re]
  rw [hshift, hinner]
  congr 2; congr 1; push_cast; ring

/-- Concrete velocity component `V_{Λ,e,μ} ψ = P_{f,μ} ψ + e • Φ(u_{Λ,0,μ}) ψ` on `D(H_f)`. -/
def pfVelocity {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) : Fock3 :=
  (Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ +
    (e : ℂ) • fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩

private lemma weyl_velocity_combine (U : Fock3 ≃ₗᵢ[ℂ] Fock3) {a b c d e₁ e₂ : Fock3}
    (h1 : e₁ = U (a + b)) (h2 : e₂ = U (c + d)) :
    e₁ + e₂ = U ((a + c) + (b + d)) := by
  rw [h1, h2, ← map_add, add_add_add_comm]

private lemma weylOp_smul_mem_Hf_domain (θ : ℂ) (f : (photonEnergyOp 3).toPMap.domain)
    (ψ : (Hf 3).toPMap.domain) :
    weylOp (θ • f.1) ψ.1 ∈ (Hf 3).toPMap.domain := by
  have hg : ((θ • f : (photonEnergyOp 3).toPMap.domain) : Phot3) = θ • f.1 :=
    Submodule.coe_smul θ f
  rw [← hg]
  exact weylOp_mem_dGamma_domain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
    (θ • f) ψ.2

/-- **Paper II, Lemma 5.3 (`lem:weyl`, full velocity shift on `D(H_f)`)**:
for `0 < k1 < K ≤ Λ`, `θ, e : ℝ`, and `ψ ∈ D(H_f)`, `W(θ f_ε) ψ ∈ D(H_f)` and
`V_μ (W(θ f_ε) ψ) = W(θ f_ε) (V_μ ψ + θ • (Φ(k_μ f_ε) ψ + (2 e ε_μ S) • ψ))`. -/
theorem lem_weyl_velocity_partI {Λ m k1 K : ℝ} (hΛ : 0 < Λ) (hm : 0 < m)
    (hk1 : 0 < k1) (hK : k1 < K) (hKΛ : K ≤ Λ) (θ e : ℝ) (ε : Vec3) (μ : Fin 3)
    (ψ : (Hf 3).toPMap.domain) :
    let f := partITrialVec ε hm hk1 (K := K)
    let kf := partITrialVecK μ ε hm hk1 (K := K)
    ∃ (hmem : weylOp ((θ : ℂ) • f) ψ.1 ∈ (Hf 3).toPMap.domain)
      (hcr : ψ.1 ∈ createDomain kf),
      pfVelocity hΛ e μ ⟨weylOp ((θ : ℂ) • f) ψ.1, hmem⟩ =
        weylOp ((θ : ℂ) • f)
          (pfVelocity hΛ e μ ψ +
            (θ : ℂ) • (fieldOp kf ⟨ψ.1, hcr⟩ + ((2 * e * ε μ * partIS m k1 K : ℝ) : ℂ) • ψ.1)) := by
  intro f kf
  obtain ⟨hf_ω, _⟩ := partITrialVec_mem_photonEnergyOp_domain ε hm hk1 (K := K)
  have hmem : weylOp ((θ : ℂ) • f) ψ.1 ∈ (Hf 3).toPMap.domain :=
    weylOp_smul_mem_Hf_domain (θ : ℂ) ⟨f, hf_ω⟩ ψ
  obtain ⟨hPf_mem, hcr, hPf⟩ := lem_weyl_Pf_partI μ θ ε hm hk1 (K := K) ψ
  have hA := lem_weyl_vectorPotential hΛ hm hk1 hK hKΛ θ e ε μ
    ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩
  have h1 : (Pf 3 μ).toPMap ⟨weylOp ((θ : ℂ) • f) ψ.1, Hf_domain_le_Pf_domain μ hmem⟩ =
      weylOp ((θ : ℂ) • f)
        ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ + (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr⟩) :=
    hPf
  have h2 : (e : ℂ) • fieldOp (pfCouplingVec hΛ μ)
        ⟨weylOp ((θ : ℂ) • f) ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ hmem⟩ =
      weylOp ((θ : ℂ) • f)
        ((e : ℂ) • fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩ +
          ((2 * θ * e * ε μ * partIS m k1 K : ℝ) : ℂ) • ψ.1) :=
    hA
  refine ⟨hmem, hcr, ?_⟩
  have hcomb := weyl_velocity_combine (weylOp ((θ : ℂ) • f)) h1 h2
  have hcoef : (θ : ℂ) • (fieldOp kf ⟨ψ.1, hcr⟩ + ((2 * e * ε μ * partIS m k1 K : ℝ) : ℂ) • ψ.1) =
      (θ : ℂ) • fieldOp kf ⟨ψ.1, hcr⟩ + ((2 * θ * e * ε μ * partIS m k1 K : ℝ) : ℂ) • ψ.1 := by
    rw [smul_add, smul_smul]; congr 2; push_cast; ring
  rw [hcoef]
  exact hcomb

end ConcreteWeylShift

/-! ### 4. Concrete Symmetries: `O(3)` Rotation (Lemma 5.1), Dilation (Lemma 2.3), Charge Sign -/

section ConcreteSymmetries

/-- Concrete fiber quadratic form on `D(H_f)`:
`q_{P, m, Λ, e}(ψ) = (1 / (2 m)) ∑_μ ‖(P_μ - V_{Λ, e, μ}) ψ‖² + Re ⟪ψ, H_f ψ⟫`. -/
def pfFiberFormOnHf {Λ : ℝ} (hΛ : 0 < Λ) (m e : ℝ) (P : Vec3)
    (ψ : (Hf 3).toPMap.domain) : ℝ :=
  (1 / (2 * m)) * (∑ μ : Fin 3, ‖(P μ : ℂ) • ψ.1 - pfVelocity hΛ e μ ψ‖ ^ 2) +
    (⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re

/-- Exact `O(3)` rotation covariance of the sharp-cutoff vector potential `Φ(u_{Λ,0,μ})`. -/
theorem fieldOp_rotUnitary_pfCouplingVec (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (rotUnitary R)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    U (fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        fieldOp (pfCouplingVec hΛ ν) ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ ν hUψ⟩ := by
  intro U hUψ
  have hsq : U (fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) =
      fieldOp (rotUnitary R (pfCouplingVec hΛ μ))
        ⟨U ψ.1, secondQuantUnitary_mem_createDomain (rotUnitary R) (pfCouplingVec hΛ μ)
          (Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2)⟩ :=
    secondQuantUnitary_fieldOp (rotUnitary R) (pfCouplingVec hΛ μ)
      ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩
  rw [hsq]
  have hrot := rotUnitary_pfCouplingVec R hΛ μ
  have hsum_dom : ∀ ν : Fin 3, U ψ.1 ∈ createDomain (((R.1 ν μ : ℝ) : ℂ) • pfCouplingVec hΛ ν) :=
    fun ν => createDomain_smul _ (Hf_domain_le_createDomain_pfCoupling hΛ ν hUψ)
  have h12 : U ψ.1 ∈ createDomain ((((R.1 0 μ : ℝ) : ℂ) • pfCouplingVec hΛ 0) +
      (((R.1 1 μ : ℝ) : ℂ) • pfCouplingVec hΛ 1)) :=
    createDomain_add (hsum_dom 0) (hsum_dom 1)
  have h123 : U ψ.1 ∈ createDomain ((((R.1 0 μ : ℝ) : ℂ) • pfCouplingVec hΛ 0) +
      (((R.1 1 μ : ℝ) : ℂ) • pfCouplingVec hΛ 1) +
      (((R.1 2 μ : ℝ) : ℂ) • pfCouplingVec hΛ 2)) :=
    createDomain_add h12 (hsum_dom 2)
  have hrot3 : rotUnitary R (pfCouplingVec hΛ μ) =
      (((R.1 0 μ : ℝ) : ℂ) • pfCouplingVec hΛ 0) +
      (((R.1 1 μ : ℝ) : ℂ) • pfCouplingVec hΛ 1) +
      (((R.1 2 μ : ℝ) : ℂ) • pfCouplingVec hΛ 2) := by
    rw [hrot, Fin.sum_univ_three]
  rw [fieldOp_eq_of_eq hrot3 _ h123, fieldOp_add h12 (hsum_dom 2),
    fieldOp_add (hsum_dom 0) (hsum_dom 1), Fin.sum_univ_three]
  rw [fieldOp_smul_real (R.1 0 μ) (pfCouplingVec hΛ 0) ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ 0 hUψ⟩,
    fieldOp_smul_real (R.1 1 μ) (pfCouplingVec hΛ 1) ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ 1 hUψ⟩,
    fieldOp_smul_real (R.1 2 μ) (pfCouplingVec hΛ 2) ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ 2 hUψ⟩]
  rfl

/-- One-particle `O(3)` rotation covariance of `photonMomentumOp 3 μ`:
`rotUnitary R (k_μ • f) = ∑_ν R_{νμ} • (k_ν • (rotUnitary R f))` for `f ∈ D(ω)`. -/
lemma rotUnitary_photonMomentumOp (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (μ : Fin 3) (f : (photonEnergyOp 3).toPMap.domain) :
    have hRf : rotUnitary R f.1 ∈ (photonEnergyOp 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (photonEnergyOp_rotUnitary R))
        (conjUnitary_mem (rotUnitary R) (photonEnergyOp 3).toPMap f.2)
    rotUnitary R ((photonMomentumOp 3 μ).toPMap
        ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        (photonMomentumOp 3 ν).toPMap
          ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩ := by
  intro hRf
  apply TransversePhotonSpace.ext_ae
  have hqmp := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving
  let g : Fin 3 → Phot3 := fun ν =>
    (photonMomentumOp 3 ν).toPMap
      ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩
  have hsum_ae : ((∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) • g ν).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        ((k ν : ℂ) • (rotUnitary R f.1).toLp k) := by
    rw [Fin.sum_univ_three]
    filter_upwards [
      Lp.coeFn_add (((R.1 0 μ : ℝ) : ℂ) • (g 0).toLp + ((R.1 1 μ : ℝ) : ℂ) • (g 1).toLp)
        (((R.1 2 μ : ℝ) : ℂ) • (g 2).toLp),
      Lp.coeFn_add (((R.1 0 μ : ℝ) : ℂ) • (g 0).toLp) (((R.1 1 μ : ℝ) : ℂ) • (g 1).toLp),
      Lp.coeFn_smul ((R.1 0 μ : ℝ) : ℂ) (g 0).toLp,
      Lp.coeFn_smul ((R.1 1 μ : ℝ) : ℂ) (g 1).toLp,
      Lp.coeFn_smul ((R.1 2 μ : ℝ) : ℂ) (g 2).toLp,
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 _ (0 : Fin 3)).measurable
        ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain 0 hRf⟩,
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 _ (1 : Fin 3)).measurable
        ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain 1 hRf⟩,
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 _ (2 : Fin 3)).measurable
        ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain 2 hRf⟩]
      with k ha1 ha2 hs0 hs1 hs2 hm0 hm1 hm2
    simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_smul, Fin.sum_univ_three]
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs0, hs1, hs2,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    dsimp only [g, photonMomentumOp]
    rw [hm0, hm1, hm2]
  filter_upwards [rotUnitary_coeFn_ae R ((photonMomentumOp 3 μ).toPMap ⟨f.1, _⟩),
    hqmp.ae_eq_comp (transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 _ μ).measurable
      ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩),
    rotUnitary_coeFn_ae R f.1, hsum_ae] with k h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h4]
  unfold photonMomentumOp
  rw [h2, map_smul, ← h3, orthVecEquiv_inv_coord R k μ]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun ν _ => by rw [smul_smul]

/-- **Exact `O(3)` rotation covariance of `P_{f,μ}` on ALL `ψ ∈ D(H_f)`**:
`Γ(U_R) (P_{f,μ} ψ) = ∑_ν R_{νμ} • P_{f,ν} (Γ(U_R) ψ)`. -/
theorem Pf_rotUnitary_on_Hf_domain (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (rotUnitary R)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    U ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        (Pf 3 ν).toPMap ⟨U ψ.1, Hf_domain_le_Pf_domain ν hUψ⟩ := by
  intro U hUψ
  have hU_Hf : ∀ φ : (Hf 3).toPMap.domain,
      ∃ hUφ : U φ.1 ∈ (Hf 3).toPMap.domain,
        (Hf 3).toPMap ⟨U φ.1, hUφ⟩ = U ((Hf 3).toPMap φ) := fun φ => by
    have heq := congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R)
    have hmem_c : U φ.1 ∈ (LinearPMap.conjUnitary U (Hf 3).toPMap).domain :=
      conjUnitary_mem U (Hf 3).toPMap φ.2
    have hmem : U φ.1 ∈ (Hf 3).toPMap.domain := mem_domain_of_eq heq hmem_c
    refine ⟨hmem, ?_⟩
    rw [linearPMap_eq_apply heq.symm hmem hmem_c, sa_conjUnitary_apply U (Hf 3) φ]
  -- Establish on the exponential core `E` of `Hf 3`.
  let E : Submodule ℂ Fock3 :=
    Submodule.span ℂ {φ : Fock3 | ∃ f : (photonEnergyOp 3).toPMap.domain, φ = expVec f.1}
  have hE_Hf : E ≤ (Hf 3).toPMap.domain := (dGamma_hasCore_expVec (photonEnergyOp 3)).le_domain
  have hspan : ∀ (φ : Fock3) (hφ : φ ∈ E),
      U ((Pf 3 μ).toPMap ⟨φ, Hf_domain_le_Pf_domain μ (hE_Hf hφ)⟩) =
        ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
          (Pf 3 ν).toPMap ⟨U φ, Hf_domain_le_Pf_domain ν (hU_Hf ⟨φ, hE_Hf hφ⟩).1⟩ := fun φ hφ => by
    refine Submodule.span_induction (p := fun φ hφ =>
        U ((Pf 3 μ).toPMap ⟨φ, Hf_domain_le_Pf_domain μ (hE_Hf hφ)⟩) =
          ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
            (Pf 3 ν).toPMap ⟨U φ, Hf_domain_le_Pf_domain ν (hU_Hf ⟨φ, hE_Hf hφ⟩).1⟩)
      ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩
      have hRf : rotUnitary R f.1 ∈ (photonEnergyOp 3).toPMap.domain :=
        mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (photonEnergyOp_rotUnitary R))
          (conjUnitary_mem (rotUnitary R) (photonEnergyOp 3).toPMap f.2)
      have hLHS : U ((Pf 3 μ).toPMap ⟨expVec f.1, Hf_domain_le_Pf_domain μ (expVec_mem_dGamma _ f)⟩) =
          create (rotUnitary R ((photonMomentumOp 3 μ).toPMap
              ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩))
            ⟨expVec (rotUnitary R f.1), expVec_mem_createDomain _ _⟩ := by
        have h1 : (Pf 3 μ).toPMap ⟨expVec f.1, Hf_domain_le_Pf_domain μ (expVec_mem_dGamma _ f)⟩ =
            create ((photonMomentumOp 3 μ).toPMap
              ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩)
              ⟨expVec f.1, expVec_mem_createDomain _ _⟩ :=
          dGamma_expVec (photonMomentumOp 3 μ)
            ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩
        have h2 : U (create ((photonMomentumOp 3 μ).toPMap
              ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩)
              ⟨expVec f.1, expVec_mem_createDomain _ _⟩) =
            create (rotUnitary R ((photonMomentumOp 3 μ).toPMap
              ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩))
              ⟨U (expVec f.1), secondQuantUnitary_mem_createDomain (rotUnitary R) _
                (expVec_mem_createDomain _ _)⟩ :=
          secondQuantUnitary_create (rotUnitary R) _ ⟨expVec f.1, expVec_mem_createDomain _ _⟩
        rw [h1, h2]
        congr 1; apply Subtype.ext; exact expVec_apply_secondQuantUnitary (rotUnitary R) f.1
      rw [hLHS]
      -- Expand `create (∑ ν, R_{νμ} • k_ν (R f)) (expVec (R f))` on `Fin 3`.
      have hRHS : ∀ ν : Fin 3,
          (Pf 3 ν).toPMap ⟨U (expVec f.1), Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, expVec_mem_dGamma _ f⟩).1⟩ =
            create ((photonMomentumOp 3 ν).toPMap
                ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩)
              ⟨expVec (rotUnitary R f.1), expVec_mem_createDomain _ _⟩ := fun ν => by
        have hsub : (⟨U (expVec f.1), Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, expVec_mem_dGamma _ f⟩).1⟩ :
            (Pf 3 ν).toPMap.domain) =
            ⟨expVec (rotUnitary R f.1), expVec_mem_dGamma (photonMomentumOp 3 ν)
              ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩⟩ :=
          Subtype.ext (expVec_apply_secondQuantUnitary (rotUnitary R) f.1)
        rw [hsub]
        exact dGamma_expVec (photonMomentumOp 3 ν)
          ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩
      simp_rw [hRHS, Fin.sum_univ_three]
      let kR : Fin 3 → Phot3 := fun ν =>
        (photonMomentumOp 3 ν).toPMap
          ⟨rotUnitary R f.1, photonEnergyOp_domain_le_photonMomentumOp_domain ν hRf⟩
      have hrot3 : rotUnitary R ((photonMomentumOp 3 μ).toPMap
            ⟨f.1, photonEnergyOp_domain_le_photonMomentumOp_domain μ f.2⟩) =
          (((R.1 0 μ : ℝ) : ℂ) • kR 0) + (((R.1 1 μ : ℝ) : ℂ) • kR 1) +
            (((R.1 2 μ : ℝ) : ℂ) • kR 2) := by
        rw [rotUnitary_photonMomentumOp R μ f, Fin.sum_univ_three]
      have hd0 : expVec (rotUnitary R f.1) ∈ createDomain (((R.1 0 μ : ℝ) : ℂ) • kR 0) :=
        createDomain_smul ((R.1 0 μ : ℝ) : ℂ) (expVec_mem_createDomain (kR 0) (rotUnitary R f.1))
      have hd1 : expVec (rotUnitary R f.1) ∈ createDomain (((R.1 1 μ : ℝ) : ℂ) • kR 1) :=
        createDomain_smul ((R.1 1 μ : ℝ) : ℂ) (expVec_mem_createDomain (kR 1) (rotUnitary R f.1))
      have hd2 : expVec (rotUnitary R f.1) ∈ createDomain (((R.1 2 μ : ℝ) : ℂ) • kR 2) :=
        createDomain_smul ((R.1 2 μ : ℝ) : ℂ) (expVec_mem_createDomain (kR 2) (rotUnitary R f.1))
      rw [create_eq_of_eq hrot3 _ (createDomain_add (createDomain_add hd0 hd1) hd2),
        create_add (createDomain_add hd0 hd1) hd2, create_add hd0 hd1,
        create_smul ((R.1 0 μ : ℝ) : ℂ) ⟨expVec (rotUnitary R f.1), expVec_mem_createDomain (kR 0) _⟩,
        create_smul ((R.1 1 μ : ℝ) : ℂ) ⟨expVec (rotUnitary R f.1), expVec_mem_createDomain (kR 1) _⟩,
        create_smul ((R.1 2 μ : ℝ) : ℂ) ⟨expVec (rotUnitary R f.1), expVec_mem_createDomain (kR 2) _⟩]
      rfl
    · have h0 : (⟨0, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.zero_mem E))⟩ :
          (Pf 3 μ).toPMap.domain) = 0 := rfl
      rw [h0, LinearPMap.map_zero]
      conv_lhs => rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun ν _ => ?_
      have h0ν : (⟨U 0, Hf_domain_le_Pf_domain ν (hU_Hf ⟨0, hE_Hf (Submodule.zero_mem E)⟩).1⟩ :
          (Pf 3 ν).toPMap.domain) = 0 := Subtype.ext (map_zero U)
      rw [h0ν, LinearPMap.map_zero, smul_zero]
    · intro φ₁ φ₂ hφ₁ hφ₂ ih₁ ih₂
      have hL : (⟨φ₁ + φ₂, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.add_mem _ hφ₁ hφ₂))⟩ :
          (Pf 3 μ).toPMap.domain) =
          ⟨φ₁, Hf_domain_le_Pf_domain μ (hE_Hf hφ₁)⟩ +
          ⟨φ₂, Hf_domain_le_Pf_domain μ (hE_Hf hφ₂)⟩ := rfl
      rw [hL, LinearPMap.map_add, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hR : (⟨U (φ₁ + φ₂), Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf (Submodule.add_mem _ hφ₁ hφ₂)⟩).1⟩ :
          (Pf 3 ν).toPMap.domain) =
          ⟨U φ₁, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf hφ₁⟩).1⟩ +
          ⟨U φ₂, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf hφ₂⟩).1⟩ := Subtype.ext (map_add U φ₁ φ₂)
      rw [hR, LinearPMap.map_add, smul_add]
    · intro c φ₁ hφ₁ ih₁
      have hL : (⟨c • φ₁, Hf_domain_le_Pf_domain μ (hE_Hf (Submodule.smul_mem _ c hφ₁))⟩ :
          (Pf 3 μ).toPMap.domain) =
          c • ⟨φ₁, Hf_domain_le_Pf_domain μ (hE_Hf hφ₁)⟩ := rfl
      rw [hL, LinearPMap.map_smul, map_smul, ih₁, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hR : (⟨U (c • φ₁), Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf (Submodule.smul_mem _ c hφ₁)⟩).1⟩ :
          (Pf 3 ν).toPMap.domain) =
          c • ⟨U φ₁, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf hφ₁⟩).1⟩ := Subtype.ext (map_smul U c φ₁)
      rw [hR, LinearPMap.map_smul, smul_comm]
  -- Close from `E` to ALL `ψ ∈ D(Hf 3)` using `norm_Pf_le_norm_Hf`.
  have hcore_eq : ((Hf 3).toPMap.domRestrict E).closure = (Hf 3).toPMap :=
    LinearPMap.hasCore_def (dGamma_hasCore_expVec (photonEnergyOp 3))
  have hcl_S : ((Hf 3).toPMap.domRestrict E).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨(Hf 3).toPMap, (Hf 3).isClosed, LinearPMap.domRestrict_le⟩
  have hgraph : (ψ.1, (Hf 3).toPMap ψ) ∈
      ((Hf 3).toPMap.domRestrict E).graph.topologicalClosure := by
    rw [hcl_S.graph_closure_eq_closure_graph, hcore_eq]
    exact (Hf 3).toPMap.mem_graph ψ
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hseq_E : ∀ k, (seq k).1 ∈ E := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, _⟩ := hmk
    exact hw1 ▸ w.2.1
  have hseq_val : ∀ k, (seq k).2 = (Hf 3).toPMap ⟨(seq k).1, hE_Hf (hseq_E k)⟩ := fun k => by
    have hmk : seq k ∈ ((Hf 3).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    have hw_eq : (⟨(seq k).1, hE_Hf (hseq_E k)⟩ : (Hf 3).toPMap.domain) = ⟨w.1, w.2.2⟩ :=
      Subtype.ext hw1.symm
    rw [← hw2, hw_eq]; rfl
  have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((Hf 3).toPMap ψ)) :=
    (continuous_snd.tendsto _).comp hseq_tend
  have ht_Pf_L : Tendsto (fun k => U ((Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩))
      atTop (𝓝 (U ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩))) := by
    refine (U.continuous.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 ht2)
    let δ : (Hf 3).toPMap.domain := ⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ
    have h1 : (Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩ -
        (Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩ =
        (Pf 3 μ).toPMap ⟨δ.1, Hf_domain_le_Pf_domain μ δ.2⟩ := by rw [← LinearPMap.map_sub]; rfl
    have h2 : (seq k).2 - (Hf 3).toPMap ψ = (Hf 3).toPMap δ := by
      change (seq k).2 - (Hf 3).toPMap ψ = (Hf 3).toPMap (⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ)
      rw [LinearPMap.map_sub, ← hseq_val k]
    rw [h1, h2]; exact norm_Pf_le_norm_Hf μ δ
  have ht_Pf_R : Tendsto (fun k => ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
      (Pf 3 ν).toPMap ⟨U (seq k).1, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf (hseq_E k)⟩).1⟩)
      atTop (𝓝 (∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        (Pf 3 ν).toPMap ⟨U ψ.1, Hf_domain_le_Pf_domain ν hUψ⟩)) := by
    refine tendsto_finsetSum Finset.univ fun ν _ => Tendsto.const_smul ?_ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 ht2)
    let δ : (Hf 3).toPMap.domain := ⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ
    let Uδ : (Hf 3).toPMap.domain := ⟨U δ.1, (hU_Hf δ).1⟩
    have h1 : (Pf 3 ν).toPMap ⟨U (seq k).1, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf (hseq_E k)⟩).1⟩ -
        (Pf 3 ν).toPMap ⟨U ψ.1, Hf_domain_le_Pf_domain ν hUψ⟩ =
        (Pf 3 ν).toPMap ⟨Uδ.1, Hf_domain_le_Pf_domain ν Uδ.2⟩ := by
      rw [← LinearPMap.map_sub]; congr 1; apply Subtype.ext; exact (map_sub U _ _).symm
    have h2 : ‖(Hf 3).toPMap Uδ‖ = ‖(seq k).2 - (Hf 3).toPMap ψ‖ := by
      rw [(hU_Hf δ).2, U.norm_map]
      congr 1
      change (Hf 3).toPMap (⟨(seq k).1, hE_Hf (hseq_E k)⟩ - ψ) = _
      rw [LinearPMap.map_sub, ← hseq_val k]
    rw [h1, ← h2]
    exact norm_Pf_le_norm_Hf ν Uδ
  have heq_k : ∀ k, U ((Pf 3 μ).toPMap ⟨(seq k).1, Hf_domain_le_Pf_domain μ (hE_Hf (hseq_E k))⟩) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) •
        (Pf 3 ν).toPMap ⟨U (seq k).1, Hf_domain_le_Pf_domain ν (hU_Hf ⟨_, hE_Hf (hseq_E k)⟩).1⟩ :=
    fun k => hspan (seq k).1 (hseq_E k)
  exact tendsto_nhds_unique (ht_Pf_L.congr heq_k) ht_Pf_R

/-- Exact `O(3)` rotation covariance of the full velocity `V_μ = P_{f,μ} + e A_μ(0)` on `D(H_f)`. -/
theorem velocity_rotUnitary_on_Hf_domain (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (rotUnitary R)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    U (pfVelocity hΛ e μ ψ) =
      ∑ ν : Fin 3, ((R.1 ν μ : ℝ) : ℂ) • pfVelocity hΛ e ν ⟨U ψ.1, hUψ⟩ := by
  intro U hUψ
  unfold pfVelocity
  rw [map_add, map_smul, Pf_rotUnitary_on_Hf_domain R μ ψ,
    fieldOp_rotUnitary_pfCouplingVec R hΛ μ ψ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => by rw [smul_add, smul_comm]

/-- **Paper II, Lemma 5.1 (`lem:rotation`, concrete `O(3)` covariance of the fiber form on `D(H_f)`)**:
for EVERY `R ∈ O(3)`, `P ∈ ℝ³`, and `ψ ∈ D(H_f)`, `Γ(U_R) ψ ∈ D(H_f)` and
`q_P(Γ(U_R) ψ) = q_{R⁻¹ P}(ψ)` (equivalently `Γ(U_R) H(Q) Γ(U_R)* = H(R Q)`). -/
theorem fiberForm_rotUnitary_eq (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (m e : ℝ) (P : Vec3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (rotUnitary R)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    pfFiberFormOnHf hΛ m e P ⟨U ψ.1, hUψ⟩ =
      pfFiberFormOnHf hΛ m e (orthVecEquiv R⁻¹ P) ψ := by
  intro U hUψ
  unfold pfFiberFormOnHf
  -- 1. Field energy invariance `Re ⟪U ψ, H_f (U ψ)⟫ = Re ⟪ψ, H_f ψ⟫`.
  have hHf_eq : (⟪U ψ.1, (Hf 3).toPMap ⟨U ψ.1, hUψ⟩⟫_ℂ).re =
      (⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re := by
    have heq := congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary R)
    have hmem_c : U ψ.1 ∈ (LinearPMap.conjUnitary U (Hf 3).toPMap).domain :=
      conjUnitary_mem U (Hf 3).toPMap ψ.2
    rw [linearPMap_eq_apply heq.symm hUψ hmem_c, sa_conjUnitary_apply U (Hf 3) ψ, U.inner_map_map]
  -- 2. Kinetic sum invariance via orthogonality of `R`.
  have hUinv : ∀ μ : Fin 3,
      U.symm (pfVelocity hΛ e μ ⟨U ψ.1, hUψ⟩) =
        ∑ ν : Fin 3, ((R.1 μ ν : ℝ) : ℂ) • pfVelocity hΛ e ν ψ := fun μ => by
    have hsym : U.symm = secondQuantUnitary (rotUnitary R⁻¹) := by
      ext1 φ; rfl
    have hrot := velocity_rotUnitary_on_Hf_domain R⁻¹ hΛ e μ ⟨U ψ.1, hUψ⟩
    have hRinv : ∀ ν : Fin 3, (R⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 ν μ = R.1 μ ν := fun ν => by
      change (star R.1) ν μ = R.1 μ ν
      simp
    have hback : secondQuantUnitary (rotUnitary R⁻¹) (U ψ.1) = ψ.1 := by
      rw [← hsym]; exact U.symm_apply_apply ψ.1
    rw [hsym, hrot]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hRinv ν]
    congr 2
    exact Subtype.ext hback
  let w : Fin 3 → Fock3 := fun ν => ((orthVecEquiv R⁻¹ P) ν : ℂ) • ψ.1 - pfVelocity hΛ e ν ψ
  have hP_exp : ∀ μ : Fin 3, P μ = ∑ ν : Fin 3, R.1 μ ν * (orthVecEquiv R⁻¹ P) ν := fun μ => by
    have h1 : orthVecEquiv R (orthVecEquiv R⁻¹ P) = P := by
      ext i
      rw [orthVecEquiv_apply, orthVecEquiv_apply]
      simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have h2 := congrArg (fun v : Vec3 => v μ) h1.symm
    rw [orthVecEquiv_apply] at h2
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using h2
  have hvec_eq : ∀ μ : Fin 3,
      ‖(P μ : ℂ) • U ψ.1 - pfVelocity hΛ e μ ⟨U ψ.1, hUψ⟩‖ ^ 2 =
        ‖∑ ν : Fin 3, ((R.1 μ ν : ℝ) : ℂ) • w ν‖ ^ 2 := fun μ => by
    rw [← U.symm.norm_map, map_sub, map_smul, U.symm_apply_apply, hUinv μ]
    refine congrArg (fun v : Fock3 => ‖v‖ ^ 2) ?_
    rw [hP_exp μ]
    push_cast
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by dsimp only [w]; rw [smul_sub, smul_smul]
  have hkin : ∑ μ : Fin 3, ‖(P μ : ℂ) • U ψ.1 - pfVelocity hΛ e μ ⟨U ψ.1, hUψ⟩‖ ^ 2 =
      ∑ ν : Fin 3, ‖w ν‖ ^ 2 := by
    simp_rw [hvec_eq]
    have horth : ∀ ν₁ ν₂ : Fin 3, ∑ μ : Fin 3, R.1 μ ν₁ * R.1 μ ν₂ = if ν₁ = ν₂ then 1 else 0 :=
      fun ν₁ ν₂ => by
        have hmul : R.1ᵀ * R.1 = 1 := by
          have h := R.2
          rw [Matrix.mem_orthogonalGroup_iff'] at h
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        have hij := congrFun (congrFun hmul ν₁) ν₂
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
    have hinner_sum : ∀ μ : Fin 3,
        ‖∑ ν : Fin 3, ((R.1 μ ν : ℝ) : ℂ) • w ν‖ ^ 2 =
          (∑ ν₁ : Fin 3, ∑ ν₂ : Fin 3,
            ((R.1 μ ν₁ * R.1 μ ν₂ : ℝ) : ℂ) * ⟪w ν₁, w ν₂⟫_ℂ).re := fun μ => by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun ν₁ _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun ν₂ _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    simp_rw [hinner_sum, ← Complex.re_sum]
    rw [Finset.sum_comm]
    have hre_inner : (∑ ν₁ : Fin 3, ∑ μ : Fin 3, ∑ ν₂ : Fin 3,
        ((R.1 μ ν₁ * R.1 μ ν₂ : ℝ) : ℂ) * ⟪w ν₁, w ν₂⟫_ℂ).re =
        ∑ ν₁ : Fin 3, ‖w ν₁‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ν₁ _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∑ ν₂ : Fin 3, ∑ μ : Fin 3,
          ((R.1 μ ν₁ * R.1 μ ν₂ : ℝ) : ℂ) * ⟪w ν₁, w ν₂⟫_ℂ = ⟪w ν₁, w ν₁⟫_ℂ := by
        have hpull : ∀ ν₂ : Fin 3,
            ∑ μ : Fin 3, ((R.1 μ ν₁ * R.1 μ ν₂ : ℝ) : ℂ) * ⟪w ν₁, w ν₂⟫_ℂ =
              ((∑ μ : Fin 3, R.1 μ ν₁ * R.1 μ ν₂ : ℝ) : ℂ) * ⟪w ν₁, w ν₂⟫_ℂ := fun ν₂ => by
          rw [← Finset.sum_mul]; push_cast; rfl
        simp_rw [hpull, horth]
        rw [Finset.sum_eq_single ν₁]
        · simp
        · intro ν₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ ν₁) h
      rw [hterm, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hre_inner
  rw [hHf_eq, hkin]

/-- Exact dilation scaling of `Φ(u_{Λ,0,μ})` under `Γ(D_a)` (`a > 0`):
`Γ(D_a) (Φ(u_{Λ,0,μ}) ψ) = a • Φ(u_{Λ/a,0,μ}) (Γ(D_a) ψ)`. -/
theorem fieldOp_dilateUnitary_pfCouplingVec {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (μ : Fin 3)
    (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (dilateUnitary (d := 3) ha)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_dilateUnitary (d := 3) ha))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    U (fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) =
      (a : ℂ) • fieldOp (pfCouplingVec (div_pos hΛ ha) μ)
        ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling (div_pos hΛ ha) μ hUψ⟩ := by
  intro U hUψ
  have hsq : U (fieldOp (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) =
      fieldOp (dilateUnitary ha (pfCouplingVec hΛ μ))
        ⟨U ψ.1, secondQuantUnitary_mem_createDomain (dilateUnitary ha) (pfCouplingVec hΛ μ)
          (Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2)⟩ :=
    secondQuantUnitary_fieldOp (dilateUnitary ha) (pfCouplingVec hΛ μ)
      ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩
  rw [hsq]
  have hdil := dilateUnitary_pfCouplingVec ha hΛ μ
  rw [fieldOp_eq_of_eq hdil _
    (createDomain_smul (a : ℂ) (Hf_domain_le_createDomain_pfCoupling (div_pos hΛ ha) μ hUψ))]
  exact fieldOp_smul_real a (pfCouplingVec (div_pos hΛ ha) μ)
    ⟨U ψ.1, Hf_domain_le_createDomain_pfCoupling (div_pos hΛ ha) μ hUψ⟩

/-- Exact dilation scaling of the full velocity `V_{Λ, e, μ}` under `Γ(D_a)` (`a > 0`):
`Γ(D_a) (V_{Λ, e, μ} ψ) = a • V_{Λ/a, e, μ} (Γ(D_a) ψ)`. -/
theorem velocity_dilateUnitary_on_Hf_domain {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) (e : ℝ)
    (μ : Fin 3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (dilateUnitary (d := 3) ha)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_dilateUnitary (d := 3) ha))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    U (pfVelocity hΛ e μ ψ) =
      (a : ℂ) • pfVelocity (div_pos hΛ ha) e μ ⟨U ψ.1, hUψ⟩ := by
  intro U hUψ
  unfold pfVelocity
  rw [map_add, map_smul, fieldOp_dilateUnitary_pfCouplingVec ha hΛ μ ψ, smul_add, smul_comm (e : ℂ) (a : ℂ)]
  congr 1
  have heq := congrArg SelfAdjointOperator.toPMap (Pf_dilateUnitary (d := 3) ha μ)
  have hmem_c : U ψ.1 ∈ (LinearPMap.conjUnitary U (Pf 3 μ).toPMap).domain :=
    conjUnitary_mem U (Pf 3 μ).toPMap (Hf_domain_le_Pf_domain μ ψ.2)
  have h1 := linearPMap_eq_apply heq hmem_c (Hf_domain_le_Pf_domain μ hUψ)
  rw [sa_conjUnitary_apply U (Pf 3 μ) ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩] at h1
  exact h1

/-- **Paper II, Lemma 2.3 (`lem:scaling`, concrete momentum dilation scaling on `D(H_f)`)**:
for EVERY `a > 0`, `m, Λ > 0`, `e : ℝ`, `P ∈ ℝ³`, and `ψ ∈ D(H_f)`, `Γ(D_a) ψ ∈ D(H_f)` and
`q_{P, m, Λ, e}(ψ) = a * q_{a⁻¹ • P, m / a, Λ / a, e}(Γ(D_a) ψ)`.
At `a = m`, this is the exact Paper II identity `q_{P, m, Λ, e}(ψ) = m * q_{P / m, 1, Λ / m, e}(Γ(D_m) ψ)`. -/
theorem fiberForm_dilateUnitary_eq {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ)
    {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) (ψ : (Hf 3).toPMap.domain) :
    let U := secondQuantUnitary (dilateUnitary (d := 3) ha)
    have hUψ : U ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap (Hf_dilateUnitary (d := 3) ha))
        (conjUnitary_mem U (Hf 3).toPMap ψ.2)
    pfFiberFormOnHf hΛ m e P ψ =
      a * pfFiberFormOnHf (div_pos hΛ ha) (m / a) e (a⁻¹ • P) ⟨U ψ.1, hUψ⟩ := by
  intro U hUψ
  unfold pfFiberFormOnHf
  -- 1. Field energy scaling `Re ⟪ψ, H_f ψ⟫ = a * Re ⟪U ψ, H_f (U ψ)⟫`.
  have hHf_eq : (⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re =
      a * (⟪U ψ.1, (Hf 3).toPMap ⟨U ψ.1, hUψ⟩⟫_ℂ).re := by
    have heq := congrArg SelfAdjointOperator.toPMap (Hf_dilateUnitary (d := 3) ha)
    have hmem_c : U ψ.1 ∈ (LinearPMap.conjUnitary U (Hf 3).toPMap).domain :=
      conjUnitary_mem U (Hf 3).toPMap ψ.2
    have h1 := linearPMap_eq_apply heq hmem_c hUψ
    rw [sa_conjUnitary_apply U (Hf 3) ψ] at h1
    rw [← U.inner_map_map, h1]
    change (⟪U ψ.1, (a : ℂ) • (Hf 3).toPMap ⟨U ψ.1, hUψ⟩⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul]
  -- 2. Kinetic term scaling `‖(P_μ - V_{Λ,μ}) ψ‖² = a² ‖((P_μ/a) - V_{Λ/a,μ}) (U ψ)‖²`.
  have hkin : ∀ μ : Fin 3,
      ‖(P μ : ℂ) • ψ.1 - pfVelocity hΛ e μ ψ‖ ^ 2 =
        a ^ 2 * ‖(((a⁻¹ • P) μ : ℝ) : ℂ) • U ψ.1 - pfVelocity (div_pos hΛ ha) e μ ⟨U ψ.1, hUψ⟩‖ ^ 2 :=
    fun μ => by
      rw [← U.norm_map, map_sub, map_smul, velocity_dilateUnitary_on_Hf_domain ha hΛ e μ ψ]
      have hP : (P μ : ℂ) = (a : ℂ) * (((a⁻¹ • P) μ : ℝ) : ℂ) := by
        simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; field_simp [ha.ne']
      rw [hP, mul_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow]
  simp_rw [hkin, ← Finset.mul_sum]
  rw [hHf_eq]
  field_simp [ha.ne', hm.ne']

/-- Photon-number parity unitary `Γ(-1)` on `Fock3`, sending `a*(f) ↦ -a*(f)`, `a(f) ↦ -a(f)`,
`Φ(f) ↦ -Φ(f)`, while fixing `H_f` and `P_{f,μ}`. -/
def parityUnitary : Fock3 ≃ₗᵢ[ℂ] Fock3 :=
  secondQuantUnitary (LinearIsometryEquiv.neg ℂ (E := Phot3))

/-- **Concrete Charge-Sign Invariance (`e ↦ -e`)**:
for every `ψ ∈ D(H_f)`, `Γ(-1) ψ ∈ D(H_f)` and `q_{P, m, Λ, -e}(Γ(-1) ψ) = q_{P, m, Λ, e}(ψ)`. -/
theorem fiberForm_charge_neg_eq {Λ : ℝ} (hΛ : 0 < Λ) (m e : ℝ) (P : Vec3)
    (ψ : (Hf 3).toPMap.domain) :
    have hneg_op : ∀ {r : Vec3 → ℝ} (hr : Measurable r),
        SelfAdjointOperator.conjUnitary (LinearIsometryEquiv.neg ℂ (E := Phot3))
            (transverseMultOp 3 hr) = transverseMultOp 3 hr := fun {r} hr => by
      let U₁ := LinearIsometryEquiv.neg ℂ (E := Phot3)
      ext1
      symm
      refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le (transverseMultOp 3 hr).isSelfAdjoint
        (SelfAdjointOperator.conjUnitary U₁ (transverseMultOp 3 hr)).isSelfAdjoint ?_
      have hstep : ∀ f : (transverseMultOp 3 hr).toPMap.domain,
          ∃ hneg : -f.1 ∈ (transverseMultOp 3 hr).toPMap.domain,
            (transverseMultOp 3 hr).toPMap ⟨-f.1, hneg⟩ = -((transverseMultOp 3 hr).toPMap f) := fun f => by
        have hneg : -f.1 ∈ (transverseMultOp 3 hr).toPMap.domain :=
          Submodule.neg_mem _ f.2
        refine ⟨hneg, ?_⟩
        exact LinearPMap.map_neg (transverseMultOp 3 hr).toPMap f
      refine ⟨fun f hf => ?_, fun f₁ f₂ h12 => ?_⟩
      · obtain ⟨hneg, _⟩ := hstep ⟨f, hf⟩
        have h := conjUnitary_mem U₁ (transverseMultOp 3 hr).toPMap hneg
        have hnn : U₁ (-f) = f := neg_neg f
        rwa [hnn] at h
      · obtain ⟨hneg, heq⟩ := hstep f₁
        let f₂' : (LinearPMap.conjUnitary U₁ (transverseMultOp 3 hr).toPMap).domain := ⟨f₂.1, f₂.2⟩
        have hf₂'_eq : f₂' = ⟨U₁ (-f₁.1), conjUnitary_mem U₁ (transverseMultOp 3 hr).toPMap hneg⟩ :=
          Subtype.ext (by change f₂.1 = -(-f₁.1); rw [neg_neg, h12])
        have hconj := (congrArg (LinearPMap.conjUnitary U₁ (transverseMultOp 3 hr).toPMap) hf₂'_eq).trans
          (conjUnitary_apply U₁ (transverseMultOp 3 hr).toPMap ⟨-f₁.1, hneg⟩)
        change (transverseMultOp 3 hr).toPMap f₁ = LinearPMap.conjUnitary U₁ (transverseMultOp 3 hr).toPMap f₂'
        rw [hconj, heq]; change _ = -(-_); rw [neg_neg]
    have hHf_par : SelfAdjointOperator.conjUnitary parityUnitary (Hf 3) = Hf 3 := by
      unfold parityUnitary Hf photonEnergyOp
      rw [dGamma_conjUnitary, hneg_op continuous_norm.measurable]
    have hPψ : parityUnitary ψ.1 ∈ (Hf 3).toPMap.domain :=
      mem_domain_of_eq (congrArg SelfAdjointOperator.toPMap hHf_par)
        (conjUnitary_mem parityUnitary (Hf 3).toPMap ψ.2)
    pfFiberFormOnHf hΛ m (-e) P ⟨parityUnitary ψ.1, hPψ⟩ =
      pfFiberFormOnHf hΛ m e P ψ := by
  intro hneg_op hHf_par hPψ
  unfold pfFiberFormOnHf
  have hHf_eq : (⟪parityUnitary ψ.1, (Hf 3).toPMap ⟨parityUnitary ψ.1, hPψ⟩⟫_ℂ).re =
      (⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re := by
    have heq := congrArg SelfAdjointOperator.toPMap hHf_par
    have hmem_c : parityUnitary ψ.1 ∈ (LinearPMap.conjUnitary parityUnitary (Hf 3).toPMap).domain :=
      conjUnitary_mem parityUnitary (Hf 3).toPMap ψ.2
    rw [linearPMap_eq_apply heq.symm hPψ hmem_c, sa_conjUnitary_apply parityUnitary (Hf 3) ψ,
      parityUnitary.inner_map_map]
  have hPf_eq : ∀ μ : Fin 3,
      (Pf 3 μ).toPMap ⟨parityUnitary ψ.1, Hf_domain_le_Pf_domain μ hPψ⟩ =
        parityUnitary ((Pf 3 μ).toPMap ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩) := fun μ => by
    have hPf_par : SelfAdjointOperator.conjUnitary parityUnitary (Pf 3 μ) = Pf 3 μ := by
      unfold parityUnitary Pf photonMomentumOp
      rw [dGamma_conjUnitary, hneg_op (PiLp.continuous_apply 2 _ μ).measurable]
    have heq := congrArg SelfAdjointOperator.toPMap hPf_par
    have hmem_c : parityUnitary ψ.1 ∈ (LinearPMap.conjUnitary parityUnitary (Pf 3 μ).toPMap).domain :=
      conjUnitary_mem parityUnitary (Pf 3 μ).toPMap (Hf_domain_le_Pf_domain μ ψ.2)
    rw [linearPMap_eq_apply heq.symm (Hf_domain_le_Pf_domain μ hPψ) hmem_c,
      sa_conjUnitary_apply parityUnitary (Pf 3 μ) ⟨ψ.1, Hf_domain_le_Pf_domain μ ψ.2⟩]
  have hA_eq : ∀ μ : Fin 3,
      ((-e : ℝ) : ℂ) • fieldOp (pfCouplingVec hΛ μ)
          ⟨parityUnitary ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ hPψ⟩ =
        parityUnitary ((e : ℂ) • fieldOp (pfCouplingVec hΛ μ)
          ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) := fun μ => by
    rw [map_smul]
    have hsq : parityUnitary (fieldOp (pfCouplingVec hΛ μ)
          ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩) =
        fieldOp (LinearIsometryEquiv.neg ℂ (E := Phot3) (pfCouplingVec hΛ μ))
          ⟨parityUnitary ψ.1,
            secondQuantUnitary_mem_createDomain (LinearIsometryEquiv.neg ℂ (E := Phot3))
              (pfCouplingVec hΛ μ) (Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2)⟩ :=
      secondQuantUnitary_fieldOp (LinearIsometryEquiv.neg ℂ (E := Phot3))
        (pfCouplingVec hΛ μ) ⟨ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2⟩
    rw [hsq]
    have hneg_f : fieldOp (LinearIsometryEquiv.neg ℂ (E := Phot3) (pfCouplingVec hΛ μ))
        ⟨parityUnitary ψ.1,
          secondQuantUnitary_mem_createDomain (LinearIsometryEquiv.neg ℂ (E := Phot3))
            (pfCouplingVec hΛ μ) (Hf_domain_le_createDomain_pfCoupling hΛ μ ψ.2)⟩ =
        -(fieldOp (pfCouplingVec hΛ μ)
          ⟨parityUnitary ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ hPψ⟩) := by
      have hneg_eq : LinearIsometryEquiv.neg ℂ (E := Phot3) (pfCouplingVec hΛ μ) =
          -pfCouplingVec hΛ μ := rfl
      exact (fieldOp_eq_of_eq hneg_eq _
        (neg_mem_createDomain (pfCouplingVec hΛ μ) (Hf_domain_le_createDomain_pfCoupling hΛ μ hPψ))).trans
        (fieldOp_neg (pfCouplingVec hΛ μ)
          ⟨parityUnitary ψ.1, Hf_domain_le_createDomain_pfCoupling hΛ μ hPψ⟩)
    rw [hneg_f, smul_neg, Complex.ofReal_neg, neg_smul]
  have hkin : ∀ μ : Fin 3,
      ‖(P μ : ℂ) • parityUnitary ψ.1 - pfVelocity hΛ (-e) μ ⟨parityUnitary ψ.1, hPψ⟩‖ ^ 2 =
        ‖(P μ : ℂ) • ψ.1 - pfVelocity hΛ e μ ψ‖ ^ 2 := fun μ => by
    unfold pfVelocity
    rw [hPf_eq μ, hA_eq μ, ← map_add, ← map_smul, ← map_sub, parityUnitary.norm_map]
  rw [hHf_eq]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun μ _ => hkin μ

end ConcreteSymmetries

end PauliFierzUV.PaperII.PartI
