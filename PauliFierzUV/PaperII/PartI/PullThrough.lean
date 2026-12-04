import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PauliFierzUV.Foundations.Operators.HilbertTensor
import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.Foundations.Gaussian.MultiplierCalculus
import PauliFierzUV.PaperII.PartI.FockOperators

/-!
# Paper II, Appendix B & Section 5: Pointwise Pull-Through Formula, Amplitude Bound, and Part I Assembly

This module formalizes the pointwise annihilation and pull-through machinery of Paper II
(`arXiv:2610.34125`, Appendix B and Section 5.2–5.4) directly on the concrete three-dimensional
transverse bosonic Fock space `Fock3 = FockSpace (TransversePhotonSpace 3)`, and wires it into
the unconditional Phase 2 Part I closure:

1. **Canonical vector-valued `L²` realization of `HilbertTensor Phot3 Fock3`** (`phot3TensorIso`):
   isometric embedding `HilbertTensor Phot3 Fock3 →ₗᵢ[ℂ] Lp (PiLp 2 (fun _ : Fin 3 => Fock3)) 2 volume`,
   almost-everywhere transversality `∑_μ k_μ • z(k)_μ = 0`, and exact Bochner integral formula for
   `contractLeft f z = ∫ ∑_μ conj(f(k)_μ) • z(k)_μ dk`.
2. **Exact field-energy identity for `weightedAnnihilate sqrtPhotonEnergyOp`**:
   for every `ψ ∈ D(H_f)`, `ψ ∈ D(a_{√ω})` and `‖a_{√ω} ψ‖² = Re ⟪ψ, H_f ψ⟫`.
3. **Fact B.1(i) (`fact:pullthrough(i)`)**:
   coordinate-free pointwise annihilation `pointwiseAnnihilate ψ k μ` (avoiding measurable
   polarization frames), exact energy integral `∫ ‖k‖ ∑_μ ‖a_μ(k) ψ‖² dk = ‖a_{√ω} ψ‖²`,
   infrared-cutoff bound `∫_{‖k‖ ≥ δ} ∑_μ ‖a_μ(k) ψ‖² dk ≤ δ⁻¹ ‖a_{√ω} ψ‖²`, transversality,
   and exact Bochner integral representation `a(ζ) ψ = ∫ ∑_μ conj(ζ(k)_μ) • a_μ(k) ψ dk`.
4. **Fact B.1(ii) (`fact:pullthrough(ii)`, exact and approximate ground states)**:
   for any `RealFiberSystem 3 Fock3` matching the Pauli–Fierz fiber action on a countable
   graph-dense core of `H(0)` (satisfying the weak smeared pull-through identity), proves the
   pointwise resolvent identity
   `a_μ(k) ψ = R_k (a_μ(k) r - (e / m) ∑_ν u_{Λ,0,ν}(k)_μ • V_ν ψ)` for a.e. `k ≠ 0`,
   both for approximate ground states with residual `r = (H(0) - E₀) ψ ∈ D(H_f)` and for exact
   ground states (`r = 0`, vanishing a.e. on `{‖k‖ > Λ}`).
5. **Lemma 5.2(iii) (`lem:amplitude(iii)`) and Complete Part I Assembly**:
   combines `fact_pullthrough_ii`, `RealFiberSystem.cor_resolvent_exact/approx`,
   `bochner_l2_minkowski_vec3`, and `partI_amplitude_3d_le` to prove the exact bound
   `√(∑_μ ‖a(k_μ f_ε) ψ₀‖²) ≤ a_K` (and its quantitative approximate-ground-state counterpart),
   together with the complete Part I assembly proving Theorem 3.1, Corollaries 3.2–3.3, and
   Remark 3.4(ii) without assuming ground-state existence or uniqueness.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real UniformSpace
open scoped InnerProductSpace BigOperators ENNReal ComplexConjugate TensorProduct

namespace PauliFierzUV.PaperII.PartI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

/-- Three-component Fock-valued Hilbert space `ℂ³ ⊗ Fock3 ≅ ℓ²(Fin 3; Fock3)`. -/
abbrev Fock3Vec := PiLp 2 (fun _ : Fin 3 => Fock3)

/-- `L²(ℝ³; ℂ³ ⊗ Fock3)` with explicit `Measure Vec3` to keep typeclass resolution immediate. -/
abbrev L2Fock3Vec := Lp Fock3Vec 2 (volume : Measure Vec3)

/-- `L²(ℝ³; Fock3)` with explicit `Measure Vec3`. -/
abbrev L2Fock3 := Lp Fock3 2 (volume : Measure Vec3)

private lemma nontrivial_Fock3 : Nontrivial Fock3 :=
  ⟨⟨vacuum Phot3, 0, fun h => by have := congrArg norm h; simp [norm_vacuum] at this⟩⟩

private def piLpCoordCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (μ : Fin 3) :
    PiLp 2 (fun _ : Fin 3 => E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => v μ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by rw [one_mul]; exact PiLp.norm_apply_le v μ)

private lemma measurable_transverseProj_vec_local (v : Vec3) :
    Measurable (fun k : Vec3 => vecToComplex 3 (transverseProj k v)) := by
  have hreal : Measurable (fun k : Vec3 => transverseProj k v) := by
    unfold transverseProj
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub
      (((continuous_id.inner continuous_const).measurable.div
        (continuous_norm.measurable.pow_const 2)).smul measurable_id)
  exact (vecToComplex 3).continuous.measurable.comp hreal

private lemma vecToComplex_transverseProj_orth_local (k v : Vec3) :
    ∑ μ : Fin 3, (k μ : ℂ) * vecToComplex 3 (transverseProj k v) μ = 0 := by
  have hreal : ∑ μ : Fin 3, k μ * transverseProj k v μ = 0 := by
    by_cases hk0 : k = 0
    · simp [hk0, transverseProj_zero]
    · unfold transverseProj
      simp only [hk0, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ μ : Fin 3, k μ * (⟪k, v⟫_ℝ / ‖k‖ ^ 2 * k μ) =
          (⟪k, v⟫_ℝ / ‖k‖ ^ 2) * ∑ μ : Fin 3, (k μ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring
      have h2 : ∑ μ : Fin 3, k μ * v μ = ⟪k, v⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun μ _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have hk2 : ∑ μ : Fin 3, (k μ) ^ 2 = ‖k‖ ^ 2 := (norm_sq_vec k).symm
      have hkn : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk0)
      rw [h1, h2, hk2, div_mul_cancel₀ _ hkn, sub_self]
  have hcast : ∑ μ : Fin 3, (k μ : ℂ) * vecToComplex 3 (transverseProj k v) μ =
      ((∑ μ : Fin 3, k μ * transverseProj k v μ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun μ _ => by simp [vecToComplex_apply]
  rw [hcast, hreal, Complex.ofReal_zero]

private lemma mem_domain_of_eq_local {T S : Fock3 →ₗ.[ℂ] Fock3} (h : T = S) {ψ : Fock3}
    (hψ : ψ ∈ T.domain) : ψ ∈ S.domain := h ▸ hψ

private lemma apply_of_eq_local {T S : Fock3 →ₗ.[ℂ] Fock3} (h : T = S) {x : Fock3}
    (hx1 : x ∈ T.domain) (hx2 : x ∈ S.domain) : T ⟨x, hx1⟩ = S ⟨x, hx2⟩ := by
  subst h; rfl

private lemma conjUnitary_symm_cancel_local (U : Fock3 ≃ₗᵢ[ℂ] Fock3) (T : Fock3 →ₗ.[ℂ] Fock3) :
    (T.conjUnitary U).conjUnitary U.symm = T := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    simp only [conjUnitary_domain, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨U x, ⟨x, hx, rfl⟩, U.symm_apply_apply x⟩
  · intro x hx1 hx2
    have hxU : U x ∈ (T.conjUnitary U).domain := conjUnitary_mem U T hx2
    have h1 : (⟨x, hx1⟩ : ((T.conjUnitary U).conjUnitary U.symm).domain) =
        ⟨U.symm (U x), conjUnitary_mem U.symm (T.conjUnitary U) hxU⟩ :=
      Subtype.ext (U.symm_apply_apply x).symm
    rw [h1, conjUnitary_apply U.symm (T.conjUnitary U) ⟨U x, hxU⟩, conjUnitary_apply U T ⟨x, hx2⟩,
      U.symm_apply_apply]

private lemma weylOp_smul_mem_Hf_domain_local (θ : ℂ) (f : (photonEnergyOp 3).toPMap.domain)
    (ψ : (Hf 3).toPMap.domain) : weylOp (θ • f.1) ψ.1 ∈ (Hf 3).toPMap.domain := by
  have h := weylOp_mem_dGamma_domain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
    (θ • f) ψ.2
  rwa [Submodule.coe_smul] at h

private lemma ir_cutoff_mem_createDomain (ψ : (Hf 3).toPMap.domain) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (ζ : Phot3) (hsupp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k₁ → ζ.toLp k = 0) :
    ψ.1 ∈ createDomain ζ := by
  have hle : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖ζ.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • ζ).toLp k‖ := by
    filter_upwards [ir_cutoff_le_sqrt_omega_mul hk₁ ζ hsupp,
      Lp.coeFn_smul (((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) ζ.toLp] with k h1 h2
    change ‖ζ.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • ζ.toLp) k‖
    rwa [h2, Pi.smul_apply]
  exact dGamma_domain_le_createDomain (photonEnergyOp 3) (photonEnergyOp_isSemiboundedBelow_zero 3)
    ζ (photonEnergyOp_inner_sq_le ζ ((((Real.sqrt k₁)⁻¹ : ℝ) : ℂ) • ζ) hle) ψ.2

/-! ### 1. Canonical Isometry `HilbertTensor Phot3 Fock3 →ₗᵢ[ℂ] L2Fock3Vec` -/

section Phot3TensorIso

/-- Pointwise vector-scaling map `v ↦ (μ ↦ v μ • φ)` from `Vec3C` to `Fock3Vec`. -/
def vec3CScaleCLM (φ : Fock3) : Vec3C →L[ℂ] Fock3Vec :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (fun μ : Fin 3 => v μ • φ)
      map_add' := fun v w => by
        ext μ; simp [PiLp.add_apply, add_smul]
      map_smul' := fun c v => by
        ext μ; simp [PiLp.smul_apply, smul_smul] }
    ‖φ‖
    (fun v => by
      have hsq : ‖WithLp.toLp 2 (fun μ : Fin 3 => v μ • φ)‖ ^ 2 = (‖φ‖ * ‖v‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
        have hsum : ∑ μ : Fin 3, ‖v μ • φ‖ ^ 2 = (∑ μ : Fin 3, ‖v μ‖ ^ 2) * ‖φ‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [norm_smul, mul_pow]
        change ∑ μ : Fin 3, ‖v μ • φ‖ ^ 2 = _
        rw [hsum]; ring
      change ‖WithLp.toLp 2 (fun μ : Fin 3 => v μ • φ)‖ ≤ ‖φ‖ * ‖v‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun μ : Fin 3 => v μ • φ)),
        mul_nonneg (norm_nonneg φ) (norm_nonneg v)])

@[simp]
lemma vec3CScaleCLM_apply (φ : Fock3) (v : Vec3C) (μ : Fin 3) :
    vec3CScaleCLM φ v μ = v μ • φ := rfl

lemma inner_vec3CScaleCLM (φ₁ φ₂ : Fock3) (v₁ v₂ : Vec3C) :
    ⟪vec3CScaleCLM φ₁ v₁, vec3CScaleCLM φ₂ v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  change ⟪v₁ μ • φ₁, v₂ μ • φ₂⟫_ℂ = ⟪v₁ μ, v₂ μ⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ
  rw [inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

/-- Product state `g ⊗ φ` realized in `L2Fock3Vec` as `k ↦ (μ ↦ g(k)_μ • φ)`. -/
def phot3ProdState (g : Phot3) (φ : Fock3) : L2Fock3Vec :=
  (vec3CScaleCLM φ).compLpL 2 (volume : Measure Vec3) g.toLp

lemma phot3ProdState_coeFn (g : Phot3) (φ : Fock3) :
    (phot3ProdState g φ : Vec3 → Fock3Vec) =ᵐ[volume]
      fun k => WithLp.toLp 2 (fun μ : Fin 3 => (g.toLp k μ) • φ) :=
  (vec3CScaleCLM φ).coeFn_compLp g.toLp

lemma phot3ProdState_add_left (g₁ g₂ : Phot3) (φ : Fock3) :
    phot3ProdState (g₁ + g₂) φ = phot3ProdState g₁ φ + phot3ProdState g₂ φ := by
  rw [phot3ProdState, phot3ProdState, phot3ProdState, TransversePhotonSpace.toLp_add, map_add]

lemma phot3ProdState_smul_left (c : ℂ) (g : Phot3) (φ : Fock3) :
    phot3ProdState (c • g) φ = c • phot3ProdState g φ := by
  rw [phot3ProdState, phot3ProdState, TransversePhotonSpace.toLp_smul, map_smul]

lemma phot3ProdState_add_right (g : Phot3) (φ₁ φ₂ : Fock3) :
    phot3ProdState g (φ₁ + φ₂) = phot3ProdState g φ₁ + phot3ProdState g φ₂ := by
  apply Lp.ext
  filter_upwards [phot3ProdState_coeFn g (φ₁ + φ₂), phot3ProdState_coeFn g φ₁,
    phot3ProdState_coeFn g φ₂, Lp.coeFn_add (phot3ProdState g φ₁) (phot3ProdState g φ₂)]
    with k h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]
  ext μ
  simp [PiLp.add_apply, smul_add]

lemma phot3ProdState_smul_right (g : Phot3) (c : ℂ) (φ : Fock3) :
    phot3ProdState g (c • φ) = c • phot3ProdState g φ := by
  apply Lp.ext
  filter_upwards [phot3ProdState_coeFn g (c • φ), phot3ProdState_coeFn g φ,
    Lp.coeFn_smul c (phot3ProdState g φ)] with k hc hφ hsm
  rw [hc, hsm, Pi.smul_apply, hφ]
  refine PiLp.ext fun μ => ?_
  change (g.toLp k μ) • (c • φ) = c • ((g.toLp k μ) • φ)
  exact smul_comm _ _ _

theorem inner_phot3ProdState (g₁ g₂ : Phot3) (φ₁ φ₂ : Fock3) :
    ⟪phot3ProdState g₁ φ₁, phot3ProdState g₂ φ₂⟫_ℂ = ⟪g₁, g₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [L2.inner_def, ← TransversePhotonSpace.inner_toLp, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [phot3ProdState_coeFn g₁ φ₁, phot3ProdState_coeFn g₂ φ₂] with k h1 h2
  rw [h1, h2]
  exact inner_vec3CScaleCLM φ₁ φ₂ (g₁.toLp k) (g₂.toLp k)

/-- Bilinear lift `(g, φ) ↦ phot3ProdState g φ` on `Phot3 × Fock3`. -/
def phot3ProdStateBilin : Phot3 →ₗ[ℂ] Fock3 →ₗ[ℂ] L2Fock3Vec where
  toFun g :=
    { toFun := phot3ProdState g
      map_add' := phot3ProdState_add_right g
      map_smul' := fun c φ => phot3ProdState_smul_right g c φ }
  map_add' g₁ g₂ := LinearMap.ext fun φ => phot3ProdState_add_left g₁ g₂ φ
  map_smul' c g := LinearMap.ext fun φ => phot3ProdState_smul_left c g φ

/-- Algebraic tensor-product isometry `Phot3 ⊗[ℂ] Fock3 →ₗᵢ[ℂ] L2Fock3Vec`. -/
def phot3TensorIsoAlg : (Phot3 ⊗[ℂ] Fock3) →ₗᵢ[ℂ] L2Fock3Vec :=
  (TensorProduct.lift phot3ProdStateBilin).isometryOfInner fun u w => by
    induction u using TensorProduct.inductionOn with
    | tmul g₁ φ₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul g₂ φ₂ =>
        simp only [TensorProduct.lift.tmul, phot3ProdStateBilin, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.inner_tmul]
        exact inner_phot3ProdState g₁ g₂ φ₁ φ₂
      | add w₁ w₂ h1 h2 =>
        simp only [map_add, inner_add_right, h1, h2]
    | add u₁ u₂ h1 h2 =>
      simp only [map_add, inner_add_left, h1, h2]

/-- Canonical linear isometry `HilbertTensor Phot3 Fock3 →ₗᵢ[ℂ] L2Fock3Vec` sending
`g ⊗̂ φ ↦ (k ↦ (μ ↦ g(k)_μ • φ))`. -/
def phot3TensorIso : HilbertTensor Phot3 Fock3 →ₗᵢ[ℂ] L2Fock3Vec where
  toLinearMap := phot3TensorIsoAlg.toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' z := by
    let F : HilbertTensor Phot3 Fock3 →L[ℂ] L2Fock3Vec :=
      phot3TensorIsoAlg.toContinuousLinearMap.fromCompletion
    change ‖F z‖ = ‖z‖
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp F.continuous) continuous_norm
    | ih w =>
      dsimp only [F]
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
      exact phot3TensorIsoAlg.norm_map w

@[simp]
theorem phot3TensorIso_tmulHilbert (g : Phot3) (φ : Fock3) :
    phot3TensorIso (tmulHilbert g φ) = phot3ProdState g φ := by
  change phot3TensorIsoAlg.toContinuousLinearMap.fromCompletion (g ⊗ₜ[ℂ] φ) = phot3ProdState g φ
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private lemma cutoffDivOp_memLp (R : ℕ) (u : L2Fock3Vec) :
    MemLp ({k : Vec3 | ‖k‖ ≤ (R : ℝ)}.indicator
      (fun k => ∑ μ : Fin 3, (k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ))
      2 volume := by
  have hmeas : AEStronglyMeasurable ({k : Vec3 | ‖k‖ ≤ (R : ℝ)}.indicator
      (fun k => ∑ μ : Fin 3, (k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ)) volume :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun μ _ =>
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).aestronglyMeasurable.smul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => Fock3) μ).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u))).indicator
      (isClosed_le continuous_norm continuous_const).measurableSet
  refine ((Lp.memLp u).norm.const_mul (R : ℝ)).mono' hmeas (Eventually.of_forall fun k => ?_)
  by_cases hle : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
  · rw [Set.indicator_of_mem hle]
    calc ‖∑ μ : Fin 3, (k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ‖
        ≤ ∑ μ : Fin 3, ‖(k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ‖ := norm_sum_le _ _
      _ = ∑ μ : Fin 3, |k μ| * ‖(u : Vec3 → Fock3Vec) k μ‖ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖k‖ * ‖(u : Vec3 → Fock3Vec) k‖ := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
            (fun μ => |k μ|) (fun μ => ‖(u : Vec3 → Fock3Vec) k μ‖)
          have hk2 : ∑ μ : Fin 3, |k μ| ^ 2 = ‖k‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs]
          have hu2 : ∑ μ : Fin 3, ‖(u : Vec3 → Fock3Vec) k μ‖ ^ 2 = ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 :=
            (PiLp.norm_sq_eq_of_L2 _ ((u : Vec3 → Fock3Vec) k)).symm
          rw [hk2, hu2] at hcs
          have hnn : 0 ≤ ∑ μ : Fin 3, |k μ| * ‖(u : Vec3 → Fock3Vec) k μ‖ :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
          nlinarith [mul_nonneg (norm_nonneg k) (norm_nonneg ((u : Vec3 → Fock3Vec) k))]
      _ ≤ (R : ℝ) * ‖(u : Vec3 → Fock3Vec) k‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · rw [Set.indicator_of_notMem hle, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg R) (norm_nonneg _)

/-- Cutoff divergence map `u ↦ (k ↦ 1_{‖k‖ ≤ R}(k) ∑_μ k_μ • u(k)_μ)` on `L2Fock3Vec`. -/
private def cutoffDivOp (R : ℕ) : L2Fock3Vec →L[ℂ] L2Fock3 :=
  LinearMap.mkContinuous
    { toFun := fun u => (cutoffDivOp_memLp R u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(cutoffDivOp_memLp R (u + v)).coeFn_toLp,
          Lp.coeFn_add ((cutoffDivOp_memLp R u).toLp _) ((cutoffDivOp_memLp R v).toLp _),
          (cutoffDivOp_memLp R u).coeFn_toLp, (cutoffDivOp_memLp R v).coeFn_toLp, Lp.coeFn_add u v]
          with k h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hle : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
        · rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle, Set.indicator_of_mem hle]
          simp only [h5, Pi.add_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
        · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hle, Set.indicator_of_notMem hle, add_zero]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(cutoffDivOp_memLp R (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((cutoffDivOp_memLp R u).toLp _),
          (cutoffDivOp_memLp R u).coeFn_toLp, Lp.coeFn_smul c u] with k h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hle : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
        · rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle]
          simp only [h4, Pi.smul_apply, PiLp.smul_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
        · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hle, smul_zero] }
    (R : ℝ)
    (fun u => by
      change ‖(cutoffDivOp_memLp R u).toLp _‖ ≤ (R : ℝ) * ‖u‖
      rw [Lp.norm_def, Lp.norm_def]
      have hnormR : ‖((R : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (R : ℝ) := by
        simp [enorm, ENNReal.ofReal_eq_coe_nnreal (Nat.cast_nonneg R)]
      have heq : ENNReal.ofReal (R : ℝ) * eLpNorm u 2 volume =
          eLpNorm (fun k : Vec3 => ((R : ℝ) : ℂ) • (u : Vec3 → Fock3Vec) k) 2 volume := by
        have hfn : (fun k : Vec3 => ((R : ℝ) : ℂ) • (u : Vec3 → Fock3Vec) k) =
            ((R : ℝ) : ℂ) • (u : Vec3 → Fock3Vec) := rfl
        rw [hfn, eLpNorm_const_smul, hnormR]
      have hel : eLpNorm ((cutoffDivOp_memLp R u).toLp _) 2 volume ≤ ENNReal.ofReal (R : ℝ) * eLpNorm u 2 volume := by
        rw [eLpNorm_congr_ae (cutoffDivOp_memLp R u).coeFn_toLp, heq]
        refine eLpNorm_mono_ae (cutoffDivOp_memLp R u).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg R)]
        by_cases hle : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
        · rw [Set.indicator_of_mem hle]
          calc ‖∑ μ : Fin 3, (k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ‖
              ≤ ∑ μ : Fin 3, |k μ| * ‖(u : Vec3 → Fock3Vec) k μ‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖k‖ * ‖(u : Vec3 → Fock3Vec) k‖ := by
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
                  (fun μ => |k μ|) (fun μ => ‖(u : Vec3 → Fock3Vec) k μ‖)
                have hk2 : ∑ μ : Fin 3, |k μ| ^ 2 = ‖k‖ ^ 2 := by
                  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun μ _ => by rw [Real.norm_eq_abs]
                have hu2 : ∑ μ : Fin 3, ‖(u : Vec3 → Fock3Vec) k μ‖ ^ 2 = ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 :=
                  (PiLp.norm_sq_eq_of_L2 _ ((u : Vec3 → Fock3Vec) k)).symm
                rw [hk2, hu2] at hcs
                have hnn : 0 ≤ ∑ μ : Fin 3, |k μ| * ‖(u : Vec3 → Fock3Vec) k μ‖ :=
                  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
                nlinarith [mul_nonneg (norm_nonneg k) (norm_nonneg ((u : Vec3 → Fock3Vec) k))]
            _ ≤ (R : ℝ) * ‖(u : Vec3 → Fock3Vec) k‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        · rw [Set.indicator_of_notMem hle, norm_zero]
          exact mul_nonneg (Nat.cast_nonneg R) (norm_nonneg _)
      have hfin : ENNReal.ofReal (R : ℝ) * eLpNorm u 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
      calc (eLpNorm ((cutoffDivOp_memLp R u).toLp _) 2 volume).toReal
          ≤ (ENNReal.ofReal (R : ℝ) * eLpNorm u 2 volume).toReal := ENNReal.toReal_mono hfin hel
        _ = (R : ℝ) * (eLpNorm u 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg R)])

private lemma cutoffDivOp_coeFn_ae (R : ℕ) (u : L2Fock3Vec) :
    (cutoffDivOp R u : Vec3 → Fock3) =ᵐ[volume]
      {k : Vec3 | ‖k‖ ≤ (R : ℝ)}.indicator
        (fun k => ∑ μ : Fin 3, (k μ : ℂ) • (u : Vec3 → Fock3Vec) k μ) :=
  (cutoffDivOp_memLp R u).coeFn_toLp

/-- Every element in the range of `phot3TensorIso` is transverse a.e.:
`∑_μ k_μ • (phot3TensorIso z)(k)_μ = 0` for `volume`-a.e. `k`. -/
theorem phot3TensorIso_transverse (z : HilbertTensor Phot3 Fock3) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      ∑ μ : Fin 3, (k μ : ℂ) • (phot3TensorIso z : Vec3 → Fock3Vec) k μ = 0 := by
  have hcut : ∀ R : ℕ, cutoffDivOp R (phot3TensorIso z) = 0 := fun R => by
    let T : HilbertTensor Phot3 Fock3 →L[ℂ] L2Fock3 :=
      (cutoffDivOp R).comp phot3TensorIso.toContinuousLinearMap
    change T z = 0
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq T.continuous continuous_const
    | ih w =>
      induction w using TensorProduct.inductionOn with
      | tmul g φ =>
        change cutoffDivOp R (phot3TensorIso (tmulHilbert g φ)) = 0
        rw [phot3TensorIso_tmulHilbert]
        apply Lp.ext
        filter_upwards [cutoffDivOp_coeFn_ae R (phot3ProdState g φ), phot3ProdState_coeFn g φ, g.2,
          Lp.coeFn_zero Fock3 2 (volume : Measure Vec3)] with k h1 h2 htr h0
        rw [h1, h0, Pi.zero_apply]
        by_cases hle : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
        · rw [Set.indicator_of_mem hle, h2]
          have hpull : ∑ μ : Fin 3, (k μ : ℂ) • ((g.toLp k μ) • φ) =
              (∑ μ : Fin 3, (k μ : ℂ) * g.toLp k μ) • φ := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun μ _ => by rw [smul_smul]
          change ∑ μ : Fin 3, (k μ : ℂ) • ((g.toLp k μ) • φ) = 0
          rw [hpull]
          change (∑ μ : Fin 3, (k μ : ℂ) * g.toLp k μ) = 0 at htr
          rw [htr, zero_smul]
        · rw [Set.indicator_of_notMem hle]
      | add w₁ w₂ h1 h2 =>
        rw [Completion.coe_add, map_add, h1, h2, add_zero]
  have hae_R : ∀ R : ℕ, ∀ᵐ k ∂(volume : Measure Vec3),
      ‖k‖ ≤ (R : ℝ) → ∑ μ : Fin 3, (k μ : ℂ) • (phot3TensorIso z : Vec3 → Fock3Vec) k μ = 0 :=
    fun R => by
      have h0 : cutoffDivOp R (phot3TensorIso z) = 0 := hcut R
      filter_upwards [cutoffDivOp_coeFn_ae R (phot3TensorIso z),
        EventuallyEq.of_eq (congrArg (fun u : L2Fock3 => (u : Vec3 → Fock3)) h0),
        Lp.coeFn_zero Fock3 2 (volume : Measure Vec3)] with k h1 h2 h3 hle
      have hz : (cutoffDivOp R (phot3TensorIso z) : Vec3 → Fock3) k = 0 := by
        rw [h2, h3, Pi.zero_apply]
      rw [h1, Set.indicator_of_mem (show k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)} from hle)] at hz
      exact hz
  filter_upwards [ae_all_iff.mpr hae_R] with k hk
  obtain ⟨R, hR⟩ := exists_nat_ge ‖k‖
  exact hk R hR

/-- Pointwise inner pairing `k ↦ ∑_μ conj(f(k)_μ) • u(k)_μ` is Bochner integrable for every
`f : Phot3` and `u : L2Fock3Vec`. -/
lemma integrable_phot3_pair (f : Phot3) (u : L2Fock3Vec) :
    Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ)
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => ∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ) volume :=
    Finset.aestronglyMeasurable_sum Finset.univ fun μ _ =>
      (Complex.conjCLE.continuous.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) μ)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f.toLp) |>.smul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => Fock3) μ).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u))
  have hdom : Integrable (fun k : Vec3 => ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖) volume :=
    (Lp.memLp f.toLp).norm.integrable_mul (Lp.memLp u).norm
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  calc ‖∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖
      ≤ ∑ μ : Fin 3, ‖conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖ := norm_sum_le _ _
    _ = ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖(u : Vec3 → Fock3Vec) k μ‖ := by
        refine Finset.sum_congr rfl fun μ _ => by rw [norm_smul, Complex.norm_conj]
    _ ≤ ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun μ => ‖f.toLp k μ‖) (fun μ => ‖(u : Vec3 → Fock3Vec) k μ‖)
        have hf2 : ∑ μ : Fin 3, ‖f.toLp k μ‖ ^ 2 = ‖f.toLp k‖ ^ 2 :=
          (PiLp.norm_sq_eq_of_L2 _ (f.toLp k)).symm
        have hu2 : ∑ μ : Fin 3, ‖(u : Vec3 → Fock3Vec) k μ‖ ^ 2 = ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 :=
          (PiLp.norm_sq_eq_of_L2 _ ((u : Vec3 → Fock3Vec) k)).symm
        rw [hf2, hu2] at hcs
        have hnn : 0 ≤ ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖(u : Vec3 → Fock3Vec) k μ‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [mul_nonneg (norm_nonneg (f.toLp k)) (norm_nonneg ((u : Vec3 → Fock3Vec) k))]

/-- Bounded linear contraction functional `u ↦ ∫ ∑_μ conj(f(k)_μ) • u(k)_μ dk` on `L2Fock3Vec`. -/
def phot3PairCLM (f : Phot3) : L2Fock3Vec →L[ℂ] Fock3 :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ k : Vec3, ∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ
      map_add' := fun u v => by
        rw [← integral_add (integrable_phot3_pair f u) (integrable_phot3_pair f v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with k hadd
        simp only [hadd, Pi.add_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with k hsm
        simp only [hsm, Pi.smul_apply, PiLp.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => smul_comm _ _ _ }
    ‖f‖
    (fun u => by
      have hpt : ∀ k : Vec3,
          ‖∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖ ≤
            ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖ := fun k => by
        calc ‖∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖
            ≤ ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖(u : Vec3 → Fock3Vec) k μ‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
              rw [norm_smul, Complex.norm_conj]
          _ ≤ ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖ := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
                (fun μ => ‖f.toLp k μ‖) (fun μ => ‖(u : Vec3 → Fock3Vec) k μ‖)
              have hf2 : ∑ μ : Fin 3, ‖f.toLp k μ‖ ^ 2 = ‖f.toLp k‖ ^ 2 :=
                (PiLp.norm_sq_eq_of_L2 _ (f.toLp k)).symm
              have hu2 : ∑ μ : Fin 3, ‖(u : Vec3 → Fock3Vec) k μ‖ ^ 2 = ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 :=
                (PiLp.norm_sq_eq_of_L2 _ ((u : Vec3 → Fock3Vec) k)).symm
              rw [hf2, hu2] at hcs
              have hnn : 0 ≤ ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖(u : Vec3 → Fock3Vec) k μ‖ :=
                Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
              nlinarith [mul_nonneg (norm_nonneg (f.toLp k)) (norm_nonneg ((u : Vec3 → Fock3Vec) k))]
      have hdom : Integrable (fun k : Vec3 => ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖) volume :=
        (Lp.memLp f.toLp).norm.integrable_mul (Lp.memLp u).norm
      have hcs_int : ∫ k : Vec3, ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖ ≤ ‖f‖ * ‖u‖ := by
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two (Eventually.of_forall fun k => norm_nonneg (f.toLp k))
          (Eventually.of_forall fun k => norm_nonneg ((u : Vec3 → Fock3Vec) k))
          (by simpa using (Lp.memLp f.toLp).norm) (by simpa using (Lp.memLp u).norm)
        have hnf : (∫ k : Vec3, ‖f.toLp k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f‖ := by
          change _ = ‖f.toLp‖
          rw [← Real.sqrt_eq_rpow]
          have hsq : ∫ k : Vec3, ‖f.toLp k‖ ^ (2 : ℝ) = ‖f.toLp‖ ^ 2 := by
            simp_rw [Real.rpow_two]
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
              ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
            refine integral_congr_ae (Eventually.of_forall fun k => ?_)
            change ‖f.toLp k‖ ^ 2 = (⟪f.toLp k, f.toLp k⟫_ℂ).re
            rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
          rw [hsq, Real.sqrt_sq (norm_nonneg _)]
        have hnu : (∫ k : Vec3, ‖(u : Vec3 → Fock3Vec) k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u‖ := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : ∫ k : Vec3, ‖(u : Vec3 → Fock3Vec) k‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := by
            simp_rw [Real.rpow_two]
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
              ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
            refine integral_congr_ae (Eventually.of_forall fun k => ?_)
            change ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 = (⟪(u : Vec3 → Fock3Vec) k, (u : Vec3 → Fock3Vec) k⟫_ℂ).re
            rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
          rw [hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [hnf, hnu] at hholder
        exact hholder
      calc ‖∫ k : Vec3, ∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖
          ≤ ∫ k : Vec3, ‖∑ μ : Fin 3, conj (f.toLp k μ) • (u : Vec3 → Fock3Vec) k μ‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ k : Vec3, ‖f.toLp k‖ * ‖(u : Vec3 → Fock3Vec) k‖ :=
            integral_mono (integrable_phot3_pair f u).norm hdom hpt
        _ ≤ ‖f‖ * ‖u‖ := hcs_int)

/-- **Exact Bochner integral formula for `contractLeft`**:
for every `f : Phot3` and `z : HilbertTensor Phot3 Fock3`,
`contractLeft f z = ∫ k, ∑_μ conj(f(k)_μ) • (phot3TensorIso z)(k)_μ dk`. -/
theorem contractLeft_eq_integral_phot3TensorIso (f : Phot3) (z : HilbertTensor Phot3 Fock3) :
    contractLeft f z =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (f.toLp k μ) • (phot3TensorIso z : Vec3 → Fock3Vec) k μ := by
  let L : HilbertTensor Phot3 Fock3 →L[ℂ] Fock3 :=
    (phot3PairCLM f).comp phot3TensorIso.toContinuousLinearMap
  have hmain : contractLeft f z = L z := by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (contractLeft f).continuous L.continuous
    | ih w =>
      induction w using TensorProduct.inductionOn with
      | tmul g φ =>
        change contractLeft f (tmulHilbert g φ) = phot3PairCLM f (phot3TensorIso (tmulHilbert g φ))
        rw [contractLeft_tmulHilbert, phot3TensorIso_tmulHilbert]
        change ⟪f, g⟫_ℂ • φ =
          ∫ k : Vec3, ∑ μ : Fin 3, conj (f.toLp k μ) • (phot3ProdState g φ : Vec3 → Fock3Vec) k μ
        have hae : (fun k : Vec3 =>
              ∑ μ : Fin 3, conj (f.toLp k μ) • (phot3ProdState g φ : Vec3 → Fock3Vec) k μ) =ᵐ[volume]
            fun k : Vec3 => (⟪f.toLp k, g.toLp k⟫_ℂ) • φ := by
          filter_upwards [phot3ProdState_coeFn g φ] with k hk
          rw [hk]
          change ∑ μ : Fin 3, conj (f.toLp k μ) • ((g.toLp k μ) • φ) = _
          rw [PiLp.inner_apply, Finset.sum_smul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [smul_smul, RCLike.inner_apply, mul_comm]
        rw [integral_congr_ae hae, integral_smul_const, ← L2.inner_def, TransversePhotonSpace.inner_toLp]
      | add w₁ w₂ h1 h2 =>
        rw [Completion.coe_add, map_add, map_add, h1, h2]
  exact hmain

end Phot3TensorIso

/-! ### 2. `sqrtPhotonEnergyOp` and Exact Field-Energy Identity on `D(H_f)` -/

section SqrtEnergy

/-- Multiplication by `√‖k‖` on `TransversePhotonSpace 3`. -/
def sqrtPhotonEnergyOp : SelfAdjointOperator Phot3 :=
  transverseMultOp 3 (Real.continuous_sqrt.comp continuous_norm).measurable

lemma photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain :
    (photonEnergyOp 3).toPMap.domain ≤ sqrtPhotonEnergyOp.toPMap.domain := by
  intro f hf
  change MemLp (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • f.toLp k) 2 volume
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • f.toLp k) volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)
  have hf_l2 : MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • f.toLp k) 2 volume := hf
  have hdom : MemLp (fun k : Vec3 => ‖f.toLp k‖ + ‖((‖k‖ : ℝ) : ℂ) • f.toLp k‖) 2 volume :=
    (Lp.memLp f.toLp).norm.add hf_l2.norm
  refine hdom.mono' hmeas (Eventually.of_forall fun k => ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
    nlinarith [Real.sq_sqrt (norm_nonneg k), Real.sqrt_nonneg ‖k‖, sq_nonneg (Real.sqrt ‖k‖ - 1)]
  nlinarith [norm_nonneg (f.toLp k)]

lemma inner_sqrtPhotonEnergyOp_eq_photonEnergyOp (f g : (photonEnergyOp 3).toPMap.domain) :
    ⟪sqrtPhotonEnergyOp.toPMap ⟨f.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain f.2⟩,
      sqrtPhotonEnergyOp.toPMap ⟨g.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain g.2⟩⟫_ℂ =
      ⟪f.1, (photonEnergyOp 3).toPMap g⟫_ℂ := by
  rw [← TransversePhotonSpace.inner_toLp, ← TransversePhotonSpace.inner_toLp, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [
    transverseMultOp_coeFn_ae 3 (Real.continuous_sqrt.comp continuous_norm).measurable
      ⟨f.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain f.2⟩,
    transverseMultOp_coeFn_ae 3 (Real.continuous_sqrt.comp continuous_norm).measurable
      ⟨g.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain g.2⟩,
    transverseMultOp_coeFn_ae 3 continuous_norm.measurable g] with k h1 h2 h3
  dsimp only [sqrtPhotonEnergyOp, photonEnergyOp]
  rw [h1, h2, h3]
  dsimp only [Function.comp_apply]
  rw [inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg k)]

/-- **Exact field-energy identity on `D(H_f)`**:
for every `ψ ∈ D(H_f)`, `ψ` belongs to `D(weightedAnnihilate sqrtPhotonEnergyOp)` and
`‖weightedAnnihilate sqrtPhotonEnergyOp ψ‖² = Re ⟪ψ, H_f ψ⟫`. -/
theorem Hf_domain_le_weightedAnnihilate_sqrt (ψ : (Hf 3).toPMap.domain) :
    ∃ hmem : ψ.1 ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain,
      ‖weightedAnnihilate sqrtPhotonEnergyOp ⟨ψ.1, hmem⟩‖ ^ 2 =
        (⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re := by
  let E : Submodule ℂ Fock3 :=
    Submodule.span ℂ {u : Fock3 | ∃ f : (photonEnergyOp 3).toPMap.domain, u = expVec f.1}
  have hcore := dGamma_hasCore_expVec (photonEnergyOp 3)
  have hE_Hf : E ≤ (Hf 3).toPMap.domain := hcore.le_domain
  -- Bilinear identity on the exponential core `E`
  have hE_bil : ∀ φ ∈ E, ∃ hmem : φ ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain,
      ∀ χ (hχ : χ ∈ E), ∃ hχ_a : χ ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain,
        ⟪weightedAnnihilate sqrtPhotonEnergyOp ⟨φ, hmem⟩,
          weightedAnnihilate sqrtPhotonEnergyOp ⟨χ, hχ_a⟩⟫_ℂ =
          ⟪φ, (Hf 3).toPMap ⟨χ, hE_Hf hχ⟩⟫_ℂ := by
    have hE_mem : ∀ u ∈ E, u ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain := fun u hu => by
      refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
        (fun c _ _ => Submodule.smul_mem _ c) hu
      rintro _ ⟨f, rfl⟩
      exact (weightedAnnihilate_expVec sqrtPhotonEnergyOp
        ⟨f.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain f.2⟩).1
    intro φ hφ
    refine ⟨hE_mem φ hφ, fun χ hχ => ⟨hE_mem χ hχ, ?_⟩⟩
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩
      induction hχ using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨g, rfl⟩
        obtain ⟨hf_a, hf_eq⟩ := weightedAnnihilate_expVec sqrtPhotonEnergyOp
          ⟨f.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain f.2⟩
        obtain ⟨hg_a, hg_eq⟩ := weightedAnnihilate_expVec sqrtPhotonEnergyOp
          ⟨g.1, photonEnergyOp_domain_le_sqrtPhotonEnergyOp_domain g.2⟩
        have hsub_f : (⟨expVec f.1, hE_mem _ (Submodule.subset_span ⟨f, rfl⟩)⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) = ⟨expVec f.1, hf_a⟩ := rfl
        have hsub_g : (⟨expVec g.1, hE_mem _ (Submodule.subset_span ⟨g, rfl⟩)⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) = ⟨expVec g.1, hg_a⟩ := rfl
        have hsub_Hf : (⟨expVec g.1, hE_Hf (Submodule.subset_span ⟨g, rfl⟩)⟩ :
            (Hf 3).toPMap.domain) = ⟨expVec g.1, expVec_mem_dGamma (photonEnergyOp 3) g⟩ := rfl
        have hcr_inner : ⟪expVec f.1,
              create ((photonEnergyOp 3).toPMap g) ⟨expVec g.1, expVec_mem_createDomain _ _⟩⟫_ℂ =
            ⟪f.1, (photonEnergyOp 3).toPMap g⟫_ℂ * ⟪expVec f.1, expVec g.1⟫_ℂ := by
          have hca : ⟪create ((photonEnergyOp 3).toPMap g) ⟨expVec g.1, expVec_mem_createDomain _ _⟩, expVec f.1⟫_ℂ =
              ⟪expVec g.1, ⟪(photonEnergyOp 3).toPMap g, f.1⟫_ℂ • expVec f.1⟫_ℂ :=
            (inner_create_eq_inner_annihilate ((photonEnergyOp 3).toPMap g)
              ⟨expVec g.1, expVec_mem_createDomain _ _⟩ ⟨expVec f.1, expVec_mem_createDomain _ _⟩).trans
              (congrArg (inner ℂ (expVec g.1)) (annihilate_expVec ((photonEnergyOp 3).toPMap g) f.1))
          rw [← inner_conj_symm, hca, inner_smul_right, map_mul, inner_conj_symm, inner_conj_symm]
        rw [hsub_f, hsub_g, hf_eq, hg_eq, inner_tmulHilbert,
          inner_sqrtPhotonEnergyOp_eq_photonEnergyOp f g, hsub_Hf,
          show (Hf 3).toPMap ⟨expVec g.1, expVec_mem_dGamma (photonEnergyOp 3) g⟩ =
            create ((photonEnergyOp 3).toPMap g) ⟨expVec g.1, expVec_mem_createDomain _ _⟩ from
              dGamma_expVec (photonEnergyOp 3) g,
          hcr_inner]
      | zero =>
        have h0 : (⟨0, hE_mem 0 (Submodule.zero_mem E)⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) = 0 := rfl
        have h0' : (⟨0, hE_Hf (Submodule.zero_mem E)⟩ : (Hf 3).toPMap.domain) = 0 := rfl
        rw [h0, h0', LinearPMap.map_zero, LinearPMap.map_zero, inner_zero_right, inner_zero_right]
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        have hadd1 : (⟨u₁ + u₂, hE_mem _ (Submodule.add_mem _ hu₁ hu₂)⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) =
            ⟨u₁, hE_mem u₁ hu₁⟩ + ⟨u₂, hE_mem u₂ hu₂⟩ := rfl
        have hadd2 : (⟨u₁ + u₂, hE_Hf (Submodule.add_mem _ hu₁ hu₂)⟩ :
            (Hf 3).toPMap.domain) = ⟨u₁, hE_Hf hu₁⟩ + ⟨u₂, hE_Hf hu₂⟩ := rfl
        rw [hadd1, hadd2, LinearPMap.map_add, LinearPMap.map_add, inner_add_right, inner_add_right,
          ih₁, ih₂]
      | smul c u hu ih =>
        have hsm1 : (⟨c • u, hE_mem _ (Submodule.smul_mem _ c hu)⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) = c • ⟨u, hE_mem u hu⟩ := rfl
        have hsm2 : (⟨c • u, hE_Hf (Submodule.smul_mem _ c hu)⟩ :
            (Hf 3).toPMap.domain) = c • ⟨u, hE_Hf hu⟩ := rfl
        rw [hsm1, hsm2, LinearPMap.map_smul, LinearPMap.map_smul, inner_smul_right, inner_smul_right,
          ih]
    | zero =>
      have h0 : (⟨0, hE_mem 0 (Submodule.zero_mem E)⟩ :
          (weightedAnnihilate sqrtPhotonEnergyOp).domain) = 0 := rfl
      rw [h0, LinearPMap.map_zero, inner_zero_left, inner_zero_left]
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      have hadd1 : (⟨u₁ + u₂, hE_mem _ (Submodule.add_mem _ hu₁ hu₂)⟩ :
          (weightedAnnihilate sqrtPhotonEnergyOp).domain) =
          ⟨u₁, hE_mem u₁ hu₁⟩ + ⟨u₂, hE_mem u₂ hu₂⟩ := rfl
      rw [hadd1, LinearPMap.map_add, inner_add_left, inner_add_left, ih₁, ih₂]
    | smul c u hu ih =>
      have hsm1 : (⟨c • u, hE_mem _ (Submodule.smul_mem _ c hu)⟩ :
          (weightedAnnihilate sqrtPhotonEnergyOp).domain) = c • ⟨u, hE_mem u hu⟩ := rfl
      rw [hsm1, LinearPMap.map_smul, inner_smul_left, inner_smul_left, ih]
  have hE_norm : ∀ u (hu : u ∈ E), ∃ hmem : u ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain,
      ‖weightedAnnihilate sqrtPhotonEnergyOp ⟨u, hmem⟩‖ ^ 2 =
        (⟪u, (Hf 3).toPMap ⟨u, hE_Hf hu⟩⟫_ℂ).re := fun u hu => by
    obtain ⟨h1, h2⟩ := hE_bil u hu
    obtain ⟨h3, h4⟩ := h2 u hu
    refine ⟨h1, ?_⟩
    have hsub : (⟨u, h3⟩ : (weightedAnnihilate sqrtPhotonEnergyOp).domain) = ⟨u, h1⟩ := rfl
    rw [hsub] at h4
    have hre := congrArg Complex.re h4
    rwa [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  -- Approximate `ψ` in graph norm of `H_f` by a sequence `u : ℕ → E`
  have hcl : (ψ.1, (Hf 3).toPMap ψ) ∈ closure (((Hf 3).toPMap.domRestrict E).graph : Set (Fock3 × Fock3)) := by
    have hmemA : (ψ.1, (Hf 3).toPMap ψ) ∈ ((dGamma (photonEnergyOp 3)).toPMap.domRestrict E).closure.graph := by
      rw [hcore.closure_eq]
      exact (dGamma (photonEnergyOp 3)).toPMap.mem_graph ψ
    have hclA : ((dGamma (photonEnergyOp 3)).toPMap.domRestrict E).IsClosable :=
      (dGamma (photonEnergyOp 3)).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    rw [← hclA.graph_closure_eq_closure_graph] at hmemA
    exact hmemA
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨seq, hseq_g, hseq_lim⟩ := hcl
  have hseq_E : ∀ n, (seq n).1 ∈ E := fun n => by
    obtain ⟨y, hy1, _⟩ := (LinearPMap.mem_graph_iff _).mp (hseq_g n)
    have hyE : y.1 ∈ E := y.2.1
    exact hy1 ▸ hyE
  have hseq_val : ∀ n, (seq n).2 = (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩ := fun n => by
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp (hseq_g n)
    have hyE : y.1 ∈ E := y.2.1
    have hsub : (⟨(seq n).1, hE_Hf (hseq_E n)⟩ : (Hf 3).toPMap.domain) = ⟨y.1, hE_Hf hyE⟩ :=
      Subtype.ext hy1.symm
    exact hy2.symm.trans (congrArg (Hf 3).toPMap hsub.symm)
  have ht1 : Tendsto (fun n => (seq n).1) atTop (𝓝 ψ.1) :=
    (continuous_fst.tendsto _).comp hseq_lim
  have ht2 : Tendsto (fun n => (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩) atTop
      (𝓝 ((Hf 3).toPMap ψ)) :=
    ((continuous_snd.tendsto _).comp hseq_lim).congr fun n => hseq_val n
  let aseq : ℕ → HilbertTensor Phot3 Fock3 := fun n =>
    weightedAnnihilate sqrtPhotonEnergyOp ⟨(seq n).1, (hE_norm _ (hseq_E n)).1⟩
  have haseq_norm : ∀ n, ‖aseq n‖ ^ 2 =
      (⟪(seq n).1, (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩⟫_ℂ).re := fun n =>
    (hE_norm _ (hseq_E n)).2
  have haseq_diff : ∀ m n, ‖aseq m - aseq n‖ ^ 2 ≤
      ‖(seq m).1 - (seq n).1‖ *
        ‖(Hf 3).toPMap ⟨(seq m).1, hE_Hf (hseq_E m)⟩ -
          (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩‖ := fun m n => by
    have hsub_E : (seq m).1 - (seq n).1 ∈ E := Submodule.sub_mem _ (hseq_E m) (hseq_E n)
    obtain ⟨hmem_sub, hnorm_sub⟩ := hE_norm _ hsub_E
    have ha_eq : aseq m - aseq n =
        weightedAnnihilate sqrtPhotonEnergyOp ⟨(seq m).1 - (seq n).1, hmem_sub⟩ := by
      have hsub_dom : (⟨(seq m).1, (hE_norm _ (hseq_E m)).1⟩ :
            (weightedAnnihilate sqrtPhotonEnergyOp).domain) -
          ⟨(seq n).1, (hE_norm _ (hseq_E n)).1⟩ = ⟨(seq m).1 - (seq n).1, hmem_sub⟩ := rfl
      rw [← hsub_dom, LinearPMap.map_sub]
    have hHf_eq : (Hf 3).toPMap ⟨(seq m).1 - (seq n).1, hE_Hf hsub_E⟩ =
        (Hf 3).toPMap ⟨(seq m).1, hE_Hf (hseq_E m)⟩ -
          (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩ := by
      have hsub_dom : (⟨(seq m).1 - (seq n).1, hE_Hf hsub_E⟩ : (Hf 3).toPMap.domain) =
          ⟨(seq m).1, hE_Hf (hseq_E m)⟩ - ⟨(seq n).1, hE_Hf (hseq_E n)⟩ := rfl
      rw [hsub_dom, LinearPMap.map_sub]
    rw [ha_eq, hnorm_sub, hHf_eq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hcauchy : CauchySeq aseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.cauchySeq_iff.mp ht1.cauchySeq) ε hε
    obtain ⟨N₂, hN₂⟩ := (Metric.cauchySeq_iff.mp ht2.cauchySeq) ε hε
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm) n ((le_max_left N₁ N₂).trans hn)
    have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
    rw [dist_eq_norm] at h1 h2
    have hprod : ‖(seq m).1 - (seq n).1‖ *
        ‖(Hf 3).toPMap ⟨(seq m).1, hE_Hf (hseq_E m)⟩ -
          (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩‖ < ε ^ 2 := by
      rw [sq]
      exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
    have hsq : ‖aseq m - aseq n‖ ^ 2 < ε ^ 2 := (haseq_diff m n).trans_lt hprod
    nlinarith [norm_nonneg (aseq m - aseq n)]
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem_graph : (ψ.1, η) ∈ (weightedAnnihilate sqrtPhotonEnergyOp).graph :=
    (weightedAnnihilate_isClosed sqrtPhotonEnergyOp).mem_of_tendsto (ht1.prodMk_nhds hη)
      (Eventually.of_forall fun n =>
        (weightedAnnihilate sqrtPhotonEnergyOp).mem_graph ⟨(seq n).1, (hE_norm _ (hseq_E n)).1⟩)
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_graph
  dsimp only at hy1 hy2
  have hmem : ψ.1 ∈ (weightedAnnihilate sqrtPhotonEnergyOp).domain := hy1 ▸ y.2
  have hη_eq : weightedAnnihilate sqrtPhotonEnergyOp ⟨ψ.1, hmem⟩ = η := by
    have hsub : (⟨ψ.1, hmem⟩ : (weightedAnnihilate sqrtPhotonEnergyOp).domain) = y :=
      Subtype.ext hy1.symm
    exact (congrArg (weightedAnnihilate sqrtPhotonEnergyOp) hsub).trans hy2
  refine ⟨hmem, ?_⟩
  rw [hη_eq]
  have hL : Tendsto (fun n => ‖aseq n‖ ^ 2) atTop (𝓝 (‖η‖ ^ 2)) := (hη.norm).pow 2
  have hR : Tendsto (fun n => (⟪(seq n).1, (Hf 3).toPMap ⟨(seq n).1, hE_Hf (hseq_E n)⟩⟫_ℂ).re)
      atTop (𝓝 ((⟪(ψ : Fock3), (Hf 3).toPMap ψ⟫_ℂ).re)) :=
    (Complex.continuous_re.tendsto _).comp (ht1.inner ht2)
  exact tendsto_nhds_unique hL (hR.congr fun n => (haseq_norm n).symm)

end SqrtEnergy

/-! ### 3. Concrete Fact B.1(i): Pointwise Annihilation, Energy Bound, and Bochner Integral -/

section FactB1i

/-- Coordinate-free pointwise annihilation `a_μ(k) ψ` for `ψ ∈ D(a_{√ω})`, defined by dividing the
`L²(ℝ³; ℂ³ ⊗ Fock3)` representative of `weightedAnnihilate sqrtPhotonEnergyOp ψ` by `√‖k‖`. -/
def pointwiseAnnihilate (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain)
    (k : Vec3) (μ : Fin 3) : Fock3 :=
  if k = 0 then 0
  else ((Real.sqrt ‖k‖)⁻¹ : ℂ) •
    ((phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ) : Vec3 → Fock3Vec) k μ)

lemma pointwiseAnnihilate_transverse (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain) :
    ∀ᵐ k ∂(volume : Measure Vec3),
      ∑ μ : Fin 3, (k μ : ℂ) • pointwiseAnnihilate ψ k μ = 0 := by
  filter_upwards [phot3TensorIso_transverse (weightedAnnihilate sqrtPhotonEnergyOp ψ)] with k hk
  by_cases hk0 : k = 0
  · simp [pointwiseAnnihilate, hk0]
  · simp only [pointwiseAnnihilate, hk0, ↓reduceIte]
    have hpull : ∑ μ : Fin 3, (k μ : ℂ) •
          (((Real.sqrt ‖k‖)⁻¹ : ℂ) •
            (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ) : Vec3 → Fock3Vec) k μ) =
        ((Real.sqrt ‖k‖)⁻¹ : ℂ) •
          ∑ μ : Fin 3, (k μ : ℂ) •
            (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ) : Vec3 → Fock3Vec) k μ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
    rw [hpull, hk, smul_zero]

/-- **Paper II, Fact B.1(i) (exact energy integral)**:
`∫ ‖k‖ (∑_μ ‖a_μ(k) ψ‖²) dk = ‖a_{√ω} ψ‖²` (which equals `Re ⟪ψ, H_f ψ⟫` on `D(H_f)`). -/
theorem fact_pullthrough_i_energy (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain) :
    Integrable (fun k : Vec3 => ‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) volume ∧
    ∫ k : Vec3, ‖k‖ * (∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) =
      ‖weightedAnnihilate sqrtPhotonEnergyOp ψ‖ ^ 2 := by
  let u : L2Fock3Vec := phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ)
  have hu_int : Integrable (fun k : Vec3 => ‖(u : Vec3 → Fock3Vec) k‖ ^ 2) volume :=
    (Lp.memLp u).norm.integrable_sq
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  have hae : (fun k : Vec3 => ‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) =ᵐ[volume]
      fun k : Vec3 => ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 := by
    filter_upwards [h0] with k hk
    have hk0 : k ≠ 0 := hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk0
    simp only [pointwiseAnnihilate, hk0, ↓reduceIte]
    have hsum : ∑ μ : Fin 3, ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) • (u : Vec3 → Fock3Vec) k μ‖ ^ 2 =
        ‖k‖⁻¹ * ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hkpos.le]
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
  refine ⟨hu_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hu_norm : ∫ k : Vec3, ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
      ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change ‖(u : Vec3 → Fock3Vec) k‖ ^ 2 = (⟪(u : Vec3 → Fock3Vec) k, (u : Vec3 → Fock3Vec) k⟫_ℂ).re
    rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hu_norm]
  exact congrArg (· ^ 2) (phot3TensorIso.norm_map _)

/-- **Paper II, Fact B.1(i) (infrared-cutoff `L²` bound)**:
for every `δ > 0` and `ψ ∈ D(a_{√ω})`,
`∫_{‖k‖ ≥ δ} ∑_μ ‖a_μ(k) ψ‖² dk ≤ δ⁻¹ ‖a_{√ω} ψ‖²`. -/
theorem fact_pullthrough_i_ir_bound (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain)
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun k : Vec3 => ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2)
      {k : Vec3 | δ ≤ ‖k‖} volume ∧
    ∫ k in {k : Vec3 | δ ≤ ‖k‖}, (∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) ≤
      δ⁻¹ * ‖weightedAnnihilate sqrtPhotonEnergyOp ψ‖ ^ 2 := by
  obtain ⟨hE_int, hE_eq⟩ := fact_pullthrough_i_energy ψ
  have hS_meas : MeasurableSet {k : Vec3 | δ ≤ ‖k‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2)
      (volume.restrict {k : Vec3 | δ ≤ ‖k‖}) := by
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
    have h1 : AEStronglyMeasurable
        (fun k : Vec3 => ‖k‖⁻¹ * (‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2)) volume :=
      (continuous_norm.measurable.inv.aestronglyMeasurable).mul hE_int.aestronglyMeasurable
    refine (h1.restrict).congr ?_
    filter_upwards [ae_restrict_of_ae h0] with k hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk
    rw [← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul]
  have hdom : IntegrableOn
      (fun k : Vec3 => δ⁻¹ * (‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2))
      {k : Vec3 | δ ≤ ‖k‖} volume :=
    (hE_int.const_mul δ⁻¹).integrableOn
  have hle_ae : ∀ᵐ k ∂(volume.restrict {k : Vec3 | δ ≤ ‖k‖}),
      ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2 ≤
        δ⁻¹ * (‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hS_meas] with k hk
    have hnn : 0 ≤ ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 1 ≤ δ⁻¹ * ‖k‖ := by
      rw [← div_eq_inv_mul, one_le_div hδ]; exact hk
    nlinarith
  have hint : IntegrableOn (fun k : Vec3 => ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2)
      {k : Vec3 | δ ≤ ‖k‖} volume := by
    refine hdom.mono' hmeas ?_
    filter_upwards [hle_ae] with k hk
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hk
  refine ⟨hint, ?_⟩
  calc ∫ k in {k : Vec3 | δ ≤ ‖k‖}, ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2
      ≤ ∫ k in {k : Vec3 | δ ≤ ‖k‖},
          δ⁻¹ * (‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2) :=
        integral_mono_ae hint hdom hle_ae
    _ = δ⁻¹ * ∫ k in {k : Vec3 | δ ≤ ‖k‖},
          ‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2 := integral_const_mul _ _
    _ ≤ δ⁻¹ * ∫ k : Vec3, ‖k‖ * ∑ μ : Fin 3, ‖pointwiseAnnihilate ψ k μ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
        exact setIntegral_le_integral hE_int
          (Eventually.of_forall fun k => mul_nonneg (norm_nonneg k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = δ⁻¹ * ‖weightedAnnihilate sqrtPhotonEnergyOp ψ‖ ^ 2 := by rw [hE_eq]

/-- **Paper II, Fact B.1(i) (Bochner integral representation of `a(ζ) ψ`)**:
for any `ζ : Phot3` with `φ ∈ D(√ω)` satisfying `√ω φ = ζ`, and any `ψ ∈ D(a_{√ω})`,
`ψ ∈ createDomain ζ`, `k ↦ ∑_μ conj(ζ(k)_μ) • a_μ(k) ψ` is Bochner integrable, and
`a(ζ) ψ = ∫ ∑_μ conj(ζ(k)_μ) • a_μ(k) ψ dk`. -/
theorem fact_pullthrough_i_bochner (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain)
    {ζ : Phot3} (φ : sqrtPhotonEnergyOp.toPMap.domain)
    (hφ : sqrtPhotonEnergyOp.toPMap φ = ζ) :
    ∃ hcr : ψ.1 ∈ createDomain ζ,
      Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) • pointwiseAnnihilate ψ k μ) volume ∧
      annihilate ζ ⟨ψ.1, hcr⟩ =
        ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) • pointwiseAnnihilate ψ k μ := by
  obtain ⟨hcr_φ, hctr⟩ := weightedAnnihilate_contractLeft sqrtPhotonEnergyOp ψ φ
  have hcr : ψ.1 ∈ createDomain ζ := hφ ▸ hcr_φ
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  have hζ_ae : (ζ.toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • φ.1.toLp k := by
    rw [← hφ]
    exact transverseMultOp_coeFn_ae 3 (Real.continuous_sqrt.comp continuous_norm).measurable φ
  have hae : (fun k : Vec3 =>
        ∑ μ : Fin 3, conj (ζ.toLp k μ) • pointwiseAnnihilate ψ k μ) =ᵐ[volume]
      fun k : Vec3 =>
        ∑ μ : Fin 3, conj (φ.1.toLp k μ) •
          (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ) : Vec3 → Fock3Vec) k μ := by
    filter_upwards [h0, hζ_ae] with k hk hζk
    have hk0 : k ≠ 0 := hk
    have hsqpos : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hk0)
    simp only [pointwiseAnnihilate, hk0, ↓reduceIte, hζk, PiLp.smul_apply, map_mul,
      Complex.conj_ofReal, smul_eq_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_smul]
    congr 1
    calc (Real.sqrt ‖k‖ : ℂ) * conj (φ.1.toLp k μ) * ((Real.sqrt ‖k‖)⁻¹ : ℂ)
        = ((Real.sqrt ‖k‖ : ℂ) * (Real.sqrt ‖k‖ : ℂ)⁻¹) * conj (φ.1.toLp k μ) := by
          push_cast; ring
      _ = conj (φ.1.toLp k μ) := by
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsqpos.ne'), one_mul]
  have hint := (integrable_phot3_pair φ.1 (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ))).congr hae.symm
  refine ⟨hcr, hint, ?_⟩
  have hann_eq : annihilate ζ ⟨ψ.1, hcr⟩ = annihilate (sqrtPhotonEnergyOp.toPMap φ) ⟨ψ.1, hcr_φ⟩ := by
    subst hφ; rfl
  rw [hann_eq, ← hctr, contractLeft_eq_integral_phot3TensorIso, integral_congr_ae hae.symm]

/-- Helper: every `ζ : Phot3` vanishing a.e. on `{‖k‖ < δ}` (`δ > 0`) lies in `Ran(√ω)`. -/
lemma exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff {δ : ℝ} (hδ : 0 < δ) {ζ : Phot3}
    (hsupp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < δ → ζ.toLp k = 0) :
    ∃ φ : sqrtPhotonEnergyOp.toPMap.domain, sqrtPhotonEnergyOp.toPMap φ = ζ := by
  let m : Vec3 → ℝ := fun k => if δ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0
  have hm : Measurable m :=
    Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
      (Real.continuous_sqrt.comp continuous_norm).measurable.inv measurable_const
  have hM0 : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hM : ∀ k : Vec3, |m k| ≤ (Real.sqrt δ)⁻¹ := fun k => by
    dsimp only [m]
    by_cases hle : δ ≤ ‖k‖
    · simp only [hle, ↓reduceIte, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hle)
    · simp [hle, hM0]
  let φ0 : Phot3 := transverseBoundedMultOp hm hM0 hM ζ
  have hae : (fun k : Vec3 => ((Real.sqrt ‖k‖ : ℝ) : ℂ) • φ0.toLp k) =ᵐ[volume] ζ.toLp := by
    filter_upwards [transverseBoundedMultOp_coeFn_ae hm hM0 hM ζ, hsupp] with k h1 h2
    dsimp only [φ0]
    rw [h1]
    by_cases hle : δ ≤ ‖k‖
    · have hsq : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 (lt_of_lt_of_le hδ hle)
      simp only [m, hle, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq.ne',
        Complex.ofReal_one, one_smul]
    · simp only [m, hle, ↓reduceIte, Complex.ofReal_zero, zero_smul, smul_zero]
      exact (h2 (lt_of_not_ge hle)).symm
  have hmem : φ0 ∈ sqrtPhotonEnergyOp.toPMap.domain := (Lp.memLp ζ.toLp).ae_eq hae.symm
  refine ⟨⟨φ0, hmem⟩, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 (Real.continuous_sqrt.comp continuous_norm).measurable
    ⟨φ0, hmem⟩).trans hae

end FactB1i

/-! ### 4. Transverse Vanishing & Concrete Fact B.1(ii) (Exact and Approximate GS) -/

section FactB1ii

private lemma annulusTransverseTest_memLp {δ R : ℝ} (_hδ : 0 < δ) {E : Set Vec3} (hE : MeasurableSet E)
    (hE_sub : E ⊆ {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}) (ν : Fin 3) :
    MemLp (fun k : Vec3 => E.indicator (fun k => vecToComplex 3 (transverseProj k (stdBasis ν))) k)
      2 volume := by
  have hE_fin : volume E < ⊤ := by
    have hsub : E ⊆ Metric.closedBall (0 : Vec3) R := fun k hk => by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hE_sub hk).2
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => E.indicator (fun k => vecToComplex 3 (transverseProj k (stdBasis ν))) k)
      volume :=
    (measurable_transverseProj_vec_local (stdBasis ν)).aestronglyMeasurable.indicator hE
  refine ((memLp_indicator_const (2 : ℝ≥0∞) hE.nullMeasurableSet (1 : ℝ) (Or.inr hE_fin.ne)).mono' hmeas
    (Eventually.of_forall fun k => ?_))
  by_cases hk : k ∈ E
  · simp only [Set.indicator_of_mem hk, (vecToComplex 3).norm_map]
    by_cases hk0 : k = 0
    · simp [hk0, transverseProj_zero]
    · have hsq : ‖transverseProj k (stdBasis ν)‖ ^ 2 ≤ 1 := by
        rw [norm_sq_transverseProj_unit (norm_stdBasis ν) hk0]
        linarith [sq_nonneg (⟪stdBasis ν, k⟫_ℝ / ‖k‖)]
      nlinarith [norm_nonneg (transverseProj k (stdBasis ν))]
  · simp [Set.indicator_of_notMem hk]

/-- Indicator-supported transverse test vector `1_E(k) • P_⊥(k) e_ν` inside `Phot3` for any
measurable set `E ⊆ {δ ≤ ‖k‖ ≤ R}` (`0 < δ`). -/
def annulusTransverseTest {δ R : ℝ} (hδ : 0 < δ) {E : Set Vec3} (hE : MeasurableSet E)
    (hE_sub : E ⊆ {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}) (ν : Fin 3) : Phot3 :=
  ⟨(annulusTransverseTest_memLp hδ hE hE_sub ν).toLp _, by
    change ∀ᵐ k ∂(volume : Measure Vec3),
      ∑ μ : Fin 3, (k μ : ℂ) * ((annulusTransverseTest_memLp hδ hE hE_sub ν).toLp _ k) μ = 0
    filter_upwards [(annulusTransverseTest_memLp hδ hE hE_sub ν).coeFn_toLp] with k hk
    rw [hk]
    by_cases hmemE : k ∈ E
    · simp only [Set.indicator_of_mem hmemE]
      exact vecToComplex_transverseProj_orth_local k (stdBasis ν)
    · simp [Set.indicator_of_notMem hmemE]⟩

lemma annulusTransverseTest_coeFn_ae {δ R : ℝ} (hδ : 0 < δ) {E : Set Vec3} (hE : MeasurableSet E)
    (hE_sub : E ⊆ {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}) (ν : Fin 3) :
    ((annulusTransverseTest hδ hE hE_sub ν).toLp : Vec3 → Vec3C) =ᵐ[volume]
      fun k => E.indicator (fun k => vecToComplex 3 (transverseProj k (stdBasis ν))) k :=
  (annulusTransverseTest_memLp hδ hE hE_sub ν).coeFn_toLp

/-- **Transverse a.e. vanishing lemma**: if `w : Vec3 → Vec3C` is integrable on every annulus
`{δ ≤ ‖k‖ ≤ R}`, transverse a.e. (`∑_μ k_μ w(k)_μ = 0`), and `∫ ∑_μ conj(ζ(k)_μ) w(k)_μ = 0`
for every `ζ : Phot3` vanishing a.e. outside `{δ ≤ ‖k‖ ≤ R}`, then `w = 0` a.e. on `ℝ³`. -/
theorem ae_eq_zero_of_transverse_integral_eq_zero {w : Vec3 → Vec3C}
    (hint : ∀ {δ R : ℝ}, 0 < δ → IntegrableOn w {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R} volume)
    (htrans : ∀ᵐ k ∂(volume : Measure Vec3), ∑ μ : Fin 3, (k μ : ℂ) * w k μ = 0)
    (hzero : ∀ {δ R : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) →
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) * w k μ = 0) :
    ∀ᵐ k ∂(volume : Measure Vec3), w k = 0 := by
  have hann : ∀ (n : ℕ) (ν : Fin 3),
      ∀ᵐ k ∂(volume.restrict {k : Vec3 | ((n : ℝ) + 1)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) + 1}),
        w k ν = 0 := fun n ν => by
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    let R : ℝ := (n : ℝ) + 1
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    let A : Set Vec3 := {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hw_int_ν : Integrable (fun k : Vec3 => w k ν) (volume.restrict A) :=
      (piLpCoordCLM ℂ ν).integrable_comp (hint hδ)
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict A)
      (f := fun k => w k ν) (fun s _ _ => hw_int_ν.integrableOn) fun s hs _ => ?_
    let E : Set Vec3 := s ∩ A
    have hE_meas : MeasurableSet E := hs.inter hA_meas
    have hE_sub : E ⊆ A := Set.inter_subset_right
    let ζ : Phot3 := annulusTransverseTest hδ hE_meas hE_sub ν
    have hζ_supp : ∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0 := by
      filter_upwards [annulusTransverseTest_coeFn_ae hδ hE_meas hE_sub ν] with k hk hnot
      rw [hk, Set.indicator_of_notMem (fun hmem => hnot (hE_sub hmem))]
    have hz := hzero hδ ζ hζ_supp
    have hae : (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) * w k μ) =ᵐ[volume]
        E.indicator (fun k => w k ν) := by
      filter_upwards [annulusTransverseTest_coeFn_ae hδ hE_meas hE_sub ν, htrans] with k hk htr
      rw [hk]
      by_cases hmem : k ∈ E
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        have hk0 : k ≠ 0 := fun h0 => by
          have := (hE_sub hmem).1
          rw [h0, norm_zero] at this; linarith
        have hsum_eq : ∑ μ : Fin 3,
              conj ((vecToComplex 3 (transverseProj k (stdBasis ν))) μ) * w k μ = w k ν := by
          simp_rw [vecToComplex_apply, Complex.conj_ofReal]
          have hproj : ∀ μ : Fin 3,
              (transverseProj k (stdBasis ν)) μ =
                (stdBasis ν μ) - (⟪k, stdBasis ν⟫_ℝ / ‖k‖ ^ 2) * k μ := fun μ => by
            simp [transverseProj, hk0, PiLp.sub_apply, PiLp.smul_apply]
          simp_rw [hproj, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib]
          have h1 : ∑ μ : Fin 3, ((stdBasis (d := 3) ν μ : ℝ) : ℂ) * w k μ = w k ν := by
            rw [Finset.sum_eq_single ν]
            · simp [stdBasis_apply]
            · intro μ _ hμν; simp [stdBasis_apply, hμν]
            · intro h; exact absurd (Finset.mem_univ ν) h
          have h2 : ∑ μ : Fin 3,
                ((⟪k, stdBasis (d := 3) ν⟫_ℝ / ‖k‖ ^ 2 : ℝ) : ℂ) * (k μ : ℂ) * w k μ = 0 := by
            have hpull : ∑ μ : Fin 3,
                  ((⟪k, stdBasis (d := 3) ν⟫_ℝ / ‖k‖ ^ 2 : ℝ) : ℂ) * (k μ : ℂ) * w k μ =
                ((⟪k, stdBasis (d := 3) ν⟫_ℝ / ‖k‖ ^ 2 : ℝ) : ℂ) *
                  ∑ μ : Fin 3, (k μ : ℂ) * w k μ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
            rw [hpull, htr, mul_zero]
          rw [h1, h2, sub_zero]
        exact hsum_eq
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        simp
    rw [integral_congr_ae hae, integral_indicator hE_meas] at hz
    rwa [Measure.restrict_restrict hs]
  have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
  have hall_n : ∀ n : ℕ, ∀ᵐ k ∂(volume : Measure Vec3),
      (((n : ℝ) + 1)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) + 1) → w k = 0 := fun n => by
    have hA_meas : MeasurableSet {k : Vec3 | ((n : ℝ) + 1)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) + 1} :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hcoords : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
        (((n : ℝ) + 1)⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) + 1) → w k ν = 0 := fun ν => by
      have h := hann n ν
      rwa [ae_restrict_iff' hA_meas] at h
    filter_upwards [ae_all_iff.mpr hcoords] with k hk hmem
    ext ν; exact hk ν hmem
  filter_upwards [h0, ae_all_iff.mpr hall_n] with k hk0 hk
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk0
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖k‖
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (‖k‖⁻¹)
  let n : ℕ := max n₁ n₂
  have hlow : ((n : ℝ) + 1)⁻¹ ≤ ‖k‖ := by
    have h1 : ‖k‖⁻¹ ≤ (n : ℝ) + 1 := by
      have : (n₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_right n₁ n₂)
      linarith
    have h2 := inv_anti₀ (inv_pos.2 hkpos) h1
    rwa [inv_inv] at h2
  have hhigh : ‖k‖ ≤ (n : ℝ) + 1 := by
    have : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_left n₁ n₂)
    linarith
  exact hk n ⟨hlow, hhigh⟩

private lemma pointwiseAnnihilate_memLp_annulus
    (ψ : (weightedAnnihilate sqrtPhotonEnergyOp).domain) {δ R : ℝ} (hδ : 0 < δ) (μ : Fin 3) :
    MemLp (fun k : Vec3 => pointwiseAnnihilate ψ k μ) 2
      (volume.restrict {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}) := by
  let A : Set Vec3 := {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hu_l2 := (Lp.memLp (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ))).restrict A
  have hcomp : MemLp (fun k =>
      (phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp ψ) : Vec3 → Fock3Vec) k μ)
      2 (volume.restrict A) :=
    (piLpCoordCLM Fock3 μ).comp_memLp' hu_l2
  have hmeas : AEStronglyMeasurable (fun k => pointwiseAnnihilate ψ k μ) (volume.restrict A) := by
    refine (((Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp continuous_norm)).measurable.inv).aestronglyMeasurable.restrict.smul
        hcomp.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hA_meas] with k hk
    have hk0 : k ≠ 0 := fun h0 => by have h1 : δ ≤ ‖k‖ := hk.1; rw [h0, norm_zero] at h1; linarith
    simp [pointwiseAnnihilate, hk0]
  refine (hcomp.norm.const_mul (Real.sqrt δ)⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hA_meas] with k hk
  have hk0 : k ≠ 0 := fun h0 => by have h1 : δ ≤ ‖k‖ := hk.1; rw [h0, norm_zero] at h1; linarith
  simp only [pointwiseAnnihilate, hk0, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hk.1)) (norm_nonneg _)

private lemma fact_pullthrough_ii_approx_pt (S : RealFiberSystem 3 Fock3)
    {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (φ₀ : (S.H 0).toPMap.domain)
    (ψ : (S.H 0).toPMap.domain)
    (r : (Hf 3).toPMap.domain)
    (hweak_φ₀ : ∀ {δ R : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) →
      let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
      let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪φ₀.1,
          pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) :
    let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
    let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
    ∀ᵐ (k : Vec3) ∂(volume : Measure Vec3), ∀ μ : Fin 3,
      ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
        pointwiseAnnihilate ψ_a k μ⟫_ℂ =
      ⟪φ₀.1,
        pointwiseAnnihilate r_a k μ -
          ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ := by
  intro ψ_a r_a
  let rhs : Vec3 → Fin 3 → Fock3 := fun k μ =>
    pointwiseAnnihilate r_a k μ -
      ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
        (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩
  let gΦ : Vec3 → Fock3 := fun k =>
    (S.H 0).toPMap φ₀ +
      ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ₀.1, hdom_Hf 0 φ₀.2⟩) +
      ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ₀.1 - ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1
  have hgΦ_eq : ∀ k : Vec3,
      (S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
        ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1 = gΦ k := fun k => by
    rw [hH_shift k φ₀]
  have hgΦ_cont : Continuous gΦ := by
    let v₀ : Fock3 := (S.H 0).toPMap φ₀
    let c₁ : ℂ := ((1 / S.m : ℝ) : ℂ)
    let v₁ : Fin 3 → Fock3 := fun ν => pfVelocity hΛ e ν ⟨φ₀.1, hdom_Hf 0 φ₀.2⟩
    let v₂ : Fock3 := φ₀.1
    change Continuous (fun k : Vec3 =>
      v₀ + c₁ • (∑ ν : Fin 3, (k ν : ℂ) • v₁ ν) +
        ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • v₂ - ((S.E 0 - ‖k‖ : ℝ) : ℂ) • v₂)
    have h1 : Continuous (fun k : Vec3 => ∑ ν : Fin 3, (k ν : ℂ) • v₁ ν) :=
      continuous_finsetSum Finset.univ fun ν _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ν)).smul
          (continuous_const (y := v₁ ν))
    have h2 : Continuous (fun k : Vec3 => ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • v₂) :=
      (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).div_const (2 * S.m))).smul
        (continuous_const (y := v₂))
    have h3 : Continuous (fun k : Vec3 => ((S.E 0 - ‖k‖ : ℝ) : ℂ) • v₂) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_norm)).smul
        (continuous_const (y := v₂))
    exact Continuous.sub
      (Continuous.add (Continuous.add (continuous_const (y := v₀)) (h1.const_smul c₁)) h2) h3
  let w : Vec3 → Vec3C := fun k => WithLp.toLp 2 fun μ : Fin 3 =>
    ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
        ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
      pointwiseAnnihilate ψ_a k μ⟫_ℂ - ⟪φ₀.1, rhs k μ⟫_ℂ
  have htrans : ∀ᵐ k ∂(volume : Measure Vec3), ∑ μ : Fin 3, (k μ : ℂ) * w k μ = 0 := by
    have hpf_tr : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
        ∑ μ : Fin 3, (k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ = 0 := fun ν => (pfCouplingVec hΛ ν).2
    filter_upwards [pointwiseAnnihilate_transverse ψ_a, pointwiseAnnihilate_transverse r_a,
      ae_all_iff.mpr hpf_tr] with k hψ_tr hr_tr hu_tr
    dsimp only [w, rhs]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ μ : Fin 3, (k μ : ℂ) *
        ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ = 0 := by
      have hp : ∑ μ : Fin 3, (k μ : ℂ) *
            ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
                ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
              pointwiseAnnihilate ψ_a k μ⟫_ℂ =
          ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
              ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
            ∑ μ : Fin 3, (k μ : ℂ) • pointwiseAnnihilate ψ_a k μ⟫_ℂ := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun μ _ => (inner_smul_right _ _ _).symm
      rw [hp, hψ_tr, inner_zero_right]
    have h2 : ∑ μ : Fin 3, (k μ : ℂ) * ⟪φ₀.1,
          pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ = 0 := by
      have hp : ∑ μ : Fin 3, (k μ : ℂ) * ⟪φ₀.1,
            pointwiseAnnihilate r_a k μ -
              ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ =
          ⟪φ₀.1,
            ∑ μ : Fin 3, (k μ : ℂ) • (pointwiseAnnihilate r_a k μ -
              ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩)⟫_ℂ := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun μ _ => (inner_smul_right _ _ _).symm
      rw [hp]
      have hvec0 : ∑ μ : Fin 3, (k μ : ℂ) • (pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, hr_tr, zero_sub, neg_eq_zero]
        have hswap : ∑ μ : Fin 3, (k μ : ℂ) • (((e / S.m : ℝ) : ℂ) •
              ∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩) =
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (∑ μ : Fin 3, (k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ) •
                pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩ := by
          simp_rw [smul_comm _ ((e / S.m : ℝ) : ℂ), ← Finset.smul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => by simp only [smul_smul]
        rw [hswap]
        have hsum0 : ∑ ν : Fin 3,
            (∑ μ : Fin 3, (k μ : ℂ) * (pfCouplingVec hΛ ν).toLp k μ) •
              pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩ = 0 :=
          Finset.sum_eq_zero fun ν _ => by rw [hu_tr ν, zero_smul]
        rw [hsum0, smul_zero]
      rw [hvec0, inner_zero_right]
    rw [h1, h2, sub_zero]
  have hw_int : ∀ {δ R : ℝ}, 0 < δ → IntegrableOn w {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R} volume := by
    intro δ R hδ
    let A : Set Vec3 := {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hA_sub : A ⊆ Metric.closedBall (0 : Vec3) R := fun k hk => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hk.2
    have hA_fin : volume A < ⊤ := (measure_mono hA_sub).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict A) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hA_fin⟩
    have hcoord_int : ∀ μ : Fin 3, IntegrableOn (fun k => w k μ) A volume := fun μ => by
      have h1 : IntegrableOn (fun k => ⟪gΦ k, pointwiseAnnihilate ψ_a k μ⟫_ℂ) A volume := by
        obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
          hgΦ_cont.continuousOn
        let C : ℝ := max C' 0
        have ha_l2 := pointwiseAnnihilate_memLp_annulus ψ_a (R := R) hδ μ
        have ha_int : Integrable (fun k => pointwiseAnnihilate ψ_a k μ) (volume.restrict A) :=
          ha_l2.integrable one_le_two
        refine (ha_int.norm.const_mul C).mono'
          (hgΦ_cont.aestronglyMeasurable.restrict.inner ha_l2.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hA_meas] with k hk
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hC' k (hA_sub hk)).trans (le_max_left _ _)) (norm_nonneg _))
      have h2 : IntegrableOn (fun k => ⟪φ₀.1, pointwiseAnnihilate r_a k μ⟫_ℂ) A volume :=
        (innerSL ℂ φ₀.1).integrable_comp
          ((pointwiseAnnihilate_memLp_annulus r_a (R := R) hδ μ).integrable one_le_two)
      have h3 : IntegrableOn (fun k => ⟪φ₀.1,
          ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) A volume := by
        have hu_int : ∀ ν : Fin 3, Integrable (fun k => (pfCouplingVec hΛ ν).toLp k μ) (volume.restrict A) :=
          fun ν => ((piLpCoordCLM ℂ μ).comp_memLp'
            ((Lp.memLp (pfCouplingVec hΛ ν).toLp).restrict A)).integrable one_le_two
        have hvec : Integrable (fun k => ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
            (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩) (volume.restrict A) :=
          (integrable_finsetSum Finset.univ fun ν _ =>
            (hu_int ν).smul_const (pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩)).smul (((e / S.m : ℝ) : ℂ))
        exact (innerSL ℂ φ₀.1).integrable_comp hvec
      have hw_eq : (fun k => w k μ) = fun k =>
          ⟪gΦ k, pointwiseAnnihilate ψ_a k μ⟫_ℂ -
            (⟪φ₀.1, pointwiseAnnihilate r_a k μ⟫_ℂ -
              ⟪φ₀.1, ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) := by
        ext k; dsimp only [w, rhs]; rw [hgΦ_eq k, inner_sub_right]
      rw [hw_eq]
      exact h1.sub (h2.sub h3)
    have hw_sum : w = fun k => ∑ μ : Fin 3, w k μ • WithLp.toLp 2 (Pi.single μ (1 : ℂ)) := by
      funext k; apply PiLp.ext; intro ν
      change w k ν = (∑ μ : Fin 3, w k μ • WithLp.toLp 2 (Pi.single μ (1 : ℂ))).ofLp ν
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ν]
      · simp [PiLp.smul_apply]
      · intro μ _ hμν; simp [PiLp.smul_apply, hμν.symm]
      · intro h; exact absurd (Finset.mem_univ ν) h
    rw [hw_sum]
    exact integrable_finsetSum Finset.univ fun μ _ => (hcoord_int μ).smul_const _
  have hw_zero := ae_eq_zero_of_transverse_integral_eq_zero hw_int htrans fun {δ R} hδ ζ hsupp => by
    have h1 := hweak_φ₀ hδ ζ hsupp
    have hsub_int : ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) * w k μ =
        (∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
          ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
              ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
            pointwiseAnnihilate ψ_a k μ⟫_ℂ) -
        (∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) * ⟪φ₀.1, rhs k μ⟫_ℂ) := by
      let A : Set Vec3 := {k : Vec3 | δ ≤ ‖k‖ ∧ ‖k‖ ≤ R}
      have hA_meas : MeasurableSet A :=
        (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hA_sub : A ⊆ Metric.closedBall (0 : Vec3) R := fun k hk => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hk.2
      have hA_fin : volume A < ⊤ := (measure_mono hA_sub).trans_lt measure_closedBall_lt_top
      have : IsFiniteMeasure (volume.restrict A) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hA_fin⟩
      have hL_int : Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) *
          ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
              ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
            pointwiseAnnihilate ψ_a k μ⟫_ℂ) volume := by
        have hmem_ind : (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) *
            ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
                ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
              pointwiseAnnihilate ψ_a k μ⟫_ℂ) =ᵐ[volume]
            A.indicator (fun k => ∑ μ : Fin 3, conj (ζ.toLp k μ) *
              ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
                  ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
                pointwiseAnnihilate ψ_a k μ⟫_ℂ) := by
          filter_upwards [hsupp] with k hk
          by_cases hmem : k ∈ A
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem, hk hmem]; simp
        refine ((integrable_indicator_iff hA_meas).mpr ?_).congr hmem_ind.symm
        obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
          hgΦ_cont.continuousOn
        let C : ℝ := max C' 0
        refine integrable_finsetSum Finset.univ fun μ _ => ?_
        have hζ_l2 : MemLp (fun k => conj (ζ.toLp k μ)) 2 (volume.restrict A) :=
          (Complex.conjCLE.toContinuousLinearMap.comp
            ((piLpCoordCLM ℂ μ).restrictScalars ℝ)).comp_memLp'
            ((Lp.memLp ζ.toLp).restrict A)
        have ha_l2 := pointwiseAnnihilate_memLp_annulus ψ_a (R := R) hδ μ
        have hdom : Integrable (fun k => C * (‖conj (ζ.toLp k μ)‖ * ‖pointwiseAnnihilate ψ_a k μ‖))
            (volume.restrict A) := (hζ_l2.norm.integrable_mul ha_l2.norm).const_mul C
        have hmeas : AEStronglyMeasurable (fun k => conj (ζ.toLp k μ) *
            ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
                ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
              pointwiseAnnihilate ψ_a k μ⟫_ℂ) (volume.restrict A) := by
          have heq : (fun k => conj (ζ.toLp k μ) *
              ⟪(S.H (-k.ofLp)).toPMap ⟨φ₀.1, by rw [hdom_eq k.ofLp]; exact φ₀.2⟩ -
                  ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ₀.1,
                pointwiseAnnihilate ψ_a k μ⟫_ℂ) =
              fun k => conj (ζ.toLp k μ) * ⟪gΦ k, pointwiseAnnihilate ψ_a k μ⟫_ℂ := by
            ext k; rw [hH_shift k φ₀]
          rw [heq]
          exact hζ_l2.aestronglyMeasurable.mul
            (hgΦ_cont.aestronglyMeasurable.restrict.inner ha_l2.aestronglyMeasurable)
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem hA_meas] with k hk
        rw [hH_shift k φ₀, norm_mul]
        have hgC : ‖gΦ k‖ ≤ C := (hC' k (hA_sub hk)).trans (le_max_left _ _)
        have hinner : ‖⟪gΦ k, pointwiseAnnihilate ψ_a k μ⟫_ℂ‖ ≤ C * ‖pointwiseAnnihilate ψ_a k μ‖ :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgC (norm_nonneg _))
        calc ‖conj (ζ.toLp k μ)‖ * ‖⟪gΦ k, pointwiseAnnihilate ψ_a k μ⟫_ℂ‖
            ≤ ‖conj (ζ.toLp k μ)‖ * (C * ‖pointwiseAnnihilate ψ_a k μ‖) :=
              mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
          _ = C * (‖conj (ζ.toLp k μ)‖ * ‖pointwiseAnnihilate ψ_a k μ‖) := by ring
      have hR_int : Integrable (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) * ⟪φ₀.1, rhs k μ⟫_ℂ)
          volume := by
        have hmem_ind : (fun k : Vec3 => ∑ μ : Fin 3, conj (ζ.toLp k μ) * ⟪φ₀.1, rhs k μ⟫_ℂ) =ᵐ[volume]
            A.indicator (fun k => ∑ μ : Fin 3, conj (ζ.toLp k μ) * ⟪φ₀.1, rhs k μ⟫_ℂ) := by
          filter_upwards [hsupp] with k hk
          by_cases hmem : k ∈ A
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem, hk hmem]; simp
        refine ((integrable_indicator_iff hA_meas).mpr ?_).congr hmem_ind.symm
        refine integrable_finsetSum Finset.univ fun μ _ => ?_
        have hζ_l2 : MemLp (fun k => conj (ζ.toLp k μ)) 2 (volume.restrict A) :=
          (Complex.conjCLE.toContinuousLinearMap.comp
            ((piLpCoordCLM ℂ μ).restrictScalars ℝ)).comp_memLp'
            ((Lp.memLp ζ.toLp).restrict A)
        have hrhs_l2 : MemLp (fun k => ⟪φ₀.1, rhs k μ⟫_ℂ) 2 (volume.restrict A) := by
          have hr_l2 := pointwiseAnnihilate_memLp_annulus r_a (R := R) hδ μ
          have hu_l2 : MemLp (fun k => ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩)
              2 (volume.restrict A) := by
            refine (memLp_finsetSum Finset.univ fun ν _ => ?_).const_smul (((e / S.m : ℝ) : ℂ))
            have hc_l2 := (piLpCoordCLM ℂ μ).comp_memLp'
              ((Lp.memLp (pfCouplingVec hΛ ν).toLp).restrict A)
            exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
              (pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩)).comp_memLp' hc_l2
          exact (innerSL ℂ φ₀.1).comp_memLp' (hr_l2.sub hu_l2)
        exact hζ_l2.integrable_mul hrhs_l2
      rw [← integral_sub hL_int hR_int]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only [w]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub_int, h1, sub_self]
  filter_upwards [hw_zero] with k hk μ
  have hμ : w k μ = 0 := by rw [hk]; rfl
  exact sub_eq_zero.mp hμ

/-- **Paper II, Fact B.1(ii) (`fact:pullthrough(ii)`, general exact & approximate ground-state form)**:
for a Pauli–Fierz `RealFiberSystem 3 Fock3` whose fibers have common domain `D(H(-k)) = D(H(0))`
with `H(-k) φ = H(0) φ + (1/m) ∑_ν k_ν V_ν φ + (‖k‖²/(2m)) φ`, and for any `ψ ∈ D(H(0)) ⊆ D(H_f)`
and `r ∈ D(H_f)` satisfying the smeared pull-through weak identity on a countable graph-dense core
`Φ : ℕ → D(H(0))` of `H(0)`, we have for `volume`-a.e. `k : Vec3` (`k ≠ 0`) and ALL `μ : Fin 3`:
`a_μ(k) ψ = (H(-k) - E₀ + ‖k‖)⁻¹ (a_μ(k) r - (e / m) ∑_ν u_{Λ,0,ν}(k)_μ • V_ν ψ)`. -/
theorem fact_pullthrough_ii_approx (S : RealFiberSystem 3 Fock3)
    {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (hV_bound : ∀ φ : (S.H 0).toPMap.domain,
      (1 / (2 * S.m)) * ∑ ν : Fin 3, ‖pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 ≤
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re)
    (Φ : ℕ → (S.H 0).toPMap.domain)
    (hΦ_dense : ∀ φ : (S.H 0).toPMap.domain,
      (φ.1, (S.H 0).toPMap φ) ∈ closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap (Φ n))))
    (ψ : (S.H 0).toPMap.domain)
    (r : (Hf 3).toPMap.domain)
    (hweak : ∀ (n : ℕ) {δ R : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) →
      let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
      let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(S.H (-k.ofLp)).toPMap ⟨(Φ n).1, by rw [hdom_eq k.ofLp]; exact (Φ n).2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ n).1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(Φ n).1,
          pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) :
    let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
    let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
    ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ_a k μ =
        S.shiftedFiberResolvent k.ofLp ‖k‖
          (pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩) := by
  intro ψ_a r_a
  let rhs : Vec3 → Fin 3 → Fock3 := fun k μ =>
    pointwiseAnnihilate r_a k μ -
      ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
        (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩
  have hpt_n : ∀ n : ℕ, ∀ᵐ (k : Vec3) ∂(volume : Measure Vec3), ∀ μ : Fin 3,
      ⟪(S.H (-k.ofLp)).toPMap ⟨(Φ n).1, by rw [hdom_eq k.ofLp]; exact (Φ n).2⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ n).1,
        pointwiseAnnihilate ψ_a k μ⟫_ℂ = ⟪(Φ n).1, rhs k μ⟫_ℂ := fun n =>
    fact_pullthrough_ii_approx_pt S hΛ e hdom_Hf hdom_eq hH_shift (Φ n) ψ r (hweak n)
  -- Step 2: Intersect over countable `n : ℕ`, extend to all `φ ∈ D(H(-k))`, and apply `R_k`.
  filter_upwards [ae_all_iff.mpr hpt_n] with k hk hk0 μ
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk0
  -- Extension from the core `Φ` to all `φ ∈ D(H(-k)) = D(H(0))`
  have hall_dom : ∀ φ : (S.H 0).toPMap.domain,
      ⟪(S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ.1,
        pointwiseAnnihilate ψ_a k μ⟫_ℂ = ⟪φ.1, rhs k μ⟫_ℂ := fun φ => by
    have hcl := hΦ_dense φ
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hcl
    choose idx hidx using hseq_mem
    have ht1 : Tendsto (fun j => (Φ (idx j)).1) atTop (𝓝 φ.1) :=
      ((continuous_fst.tendsto _).comp hseq_lim).congr fun j => congrArg Prod.fst (hidx j).symm
    have htH0 : Tendsto (fun j => (S.H 0).toPMap (Φ (idx j))) atTop (𝓝 ((S.H 0).toPMap φ)) :=
      ((continuous_snd.tendsto _).comp hseq_lim).congr fun j => congrArg Prod.snd (hidx j).symm
    -- `V_ν (Φ (idx j)) → V_ν φ` via `‖V_ν (u - φ)‖² ≤ 2 m Re ⟪u - φ, H(0) (u - φ)⟫`
    have htV : ∀ ν : Fin 3,
        Tendsto (fun j => pfVelocity hΛ e ν ⟨(Φ (idx j)).1, hdom_Hf 0 (Φ (idx j)).2⟩) atTop
          (𝓝 (pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩)) := fun ν => by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hdiff_lim : Tendsto (fun j =>
          2 * S.m * ‖(Φ (idx j)).1 - φ.1‖ *
            ‖(S.H 0).toPMap (Φ (idx j)) - (S.H 0).toPMap φ‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => ‖(Φ (idx j)).1 - φ.1‖) atTop (𝓝 0) := by
          simpa using (ht1.sub (tendsto_const_nhds (x := φ.1))).norm
        have h2 : Tendsto (fun j => ‖(S.H 0).toPMap (Φ (idx j)) - (S.H 0).toPMap φ‖) atTop (𝓝 0) := by
          simpa using (htH0.sub (tendsto_const_nhds (x := (S.H 0).toPMap φ))).norm
        simpa using (tendsto_const_nhds.mul h1).mul h2
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiff_lim) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨J, fun j hj => ?_⟩
      rw [dist_eq_norm]
      let d : (S.H 0).toPMap.domain := Φ (idx j) - φ
      let d_Hf : (Hf 3).toPMap.domain := ⟨d.1, hdom_Hf 0 d.2⟩
      have hsub_V : pfVelocity hΛ e ν ⟨(Φ (idx j)).1, hdom_Hf 0 (Φ (idx j)).2⟩ -
            pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩ =
          pfVelocity hΛ e ν d_Hf := by
        unfold pfVelocity
        have hPf_sub : (Pf 3 ν).toPMap ⟨d_Hf.1, Hf_domain_le_Pf_domain ν d_Hf.2⟩ =
            (Pf 3 ν).toPMap ⟨(Φ (idx j)).1, Hf_domain_le_Pf_domain ν (hdom_Hf 0 (Φ (idx j)).2)⟩ -
              (Pf 3 ν).toPMap ⟨φ.1, Hf_domain_le_Pf_domain ν (hdom_Hf 0 φ.2)⟩ := by
          have hd : (⟨d_Hf.1, Hf_domain_le_Pf_domain ν d_Hf.2⟩ : (Pf 3 ν).toPMap.domain) =
              ⟨(Φ (idx j)).1, Hf_domain_le_Pf_domain ν (hdom_Hf 0 (Φ (idx j)).2)⟩ -
              ⟨φ.1, Hf_domain_le_Pf_domain ν (hdom_Hf 0 φ.2)⟩ := rfl
          rw [hd, LinearPMap.map_sub]
        have hA_sub : fieldOp (pfCouplingVec hΛ ν)
              ⟨d_Hf.1, Hf_domain_le_createDomain_pfCoupling hΛ ν d_Hf.2⟩ =
            fieldOp (pfCouplingVec hΛ ν)
              ⟨(Φ (idx j)).1, Hf_domain_le_createDomain_pfCoupling hΛ ν (hdom_Hf 0 (Φ (idx j)).2)⟩ -
            fieldOp (pfCouplingVec hΛ ν)
              ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ ν (hdom_Hf 0 φ.2)⟩ := by
          have hd : (⟨d_Hf.1, Hf_domain_le_createDomain_pfCoupling hΛ ν d_Hf.2⟩ :
              (fieldOp (pfCouplingVec hΛ ν)).domain) =
              ⟨(Φ (idx j)).1, Hf_domain_le_createDomain_pfCoupling hΛ ν (hdom_Hf 0 (Φ (idx j)).2)⟩ -
              ⟨φ.1, Hf_domain_le_createDomain_pfCoupling hΛ ν (hdom_Hf 0 φ.2)⟩ := rfl
          rw [hd, LinearPMap.map_sub]
        rw [hPf_sub, hA_sub, smul_sub]
        abel
      have hbd := hV_bound d
      have hterm_le : ‖pfVelocity hΛ e ν d_Hf‖ ^ 2 ≤
          2 * S.m * (⟪(d : Fock3), (S.H 0).toPMap d⟫_ℂ).re := by
        have hsingle : ‖pfVelocity hΛ e ν d_Hf‖ ^ 2 ≤
            ∑ i : Fin 3, ‖pfVelocity hΛ e i d_Hf‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 => ‖pfVelocity hΛ e i d_Hf‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ ν)
        have hm2 : 0 < 2 * S.m := by linarith [S.hm]
        have hmul := mul_le_mul_of_nonneg_left hbd hm2.le
        have hcancel : 2 * S.m * (1 / (2 * S.m) *
            ∑ i : Fin 3, ‖pfVelocity hΛ e i d_Hf‖ ^ 2) =
            ∑ i : Fin 3, ‖pfVelocity hΛ e i d_Hf‖ ^ 2 := by
          field_simp [S.hm.ne']
        linarith
      have hcs : (⟪(d : Fock3), (S.H 0).toPMap d⟫_ℂ).re ≤
          ‖(Φ (idx j)).1 - φ.1‖ * ‖(S.H 0).toPMap (Φ (idx j)) - (S.H 0).toPMap φ‖ := by
        dsimp only [d]
        rw [LinearPMap.map_sub]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hlt : 2 * S.m * ‖(Φ (idx j)).1 - φ.1‖ *
          ‖(S.H 0).toPMap (Φ (idx j)) - (S.H 0).toPMap φ‖ < ε ^ 2 := by
        have h := hJ j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := S.hm; positivity)] at h
        exact h
      rw [hsub_V]
      have hsq : ‖pfVelocity hΛ e ν d_Hf‖ ^ 2 < ε ^ 2 :=
        hterm_le.trans_lt ((mul_le_mul_of_nonneg_left hcs (by linarith [S.hm])).trans_lt (by linarith))
      calc ‖pfVelocity hΛ e ν d_Hf‖
          = Real.sqrt (‖pfVelocity hΛ e ν d_Hf‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = ε := Real.sqrt_sq hε.le
    -- Hence `(H(-k) - E₀ + ‖k‖) (Φ (idx j)) → (H(-k) - E₀ + ‖k‖) φ`
    have htHk : Tendsto (fun j =>
        (S.H (-k.ofLp)).toPMap ⟨(Φ (idx j)).1, by rw [hdom_eq k.ofLp]; exact (Φ (idx j)).2⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ (idx j)).1) atTop
        (𝓝 ((S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ -
          ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ.1)) := by
      simp_rw [hH_shift k]
      have hsumV : Tendsto (fun j => ∑ ν : Fin 3,
          (k ν : ℂ) • pfVelocity hΛ e ν ⟨(Φ (idx j)).1, hdom_Hf 0 (Φ (idx j)).2⟩) atTop
          (𝓝 (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩)) :=
        tendsto_finsetSum Finset.univ fun ν _ => (htV ν).const_smul (k ν : ℂ)
      exact ((htH0.add (hsumV.const_smul _)).add (ht1.const_smul _)).sub (ht1.const_smul _)
    have hL : Tendsto (fun j =>
        ⟪(S.H (-k.ofLp)).toPMap ⟨(Φ (idx j)).1, by rw [hdom_eq k.ofLp]; exact (Φ (idx j)).2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ (idx j)).1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ) atTop
        (𝓝 (⟪(S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • φ.1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ)) :=
      htHk.inner tendsto_const_nhds
    have hR : Tendsto (fun j => ⟪(Φ (idx j)).1, rhs k μ⟫_ℂ) atTop (𝓝 (⟪φ.1, rhs k μ⟫_ℂ)) :=
      ht1.inner tendsto_const_nhds
    exact tendsto_nhds_unique hL (hR.congr fun j => (hk (idx j) μ).symm)
  -- Test against `φ = R_k v` for arbitrary `v : Fock3` and use self-adjointness of `R_k`
  refine ext_inner_left ℂ fun v => ?_
  have hz := S.mem_resolventSet_shiftedFiber k.ofLp hkpos
  have hmem_k : S.shiftedFiberResolvent k.ofLp ‖k‖ v ∈ (S.H (-k.ofLp)).toPMap.domain :=
    resolvent_mem_domain hz v
  have hmem_0 : S.shiftedFiberResolvent k.ofLp ‖k‖ v ∈ (S.H 0).toPMap.domain := by
    rwa [← hdom_eq k.ofLp]
  have htest := hall_dom ⟨S.shiftedFiberResolvent k.ofLp ‖k‖ v, hmem_0⟩
  have happly : (S.H (-k.ofLp)).toPMap ⟨S.shiftedFiberResolvent k.ofLp ‖k‖ v, hmem_k⟩ -
      ((S.E 0 - ‖k‖ : ℝ) : ℂ) • S.shiftedFiberResolvent k.ofLp ‖k‖ v = v :=
    subScalar_resolvent_apply hz v
  have hsub : (⟨S.shiftedFiberResolvent k.ofLp ‖k‖ v, by rw [hdom_eq k.ofLp]; exact hmem_0⟩ :
      (S.H (-k.ofLp)).toPMap.domain) = ⟨S.shiftedFiberResolvent k.ofLp ‖k‖ v, hmem_k⟩ := rfl
  rw [hsub, happly] at htest
  rw [htest]
  have hsa : (S.shiftedFiberResolvent k.ofLp ‖k‖).adjoint = S.shiftedFiberResolvent k.ofLp ‖k‖ :=
    resolvent_real_isSelfAdjoint (S.H (-k.ofLp)).isSelfAdjoint hz
  have hadj := ContinuousLinearMap.adjoint_inner_right (S.shiftedFiberResolvent k.ofLp ‖k‖) v (rhs k μ)
  rw [hsa] at hadj
  exact hadj.symm

/-- **Paper II, Fact B.1(ii) (`fact:pullthrough(ii)`, exact ground state specialization `r = 0`)**:
for an exact ground state `ψ₀`, for a.e. `k ≠ 0` and all `μ : Fin 3`:
`a_μ(k) ψ₀ = -(e / m) R_k (∑_ν u_{Λ,0,ν}(k)_μ • V_ν ψ₀)` (and `= 0` for a.e. `‖k‖ > Λ`). -/
theorem fact_pullthrough_ii_exact (S : RealFiberSystem 3 Fock3)
    {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (hV_bound : ∀ φ : (S.H 0).toPMap.domain,
      (1 / (2 * S.m)) * ∑ ν : Fin 3, ‖pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 ≤
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re)
    (Φ : ℕ → (S.H 0).toPMap.domain)
    (hΦ_dense : ∀ φ : (S.H 0).toPMap.domain,
      (φ.1, (S.H 0).toPMap φ) ∈ closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap (Φ n))))
    (ψ₀ : (S.H 0).toPMap.domain)
    (hweak : ∀ (n : ℕ) {δ R : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
      (∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) →
      let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨ψ₀.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩).1⟩
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(S.H (-k.ofLp)).toPMap ⟨(Φ n).1, by rw [hdom_eq k.ofLp]; exact (Φ n).2⟩ -
            ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ n).1,
          pointwiseAnnihilate ψ_a k μ⟫_ℂ =
      ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
        ⟪(Φ n).1,
          -(((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩)⟫_ℂ) :
    let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ₀.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩).1⟩
    (∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ_a k μ =
        -((e / S.m : ℝ) : ℂ) • S.shiftedFiberResolvent k.ofLp ‖k‖
          (∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩)) ∧
    (∀ᵐ k ∂(volume : Measure Vec3), Λ < ‖k‖ → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ_a k μ = 0) := by
  intro ψ_a
  have hzero_a : ∀ᵐ k ∂(volume : Measure Vec3), ∀ μ : Fin 3,
      pointwiseAnnihilate (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (weightedAnnihilate sqrtPhotonEnergyOp).domain) k μ = 0 := by
    have hsub0 : (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (weightedAnnihilate sqrtPhotonEnergyOp).domain) = 0 := rfl
    have h0 : weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(0 : (Hf 3).toPMap.domain).1,
          (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ = 0 := by
      rw [hsub0, LinearPMap.map_zero]
    have h0_iso : phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(0 : (Hf 3).toPMap.domain).1,
          (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩) = 0 := by
      rw [h0, map_zero]
    filter_upwards [EventuallyEq.of_eq (congrArg (fun u : L2Fock3Vec => (u : Vec3 → Fock3Vec)) h0_iso),
      Lp.coeFn_zero Fock3Vec 2 (volume : Measure Vec3)] with k h1 h2 μ
    unfold pointwiseAnnihilate
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, h1, h2, Pi.zero_apply, PiLp.zero_apply, smul_zero]
  have hpt := fact_pullthrough_ii_approx S hΛ e hdom_Hf hdom_eq hH_shift hV_bound Φ hΦ_dense ψ₀
    (0 : (Hf 3).toPMap.domain) (fun n {δ R} hδ ζ hsupp => by
      dsimp only
      rw [hweak n hδ ζ hsupp]
      refine integral_congr_ae ?_
      filter_upwards [hzero_a] with k hk
      refine Finset.sum_congr rfl fun μ _ => by rw [hk μ, zero_sub])
  have h1 : ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ_a k μ =
        -((e / S.m : ℝ) : ℂ) • S.shiftedFiberResolvent k.ofLp ‖k‖
          (∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩) := by
    filter_upwards [hpt, hzero_a] with k hpk hzk hk0 μ
    rw [hpk hk0 μ, hzk μ, zero_sub, map_neg, map_smul, neg_smul]
  refine ⟨h1, ?_⟩
  have hpf_zero : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3), Λ < ‖k‖ → (pfCouplingVec hΛ ν).toLp k = 0 :=
    fun ν => by
      filter_upwards [transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis ν)
        (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)] with k hk hgt
      unfold pfCouplingVec
      rw [hk]
      simp [pfCouplingRad, not_le.2 hgt]
  filter_upwards [h1, ae_all_iff.mpr hpf_zero] with k hk1 hku hgt μ
  have hk0 : k ≠ 0 := fun h0 => by rw [h0, norm_zero] at hgt; linarith
  rw [hk1 hk0 μ]
  have hsum0 : ∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩ = 0 :=
    Finset.sum_eq_zero fun ν _ => by rw [hku ν hgt, PiLp.zero_apply, zero_smul]
  rw [hsum0, map_zero, smul_zero]

end FactB1ii

/-! ### 5. Concrete Lemma 5.2(iii) (`lem:amplitude(iii)`) & Complete Part I Assembly -/

section AmplitudeAndAssembly

/-- Helper: contracting `P_⊥(k) ε` with `u_{Λ,0,ν}(k)` for `‖k‖ ≤ Λ` recovers
`ϰ_k · (P_⊥(k) ε)_ν` (symmetric idempotence of `P_⊥(k)`). -/
lemma sum_transverseProj_pfCouplingVec {Λ : ℝ} (hΛ : 0 < Λ) (ε : Vec3) :
    ∀ᵐ k ∂(volume : Measure Vec3), ∀ ν : Fin 3,
      ∑ μ : Fin 3, (vecToComplex 3 (transverseProj k ε) μ) * (pfCouplingVec hΛ ν).toLp k μ =
        (pfCouplingRad Λ ‖k‖ : ℂ) * ((transverseProj k ε ν : ℝ) : ℂ) := by
  have hpf_ae : ∀ ν : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
      (pfCouplingVec hΛ ν).toLp k =
        (pfCouplingRad Λ ‖k‖ : ℂ) • vecToComplex 3 (transverseProj k (stdBasis ν)) := fun ν =>
    transverseOfRealRad_coeFn_ae (pfCouplingRad Λ) (stdBasis ν)
      (measurable_pfCouplingRad Λ) (integrable_pfCouplingRad_sq hΛ)
  filter_upwards [ae_all_iff.mpr hpf_ae] with k hpf ν
  by_cases hk0 : k = 0
  · subst hk0
    simp [transverseProj_zero, hpf ν]
  · have hsum : ∑ μ : Fin 3, (vecToComplex 3 (transverseProj k ε) μ) * (pfCouplingVec hΛ ν).toLp k μ =
        (pfCouplingRad Λ ‖k‖ : ℂ) *
          ((⟪transverseProj k ε, transverseProj k (stdBasis ν)⟫_ℝ : ℝ) : ℂ) := by
      simp_rw [hpf ν, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
      have hpull : ∑ μ : Fin 3, ((transverseProj k ε μ : ℝ) : ℂ) *
            ((pfCouplingRad Λ ‖k‖ : ℂ) * ((transverseProj k (stdBasis ν) μ : ℝ) : ℂ)) =
          (pfCouplingRad Λ ‖k‖ : ℂ) *
            ∑ μ : Fin 3, (((transverseProj k ε μ) * (transverseProj k (stdBasis ν) μ) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [Complex.ofReal_mul]; ring
      rw [hpull, ← Complex.ofReal_sum]
      congr 2
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun μ _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hsum]
    congr 2
    -- `⟪P_⊥(k) ε, P_⊥(k) e_ν⟫ = ⟪P_⊥(k) ε, e_ν⟫ = (P_⊥(k) ε)_ν`
    rw [inner_transverseProj_eq k ε (stdBasis ν) hk0]
    simp only [transverseProj, hk0, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_stdBasis_right]
    ring

/-- **Paper II, Lemma 5.2(iii) (`lem:amplitude(iii)`, quantitative approximate-GS bound)**:
for `0 < k₁ < K ≤ Λ`, unit `ε : Vec3`, ANY normalized `ψ ∈ D(H(0))` with residual `r ∈ D(H_f)`
satisfying the pointwise pull-through formula `fact_pullthrough_ii_approx`, and ANY `s > 0` with
`γ_max := √(2 m) s / √(k₁ / (1 + K / (2 m))) < 1`:
`√(∑_μ ‖a(k_μ f_ε) ψ‖²) ≤ (1 / (1 - γ_max)) * partIa e m K + err(s, D₀(ψ), ‖a_{√ω} r‖)`
where `err → 0` as `D₀(ψ) → 0`, `s → 0`, and `‖a_{√ω} r‖ → 0` at fixed `(k₁, K)`. -/
theorem lem_amplitude_iii_approx (S : RealFiberSystem 3 Fock3)
    {Λ k₁ K : ℝ} (hΛ : 0 < Λ) (hk₁ : 0 < k₁) (hK : k₁ < K) (hKΛ : K ≤ Λ) (e : ℝ)
    {ε : Vec3} (hε : ‖ε‖ = 1)
    (hdom_Hf : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hV_eq : ∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3),
      S.V μ ⟨ψ.1, (S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2)⟩ =
        pfVelocity hΛ e μ ⟨ψ.1, hdom_Hf ψ.2⟩)
    (ψ : (S.H 0).toPMap.domain) (hψ_norm : ‖(ψ : Fock3)‖ = 1)
    (r : (Hf 3).toPMap.domain)
    (hpt : let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf ψ.2⟩).1⟩
      let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
      ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
        pointwiseAnnihilate ψ_a k μ =
          S.shiftedFiberResolvent k ‖k‖
            (pointwiseAnnihilate r_a k μ -
              ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩))
    {s : ℝ} (hs : 0 < s)
    (hγ_max : Real.sqrt (2 * S.m) * s / Real.sqrt (k₁ / (1 + K / (2 * S.m))) < 1) :
    let ψ_Qf : S.Qf := ⟨ψ.1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2⟩
    let D0 : ℝ := S.toFiberFamily.D₀ ψ_Qf
    let γ_max : ℝ := Real.sqrt (2 * S.m) * s / Real.sqrt (k₁ / (1 + K / (2 * S.m)))
    let C_band : ℝ := |e| / S.m * ∫ k : Vec3, ‖k‖ * varkappaSq k *
      ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) * ‖transverseProj k ε‖
    let f := partITrialVec ε S.hm hk₁ (K := K)
    let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
    ∃ hcr : ∀ μ : Fin 3, ψ.1 ∈ createDomain (partITrialVecK μ ε S.hm hk₁ (K := K)),
      Real.sqrt (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ.1, hcr μ⟩‖ ^ 2) ≤
        (1 / (1 - γ_max)) * partIa e S.m K +
        C_band * ((1 / Real.sqrt k₁) *
          ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
            Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max)))) +
        (Real.sqrt k₁)⁻¹ * ‖f‖ * ‖weightedAnnihilate sqrtPhotonEnergyOp r_a‖ := by
  intro ψ_Qf D0 γ_max C_band f r_a
  have : Nontrivial Fock3 := nontrivial_Fock3
  have hKpos : 0 < K := hk₁.trans hK
  have hmpos : 0 < S.m := S.hm
  let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
    ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf ψ.2⟩).1⟩
  have h1mγ : 0 < 1 - γ_max := sub_pos.2 hγ_max
  -- Step 1: Represent `a(k_μ f) ψ = ∫ (k μ) • v(k) dk` via Fact B.1(i)
  let v : Vec3 → Fock3 := fun k =>
    ∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ_a k μ
  have hf_supp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k₁ → f.toLp k = 0 := by
    filter_upwards [transverseOfRealRad_coeFn_ae (partIRadProfile 0 S.m k₁ K) ε
      (measurable_partIRadProfile 0 S.m k₁ K) (by simpa using integrable_partIRadProfile_sq 0 0 S.hm hk₁)]
      with k hk hlt
    dsimp only [f, partITrialVec]
    rw [hk]
    have hnot : ‖k‖ ∉ Icc k₁ K := fun h => not_lt_of_ge h.1 hlt
    simp [partIRadProfile, Set.indicator_of_notMem hnot]
  have hkf_supp : ∀ μ : Fin 3, ∀ᵐ k ∂(volume : Measure Vec3),
      ‖k‖ < k₁ → (partITrialVecK μ ε S.hm hk₁ (K := K)).toLp k = 0 := fun μ => by
    filter_upwards [mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 S.m k₁ K) ε
      (measurable_partIRadProfile 0 S.m k₁ K) (integrable_partIRadProfile_sq 0 2 S.hm hk₁)] with k hk hlt
    rw [partITrialVecK, hk]
    have hnot : ‖k‖ ∉ Icc k₁ K := fun h => not_lt_of_ge h.1 hlt
    simp [partIRadProfile, Set.indicator_of_notMem hnot]
  have hkf_boch : ∀ μ : Fin 3,
      ∃ (hcr : ψ.1 ∈ createDomain (partITrialVecK μ ε S.hm hk₁ (K := K))),
        Integrable (fun k : Vec3 => (k μ : ℂ) • v k) volume ∧
        annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ.1, hcr⟩ =
          ∫ k : Vec3, (k μ : ℂ) • v k := fun μ => by
    obtain ⟨φ, hφ⟩ := exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff hk₁ (hkf_supp μ)
    obtain ⟨hcr, hint, heq⟩ := fact_pullthrough_i_bochner ψ_a φ hφ
    have hae : (fun k : Vec3 =>
          ∑ ν : Fin 3, conj ((partITrialVecK μ ε S.hm hk₁ (K := K)).toLp k ν) •
            pointwiseAnnihilate ψ_a k ν) =ᵐ[volume]
        fun k : Vec3 => (k μ : ℂ) • v k := by
      filter_upwards [
        mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 S.m k₁ K) ε
          (measurable_partIRadProfile 0 S.m k₁ K) (integrable_partIRadProfile_sq 0 2 S.hm hk₁),
        transverseOfRealRad_coeFn_ae (partIRadProfile 0 S.m k₁ K) ε
          (measurable_partIRadProfile 0 S.m k₁ K) (by simpa using integrable_partIRadProfile_sq 0 0 S.hm hk₁)]
        with k hk1 hk2
      dsimp only [v, f, partITrialVec, partITrialVecK]
      rw [hk1, hk2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, smul_smul]
      congr 1; push_cast; ring
    exact ⟨hcr, hint.congr hae, heq.trans (integral_congr_ae hae)⟩
  refine ⟨fun μ => (hkf_boch μ).1, ?_⟩
  have heq_norm : ∀ μ : Fin 3,
      ‖annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ.1, (hkf_boch μ).1⟩‖ =
        ‖∫ k : Vec3, (k μ : ℂ) • v k‖ := fun μ => congrArg norm (hkf_boch μ).2.2
  simp_rw [heq_norm]
  -- Step 2: Pointwise bound on `‖k‖ * ‖v k‖` from Fact B.1(ii) + `cor_resolvent_approx`
  let mainPt : Vec3 → ℝ := fun k =>
    (|e| / S.m) * (1 / (1 - γ_max)) * ‖k‖ * varkappaSq k *
      ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹ * betaAmp S.m t) ‖k‖) *
      ‖transverseProj k ε‖
  let errResPt : Vec3 → ℝ := fun k =>
    (|e| / S.m) * ‖k‖ * varkappaSq k *
      ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) * ‖transverseProj k ε‖ *
      ((1 / Real.sqrt k₁) *
        ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
          Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max))))
  let errRPt : Vec3 → ℝ := fun k =>
    ‖f.toLp k‖ * Real.sqrt (∑ μ : Fin 3, ‖pointwiseAnnihilate r_a k μ‖ ^ 2)
  have hpt_bd : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖k‖ * ‖v k‖ ≤ mainPt k + errResPt k + errRPt k := by
    filter_upwards [hpt,
      transverseOfRealRad_coeFn_ae (partIRadProfile 0 S.m k₁ K) ε
        (measurable_partIRadProfile 0 S.m k₁ K) (by simpa using integrable_partIRadProfile_sq 0 0 S.hm hk₁),
      sum_transverseProj_pfCouplingVec hΛ ε] with k hpt_k hf_k hsum_u
    by_cases hmem : ‖k‖ ∈ Icc k₁ K
    · have hkpos : 0 < ‖k‖ := lt_of_lt_of_le hk₁ hmem.1
      have hk0 : k ≠ 0 := norm_ne_zero_iff.mp hkpos.ne'
      -- Evaluate `v k` by substituting `hpt_k` and moving the bounded linear operator `R_k` outside
      let Rk : Fock3 →L[ℂ] Fock3 := S.shiftedFiberResolvent k ‖k‖
      have hv_eq : v k =
          Rk (∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ) -
          ((e / S.m * partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
            Rk (∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) •
              pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩) := by
        dsimp only [v]
        have hstep1 : ∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ_a k μ =
            Rk (∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ) -
            Rk (((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (∑ μ : Fin 3, conj (f.toLp k μ) * (pfCouplingVec hΛ ν).toLp k μ) •
                pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩) := by
          have hsub : ∀ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate ψ_a k μ =
              Rk (conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ) -
              Rk (conj (f.toLp k μ) • (((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩)) := fun μ => by
            rw [hpt_k hk0 μ, map_sub, smul_sub, ← map_smul, ← map_smul]
          simp_rw [hsub, Finset.sum_sub_distrib, ← map_sum]
          congr 2
          simp_rw [smul_comm _ ((e / S.m : ℝ) : ℂ), ← Finset.smul_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => by simp only [smul_smul]
        rw [hstep1]
        congr 1
        have hcoef_sum : ∀ ν : Fin 3,
            ∑ μ : Fin 3, conj (f.toLp k μ) * (pfCouplingVec hΛ ν).toLp k μ =
              ((partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) *
                ((transverseProj k ε ν : ℝ) : ℂ) := fun ν => by
          have hfk : ∀ μ : Fin 3, conj (f.toLp k μ) =
              (partIRadProfile 0 S.m k₁ K ‖k‖ : ℂ) * vecToComplex 3 (transverseProj k ε) μ := fun μ => by
            dsimp only [f, partITrialVec]
            rw [hf_k, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
              vecToComplex_apply, Complex.conj_ofReal]
          simp_rw [hfk, mul_assoc, ← Finset.mul_sum, hsum_u ν, ← mul_assoc, ← Complex.ofReal_mul]
        simp_rw [hcoef_sum]
        have hpull : ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (((partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) *
                ((transverseProj k ε ν : ℝ) : ℂ)) • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩ =
            ((e / S.m * partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
              ∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) •
                pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩ := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [smul_smul, smul_smul]
          congr 1; push_cast; ring
        rw [hpull, map_smul]
      -- Bound the residual term `‖k‖ * ‖Rk (∑ conj(f_μ) a_μ(k) r)‖ ≤ errRPt k`
      have hRk_norm : ‖Rk‖ ≤ ‖k‖⁻¹ := by
        have hS := isSemiboundedBelow_infSpectrum (S.H (-k.ofLp)).isSelfAdjoint (S.hB (-k.ofLp))
        have hlt : S.E 0 - ‖k‖ < infSpectrum (S.H (-k.ofLp)).toPMap := by
          have hd := S.diamagnetic (-k.ofLp); unfold RealFiberSystem.E; linarith
        have h2 := (mem_operatorResolventSet_of_lt_lowerBound (S.H (-k.ofLp)).isSelfAdjoint hS hlt).2
        have hden : ‖k‖ ≤ infSpectrum (S.H (-k.ofLp)).toPMap - (S.E 0 - ‖k‖) := by
          have hd := S.diamagnetic (-k.ofLp); unfold RealFiberSystem.E; linarith
        exact h2.trans (inv_anti₀ hkpos hden)
      have hR_term : ‖k‖ * ‖Rk (∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ)‖ ≤
          errRPt k := by
        have hcs : ‖∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ‖ ≤ errRPt k := by
          calc ‖∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ‖
              ≤ ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖pointwiseAnnihilate r_a k μ‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
                rw [norm_smul, Complex.norm_conj]
            _ ≤ ‖f.toLp k‖ * Real.sqrt (∑ μ : Fin 3, ‖pointwiseAnnihilate r_a k μ‖ ^ 2) := by
                have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
                  (fun μ => ‖f.toLp k μ‖) (fun μ => ‖pointwiseAnnihilate r_a k μ‖)
                have hf2 : ∑ μ : Fin 3, ‖f.toLp k μ‖ ^ 2 = ‖f.toLp k‖ ^ 2 :=
                  (PiLp.norm_sq_eq_of_L2 _ (f.toLp k)).symm
                rw [hf2] at hsq
                calc ∑ μ : Fin 3, ‖f.toLp k μ‖ * ‖pointwiseAnnihilate r_a k μ‖
                    ≤ Real.sqrt (‖f.toLp k‖ ^ 2 * ∑ μ : Fin 3, ‖pointwiseAnnihilate r_a k μ‖ ^ 2) :=
                      Real.le_sqrt_of_sq_le hsq
                  _ = ‖f.toLp k‖ * Real.sqrt (∑ μ : Fin 3, ‖pointwiseAnnihilate r_a k μ‖ ^ 2) := by
                      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        calc ‖k‖ * ‖Rk (∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ)‖
            ≤ ‖k‖ * (‖Rk‖ * ‖∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ‖) :=
              mul_le_mul_of_nonneg_left (Rk.le_opNorm _) hkpos.le
          _ ≤ ‖k‖ * (‖k‖⁻¹ * errRPt k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hRk_norm hcs (norm_nonneg _) (inv_nonneg.2 hkpos.le)) hkpos.le
          _ = errRPt k := by field_simp [hkpos.ne']
      -- Bound the main term via `cor_resolvent_approx`
      have hmain_term : ‖k‖ *
          ‖((e / S.m * partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
            Rk (∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) •
              pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩)‖ ≤ mainPt k + errResPt k := by
        have hrad : |partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖| =
            varkappaSq k * (omegaDisp S.m ‖k‖)⁻¹ := by
          have hkΛ : ‖k‖ ≤ Λ := hmem.2.trans hKΛ
          unfold partIRadProfile pfCouplingRad varkappaSq
          simp only [Set.indicator_of_mem hmem, pow_zero, one_mul, hkΛ, ↓reduceIte]
          have hω : 0 < omegaDisp S.m ‖k‖ := omegaDisp_pos S.hm hkpos
          rw [abs_of_nonneg (by positivity)]
          calc Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) * (omegaDisp S.m ‖k‖)⁻¹ *
                Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))
              = (Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖))) *
                  Real.sqrt (1 / ((2 * π) ^ 3 * (2 * ‖k‖)))) * (omegaDisp S.m ‖k‖)⁻¹ := by ring
            _ = 1 / ((2 * π) ^ 3 * (2 * ‖k‖)) * (omegaDisp S.m ‖k‖)⁻¹ := by
                rw [Real.mul_self_sqrt (by positivity)]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc (e / S.m), abs_mul, abs_div,
          abs_of_pos S.hm, hrad]
        by_cases hproj0 : transverseProj k ε = 0
        · simp [hproj0, mainPt, errResPt]
        · have hpn_pos : 0 < ‖transverseProj k ε‖ := norm_pos_iff.2 hproj0
          let ehat : Fin 3 → ℝ := fun ν => ‖transverseProj k ε‖⁻¹ * transverseProj k ε ν
          have hehat_unit : ∑ ν : Fin 3, (ehat ν) ^ 2 = 1 := by
            dsimp only [ehat]
            simp_rw [mul_pow, ← Finset.mul_sum, ← norm_sq_vec]
            field_simp [hpn_pos.ne']
          have hV_dir : ∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) •
                pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩ =
              (‖transverseProj k ε‖ : ℂ) • S.toFiberFamily.V_dir ehat ψ_Qf := by
            change _ = (‖transverseProj k ε‖ : ℂ) • ∑ ν : Fin 3, (ehat ν : ℂ) • S.V ν ψ_Qf
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [hV_eq ψ ν, smul_smul, ← Complex.ofReal_mul]
            congr 2
            dsimp only [ehat]; field_simp [hpn_pos.ne']
          rw [hV_dir, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpn_pos.le]
          -- Apply `S.cor_resolvent_approx` at `q = k`, `τ = ‖k‖`
          have hqSq : ∑ μ : Fin 3, (k μ) ^ 2 = ‖k‖ ^ 2 := (norm_sq_vec k).symm
          have htq_low : k₁ / (1 + K / (2 * S.m)) ≤
              ‖k‖ * FiberFamily.shiftCoeff S.m ‖k‖ (∑ μ : Fin 3, (k μ) ^ 2) := by
            rw [hqSq]
            have hrew : ‖k‖ * FiberFamily.shiftCoeff S.m ‖k‖ (‖k‖ ^ 2) =
                ‖k‖ / (1 + ‖k‖ / (2 * S.m)) := by
              unfold FiberFamily.shiftCoeff
              have hden1 : 2 * S.m * ‖k‖ + ‖k‖ ^ 2 ≠ 0 := by positivity
              have hden2 : 1 + ‖k‖ / (2 * S.m) ≠ 0 := by positivity
              field_simp [hkpos.ne', hmpos.ne', hden1, hden2]
            rw [hrew]
            have hden_pos : 0 < 1 + ‖k‖ / (2 * S.m) := by positivity
            have hden_le : 1 + ‖k‖ / (2 * S.m) ≤ 1 + K / (2 * S.m) := by
              gcongr; exact hmem.2
            calc k₁ / (1 + K / (2 * S.m))
                ≤ ‖k‖ / (1 + K / (2 * S.m)) := div_le_div_of_nonneg_right hmem.1 (by positivity)
              _ ≤ ‖k‖ / (1 + ‖k‖ / (2 * S.m)) := div_le_div_of_nonneg_left hkpos.le hden_pos hden_le
          have hγ_le : Real.sqrt (2 * S.m) * s /
                Real.sqrt (‖k‖ * FiberFamily.shiftCoeff S.m ‖k‖ (∑ μ : Fin 3, (k μ) ^ 2)) ≤ γ_max := by
            dsimp only [γ_max]
            exact div_le_div_of_nonneg_left (by positivity)
              (Real.sqrt_pos.2 (div_pos hk₁ (by positivity))) (Real.sqrt_le_sqrt htq_low)
          have hcor := S.cor_resolvent_approx (ψ := ψ_Qf) hehat_unit hψ_norm k.ofLp hkpos hs
            (hγ_le.trans_lt hγ_max)
          -- Compare `cor_resolvent_approx` RHS with `(1/(1-γ_max)) β(k) + err_res`
          have hB_eq : (1 / Real.sqrt ‖k‖) *
              Real.sqrt ((S.m / 2) * (1 + (∑ μ : Fin 3, (k μ) ^ 2) / (2 * S.m * ‖k‖))) =
              betaAmp S.m ‖k‖ := by
            rw [hqSq]
            unfold betaAmp
            rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hkpos.le)]
            congr 1
            field_simp [hkpos.ne', S.hm.ne']
          have hinv_k : 1 / Real.sqrt ‖k‖ ≤ 1 / Real.sqrt k₁ :=
            one_div_le_one_div_of_le (Real.sqrt_pos.2 hk₁) (Real.sqrt_le_sqrt hmem.1)
          have hinv_γ : 1 / (1 - Real.sqrt (2 * S.m) * s /
                Real.sqrt (‖k‖ * FiberFamily.shiftCoeff S.m ‖k‖ (∑ μ : Fin 3, (k μ) ^ 2))) ≤
              1 / (1 - γ_max) :=
            one_div_le_one_div_of_le h1mγ (by linarith)
          have hD0_nn : 0 ≤ D0 := by
            dsimp only [D0, FiberFamily.D₀]
            have h1 := S.energy_mul_norm_sq_le_form 0 ψ_Qf
            rw [hψ_norm, one_pow, mul_one, ← S.toFiberFamily_qForm_eq 0 ψ_Qf] at h1
            have h2 : S.toFiberFamily.qForm 0 ψ_Qf = (S.toFiberFamily.q₀ ψ_Qf ψ_Qf).re := by
              unfold FiberFamily.qForm; simp
            rw [h2] at h1
            change 0 ≤ (S.toFiberFamily.q₀ ψ_Qf ψ_Qf).re - S.E 0 * ‖(ψ_Qf : Fock3)‖ ^ 2
            rw [hψ_norm, one_pow, mul_one]; linarith
          set γk := Real.sqrt (2 * S.m) * s /
            Real.sqrt (‖k‖ * FiberFamily.shiftCoeff S.m ‖k‖ (∑ μ : Fin 3, (k μ) ^ 2))
          have h1mγk : 0 < 1 - γk := by linarith
          set Bk := Real.sqrt ((S.m / 2) * (1 + (∑ μ : Fin 3, (k μ) ^ 2) / (2 * S.m * ‖k‖)))
          have hRk_le : ‖Rk (S.toFiberFamily.V_dir ehat ψ_Qf)‖ ≤
              (1 / (1 - γ_max)) * betaAmp S.m ‖k‖ +
              (1 / Real.sqrt k₁) *
                ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
                  Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max))) := by
            have h1 : (1 / Real.sqrt ‖k‖) * (Bk / (1 - γk)) ≤ (1 / (1 - γ_max)) * betaAmp S.m ‖k‖ := by
              rw [← hB_eq]
              have hrew : (1 / Real.sqrt ‖k‖) * (Bk / (1 - γk)) =
                  (1 / (1 - γk)) * ((1 / Real.sqrt ‖k‖) * Bk) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hinv_γ (by positivity)
            have h2 : (1 / Real.sqrt ‖k‖) *
                  ((Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0) / (1 - γk)) ≤
                (1 / Real.sqrt k₁) *
                  ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max)) := by
              have hnum : Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0 ≤
                  Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0 := by gcongr
              have hfrac : (Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0) / (1 - γk) ≤
                  (Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) :=
                div_le_div₀ (by positivity) hnum h1mγ (by linarith)
              exact mul_le_mul hinv_k hfrac (by positivity) (by positivity)
            have h3 : (1 / Real.sqrt ‖k‖) *
                  Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γk)) ≤
                (1 / Real.sqrt k₁) *
                  Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max)) := by
              have hfrac : Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γk) ≤
                  Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max) :=
                div_le_div_of_nonneg_left (by positivity) h1mγ (by linarith)
              exact mul_le_mul hinv_k (Real.sqrt_le_sqrt hfrac) (Real.sqrt_nonneg _) (by positivity)
            have hsplit : (1 / Real.sqrt ‖k‖) *
                  ((Bk + Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0) / (1 - γk) +
                    Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γk))) =
                (1 / Real.sqrt ‖k‖) * (Bk / (1 - γk)) +
                (1 / Real.sqrt ‖k‖) * ((Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0) / (1 - γk)) +
                (1 / Real.sqrt ‖k‖) * Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γk)) := by
              ring
            have hcor' : ‖Rk (S.toFiberFamily.V_dir ehat ψ_Qf)‖ ≤
                (1 / Real.sqrt ‖k‖) *
                  ((Bk + Real.sqrt (S.m / 2) * (1 / Real.sqrt ‖k‖) * Real.sqrt D0) / (1 - γk) +
                    Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γk))) := hcor
            rw [hsplit] at hcor'
            linarith
          have hpref_nn : 0 ≤ ‖k‖ * (|e| / S.m * (varkappaSq k * (omegaDisp S.m ‖k‖)⁻¹)) * ‖transverseProj k ε‖ :=
            mul_nonneg (mul_nonneg hkpos.le (mul_nonneg (by positivity)
              (mul_nonneg (varkappaSq_nonneg k) (inv_nonneg.2 (omegaDisp_pos S.hm hkpos).le)))) hpn_pos.le
          have hmul := mul_le_mul_of_nonneg_left hRk_le hpref_nn
          have hlhs_eq : ‖k‖ * (|e| / S.m * (varkappaSq k * (omegaDisp S.m ‖k‖)⁻¹) *
                (‖transverseProj k ε‖ * ‖Rk (S.toFiberFamily.V_dir ehat ψ_Qf)‖)) =
              ‖k‖ * (|e| / S.m * (varkappaSq k * (omegaDisp S.m ‖k‖)⁻¹)) * ‖transverseProj k ε‖ *
                ‖Rk (S.toFiberFamily.V_dir ehat ψ_Qf)‖ := by ring
          have hrhs_eq : ‖k‖ * (|e| / S.m * (varkappaSq k * (omegaDisp S.m ‖k‖)⁻¹)) * ‖transverseProj k ε‖ *
                ((1 / (1 - γ_max)) * betaAmp S.m ‖k‖ +
                  (1 / Real.sqrt k₁) *
                    ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
                      Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max)))) =
              mainPt k + errResPt k := by
            dsimp only [mainPt, errResPt]
            simp only [Set.indicator_of_mem hmem]
            ring
          rw [hlhs_eq, ← hrhs_eq]
          exact hmul
      rw [hv_eq]
      have htri := norm_sub_le
        (Rk (∑ μ : Fin 3, conj (f.toLp k μ) • pointwiseAnnihilate r_a k μ))
        (((e / S.m * partIRadProfile 0 S.m k₁ K ‖k‖ * pfCouplingRad Λ ‖k‖ : ℝ) : ℂ) •
          Rk (∑ ν : Fin 3, ((transverseProj k ε ν : ℝ) : ℂ) •
            pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf ψ.2⟩))
      have hmul_tri := mul_le_mul_of_nonneg_left htri hkpos.le
      rw [mul_add] at hmul_tri
      linarith
    · -- Outside `[k₁, K]`, `f(k) = 0`, so `v(k) = 0`!
      have hf0 : f.toLp k = 0 := by
        dsimp only [f, partITrialVec]
        rw [hf_k]
        simp [partIRadProfile, Set.indicator_of_notMem hmem]
      have hv0 : v k = 0 := by
        dsimp only [v]; rw [hf0]; simp
      rw [hv0, norm_zero, mul_zero]
      have h1 : 0 ≤ mainPt k := by
        dsimp only [mainPt]; simp [Set.indicator_of_notMem hmem]
      have h2 : 0 ≤ errResPt k := by
        dsimp only [errResPt]; simp [Set.indicator_of_notMem hmem]
      have h3 : 0 ≤ errRPt k := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      linarith
  -- Step 3: Integrability of all three dominating terms and Bochner Minkowski inequality
  have hmain_int : Integrable mainPt volume := by
    have h1 : Integrable (fun k : Vec3 => ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹ * betaAmp S.m t) ‖k‖) *
        ‖transverseProj k ε‖) volume := by
      let Φ : ℝ → ℝ := (Icc k₁ K).indicator (fun t => t * (1 / ((2 * π) ^ 3 * (2 * t))) *
        ((omegaDisp S.m t)⁻¹ * betaAmp S.m t))
      have hΦ_m : Measurable Φ := by
        have hβ : Measurable (betaAmp S.m) :=
          Real.continuous_sqrt.measurable.comp
            ((measurable_const.div (measurable_const.mul measurable_id)).mul
              (measurable_const.add (measurable_id.div_const (2 * S.m))))
        exact ((measurable_id.mul
          (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))).mul
          (((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * S.m))).inv).mul hβ)).indicator
          measurableSet_Icc
      have hΦ_int : IntegrableOn (fun t => t ^ 2 * Φ t) (Ioi 0) := by
        have hsub : Icc k₁ K ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hk₁ ht.1
        have heq : (fun t => t ^ 2 * Φ t) = (Icc k₁ K).indicator
            (fun t => t ^ 2 * (t * (1 / ((2 * π) ^ 3 * (2 * t))) *
              ((omegaDisp S.m t)⁻¹ * betaAmp S.m t))) := by
          ext t; by_cases ht : t ∈ Icc k₁ K <;> simp [Φ, Set.indicator, ht]
        rw [heq]; unfold IntegrableOn
        rw [integrable_indicator_iff measurableSet_Icc]
        unfold IntegrableOn
        rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le hk₁ ht.1
        have hω : omegaDisp S.m t ≠ 0 := (omegaDisp_pos S.hm ht0).ne'
        have hden : (2 * π) ^ 3 * (2 * t) ≠ 0 := by positivity
        have hβ : ContinuousAt (betaAmp S.m) t :=
          Real.continuous_sqrt.continuousAt.comp
            ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero two_ne_zero ht0.ne')).mul
              (continuousAt_const.add (continuousAt_id.div_const (2 * S.m))))
        exact ((continuousAt_id.pow 2).mul
          ((continuousAt_id.mul
            (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)) hden)).mul
            (((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * S.m))).inv₀ hω).mul hβ))).continuousWithinAt
      have hΨ_m : Measurable (fun c : ℝ => Real.sqrt (max (1 - c ^ 2) 0)) :=
        Real.continuous_sqrt.measurable.comp ((measurable_const.sub (measurable_id.pow_const 2)).max measurable_const)
      have hΨ_int : IntegrableOn (fun θ => Real.sin θ * Real.sqrt (max (1 - Real.cos θ ^ 2) 0)) (Ioo 0 π) := by
        refine ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun θ hθ => ?_) measurableSet_Ioo
        have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
        have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, max_eq_left (sq_nonneg _), Real.sqrt_sq hsin_nn, sq]; rfl
      have hbase := integrable_vec3_spherical hε Φ (fun c => Real.sqrt (max (1 - c ^ 2) 0))
        hΦ_m hΨ_m hΦ_int hΨ_int
      refine hbase.congr ?_
      have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
      filter_upwards [h0] with k hk
      have hsq := norm_sq_transverseProj_unit hε hk
      have hnn : 0 ≤ 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by rw [← hsq]; positivity
      rw [max_eq_left hnn, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [Φ, varkappaSq]
      by_cases hmem : ‖k‖ ∈ Icc k₁ K
      · simp only [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    have hrew : mainPt = fun k => (|e| / S.m * (1 / (1 - γ_max))) * (‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹ * betaAmp S.m t) ‖k‖) *
        ‖transverseProj k ε‖) := by
      ext k; dsimp only [mainPt]; ring
    rw [hrew]
    exact h1.const_mul _
  have herrRes_int : Integrable errResPt volume := by
    have h1 : Integrable (fun k : Vec3 => ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) * ‖transverseProj k ε‖) volume := by
      let Φ : ℝ → ℝ := (Icc k₁ K).indicator (fun t => t * (1 / ((2 * π) ^ 3 * (2 * t))) *
        (omegaDisp S.m t)⁻¹)
      have hΦ_m : Measurable Φ :=
        ((measurable_id.mul
          (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))).mul
          ((measurable_id.add ((measurable_id.pow_const 2).div_const (2 * S.m))).inv)).indicator
          measurableSet_Icc
      have hΦ_int : IntegrableOn (fun t => t ^ 2 * Φ t) (Ioi 0) := by
        have hsub : Icc k₁ K ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hk₁ ht.1
        have heq : (fun t => t ^ 2 * Φ t) = (Icc k₁ K).indicator
            (fun t => t ^ 2 * (t * (1 / ((2 * π) ^ 3 * (2 * t))) * (omegaDisp S.m t)⁻¹)) := by
          ext t; by_cases ht : t ∈ Icc k₁ K <;> simp [Φ, Set.indicator, ht]
        rw [heq]; unfold IntegrableOn
        rw [integrable_indicator_iff measurableSet_Icc]
        unfold IntegrableOn
        rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le hk₁ ht.1
        have hω : omegaDisp S.m t ≠ 0 := (omegaDisp_pos S.hm ht0).ne'
        have hden : (2 * π) ^ 3 * (2 * t) ≠ 0 := by positivity
        exact ((continuousAt_id.pow 2).mul
          ((continuousAt_id.mul
            (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)) hden)).mul
            ((continuousAt_id.add ((continuousAt_id.pow 2).div_const (2 * S.m))).inv₀ hω))).continuousWithinAt
      have hΨ_m : Measurable (fun c : ℝ => Real.sqrt (max (1 - c ^ 2) 0)) :=
        Real.continuous_sqrt.measurable.comp ((measurable_const.sub (measurable_id.pow_const 2)).max measurable_const)
      have hΨ_int : IntegrableOn (fun θ => Real.sin θ * Real.sqrt (max (1 - Real.cos θ ^ 2) 0)) (Ioo 0 π) := by
        refine ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun θ hθ => ?_) measurableSet_Ioo
        have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
        have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, max_eq_left (sq_nonneg _), Real.sqrt_sq hsin_nn, sq]; rfl
      have hbase := integrable_vec3_spherical hε Φ (fun c => Real.sqrt (max (1 - c ^ 2) 0))
        hΦ_m hΨ_m hΦ_int hΨ_int
      refine hbase.congr ?_
      have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
      filter_upwards [h0] with k hk
      have hsq := norm_sq_transverseProj_unit hε hk
      have hnn : 0 ≤ 1 - (⟪ε, k⟫_ℝ / ‖k‖) ^ 2 := by rw [← hsq]; positivity
      rw [max_eq_left hnn, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [Φ, varkappaSq]
      by_cases hmem : ‖k‖ ∈ Icc k₁ K
      · simp only [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    have hrew : errResPt = fun k =>
        (|e| / S.m * ((1 / Real.sqrt k₁) *
          ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
            Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max))))) *
        (‖k‖ * varkappaSq k * ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) *
          ‖transverseProj k ε‖) := by
      ext k; dsimp only [errResPt]; ring
    rw [hrew]
    exact h1.const_mul _
  have herrR_int_and_le : Integrable errRPt volume ∧
      ∫ k : Vec3, errRPt k ≤ (Real.sqrt k₁)⁻¹ * ‖f‖ * ‖weightedAnnihilate sqrtPhotonEnergyOp r_a‖ := by
    let u_r : L2Fock3Vec := phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp r_a)
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae (volume : Measure Vec3) := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : Vec3)
    have hae_R : errRPt =ᵐ[volume] fun k : Vec3 =>
        ‖f.toLp k‖ * ((if k₁ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0) * ‖(u_r : Vec3 → Fock3Vec) k‖) := by
      filter_upwards [h0, hf_supp] with k hk hfs
      have hk0 : k ≠ 0 := hk
      dsimp only [errRPt]
      by_cases hge : k₁ ≤ ‖k‖
      · simp only [hge, ↓reduceIte, pointwiseAnnihilate, hk0]
        congr 1
        have hsum : ∑ μ : Fin 3, ‖((Real.sqrt ‖k‖)⁻¹ : ℂ) • (u_r : Vec3 → Fock3Vec) k μ‖ ^ 2 =
            ((Real.sqrt ‖k‖)⁻¹ * ‖(u_r : Vec3 → Fock3Vec) k‖) ^ 2 := by
          rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow]
        rw [hsum, Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (norm_nonneg _))]
      · rw [hfs (lt_of_not_ge hge), norm_zero, zero_mul, zero_mul]
    have hdom : Integrable (fun k : Vec3 => (Real.sqrt k₁)⁻¹ * (‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖)) volume :=
      ((Lp.memLp f.toLp).norm.integrable_mul (Lp.memLp u_r).norm).const_mul _
    have hmeas : AEStronglyMeasurable
        (fun k : Vec3 => ‖f.toLp k‖ * ((if k₁ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0) * ‖(u_r : Vec3 → Fock3Vec) k‖))
        volume :=
      (Lp.aestronglyMeasurable f.toLp).norm.mul
        ((Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
          (Real.continuous_sqrt.comp continuous_norm).measurable.inv measurable_const).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u_r).norm)
    have hpt_r : ∀ k : Vec3,
        ‖f.toLp k‖ * ((if k₁ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0) * ‖(u_r : Vec3 → Fock3Vec) k‖) ≤
          (Real.sqrt k₁)⁻¹ * (‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖) := fun k => by
      by_cases hge : k₁ ≤ ‖k‖
      · simp only [hge, ↓reduceIte]
        have hinv : (Real.sqrt ‖k‖)⁻¹ ≤ (Real.sqrt k₁)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.2 hk₁) (Real.sqrt_le_sqrt hge)
        have hnn : 0 ≤ ‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖ :=
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc ‖f.toLp k‖ * ((Real.sqrt ‖k‖)⁻¹ * ‖(u_r : Vec3 → Fock3Vec) k‖)
            = (Real.sqrt ‖k‖)⁻¹ * (‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖) := by ring
          _ ≤ (Real.sqrt k₁)⁻¹ * (‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖) :=
              mul_le_mul_of_nonneg_right hinv hnn
      · simp only [hge, ↓reduceIte, zero_mul, mul_zero]
        exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hint' : Integrable
        (fun k : Vec3 => ‖f.toLp k‖ * ((if k₁ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0) * ‖(u_r : Vec3 → Fock3Vec) k‖))
        volume :=
      hdom.mono' hmeas (Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)))]
        exact hpt_r k)
    have hint : Integrable errRPt volume := hint'.congr hae_R.symm
    refine ⟨hint, ?_⟩
    have hcs_fu : ∫ k : Vec3, ‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖ ≤ ‖f‖ * ‖u_r‖ := by
      have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        Real.HolderConjugate.two_two (Eventually.of_forall fun k => norm_nonneg (f.toLp k))
        (Eventually.of_forall fun k => norm_nonneg ((u_r : Vec3 → Fock3Vec) k))
        (by simpa using (Lp.memLp f.toLp).norm) (by simpa using (Lp.memLp u_r).norm)
      have hnf : (∫ k : Vec3, ‖f.toLp k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f‖ := by
        change _ = ‖f.toLp‖
        rw [← Real.sqrt_eq_rpow]
        have hsq : ∫ k : Vec3, ‖f.toLp k‖ ^ (2 : ℝ) = ‖f.toLp‖ ^ 2 := by
          simp_rw [Real.rpow_two]
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
            ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
          refine integral_congr_ae (Eventually.of_forall fun k => ?_)
          change ‖f.toLp k‖ ^ 2 = (⟪f.toLp k, f.toLp k⟫_ℂ).re
          rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
        rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      have hnu : (∫ k : Vec3, ‖(u_r : Vec3 → Fock3Vec) k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u_r‖ := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : ∫ k : Vec3, ‖(u_r : Vec3 → Fock3Vec) k‖ ^ (2 : ℝ) = ‖u_r‖ ^ 2 := by
          simp_rw [Real.rpow_two]
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
            ← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm]
          refine integral_congr_ae (Eventually.of_forall fun k => ?_)
          change ‖(u_r : Vec3 → Fock3Vec) k‖ ^ 2 = (⟪(u_r : Vec3 → Fock3Vec) k, (u_r : Vec3 → Fock3Vec) k⟫_ℂ).re
          rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
        rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnf, hnu] at hholder
      exact hholder
    calc ∫ k : Vec3, errRPt k
        = ∫ k : Vec3, ‖f.toLp k‖ * ((if k₁ ≤ ‖k‖ then (Real.sqrt ‖k‖)⁻¹ else 0) * ‖(u_r : Vec3 → Fock3Vec) k‖) :=
          integral_congr_ae hae_R
      _ ≤ ∫ k : Vec3, (Real.sqrt k₁)⁻¹ * (‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖) :=
          integral_mono hint' hdom hpt_r
      _ = (Real.sqrt k₁)⁻¹ * ∫ k : Vec3, ‖f.toLp k‖ * ‖(u_r : Vec3 → Fock3Vec) k‖ :=
          integral_const_mul _ _
      _ ≤ (Real.sqrt k₁)⁻¹ * (‖f‖ * ‖u_r‖) :=
          mul_le_mul_of_nonneg_left hcs_fu (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = (Real.sqrt k₁)⁻¹ * ‖f‖ * ‖weightedAnnihilate sqrtPhotonEnergyOp r_a‖ := by
          rw [phot3TensorIso.norm_map]; ring
  have hnorm_int : Integrable (fun k : Vec3 => ‖k‖ * ‖v k‖) volume := by
    have hv_meas : AEStronglyMeasurable v volume := by
      obtain ⟨φ, hφ⟩ := exists_preimage_sqrtPhotonEnergyOp_of_ir_cutoff hk₁ hf_supp
      exact (fact_pullthrough_i_bochner ψ_a φ hφ).2.1.aestronglyMeasurable
    refine ((hmain_int.add herrRes_int).add herrR_int_and_le.1).mono'
      (continuous_norm.aestronglyMeasurable.mul hv_meas.norm) ?_
    filter_upwards [hpt_bd] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hk
  have hmink := bochner_l2_minkowski_vec3 (fun μ => (hkf_boch μ).2.1) hnorm_int
  have hint_le : ∫ k : Vec3, ‖k‖ * ‖v k‖ ≤
      (∫ k : Vec3, mainPt k) + (∫ k : Vec3, errResPt k) + (∫ k : Vec3, errRPt k) := by
    have h12 : (∫ k : Vec3, mainPt k) + (∫ k : Vec3, errResPt k) =
        ∫ k : Vec3, (mainPt k + errResPt k) := (integral_add hmain_int herrRes_int).symm
    have h123 : (∫ k : Vec3, (mainPt k + errResPt k)) + (∫ k : Vec3, errRPt k) =
        ∫ k : Vec3, (mainPt k + errResPt k + errRPt k) :=
      (integral_add (hmain_int.add herrRes_int) herrR_int_and_le.1).symm
    rw [h12, h123]
    exact integral_mono_ae hnorm_int ((hmain_int.add herrRes_int).add herrR_int_and_le.1) hpt_bd
  have hmain_le : ∫ k : Vec3, mainPt k ≤ (1 / (1 - γ_max)) * partIa e S.m K := by
    have hrew : ∫ k : Vec3, mainPt k =
        (1 / (1 - γ_max)) * (|e| / S.m * ∫ k : Vec3, ‖k‖ * varkappaSq k *
          ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹ * betaAmp S.m t) ‖k‖) *
          ‖transverseProj k ε‖) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun k => by dsimp only [mainPt]; ring)
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (partI_amplitude_3d_le hε S.hm hk₁ hK) (by positivity)
  have herrRes_eq : ∫ k : Vec3, errResPt k =
      C_band * ((1 / Real.sqrt k₁) *
        ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
          Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max)))) := by
    dsimp only [C_band]
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun k => by dsimp only [errResPt]; ring)
  calc Real.sqrt (∑ μ : Fin 3, ‖∫ k : Vec3, (k μ : ℂ) • v k‖ ^ 2)
      ≤ ∫ k : Vec3, ‖k‖ * ‖v k‖ := hmink
    _ ≤ (∫ k : Vec3, mainPt k) + (∫ k : Vec3, errResPt k) + (∫ k : Vec3, errRPt k) := hint_le
    _ ≤ (1 / (1 - γ_max)) * partIa e S.m K +
        C_band * ((1 / Real.sqrt k₁) *
          ((Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D0) / (1 - γ_max) +
            Real.sqrt (Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt D0 / (1 - γ_max)))) +
        (Real.sqrt k₁)⁻¹ * ‖f‖ * ‖weightedAnnihilate sqrtPhotonEnergyOp r_a‖ := by
      linarith [hmain_le, herrRes_eq, herrR_int_and_le.2]

/-- **Paper II, Lemma 5.2(iii) (`lem:amplitude(iii)`, exact ground state specialization)**:
for `0 < k₁ < K ≤ Λ`, unit `ε : Vec3`, and a normalized exact ground state `ψ₀` (`D₀(ψ₀) = 0`)
satisfying `fact_pullthrough_ii_exact`,
`√(∑_μ ‖a(k_μ f_ε) ψ₀‖²) ≤ partIa e m K = (|e| m / (8 π)) L(K / (2 m))`. -/
theorem lem_amplitude_iii_exact (S : RealFiberSystem 3 Fock3)
    {Λ k₁ K : ℝ} (hΛ : 0 < Λ) (hk₁ : 0 < k₁) (hK : k₁ < K) (hKΛ : K ≤ Λ) (e : ℝ)
    {ε : Vec3} (hε : ‖ε‖ = 1)
    (hdom_Hf : (S.H 0).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hV_eq : ∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3),
      S.V μ ⟨ψ.1, (S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2)⟩ =
        pfVelocity hΛ e μ ⟨ψ.1, hdom_Hf ψ.2⟩)
    (ψ₀ : (S.H 0).toPMap.domain) (hψ₀_norm : ‖(ψ₀ : Fock3)‖ = 1)
    (hgs : S.toFiberFamily.D₀
      (⟨ψ₀.1, show ψ₀.1 ∈ S.Qf from S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ₀.2⟩ :
        S.Qf) = 0)
    (hpt : let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
        ⟨ψ₀.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ₀.1, hdom_Hf ψ₀.2⟩).1⟩
      ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
        pointwiseAnnihilate ψ_a k μ =
          -((e / S.m : ℝ) : ℂ) • S.shiftedFiberResolvent k.ofLp ‖k‖
            (∑ ν : Fin 3, (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf ψ₀.2⟩)) :
    ∃ hcr : ∀ μ : Fin 3, ψ₀.1 ∈ createDomain (partITrialVecK μ ε S.hm hk₁ (K := K)),
      Real.sqrt (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ₀.1, hcr μ⟩‖ ^ 2) ≤
        partIa e S.m K := by
  have hKpos : 0 < K := hk₁.trans hK
  have hmpos : 0 < S.m := S.hm
  -- Deduce directly by taking `s ↓ 0` in `lem_amplitude_iii_approx` with `r = 0`!
  have hzero_a : ∀ᵐ k ∂(volume : Measure Vec3), ∀ μ : Fin 3,
      pointwiseAnnihilate (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (weightedAnnihilate sqrtPhotonEnergyOp).domain) k μ = 0 := by
    have hsub0 : (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (weightedAnnihilate sqrtPhotonEnergyOp).domain) = 0 := rfl
    have h0_iso : phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(0 : (Hf 3).toPMap.domain).1,
          (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩) = 0 := by
      rw [hsub0, LinearPMap.map_zero, map_zero]
    filter_upwards [EventuallyEq.of_eq (congrArg (fun u : L2Fock3Vec => (u : Vec3 → Fock3Vec)) h0_iso),
      Lp.coeFn_zero Fock3Vec 2 (volume : Measure Vec3)] with k h1 h2 μ
    unfold pointwiseAnnihilate
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      change ((Real.sqrt ‖k‖)⁻¹ : ℂ) •
        ((phot3TensorIso (weightedAnnihilate sqrtPhotonEnergyOp
          ⟨(0 : (Hf 3).toPMap.domain).1,
            (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩) : Vec3 → Fock3Vec) k μ) = 0
      rw [h1, h2, Pi.zero_apply, PiLp.zero_apply, smul_zero]
  have hpt' : let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨ψ₀.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ₀.1, hdom_Hf ψ₀.2⟩).1⟩
    let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
      ⟨(0 : (Hf 3).toPMap.domain).1, (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩
    ∀ᵐ k ∂(volume : Measure Vec3), k ≠ 0 → ∀ μ : Fin 3,
      pointwiseAnnihilate ψ_a k μ =
        S.shiftedFiberResolvent k.ofLp ‖k‖
          (pointwiseAnnihilate r_a k μ -
            ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
              (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ₀.1, hdom_Hf ψ₀.2⟩) := by
    filter_upwards [hpt, hzero_a] with k hpk hzk hk0 μ
    rw [hpk hk0 μ, hzk μ, zero_sub, map_neg, map_smul, neg_smul]
  set c_s : ℝ := Real.sqrt (2 * S.m) / Real.sqrt (k₁ / (1 + K / (2 * S.m)))
  have hnum_pos : 0 < Real.sqrt (2 * S.m) := by positivity
  have hden_pos : 0 < Real.sqrt (k₁ / (1 + K / (2 * S.m))) := by positivity
  have hcs_pos : 0 < c_s := div_pos hnum_pos hden_pos
  obtain ⟨hcr, _⟩ := lem_amplitude_iii_approx S hΛ hk₁ hK hKΛ e hε hdom_Hf hV_eq ψ₀ hψ₀_norm
    (0 : (Hf 3).toPMap.domain) hpt' (s := (2 * c_s)⁻¹) (by positivity) (by
      have heq : Real.sqrt (2 * S.m) * (2 * c_s)⁻¹ / Real.sqrt (k₁ / (1 + K / (2 * S.m))) = 1 / 2 := by
        dsimp only [c_s]; field_simp [hnum_pos.ne', hden_pos.ne']
      rw [heq]; norm_num)
  refine ⟨hcr, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hA_nn : 0 ≤ partIa e S.m K := by
    have h1 := partI_amplitude_3d_le (ε := ε) hε (e := e) S.hm hk₁ hK
    have hint_nn : 0 ≤ ∫ k : Vec3, ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun r => (omegaDisp S.m r)⁻¹ * betaAmp S.m r) ‖k‖) *
        ‖transverseProj k ε‖ :=
      integral_nonneg fun k => by
        by_cases hk : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hk]
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg k) (varkappaSq_nonneg k))
            (mul_nonneg (inv_nonneg.2 (omegaDisp_pos S.hm (lt_of_lt_of_le hk₁ hk.1)).le)
              (Real.sqrt_nonneg _))) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hk]
    exact le_trans (mul_nonneg (by positivity) hint_nn) h1
  let γ_t : ℝ := min (1 / 2) (δ / (2 * (partIa e S.m K + 1)))
  have hγt_pos : 0 < γ_t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hγt_lt1 : γ_t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let s : ℝ := γ_t / c_s
  have hs_pos : 0 < s := div_pos hγt_pos hcs_pos
  have hγ_eq : Real.sqrt (2 * S.m) * s / Real.sqrt (k₁ / (1 + K / (2 * S.m))) = γ_t := by
    dsimp only [s, c_s]; field_simp [hnum_pos.ne', hden_pos.ne']
  obtain ⟨hcr', hbd⟩ := lem_amplitude_iii_approx S hΛ hk₁ hK hKΛ e hε hdom_Hf hV_eq ψ₀ hψ₀_norm
    (0 : (Hf 3).toPMap.domain) hpt' hs_pos (hγ_eq.symm ▸ hγt_lt1)
  have h0_norm : ‖weightedAnnihilate sqrtPhotonEnergyOp
      ⟨(0 : (Hf 3).toPMap.domain).1, (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩‖ = 0 := by
    have hsub0 : (⟨(0 : (Hf 3).toPMap.domain).1,
        (Hf_domain_le_weightedAnnihilate_sqrt (0 : (Hf 3).toPMap.domain)).1⟩ :
        (weightedAnnihilate sqrtPhotonEnergyOp).domain) = 0 := rfl
    rw [hsub0, LinearPMap.map_zero, norm_zero]
  rw [hγ_eq, hgs, h0_norm] at hbd
  simp only [Real.sqrt_zero, mul_zero, zero_div, add_zero] at hbd
  have hsub_cr : ∀ μ : Fin 3,
      annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ₀.1, hcr μ⟩ =
      annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨ψ₀.1, hcr' μ⟩ := fun _ => rfl
  simp_rw [hsub_cr]
  refine hbd.trans ?_
  have h1mγ : (1 / 2 : ℝ) ≤ 1 - γ_t := by linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * (partIa e S.m K + 1)))]
  have hdiff : (1 / (1 - γ_t)) * partIa e S.m K - partIa e S.m K = (γ_t / (1 - γ_t)) * partIa e S.m K := by
    field_simp [(by linarith : 1 - γ_t ≠ 0)]; ring
  have hle_δ : (γ_t / (1 - γ_t)) * partIa e S.m K ≤ δ := by
    have h1 : γ_t / (1 - γ_t) ≤ 2 * γ_t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 2 * γ_t * partIa e S.m K ≤ δ := by
      have hg : γ_t ≤ δ / (2 * (partIa e S.m K + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * partIa e S.m K)
      calc 2 * γ_t * partIa e S.m K
          = (2 * partIa e S.m K) * γ_t := by ring
        _ ≤ (2 * partIa e S.m K) * (δ / (2 * (partIa e S.m K + 1))) := hmul
        _ ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    calc (γ_t / (1 - γ_t)) * partIa e S.m K
        ≤ (2 * γ_t) * partIa e S.m K := mul_le_mul_of_nonneg_right h1 hA_nn
      _ ≤ δ := h2
  linarith

/-- Infrared-cutoff spectral projection `ζ ↦ 1_{‖k‖ ≥ k₁} ζ` on `Phot3`. -/
private def irCutoffProj (k₁ : ℝ) : Phot3 →L[ℂ] Phot3 :=
  transverseBoundedMultOp
    (m := fun k : Vec3 => if k₁ ≤ ‖k‖ then (1 : ℝ) else 0)
    (Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
      measurable_const measurable_const)
    zero_le_one
    (fun k => by split_ifs <;> norm_num)

private lemma irCutoffProj_supp (k₁ : ℝ) (ζ : Phot3) :
    ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k₁ → (irCutoffProj k₁ ζ).toLp k = 0 := by
  filter_upwards [transverseBoundedMultOp_coeFn_ae
    (m := fun k : Vec3 => if k₁ ≤ ‖k‖ then (1 : ℝ) else 0)
    (Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
      measurable_const measurable_const)
    zero_le_one (fun k => by split_ifs <;> norm_num) ζ] with k hk hlt
  dsimp only [irCutoffProj]
  rw [hk]
  simp [not_le.2 hlt]

private lemma irCutoffProj_mem_createDomain (ψ : (Hf 3).toPMap.domain) {k₁ : ℝ} (hk₁ : 0 < k₁)
    (ζ : Phot3) : ψ.1 ∈ createDomain (irCutoffProj k₁ ζ) :=
  ir_cutoff_mem_createDomain ψ hk₁ (irCutoffProj k₁ ζ) (irCutoffProj_supp k₁ ζ)

/-- Helper: real-linear expectation functional `T_ψ(ζ) = Re ⟪ψ, Φ(1_{‖k‖ ≥ k₁} ζ) ψ⟫` on ALL of
`Phot3`, used to invoke `octahedral_avg_partITrialVecK_eq_zero` without ground-state invariance. -/
def irCutoffFieldExpectation (ψ : (Hf 3).toPMap.domain) {k₁ : ℝ} (hk₁ : 0 < k₁) :
    Phot3 →ₗ[ℝ] ℝ where
  toFun := fun ζ =>
    (⟪(ψ : Fock3), fieldOp (irCutoffProj k₁ ζ) ⟨ψ.1, irCutoffProj_mem_createDomain ψ hk₁ ζ⟩⟫_ℂ).re
  map_add' := fun ζ₁ ζ₂ => by
    have h1 : irCutoffProj k₁ (ζ₁ + ζ₂) = irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂ :=
      map_add (irCutoffProj k₁) ζ₁ ζ₂
    have hdom₁ := irCutoffProj_mem_createDomain ψ hk₁ ζ₁
    have hdom₂ := irCutoffProj_mem_createDomain ψ hk₁ ζ₂
    have hdom12 := irCutoffProj_mem_createDomain ψ hk₁ (ζ₁ + ζ₂)
    have hdom_add : ψ.1 ∈ createDomain (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) := by
      rw [← h1]; exact hdom12
    have hfield_eq : ∀ {w₁ w₂ : Phot3} (hw₁ : ψ.1 ∈ createDomain w₁) (hw₂ : ψ.1 ∈ createDomain w₂),
        w₁ = w₂ → fieldOp w₁ ⟨ψ.1, hw₁⟩ = fieldOp w₂ ⟨ψ.1, hw₂⟩ := by
      intro w₁ w₂ hw₁ hw₂ h; subst h; rfl
    have heq : fieldOp (irCutoffProj k₁ (ζ₁ + ζ₂)) ⟨ψ.1, hdom12⟩ =
        fieldOp (irCutoffProj k₁ ζ₁) ⟨ψ.1, hdom₁⟩ + fieldOp (irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom₂⟩ := by
      rw [hfield_eq hdom12 hdom_add h1]
      change create (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom_add⟩ +
          annihilate (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom_add⟩ =
        (create (irCutoffProj k₁ ζ₁) ⟨ψ.1, hdom₁⟩ + annihilate (irCutoffProj k₁ ζ₁) ⟨ψ.1, hdom₁⟩) +
        (create (irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom₂⟩ + annihilate (irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom₂⟩)
      have hcr_add : create (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom_add⟩ =
          create (irCutoffProj k₁ ζ₁) ⟨ψ.1, hdom₁⟩ + create (irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom₂⟩ := by
        ext n
        cases n with
        | zero =>
          change (0 : SymHilbert 0 Phot3) = 0 + 0
          simp
        | succ n =>
          change createSector n (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) (ψ.1 n) =
            createSector n (irCutoffProj k₁ ζ₁) (ψ.1 n) + createSector n (irCutoffProj k₁ ζ₂) (ψ.1 n)
          exact ContinuousLinearMap.ext_iff.mp
            (createSector_add n (irCutoffProj k₁ ζ₁) (irCutoffProj k₁ ζ₂)) (ψ.1 n)
      have hann_add : annihilate (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom_add⟩ =
          annihilate (irCutoffProj k₁ ζ₁) ⟨ψ.1, hdom₁⟩ + annihilate (irCutoffProj k₁ ζ₂) ⟨ψ.1, hdom₂⟩ := by
        ext n
        change annihilateSector n (irCutoffProj k₁ ζ₁ + irCutoffProj k₁ ζ₂) (ψ.1 (n + 1)) =
          annihilateSector n (irCutoffProj k₁ ζ₁) (ψ.1 (n + 1)) +
            annihilateSector n (irCutoffProj k₁ ζ₂) (ψ.1 (n + 1))
        exact ContinuousLinearMap.ext_iff.mp
          (annihilateSector_add n (irCutoffProj k₁ ζ₁) (irCutoffProj k₁ ζ₂)) (ψ.1 (n + 1))
      rw [hcr_add, hann_add]; abel
    rw [heq, inner_add_right, Complex.add_re]
  map_smul' := fun r ζ => by
    rw [RingHom.id_apply, smul_eq_mul]
    have h1 : irCutoffProj k₁ (r • ζ) = (r : ℂ) • irCutoffProj k₁ ζ := by
      change irCutoffProj k₁ ((r : ℂ) • ζ) = (r : ℂ) • irCutoffProj k₁ ζ
      exact map_smul (irCutoffProj k₁) (r : ℂ) ζ
    have hdomζ := irCutoffProj_mem_createDomain ψ hk₁ ζ
    have hdomr := irCutoffProj_mem_createDomain ψ hk₁ (r • ζ)
    have hdom_sm : ψ.1 ∈ createDomain ((r : ℂ) • irCutoffProj k₁ ζ) := by
      rw [← h1]; exact hdomr
    have hfield_eq : ∀ {w₁ w₂ : Phot3} (hw₁ : ψ.1 ∈ createDomain w₁) (hw₂ : ψ.1 ∈ createDomain w₂),
        w₁ = w₂ → fieldOp w₁ ⟨ψ.1, hw₁⟩ = fieldOp w₂ ⟨ψ.1, hw₂⟩ := by
      intro w₁ w₂ hw₁ hw₂ h; subst h; rfl
    have hsm : fieldOp ((r : ℂ) • irCutoffProj k₁ ζ) ⟨ψ.1, hdom_sm⟩ =
        (r : ℂ) • fieldOp (irCutoffProj k₁ ζ) ⟨ψ.1, hdomζ⟩ := by
      change create ((r : ℂ) • irCutoffProj k₁ ζ) ⟨ψ.1, hdom_sm⟩ +
          annihilate ((r : ℂ) • irCutoffProj k₁ ζ) ⟨ψ.1, hdom_sm⟩ =
        (r : ℂ) • (create (irCutoffProj k₁ ζ) ⟨ψ.1, hdomζ⟩ +
          annihilate (irCutoffProj k₁ ζ) ⟨ψ.1, hdomζ⟩)
      have hcr_sm : create ((r : ℂ) • irCutoffProj k₁ ζ) ⟨ψ.1, hdom_sm⟩ =
          (r : ℂ) • create (irCutoffProj k₁ ζ) ⟨ψ.1, hdomζ⟩ := by
        ext n
        cases n with
        | zero =>
          change (0 : SymHilbert 0 Phot3) = (r : ℂ) • (0 : SymHilbert 0 Phot3)
          simp
        | succ n =>
          change createSector n ((r : ℂ) • irCutoffProj k₁ ζ) (ψ.1 n) =
            (r : ℂ) • createSector n (irCutoffProj k₁ ζ) (ψ.1 n)
          exact ContinuousLinearMap.ext_iff.mp
            (createSector_smul n (r : ℂ) (irCutoffProj k₁ ζ)) (ψ.1 n)
      have hann_sm : annihilate ((r : ℂ) • irCutoffProj k₁ ζ) ⟨ψ.1, hdom_sm⟩ =
          (r : ℂ) • annihilate (irCutoffProj k₁ ζ) ⟨ψ.1, hdomζ⟩ := by
        ext n
        change annihilateSector n ((r : ℂ) • irCutoffProj k₁ ζ) (ψ.1 (n + 1)) =
          (r : ℂ) • annihilateSector n (irCutoffProj k₁ ζ) (ψ.1 (n + 1))
        have h := ContinuousLinearMap.ext_iff.mp
          (annihilateSector_smul n (r : ℂ) (irCutoffProj k₁ ζ)) (ψ.1 (n + 1))
        simpa [Complex.conj_ofReal] using h
      rw [hcr_sm, hann_sm, smul_add]
    rw [hfield_eq hdomr hdom_sm h1, hsm, inner_smul_right, Complex.re_ofReal_mul]

lemma irCutoffFieldExpectation_apply_of_supp (ψ : (Hf 3).toPMap.domain) {k₁ : ℝ} (hk₁ : 0 < k₁)
    {ζ : Phot3} (hsupp : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < k₁ → ζ.toLp k = 0)
    (hcr : ψ.1 ∈ createDomain ζ) :
    irCutoffFieldExpectation ψ hk₁ ζ = (⟪(ψ : Fock3), fieldOp ζ ⟨ψ.1, hcr⟩⟫_ℂ).re := by
  dsimp only [irCutoffFieldExpectation, LinearMap.coe_mk, AddHom.coe_mk]
  have hPζ : irCutoffProj k₁ ζ = ζ := by
    apply TransversePhotonSpace.ext_ae
    filter_upwards [transverseBoundedMultOp_coeFn_ae
      (m := fun k : Vec3 => if k₁ ≤ ‖k‖ then (1 : ℝ) else 0)
      (Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
        measurable_const measurable_const)
      zero_le_one (fun k => by split_ifs <;> norm_num) ζ, hsupp] with k hk h0
    dsimp only [irCutoffProj]
    rw [hk]
    by_cases hle : k₁ ≤ ‖k‖
    · simp [hle]
    · simp [hle, h0 (lt_of_not_ge hle)]
  have hfeq : ∀ {w : Phot3} (hw : ψ.1 ∈ createDomain w), w = ζ →
      fieldOp w ⟨ψ.1, hw⟩ = fieldOp ζ ⟨ψ.1, hcr⟩ := by
    intro w hw h; subst h; rfl
  rw [hfeq _ hPζ]

private lemma partI_oct_avg_V_and_A_eq_zero
    {Λ m k₁ K : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (hk₁ : 0 < k₁) (e : ℝ) (ε : Vec3)
    (ψ₀ : (Hf 3).toPMap.domain)
    (hφ_Hf : ∀ g : OctElem, (secondQuantUnitary (octRotUnitary g)).symm ψ₀.1 ∈ (Hf 3).toPMap.domain)
    (hcr_g : ∀ (g : OctElem) (μ : Fin 3),
      (secondQuantUnitary (octRotUnitary g)).symm ψ₀.1 ∈ createDomain (partITrialVecK μ ε hm hk₁ (K := K))) :
    let U : OctElem → (Fock3 ≃ₗᵢ[ℂ] Fock3) := fun g => secondQuantUnitary (octRotUnitary g)
    ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3,
      ε μ * (⟪(U g).symm ψ₀.1, pfVelocity hΛ e μ ⟨(U g).symm ψ₀.1, hφ_Hf g⟩⟫_ℂ).re = 0) ∧
    ((1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3,
      ε μ * (⟪(U g).symm ψ₀.1, fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨(U g).symm ψ₀.1, hcr_g g μ⟩⟫_ℂ).re = 0) := by
  intro U
  constructor
  · let v₀ : Fin 3 → ℝ := fun ν => (⟪(ψ₀ : Fock3), pfVelocity hΛ e ν ψ₀⟫_ℂ).re
    have hterm : ∀ g : OctElem, ∑ μ : Fin 3,
          ε μ * (⟪(U g).symm ψ₀.1, pfVelocity hΛ e μ ⟨(U g).symm ψ₀.1, hφ_Hf g⟩⟫_ℂ).re =
        ∑ ν : Fin 3, octApplyFun g ε.ofLp ν * v₀ ν := fun g => by
      have hrot_inner : ∀ μ : Fin 3,
          (⟪(U g).symm ψ₀.1, pfVelocity hΛ e μ ⟨(U g).symm ψ₀.1, hφ_Hf g⟩⟫_ℂ).re =
          ∑ ν : Fin 3, octMat g ν μ * v₀ ν := fun μ => by
        rw [← (U g).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        have hrot := velocity_rotUnitary_on_Hf_domain (octOrth g) hΛ e μ ⟨(U g).symm ψ₀.1, hφ_Hf g⟩
        have hback : secondQuantUnitary (rotUnitary (octOrth g)) ((U g).symm ψ₀.1) = ψ₀.1 :=
          (U g).apply_symm_apply ψ₀.1
        have hsub : (⟨secondQuantUnitary (rotUnitary (octOrth g)) ((U g).symm ψ₀.1),
            mem_domain_of_eq_local (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary (octOrth g)))
              (conjUnitary_mem (secondQuantUnitary (rotUnitary (octOrth g))) (Hf 3).toPMap (hφ_Hf g))⟩ :
            (Hf 3).toPMap.domain) = ψ₀ :=
          Subtype.ext hback
        change (⟪ψ₀.1, secondQuantUnitary (rotUnitary (octOrth g))
          (pfVelocity hΛ e μ ⟨(U g).symm ψ₀.1, hφ_Hf g⟩)⟫_ℂ).re = _
        rw [hrot, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hsub' : (⟨secondQuantUnitary (rotUnitary (octOrth g)) (⟨(U g).symm ψ₀.1, hφ_Hf g⟩ : (Hf 3).toPMap.domain).1,
            mem_domain_of_eq_local (congrArg SelfAdjointOperator.toPMap (Hf_rotUnitary (octOrth g)))
              (conjUnitary_mem (secondQuantUnitary (rotUnitary (octOrth g))) (Hf 3).toPMap (hφ_Hf g))⟩ :
            (Hf 3).toPMap.domain) = ψ₀ := hsub
        rw [hsub', inner_smul_right, Complex.re_ofReal_mul]
        rfl
      simp_rw [hrot_inner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hmat : ∑ μ : Fin 3, ε μ * octMat g ν μ = octApplyFun g ε.ofLp ν := by
        rw [← congrFun (octMat_mulVec g ε.ofLp) ν]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [← hmat, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hzero : ∀ ν : Fin 3, ∑ g : OctElem, octApplyFun g ε.ofLp ν * v₀ ν = 0 := fun ν => by
      rw [← Finset.sum_mul]
      have h := congrFun (sum_octApplyFun ε.ofLp) ν
      simp only [Finset.sum_apply] at h
      rw [h, Pi.zero_apply, zero_mul]
    simp [hzero]
  · let T : Phot3 →ₗ[ℝ] ℝ := irCutoffFieldExpectation ψ₀ hk₁
    have hterm : ∀ (g : OctElem) (μ : Fin 3),
        (⟪(U g).symm ψ₀.1, fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨(U g).symm ψ₀.1, hcr_g g μ⟩⟫_ℂ).re =
        T (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K))) := fun g μ => by
      rw [← (U g).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      have hsq := secondQuantUnitary_fieldOp (octRotUnitary g) (partITrialVecK μ ε hm hk₁ (K := K))
        ⟨(U g).symm ψ₀.1, hcr_g g μ⟩
      have hback : U g ((U g).symm ψ₀.1) = ψ₀.1 := (U g).apply_symm_apply ψ₀.1
      have hdom_rot : ψ₀.1 ∈ createDomain (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K))) := by
        rw [← hback]
        exact secondQuantUnitary_mem_createDomain (octRotUnitary g) _ (hcr_g g μ)
      have hsub : (⟨U g ((U g).symm ψ₀.1), secondQuantUnitary_mem_createDomain (octRotUnitary g) _ (hcr_g g μ)⟩ :
          createDomain (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K)))) = ⟨ψ₀.1, hdom_rot⟩ :=
        Subtype.ext hback
      have hsupp : ∀ᵐ k ∂(volume : Measure Vec3),
          ‖k‖ < k₁ → (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K))).toLp k = 0 := by
        have hqmp := (orthVecEquiv (octOrth g)⁻¹).measurePreserving.quasiMeasurePreserving
        filter_upwards [rotUnitary_coeFn_ae (octOrth g) (partITrialVecK μ ε hm hk₁ (K := K)),
          hqmp.ae_eq_comp (mulCoordTransverse_coeFn_ae μ (partIRadProfile 0 m k₁ K) ε
            (measurable_partIRadProfile 0 m k₁ K) (integrable_partIRadProfile_sq 0 2 hm hk₁))]
          with k h1 h2 hlt
        dsimp only [octRotUnitary]
        rw [h1]
        dsimp only [partITrialVecK]
        simp only [Function.comp_apply] at h2
        rw [h2]
        have hnorm_eq : ‖orthVecEquiv (octOrth g)⁻¹ k‖ = ‖k‖ := (orthVecEquiv (octOrth g)⁻¹).norm_map k
        have hnot : ‖orthVecEquiv (octOrth g)⁻¹ k‖ ∉ Icc k₁ K := fun h => not_lt_of_ge h.1 (hnorm_eq.symm ▸ hlt)
        rw [partIRadProfile, Set.indicator_of_notMem hnot]
        simp
      have hsq_eq : U g (fieldOp (partITrialVecK μ ε hm hk₁ (K := K)) ⟨(U g).symm ψ₀.1, hcr_g g μ⟩) =
          fieldOp (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K))) ⟨ψ₀.1, hdom_rot⟩ :=
        hsq.trans (congrArg (fieldOp (octRotUnitary g (partITrialVecK μ ε hm hk₁ (K := K)))) hsub)
      exact (congrArg (fun v : Fock3 => (⟪ψ₀.1, v⟫_ℂ).re) hsq_eq).trans
        (irCutoffFieldExpectation_apply_of_supp ψ₀ hk₁ hsupp hdom_rot).symm
    simp_rw [hterm]
    exact octahedral_avg_partITrialVecK_eq_zero T ε hm hk₁ (K := K)

private lemma partI_weyl_var_bound (S : RealFiberSystem 3 Fock3)
    {Λ k₁ K : ℝ} (hΛ : 0 < Λ) (hk₁ : 0 < k₁) (hk₁K : k₁ < K) (hKΛ : K ≤ Λ) (e : ℝ) (ε : Vec3)
    (hHf_le_Qf : (Hf 3).toPMap.domain ≤ S.Qf)
    (hform_Hf : ∀ (P : Vec3) (ψ : (Hf 3).toPMap.domain),
      S.toFiberFamily.qForm P.ofLp ⟨ψ.1, hHf_le_Qf ψ.2⟩ = pfFiberFormOnHf hΛ S.m e P ψ)
    (φ : (Hf 3).toPMap.domain) (hφ_norm : ‖(φ : Fock3)‖ = 1)
    (hcr_K : ∀ μ : Fin 3, φ.1 ∈ createDomain (partITrialVecK μ ε S.hm hk₁ (K := K)))
    (hcr_ω : φ.1 ∈ createDomain (partITrialVecOmega ε S.hm hk₁ (K := K)))
    (p θ : ℝ) :
    S.E (p • ε).ofLp ≤
      (1 / (2 * S.m)) * (∑ μ : Fin 3,
        ‖((p * ε μ : ℝ) : ℂ) • φ.1 - pfVelocity hΛ e μ φ -
          (θ : ℂ) • (fieldOp (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨φ.1, hcr_K μ⟩ +
            ((2 * e * ε μ * partIS S.m k₁ K : ℝ) : ℂ) • φ.1)‖ ^ 2) +
        ((⟪(φ : Fock3), (Hf 3).toPMap φ⟫_ℂ).re +
          θ * (⟪(φ : Fock3), fieldOp (partITrialVecOmega ε S.hm hk₁ (K := K)) ⟨φ.1, hcr_ω⟩⟫_ℂ).re +
          θ ^ 2 * (⟪partITrialVec ε S.hm hk₁ (K := K), partITrialVecOmega ε S.hm hk₁ (K := K)⟫_ℂ).re) := by
  let f := partITrialVec ε S.hm hk₁ (K := K)
  obtain ⟨hf_ω, _⟩ := partITrialVec_mem_photonEnergyOp_domain ε S.hm hk₁ (K := K)
  have hmem_W : weylOp ((θ : ℂ) • f) φ.1 ∈ (Hf 3).toPMap.domain :=
    weylOp_smul_mem_Hf_domain_local (θ : ℂ) ⟨f, hf_ω⟩ φ
  have hW_norm : ‖weylOp ((θ : ℂ) • f) φ.1‖ = 1 := by
    rw [(weylOp ((θ : ℂ) • f)).norm_map, hφ_norm]
  have hv0 := S.energy_le_qForm (p • ε).ofLp (ψ := ⟨weylOp ((θ : ℂ) • f) φ.1, hHf_le_Qf hmem_W⟩) hW_norm
  have hq := hform_Hf (p • ε) ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩
  have hv : S.E (p • ε).ofLp ≤ pfFiberFormOnHf hΛ S.m e (p • ε) ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩ :=
    hv0.trans_eq hq
  unfold pfFiberFormOnHf at hv
  have hHf_W : (⟪weylOp ((θ : ℂ) • f) φ.1, (Hf 3).toPMap ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩⟫_ℂ).re =
      (⟪(φ : Fock3), (Hf 3).toPMap φ⟫_ℂ).re +
        θ * (⟪(φ : Fock3), fieldOp (partITrialVecOmega ε S.hm hk₁ (K := K)) ⟨φ.1, hcr_ω⟩⟫_ℂ).re +
        θ ^ 2 * (⟪partITrialVec ε S.hm hk₁ (K := K), partITrialVecOmega ε S.hm hk₁ (K := K)⟫_ℂ).re := by
    have h1 := ((Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩).symm
    obtain ⟨hmem_q, _, hform_W⟩ := lem_weyl_Hf_form θ ε S.hm hk₁ (K := K)
      ⟨φ.1, ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain φ.2⟩
    have hsub_W : (⟨weylOp ((θ : ℂ) • f) φ.1,
          ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hmem_W⟩ :
        ((Hf 3).form (Hf_bddBelow 3)).domain) = ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_q⟩ := rfl
    rw [h1, hsub_W, hform_W, (Hf 3).form_eval_domain (Hf_bddBelow 3) φ, hφ_norm, one_pow, mul_one]
  have hkin_W : ∀ μ : Fin 3,
      ‖((p • ε) μ : ℂ) • weylOp ((θ : ℂ) • f) φ.1 -
          pfVelocity hΛ e μ ⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩‖ ^ 2 =
        ‖((p * ε μ : ℝ) : ℂ) • φ.1 - pfVelocity hΛ e μ φ -
          (θ : ℂ) • (fieldOp (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨φ.1, hcr_K μ⟩ +
            ((2 * e * ε μ * partIS S.m k₁ K : ℝ) : ℂ) • φ.1)‖ ^ 2 := fun μ => by
    obtain ⟨hmem', hcr', hV_W⟩ := lem_weyl_velocity_partI hΛ S.hm hk₁ hk₁K hKΛ θ e ε μ φ
    have hsub_V : (⟨weylOp ((θ : ℂ) • f) φ.1, hmem_W⟩ : (Hf 3).toPMap.domain) =
        ⟨weylOp ((θ : ℂ) • f) φ.1, hmem'⟩ := rfl
    rw [hsub_V, hV_W]
    have hp_eq : (((p • ε) μ : ℝ) : ℂ) = ((p * ε μ : ℝ) : ℂ) := by simp [PiLp.smul_apply]
    rw [hp_eq, ← map_smul, ← map_sub, (weylOp ((θ : ℂ) • f)).norm_map]
    congr 2
    have hsub_A : fieldOp (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨φ.1, hcr'⟩ =
        fieldOp (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨φ.1, hcr_K μ⟩ := rfl
    rw [hsub_A]
    abel
  rw [hHf_W] at hv
  simp_rw [hkin_W] at hv
  exact hv

private lemma partI_amp_error_budget {m k₁ s_val C_band A_val δA γ_t D_val R_val K_r K_D1 K_D2 ε_w f_norm E0_abs : ℝ}
    (hm : 0 < m) (hk₁ : 0 < k₁) (hs : 0 < s_val) (hCb : 0 ≤ C_band) (hA : 0 ≤ A_val)
    (hδA : 0 < δA) (hγ_pos : 0 < γ_t) (hγ_half : γ_t ≤ 1 / 2)
    (hγ_le : γ_t ≤ δA / (6 * (A_val + 1)))
    (hKr_def : K_r = (Real.sqrt k₁)⁻¹ * f_norm * Real.sqrt (4 + 4 * E0_abs) + 1)
    (hKD1_def : K_D1 = (C_band + 1) * (1 / Real.sqrt k₁) * (Real.sqrt (m / 2) * (1 / Real.sqrt k₁)) * 2)
    (hKD2_def : K_D2 = (C_band + 1) * (1 / Real.sqrt k₁) * Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * 2))
    (hfn_nn : 0 ≤ f_norm) (hE0_nn : 0 ≤ E0_abs) (hεw_pos : 0 < ε_w)
    (hε_r : ε_w ≤ δA / (3 * K_r))
    (hε_D1 : 8 * ε_w ≤ (δA / (6 * K_D1)) ^ 2)
    (hε_D2 : 8 * ε_w ≤ ((δA / (6 * K_D2)) ^ 2) ^ 2)
    (hD_le : D_val ≤ 8 * ε_w)
    (hR_le : R_val ≤ Real.sqrt (4 + 4 * E0_abs) * ε_w) :
    (1 / (1 - γ_t)) * A_val +
      C_band * ((1 / Real.sqrt k₁) *
        ((Real.sqrt (m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D_val) / (1 - γ_t) +
          Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t)))) +
      (Real.sqrt k₁)⁻¹ * f_norm * R_val ≤ A_val + δA := by
  have h1mγ_ge : (1 / 2 : ℝ) ≤ 1 - γ_t := by linarith
  have h1mγ_pos : 0 < 1 - γ_t := by linarith
  have hKr_pos : 0 < K_r := by rw [hKr_def]; positivity
  have hKD1_pos : 0 < K_D1 := by rw [hKD1_def]; positivity
  have hKD2_pos : 0 < K_D2 := by rw [hKD2_def]; positivity
  have hinv2 : (1 - γ_t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1mγ_pos (by norm_num)]; linarith
  have ht1 : (1 / (1 - γ_t)) * A_val ≤ A_val + δA / 3 := by
    have hdiff : (1 / (1 - γ_t)) * A_val - A_val = (γ_t / (1 - γ_t)) * A_val := by
      field_simp [h1mγ_pos.ne']; ring
    have hfrac : γ_t / (1 - γ_t) ≤ 2 * γ_t := by
      calc γ_t / (1 - γ_t) = γ_t * (1 - γ_t)⁻¹ := div_eq_mul_inv _ _
        _ ≤ γ_t * 2 := mul_le_mul_of_nonneg_left hinv2 hγ_pos.le
        _ = 2 * γ_t := by ring
    have hmul : 2 * γ_t * A_val ≤ δA / 3 := by
      calc 2 * γ_t * A_val = (2 * A_val) * γ_t := by ring
        _ ≤ (2 * A_val) * (δA / (6 * (A_val + 1))) := mul_le_mul_of_nonneg_left hγ_le (by positivity)
        _ = (A_val / (A_val + 1)) * (δA / 3) := by field_simp [show A_val + 1 ≠ 0 by linarith]; ring
        _ ≤ 1 * (δA / 3) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) (by positivity)
        _ = δA / 3 := one_mul _
    have := mul_le_mul_of_nonneg_right hfrac hA
    linarith
  have hsqrtD1 : Real.sqrt D_val ≤ δA / (6 * K_D1) := by
    calc Real.sqrt D_val ≤ Real.sqrt ((δA / (6 * K_D1)) ^ 2) := Real.sqrt_le_sqrt (hD_le.trans hε_D1)
      _ = δA / (6 * K_D1) := Real.sqrt_sq (by positivity)
  have hsqrtD2 : Real.sqrt (Real.sqrt D_val) ≤ δA / (6 * K_D2) := by
    have h1 : Real.sqrt D_val ≤ (δA / (6 * K_D2)) ^ 2 := by
      calc Real.sqrt D_val ≤ Real.sqrt (((δA / (6 * K_D2)) ^ 2) ^ 2) := Real.sqrt_le_sqrt (hD_le.trans hε_D2)
        _ = (δA / (6 * K_D2)) ^ 2 := Real.sqrt_sq (by positivity)
    calc Real.sqrt (Real.sqrt D_val) ≤ Real.sqrt ((δA / (6 * K_D2)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δA / (6 * K_D2) := Real.sqrt_sq (by positivity)
  have ht2 : C_band * ((1 / Real.sqrt k₁) *
      ((Real.sqrt (m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D_val) / (1 - γ_t) +
        Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t)))) ≤ δA / 3 := by
    have ha : C_band * (1 / Real.sqrt k₁) *
        ((Real.sqrt (m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D_val) / (1 - γ_t)) ≤ δA / 6 := by
      have hstep : C_band * (1 / Real.sqrt k₁) *
          ((Real.sqrt (m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D_val) / (1 - γ_t)) ≤
          K_D1 * Real.sqrt D_val := by
        rw [hKD1_def]
        have hcb : C_band ≤ C_band + 1 := by linarith
        have hnn1 : 0 ≤ (1 / Real.sqrt k₁) * (Real.sqrt (m / 2) * (1 / Real.sqrt k₁)) := by positivity
        have hA1 : C_band * (1 - γ_t)⁻¹ ≤ (C_band + 1) * 2 :=
          mul_le_mul hcb hinv2 (inv_nonneg.2 h1mγ_pos.le) (by linarith)
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hnn1) (Real.sqrt_nonneg D_val)
        calc C_band * (1 / Real.sqrt k₁) *
              ((Real.sqrt (m / 2) * (1 / Real.sqrt k₁) * Real.sqrt D_val) / (1 - γ_t))
            = C_band * (1 - γ_t)⁻¹ * (1 / Real.sqrt k₁ * (Real.sqrt (m / 2) * (1 / Real.sqrt k₁))) *
                Real.sqrt D_val := by ring
          _ ≤ (C_band + 1) * 2 * (1 / Real.sqrt k₁ * (Real.sqrt (m / 2) * (1 / Real.sqrt k₁))) *
                Real.sqrt D_val := hmul
          _ = (C_band + 1) * (1 / Real.sqrt k₁) * (Real.sqrt (m / 2) * (1 / Real.sqrt k₁)) * 2 *
                Real.sqrt D_val := by ring
      calc _ ≤ K_D1 * (δA / (6 * K_D1)) := hstep.trans (mul_le_mul_of_nonneg_left hsqrtD1 hKD1_pos.le)
        _ = δA / 6 := by field_simp [hKD1_pos.ne']
    have hb : C_band * (1 / Real.sqrt k₁) *
        Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t)) ≤ δA / 6 := by
      have hstep : C_band * (1 / Real.sqrt k₁) *
          Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t)) ≤
          K_D2 * Real.sqrt (Real.sqrt D_val) := by
        rw [hKD2_def]
        have hrad_le : Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t) ≤
            (Real.sqrt (m / 2) * (2 / s_val) * 2) * Real.sqrt D_val := by
          rw [div_eq_mul_inv]
          have h1 := mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val)
          linarith
        have hsq_le : Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t)) ≤
            Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * 2) * Real.sqrt (Real.sqrt D_val) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hrad_le
        have hcb : C_band * (1 / Real.sqrt k₁) ≤ (C_band + 1) * (1 / Real.sqrt k₁) := by gcongr; linarith
        calc C_band * (1 / Real.sqrt k₁) *
              Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * Real.sqrt D_val / (1 - γ_t))
            ≤ ((C_band + 1) * (1 / Real.sqrt k₁)) *
              (Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * 2) * Real.sqrt (Real.sqrt D_val)) :=
              mul_le_mul hcb hsq_le (Real.sqrt_nonneg _) (by positivity)
          _ = (C_band + 1) * (1 / Real.sqrt k₁) * Real.sqrt (Real.sqrt (m / 2) * (2 / s_val) * 2) *
                Real.sqrt (Real.sqrt D_val) := by ring
      calc _ ≤ K_D2 * (δA / (6 * K_D2)) := hstep.trans (mul_le_mul_of_nonneg_left hsqrtD2 hKD2_pos.le)
        _ = δA / 6 := by field_simp [hKD2_pos.ne']
    rw [mul_add, mul_add] at *
    linarith
  have ht3 : (Real.sqrt k₁)⁻¹ * f_norm * R_val ≤ δA / 3 := by
    calc (Real.sqrt k₁)⁻¹ * f_norm * R_val
        ≤ (Real.sqrt k₁)⁻¹ * f_norm * (Real.sqrt (4 + 4 * E0_abs) * ε_w) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ ≤ K_r * ε_w := by
          have hle : (Real.sqrt k₁)⁻¹ * f_norm * Real.sqrt (4 + 4 * E0_abs) ≤ K_r := by rw [hKr_def]; linarith
          calc _ = ((Real.sqrt k₁)⁻¹ * f_norm * Real.sqrt (4 + 4 * E0_abs)) * ε_w := by ring
            _ ≤ K_r * ε_w := mul_le_mul_of_nonneg_right hle hεw_pos.le
      _ ≤ K_r * (δA / (3 * K_r)) := mul_le_mul_of_nonneg_left hε_r hKr_pos.le
      _ = δA / 3 := by field_simp [hKr_pos.ne']
  linarith

/-- **Complete Unconditional Part I Assembly (Paper II, Theorem 3.1 without ground-state existence or uniqueness)**:
for ANY concrete Pauli–Fierz `RealFiberSystem 3 Fock3` (`m, Λ > 0`, `e : ℝ`) whose fiber forms agree
with `pfFiberFormOnHf` on `D(H_f)`, whose zero-momentum fiber `H(0)` is `O`-invariant under the
24-element chiral octahedral group, and which satisfies the weak smeared pull-through identity on a
countable graph-dense core of `H(0)`, proves BOTH inequalities of Paper II **Theorem 3.1 (`thm:partI`)**
for every `0 < K ≤ Λ`:
1. `E(P) - E(0) ≤ (‖P‖² / (2 m)) * (partIBound α σ)⁻¹` for all `P ∈ ℝ³`, and
2. `ENNReal.ofReal (partIBound α σ) ≤ hLsOf (fun P => S.E P.ofLp) m`. -/
theorem partI_theorem_3_1_of_pf_realFiberSystem (S : RealFiberSystem 3 Fock3)
    {Λ K : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hKΛ : K ≤ Λ) (e : ℝ)
    (hdom_Hf : ∀ P : Fin 3 → ℝ, (S.H P).toPMap.domain ≤ (Hf 3).toPMap.domain)
    (hHf_le_Qf : (Hf 3).toPMap.domain ≤ S.Qf)
    (hform_Hf : ∀ (P : Vec3) (ψ : (Hf 3).toPMap.domain),
      S.toFiberFamily.qForm P.ofLp ⟨ψ.1, hHf_le_Qf ψ.2⟩ = pfFiberFormOnHf hΛ S.m e P ψ)
    (hV_eq : ∀ (ψ : (S.H 0).toPMap.domain) (μ : Fin 3),
      S.V μ ⟨ψ.1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain ψ.2⟩ =
        pfVelocity hΛ e μ ⟨ψ.1, hdom_Hf 0 ψ.2⟩)
    (hdom_eq : ∀ k : Fin 3 → ℝ, (S.H (-k)).toPMap.domain = (S.H 0).toPMap.domain)
    (hH_shift : ∀ (k : Vec3) (φ : (S.H 0).toPMap.domain),
      (S.H (-k.ofLp)).toPMap ⟨φ.1, by rw [hdom_eq k.ofLp]; exact φ.2⟩ =
        (S.H 0).toPMap φ +
          ((1 / S.m : ℝ) : ℂ) • (∑ ν : Fin 3, (k ν : ℂ) • pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩) +
          ((‖k‖ ^ 2 / (2 * S.m) : ℝ) : ℂ) • φ.1)
    (hOct_H0 : ∀ g : OctElem,
      SelfAdjointOperator.conjUnitary (secondQuantUnitary (octRotUnitary g)) (S.H 0) = S.H 0)
    (Φ : ℕ → (S.H 0).toPMap.domain)
    (hΦ_dense : ∀ φ : (S.H 0).toPMap.domain,
      (φ.1, (S.H 0).toPMap φ) ∈ closure (Set.range fun n : ℕ => ((Φ n).1, (S.H 0).toPMap (Φ n))))
    (hweak : ∀ (ψ : (S.H 0).toPMap.domain) (r : (Hf 3).toPMap.domain),
      r.1 = (S.H 0).toPMap ψ - (S.E 0 : ℂ) • ψ.1 →
      ∀ (n : ℕ) {δ R : ℝ} (_hδ : 0 < δ) (ζ : Phot3),
        (∀ᵐ k ∂(volume : Measure Vec3), ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → ζ.toLp k = 0) →
        let ψ_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
          ⟨ψ.1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨ψ.1, hdom_Hf 0 ψ.2⟩).1⟩
        let r_a : (weightedAnnihilate sqrtPhotonEnergyOp).domain :=
          ⟨r.1, (Hf_domain_le_weightedAnnihilate_sqrt r).1⟩
        ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
          ⟪(S.H (-k.ofLp)).toPMap ⟨(Φ n).1, by rw [hdom_eq k.ofLp]; exact (Φ n).2⟩ -
              ((S.E 0 - ‖k‖ : ℝ) : ℂ) • (Φ n).1,
            pointwiseAnnihilate ψ_a k μ⟫_ℂ =
        ∫ k : Vec3, ∑ μ : Fin 3, conj (ζ.toLp k μ) *
          ⟪(Φ n).1,
            pointwiseAnnihilate r_a k μ -
              ((e / S.m : ℝ) : ℂ) • ∑ ν : Fin 3,
                (pfCouplingVec hΛ ν).toLp k μ • pfVelocity hΛ e ν ⟨ψ.1, hdom_Hf 0 ψ.2⟩⟫_ℂ) :
    let α := e ^ 2 / (4 * π)
    let σ := K / (2 * S.m)
    (∀ P : Vec3, S.E P.ofLp - S.E 0 ≤ ‖P‖ ^ 2 / (2 * S.m) * (partIBound α σ)⁻¹) ∧
    ENNReal.ofReal (partIBound α σ) ≤ hLsOf (fun P : Vec3 => S.E P.ofLp) S.m := by
  have : Nontrivial Fock3 := nontrivial_Fock3
  have hmpos : 0 < S.m := S.hm
  have hV_bound : ∀ φ : (S.H 0).toPMap.domain,
      (1 / (2 * S.m)) * ∑ ν : Fin 3, ‖pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 ≤
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re := fun φ => by
    have hq := hform_Hf 0 ⟨φ.1, hdom_Hf 0 φ.2⟩
    have hfeval : S.toFiberFamily.qForm 0 (⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩ : S.Qf) =
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re := by
      rw [S.toFiberFamily_qForm_eq 0 ⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩]
      have he := (S.H 0).form_eval_domain (S.hB 0) φ
      convert he using 2
    change S.toFiberFamily.qForm 0 (⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩ : S.Qf) = _ at hq
    rw [hfeval] at hq
    unfold pfFiberFormOnHf at hq
    have hHf_nn : 0 ≤ (⟪(φ : Fock3), (Hf 3).toPMap ⟨φ.1, hdom_Hf 0 φ.2⟩⟫_ℂ).re := by
      simpa using (Hf_isSemiboundedBelow_zero 3).2 ⟨φ.1, hdom_Hf 0 φ.2⟩
    have hnorm0 : ∀ ν : Fin 3,
        ‖((0 : Vec3) ν : ℂ) • φ.1 - pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 =
          ‖pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 := fun ν => by
      simp
    simp_rw [hnorm0] at hq
    linarith
  have hHf_le_H0 : ∀ φ : (S.H 0).toPMap.domain,
      (⟪(φ : Fock3), (Hf 3).toPMap ⟨φ.1, hdom_Hf 0 φ.2⟩⟫_ℂ).re ≤
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re := fun φ => by
    have hq := hform_Hf 0 ⟨φ.1, hdom_Hf 0 φ.2⟩
    have hfeval : S.toFiberFamily.qForm 0 (⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩ : S.Qf) =
        (⟪(φ : Fock3), (S.H 0).toPMap φ⟫_ℂ).re := by
      rw [S.toFiberFamily_qForm_eq 0 ⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩]
      have he := (S.H 0).form_eval_domain (S.hB 0) φ
      convert he using 2
    change S.toFiberFamily.qForm 0 (⟨φ.1, hHf_le_Qf (hdom_Hf 0 φ.2)⟩ : S.Qf) = _ at hq
    rw [hfeval] at hq
    unfold pfFiberFormOnHf at hq
    have hkin_nn : 0 ≤ (1 / (2 * S.m)) * ∑ ν : Fin 3,
        ‖((0 : Vec3) ν : ℂ) • φ.1 - pfVelocity hΛ e ν ⟨φ.1, hdom_Hf 0 φ.2⟩‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  refine partI_theorem_3_1_of_approx_boost (E := fun P : Vec3 => S.E P.ofLp)
    S.hm hK (fun p => S.diamagnetic (p • stdBasis 2).ofLp) ?_
  intro ε hε k₁ hk₁ hk₁K S_val Q_star δ hδ
  have hS_pos : 0 < S_val := partIS_pos S.hm hk₁ hk₁K
  have hf_sum_S := partITrialVec_energy_sum_eq hε S.hm hk₁ hk₁K
  have hkf_le_N := sum_norm_sq_partITrialVecK_le hε S.hm hk₁ hk₁K
  -- Identify `Q_star` with `S_val + (2/m)(√N_K a_K + a_K²) + 2 e² S² / m`
  have hQ_star_eq : Q_star =
      S_val + (2 / S.m) * (Real.sqrt (partIN S.m K) * partIa e S.m K + (partIa e S.m K) ^ 2) +
        2 * e ^ 2 * S_val ^ 2 / S.m := by
    dsimp only [Q_star, S_val]
    unfold partIRho
    have hS0 : partIS S.m k₁ K ≠ 0 := hS_pos.ne'
    field_simp [hmpos.ne', hS0]
    ring
  -- Choose `A_bd ≥ partIa e S.m K` close enough to `partIa` that the `Q` excess is `≤ δ`
  have hA_nn : 0 ≤ partIa e S.m K := by
    have h1 := partI_amplitude_3d_le (ε := ε) hε (e := e) S.hm hk₁ hk₁K
    have hint_nn : 0 ≤ ∫ k : Vec3, ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun r => (omegaDisp S.m r)⁻¹ * betaAmp S.m r) ‖k‖) *
        ‖transverseProj k ε‖ :=
      integral_nonneg fun k => by
        by_cases hk : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hk]
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg k) (varkappaSq_nonneg k))
            (mul_nonneg (inv_nonneg.2 (omegaDisp_pos S.hm (lt_of_lt_of_le hk₁ hk.1)).le)
              (Real.sqrt_nonneg _))) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hk]
    exact le_trans (mul_nonneg (by positivity) hint_nn) h1
  set M_Q : ℝ := (2 / S.m) * (Real.sqrt (partIN S.m K) + 2 * partIa e S.m K + 1)
  have hMQ_pos : 0 < M_Q := by
    dsimp only [M_Q]; have := Real.sqrt_nonneg (partIN S.m K); positivity
  set δA : ℝ := min 1 (δ / M_Q)
  have hδA_pos : 0 < δA := lt_min one_pos (div_pos hδ hMQ_pos)
  have hδA_le1 : δA ≤ 1 := min_le_left _ _
  -- Split `δA` into three budgets `δA/3` for `(1/(1-γ)-1) a_K`, `C_band * err_D0`, and `err_r`
  have hnum_pos : 0 < Real.sqrt (2 * S.m) := by positivity
  have hden_pos : 0 < Real.sqrt (k₁ / (1 + K / (2 * S.m))) := by positivity
  set c_s : ℝ := Real.sqrt (2 * S.m) / Real.sqrt (k₁ / (1 + K / (2 * S.m)))
  have hcs_pos : 0 < c_s := div_pos hnum_pos hden_pos
  set γ_t : ℝ := min (1 / 2) (δA / (6 * (partIa e S.m K + 1)))
  have hγt_pos : 0 < γ_t := lt_min (by norm_num) (div_pos hδA_pos (by positivity))
  have hγt_le_half : γ_t ≤ 1 / 2 := min_le_left _ _
  have hγt_lt1 : γ_t < 1 := hγt_le_half.trans_lt (by norm_num)
  set s_val : ℝ := γ_t / c_s
  have hs_pos : 0 < s_val := div_pos hγt_pos hcs_pos
  have hγ_eq : Real.sqrt (2 * S.m) * s_val / Real.sqrt (k₁ / (1 + K / (2 * S.m))) = γ_t := by
    dsimp only [s_val, c_s]; field_simp [hnum_pos.ne', hden_pos.ne']
  set C_band : ℝ := |e| / S.m * ∫ k : Vec3, ‖k‖ * varkappaSq k *
    ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) * ‖transverseProj k ε‖
  have hCb_nn : 0 ≤ C_band := by
    dsimp only [C_band]
    have hint_nn : 0 ≤ ∫ k : Vec3, ‖k‖ * varkappaSq k *
        ((Icc k₁ K).indicator (fun t => (omegaDisp S.m t)⁻¹) ‖k‖) * ‖transverseProj k ε‖ :=
      integral_nonneg fun k => by
        by_cases hk : ‖k‖ ∈ Icc k₁ K
        · simp only [Set.indicator_of_mem hk]
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg k) (varkappaSq_nonneg k))
            (inv_nonneg.2 (omegaDisp_pos S.hm (lt_of_lt_of_le hk₁ hk.1)).le)) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hk]
    exact mul_nonneg (by positivity) hint_nn
  -- Pick `ε_w > 0` small enough for BOTH `η = 8 ε_w ≤ δ` AND the two `δA/3` amplitude budgets
  set K_r : ℝ := (Real.sqrt k₁)⁻¹ * ‖partITrialVec ε S.hm hk₁ (K := K)‖ *
    Real.sqrt (4 + 4 * |S.E 0|) + 1
  have hKr_pos : 0 < K_r := by dsimp only [K_r]; positivity
  set K_D1 : ℝ := (C_band + 1) * (1 / Real.sqrt k₁) * (Real.sqrt (S.m / 2) * (1 / Real.sqrt k₁)) * 2
  have hKD1_pos : 0 < K_D1 := by dsimp only [K_D1]; positivity
  set K_D2 : ℝ := (C_band + 1) * (1 / Real.sqrt k₁) * Real.sqrt (Real.sqrt (S.m / 2) * (2 / s_val) * 2)
  have hKD2_pos : 0 < K_D2 := by dsimp only [K_D2]; positivity
  set ε_w : ℝ := min (1 / 2) (min (δ / 8) (min (δA / (3 * K_r))
    (min ((δA / (6 * K_D1)) ^ 2 / 8) (((δA / (6 * K_D2)) ^ 2) ^ 2 / 8))))
  have hεw_pos : 0 < ε_w := by
    dsimp only [ε_w]
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hεw_le_half : ε_w ≤ 1 / 2 := min_le_left _ _
  -- Invoke `exists_double_smoothed_weyl` at `μ = 1`, `ε = ε_w`
  obtain ⟨ψ₀, r₀, hψ₀_norm, hr₀_eq, hD₀_nn, hD₀_le, hr₀_norm, _, hr₀_quad⟩ :=
    exists_double_smoothed_weyl (S.H 0) (S.hB 0) (μ := 1) one_pos hεw_pos (by linarith)
  have hr₀_eq' : r₀.1 = (S.H 0).toPMap ψ₀ - (S.E 0 : ℂ) • ψ₀.1 := hr₀_eq
  have hr₀_quad' : (⟪(r₀ : Fock3), (S.H 0).toPMap r₀ - (S.E 0 : ℂ) • (r₀ : Fock3)⟫_ℂ).re ≤
      4 * ε_w ^ 2 := by
    have h : (⟪(r₀ : Fock3), (S.H 0).toPMap r₀ - (S.E 0 : ℂ) • (r₀ : Fock3)⟫_ℂ).re ≤
        4 * 1 * ε_w ^ 2 := hr₀_quad
    linarith
  -- Define the 24 rotated states `φ_g = U_g⁻¹ ψ₀` and residuals `r_g = U_g⁻¹ r₀`
  let U : OctElem → (Fock3 ≃ₗᵢ[ℂ] Fock3) := fun g => secondQuantUnitary (octRotUnitary g)
  have hU_H0_inv : ∀ g : OctElem,
      LinearPMap.conjUnitary (U g).symm (S.H 0).toPMap = (S.H 0).toPMap := fun g => by
    have h : LinearPMap.conjUnitary (U g) (S.H 0).toPMap = (S.H 0).toPMap :=
      congrArg SelfAdjointOperator.toPMap (hOct_H0 g)
    calc LinearPMap.conjUnitary (U g).symm (S.H 0).toPMap
        = LinearPMap.conjUnitary (U g).symm (LinearPMap.conjUnitary (U g) (S.H 0).toPMap) := by
          rw [h]
      _ = (S.H 0).toPMap := conjUnitary_symm_cancel_local (U g) (S.H 0).toPMap
  have hφ_dom : ∀ g : OctElem, (U g).symm ψ₀.1 ∈ (S.H 0).toPMap.domain := fun g =>
    mem_domain_of_eq_local (hU_H0_inv g) (conjUnitary_mem (U g).symm (S.H 0).toPMap ψ₀.2)
  have hr_dom : ∀ g : OctElem, (U g).symm r₀.1 ∈ (S.H 0).toPMap.domain := fun g =>
    mem_domain_of_eq_local (hU_H0_inv g) (conjUnitary_mem (U g).symm (S.H 0).toPMap r₀.2)
  let φ_g : OctElem → (S.H 0).toPMap.domain := fun g => ⟨(U g).symm ψ₀.1, hφ_dom g⟩
  let r_g : OctElem → (S.H 0).toPMap.domain := fun g => ⟨(U g).symm r₀.1, hr_dom g⟩
  have hφ_H0_apply : ∀ g : OctElem, (S.H 0).toPMap (φ_g g) = (U g).symm ((S.H 0).toPMap ψ₀) := fun g => by
    rw [← apply_of_eq_local (hU_H0_inv g) (conjUnitary_mem (U g).symm (S.H 0).toPMap ψ₀.2) (hφ_dom g)]
    exact conjUnitary_apply (U g).symm (S.H 0).toPMap ψ₀
  have hr_H0_apply : ∀ g : OctElem, (S.H 0).toPMap (r_g g) = (U g).symm ((S.H 0).toPMap r₀) := fun g => by
    rw [← apply_of_eq_local (hU_H0_inv g) (conjUnitary_mem (U g).symm (S.H 0).toPMap r₀.2) (hr_dom g)]
    exact conjUnitary_apply (U g).symm (S.H 0).toPMap r₀
  have hφ_norm : ∀ g : OctElem, ‖(φ_g g : Fock3)‖ = 1 := fun g => by
    change ‖(U g).symm ψ₀.1‖ = 1; rw [(U g).symm.norm_map, hψ₀_norm]
  have hrg_eq : ∀ g : OctElem, (r_g g).1 = (S.H 0).toPMap (φ_g g) - (S.E 0 : ℂ) • (φ_g g).1 := fun g => by
    change (U g).symm r₀.1 = _
    rw [hr₀_eq', map_sub, map_smul, hφ_H0_apply g]
  -- Exact energy excess `D₀(φ_g) ≤ 8 ε_w` and residual field energy `‖a_{√ω} r_g‖ ≤ √(4 + 4|E₀|) ε_w`
  have hD₀_g_eq : ∀ g : OctElem,
      S.toFiberFamily.D₀
        (⟨(φ_g g).1, show (φ_g g).1 ∈ S.Qf from S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain (φ_g g).2⟩ : S.Qf) =
        (⟪(ψ₀ : Fock3), (S.H 0).toPMap ψ₀ - (S.E 0 : ℂ) • (ψ₀ : Fock3)⟫_ℂ).re := fun g => by
    let φ_Qf : S.Qf := ⟨(φ_g g).1, S.hdom 0 ▸ ((S.H 0).form_hasFormCore_domain (S.hB 0)).le_domain (φ_g g).2⟩
    dsimp only [FiberFamily.D₀]
    have hfeval : (S.toFiberFamily.q₀ φ_Qf φ_Qf).re = (⟪(φ_g g : Fock3), (S.H 0).toPMap (φ_g g)⟫_ℂ).re := by
      have h1 := S.toFiberFamily_qForm_eq 0 φ_Qf
      have h2 : S.toFiberFamily.qForm 0 φ_Qf = (S.toFiberFamily.q₀ φ_Qf φ_Qf).re := by
        unfold FiberFamily.qForm; simp
      rw [← h2, h1]
      have he := (S.H 0).form_eval_domain (S.hB 0) (φ_g g)
      convert he using 2
    change (S.toFiberFamily.q₀ φ_Qf φ_Qf).re - S.E 0 * ‖(φ_g g : Fock3)‖ ^ 2 = _
    rw [hfeval, hφ_H0_apply g, hφ_norm g, one_pow, mul_one]
    change (⟪(U g).symm ψ₀.1, (U g).symm ((S.H 0).toPMap ψ₀)⟫_ℂ).re - S.E 0 = _
    rw [(U g).symm.inner_map_map, inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self,
      hψ₀_norm, one_pow, mul_one]
  have hrg_Hf_le : ∀ g : OctElem,
      ‖weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(r_g g).1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩).1⟩‖ ≤
        Real.sqrt (4 + 4 * |S.E 0|) * ε_w := fun g => by
    have hsq := (Hf_domain_le_weightedAnnihilate_sqrt ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩).2
    have hle1 := hHf_le_H0 (r_g g)
    have hsame : (⟪(r_g g : Fock3), (S.H 0).toPMap (r_g g)⟫_ℂ).re =
        (⟪(r₀ : Fock3), (S.H 0).toPMap r₀⟫_ℂ).re := by
      rw [hr_H0_apply g]; exact congrArg Complex.re ((U g).symm.inner_map_map _ _)
    have hshift_eq : (⟪(r₀ : Fock3), (S.H 0).toPMap r₀⟫_ℂ).re =
        (⟪(r₀ : Fock3), (S.H 0).toPMap r₀ - (S.E 0 : ℂ) • (r₀ : Fock3)⟫_ℂ).re +
        S.E 0 * ‖(r₀ : Fock3)‖ ^ 2 := by
      rw [inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self]; ring
    have hnorm_sq : ‖(r₀ : Fock3)‖ ^ 2 ≤ 4 * ε_w ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hr₀_norm 2; linarith
    have hE0_term : S.E 0 * ‖(r₀ : Fock3)‖ ^ 2 ≤ 4 * |S.E 0| * ε_w ^ 2 := by
      calc S.E 0 * ‖(r₀ : Fock3)‖ ^ 2
          ≤ |S.E 0| * ‖(r₀ : Fock3)‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |S.E 0| * (4 * ε_w ^ 2) := mul_le_mul_of_nonneg_left hnorm_sq (abs_nonneg _)
        _ = 4 * |S.E 0| * ε_w ^ 2 := by ring
    have htot_sq : ‖weightedAnnihilate sqrtPhotonEnergyOp
        ⟨(r_g g).1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩).1⟩‖ ^ 2 ≤
        (Real.sqrt (4 + 4 * |S.E 0|) * ε_w) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    calc ‖weightedAnnihilate sqrtPhotonEnergyOp
          ⟨(r_g g).1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩).1⟩‖
        = Real.sqrt (‖weightedAnnihilate sqrtPhotonEnergyOp
            ⟨(r_g g).1, (Hf_domain_le_weightedAnnihilate_sqrt ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩).1⟩‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (4 + 4 * |S.E 0|) * ε_w) ^ 2) := Real.sqrt_le_sqrt htot_sq
      _ = Real.sqrt (4 + 4 * |S.E 0|) * ε_w := Real.sqrt_sq (by positivity)
  -- Apply Fact B.1(ii) + Lemma 5.2(iii) to every `φ_g` → uniform bound `≤ partIa + δA`!
  have hamp_g : ∀ g : OctElem,
      ∃ hcr : ∀ μ : Fin 3, (φ_g g).1 ∈ createDomain (partITrialVecK μ ε S.hm hk₁ (K := K)),
        Real.sqrt (∑ μ : Fin 3, ‖annihilate (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨(φ_g g).1, hcr μ⟩‖ ^ 2) ≤
          partIa e S.m K + δA := fun g => by
    have hpt_g := fact_pullthrough_ii_approx S hΛ e hdom_Hf hdom_eq hH_shift hV_bound Φ hΦ_dense
      (φ_g g) ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩ (hweak (φ_g g) ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩ (hrg_eq g))
    obtain ⟨hcr, hbd⟩ := lem_amplitude_iii_approx S hΛ hk₁ hk₁K hKΛ e hε (hdom_Hf 0) hV_eq
      (φ_g g) (hφ_norm g) ⟨(r_g g).1, hdom_Hf 0 (r_g g).2⟩ hpt_g hs_pos (hγ_eq.symm ▸ hγt_lt1)
    refine ⟨hcr, hbd.trans ?_⟩
    rw [hγ_eq, hD₀_g_eq g]
    exact partI_amp_error_budget S.hm hk₁ hs_pos hCb_nn hA_nn hδA_pos hγt_pos hγt_le_half
      (min_le_right _ _) rfl rfl rfl (norm_nonneg _) (abs_nonneg _) hεw_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by
        have h1 : ε_w ≤ (δA / (6 * K_D1)) ^ 2 / 8 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith)
      (by
        have h1 : ε_w ≤ ((δA / (6 * K_D2)) ^ 2) ^ 2 / 8 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        linarith)
      (by rwa [← hr₀_eq']) (hrg_Hf_le g)
  -- Assemble the 24-element octahedral average via `octahedral_coherent_boost_assembly` + `octahedral_Q_avg_le`!
  let φ_vec : OctElem → Fock3 := fun g => (φ_g g).1
  let V_φ : OctElem → Fin 3 → Fock3 := fun g μ => pfVelocity hΛ e μ ⟨(φ_g g).1, hdom_Hf 0 (φ_g g).2⟩
  let A_φ : OctElem → Fin 3 → Fock3 := fun g μ =>
    fieldOp (partITrialVecK μ ε S.hm hk₁ (K := K)) ⟨(φ_g g).1, (hamp_g g).1 μ⟩
  let qf : OctElem → ℝ := fun g =>
    (⟪(φ_g g : Fock3), (Hf 3).toPMap ⟨(φ_g g).1, hdom_Hf 0 (φ_g g).2⟩⟫_ℂ).re
  have hcr_ω : ∀ g : OctElem, (φ_g g).1 ∈ createDomain (partITrialVecOmega ε S.hm hk₁ (K := K)) := fun g => by
    have hsupp : ∀ᵐ k ∂(volume : Measure Vec3),
        ‖k‖ < k₁ → (partITrialVecOmega ε S.hm hk₁ (K := K)).toLp k = 0 := by
      filter_upwards [transverseOfRealRad_coeFn_ae (partIRadProfile 1 S.m k₁ K) ε
        (measurable_partIRadProfile 1 S.m k₁ K) (by simpa using integrable_partIRadProfile_sq 1 0 S.hm hk₁)]
        with k hk hlt
      rw [partITrialVecOmega, hk]
      have hnot : ‖k‖ ∉ Icc k₁ K := fun h => not_lt_of_ge h.1 hlt
      simp [partIRadProfile, Set.indicator_of_notMem hnot]
    exact ir_cutoff_mem_createDomain ⟨(φ_g g).1, hdom_Hf 0 (φ_g g).2⟩ hk₁ _ hsupp
  let a_ω : OctElem → ℝ := fun g =>
    (⟪(φ_g g : Fock3), fieldOp (partITrialVecOmega ε S.hm hk₁ (K := K)) ⟨(φ_g g).1, hcr_ω g⟩⟫_ℂ).re
  let ω_f : ℝ := (⟪partITrialVec ε S.hm hk₁ (K := K), partITrialVecOmega ε S.hm hk₁ (K := K)⟫_ℂ).re
  have hω_nn : 0 ≤ ω_f := by
    dsimp only [ω_f]
    obtain ⟨hf_ω, hω_eq⟩ := partITrialVec_mem_photonEnergyOp_domain ε S.hm hk₁ (K := K)
    rw [← hω_eq]
    simpa using (photonEnergyOp_isSemiboundedBelow_zero 3).2 ⟨_, hf_ω⟩
  have hq₀_le_g : ∀ g : OctElem, (1 / (2 * S.m)) * (∑ μ : Fin 3, ‖V_φ g μ‖ ^ 2) + qf g - S.E 0 ≤ 8 * ε_w :=
    fun g => by
      have hq := hform_Hf 0 ⟨(φ_g g).1, hdom_Hf 0 (φ_g g).2⟩
      have hfeval : S.toFiberFamily.qForm 0 (⟨(φ_g g).1, hHf_le_Qf (hdom_Hf 0 (φ_g g).2)⟩ : S.Qf) =
          (⟪(φ_g g : Fock3), (S.H 0).toPMap (φ_g g)⟫_ℂ).re := by
        rw [S.toFiberFamily_qForm_eq 0 ⟨(φ_g g).1, hHf_le_Qf (hdom_Hf 0 (φ_g g).2)⟩]
        have he := (S.H 0).form_eval_domain (S.hB 0) (φ_g g)
        convert he using 2
      have hD0_g' : (⟪(φ_g g : Fock3), (S.H 0).toPMap (φ_g g)⟫_ℂ).re - S.E 0 =
          (⟪(ψ₀ : Fock3), (S.H 0).toPMap ψ₀ - (S.E 0 : ℂ) • (ψ₀ : Fock3)⟫_ℂ).re := by
        rw [hφ_H0_apply g]
        change (⟪(U g).symm ψ₀.1, (U g).symm ((S.H 0).toPMap ψ₀)⟫_ℂ).re - S.E 0 = _
        rw [(U g).symm.inner_map_map, inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self,
          hψ₀_norm, one_pow, mul_one]
      have hD_le : (⟪(ψ₀ : Fock3), (S.H 0).toPMap ψ₀ - (S.E 0 : ℂ) • (ψ₀ : Fock3)⟫_ℂ).re ≤ 8 * ε_w := by
        rwa [← hr₀_eq']
      change S.toFiberFamily.qForm 0 (⟨(φ_g g).1, hHf_le_Qf (hdom_Hf 0 (φ_g g).2)⟩ : S.Qf) = _ at hq
      rw [hfeval] at hq
      unfold pfFiberFormOnHf at hq
      have hnorm0 : ∀ μ : Fin 3, ‖((0 : Vec3) μ : ℂ) • (φ_g g).1 - V_φ g μ‖ ^ 2 = ‖V_φ g μ‖ ^ 2 :=
        fun μ => by simp
      dsimp only [V_φ, qf] at hnorm0 ⊢
      simp_rw [hnorm0] at hq
      linarith
  -- Vanishing of octahedral averages of `⟨V⟩` and `⟨Φ(k_μ f)⟩`
  obtain ⟨hV_avg, hA_avg⟩ := partI_oct_avg_V_and_A_eq_zero hΛ S.hm hk₁ e ε
    ⟨ψ₀.1, hdom_Hf 0 ψ₀.2⟩ (fun g => hdom_Hf 0 (φ_g g).2) (fun g => (hamp_g g).1)
  -- Variational upper bounds `E(p ε) ≤ q_{p ε}(W_θ φ_g)` and `E(0) ≤ q_0(W_θ φ_g)`
  have hvar_all : ∀ (g : OctElem) (p θ : ℝ),
      S.E (p • ε).ofLp ≤
        (1 / (2 * S.m)) * (∑ μ : Fin 3,
          ‖((p * ε μ : ℝ) : ℂ) • φ_vec g - V_φ g μ -
            (θ : ℂ) • (A_φ g μ + ((2 * e * ε μ * S_val : ℝ) : ℂ) • φ_vec g)‖ ^ 2) +
          (qf g + θ * a_ω g + θ ^ 2 * ω_f) := fun g p θ =>
    partI_weyl_var_bound S hΛ hk₁ hk₁K hKΛ e ε hHf_le_Qf hform_Hf
      ⟨(φ_g g).1, hdom_Hf 0 (φ_g g).2⟩ (hφ_norm g) (hamp_g g).1 (hcr_ω g) p θ
  have hvar_0 : ∀ (g : OctElem) (θ : ℝ),
      S.E (0 : Vec3).ofLp ≤
        (1 / (2 * S.m)) * (∑ μ : Fin 3,
          ‖-V_φ g μ - (θ : ℂ) • (A_φ g μ + ((2 * e * ε μ * S_val : ℝ) : ℂ) • φ_vec g)‖ ^ 2) +
          (qf g + θ * a_ω g + θ ^ 2 * ω_f) := fun g θ => by
    have h := hvar_all g 0 θ
    simpa only [zero_smul, zero_mul, Complex.ofReal_zero, zero_sub] using h
  obtain ⟨L_avg, hQ_nn, hpoly_0, hpoly_p⟩ :=
    octahedral_coherent_boost_assembly (E := fun P : Vec3 => S.E P.ofLp)
      S.hm (by positivity : (0 : ℝ) ≤ 8 * ε_w) hε φ_vec hφ_norm
      V_φ A_φ qf a_ω ω_f hω_nn hq₀_le_g hV_avg hA_avg hvar_all hvar_0
  -- Bound `Q_avg ≤ Q_star + δ` using `sum_norm_fieldOp_sq_le` + `octahedral_Q_avg_le`
  set Q_avg : ℝ := ω_f + (1 / (2 * S.m)) *
    ((1 / 24 : ℝ) * (∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2) + 4 * e ^ 2 * S_val ^ 2)
  have hQ_le_star : Q_avg ≤ Q_star + δ := by
    have hA_avg_le : (1 / 24 : ℝ) * (∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2) ≤
        (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε S.hm hk₁ (K := K)‖ ^ 2) +
          2 * (partIa e S.m K + δA)) ^ 2 := by
      have hpt : ∀ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2 ≤
          (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε S.hm hk₁ (K := K)‖ ^ 2) +
            2 * (partIa e S.m K + δA)) ^ 2 := fun g => by
        have h1 := sum_norm_fieldOp_sq_le (fun μ => partITrialVecK μ ε S.hm hk₁ (K := K))
          (hφ_norm g) (hamp_g g).1
        have h2 := (hamp_g g).2
        refine h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset OctElem)) fun g _ => hpt g
      have hcard : (1 / 24 : ℝ) * ∑ _g : OctElem,
          (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε S.hm hk₁ (K := K)‖ ^ 2) +
            2 * (partIa e S.m K + δA)) ^ 2 =
          (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε S.hm hk₁ (K := K)‖ ^ 2) +
            2 * (partIa e S.m K + δA)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_octElem]; norm_num; ring
      calc (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ‖A_φ g μ‖ ^ 2
          ≤ (1 / 24 : ℝ) * ∑ _g : OctElem,
              (Real.sqrt (∑ μ : Fin 3, ‖partITrialVecK μ ε S.hm hk₁ (K := K)‖ ^ 2) +
                2 * (partIa e S.m K + δA)) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := hcard
    have hQ_le := octahedral_Q_avg_le S.hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hkf_le_N (by linarith) (by simpa [ω_f, S_val, div_eq_mul_inv, mul_comm] using hf_sum_S)
      (rfl : Q_avg = _) hA_avg_le
    rw [hQ_star_eq]
    have hdiff_le : (2 / S.m) * (Real.sqrt (partIN S.m K) * (partIa e S.m K + δA) + (partIa e S.m K + δA) ^ 2) -
        (2 / S.m) * (Real.sqrt (partIN S.m K) * partIa e S.m K + (partIa e S.m K) ^ 2) ≤ δ := by
      have hrew : (2 / S.m) * (Real.sqrt (partIN S.m K) * (partIa e S.m K + δA) + (partIa e S.m K + δA) ^ 2) -
          (2 / S.m) * (Real.sqrt (partIN S.m K) * partIa e S.m K + (partIa e S.m K) ^ 2) =
          (2 / S.m) * (Real.sqrt (partIN S.m K) + 2 * partIa e S.m K + δA) * δA := by ring
      rw [hrew]
      have h1 : (2 / S.m) * (Real.sqrt (partIN S.m K) + 2 * partIa e S.m K + δA) ≤ M_Q := by
        dsimp only [M_Q]
        have := S.hm
        gcongr
      have h2 : δA ≤ δ / M_Q := min_le_right _ _
      calc (2 / S.m) * (Real.sqrt (partIN S.m K) + 2 * partIa e S.m K + δA) * δA
          ≤ M_Q * δA := mul_le_mul_of_nonneg_right h1 hδA_pos.le
        _ ≤ M_Q * (δ / M_Q) := mul_le_mul_of_nonneg_left h2 hMQ_pos.le
        _ = δ := mul_div_cancel₀ δ hMQ_pos.ne'
    linarith
  have h8ε_le : 8 * ε_w ≤ δ := by
    have h1 : ε_w ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact ⟨8 * ε_w, L_avg, Q_avg, by positivity, h8ε_le, hQ_nn, hQ_le_star, hpoly_0, hpoly_p⟩

end AmplitudeAndAssembly

end PauliFierzUV.PaperII.PartI
