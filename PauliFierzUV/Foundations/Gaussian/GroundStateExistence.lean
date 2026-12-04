import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PauliFierzUV.Foundations.Gaussian.LatticeCompactness

/-!
# Unconditional Ground-State Existence for the Sharp-Cutoff Pauli–Fierz Fiber Hamiltonian

This module proves unconditional existence of a ground state for the 3D zero-total-momentum
Pauli–Fierz fiber Hamiltonian with sharp ultraviolet cutoff `Λ > 0`, for all `m > 0` and all
coupling constants `e : ℝ`, by passing to the continuum limit (`L → ∞`) of the finite-mode
momentum-lattice ground states constructed in `LatticePF.lean` and shown precompact in
`LatticeCompactness.lean`:

1. **Indicator projections, sharp coupling vector, and continuum fiber Hamiltonian**:
   - `ambientIndicatorCLM`, `transverseIndicatorCLM`, and `re_inner_dGamma_ambientIndicatorCLM`.
   - `sharpCouplingVec Λ hΛ μ : TransversePhotonSpace 3` and its `H_f`-form relative bound.
   - `sharpFiberForm Λ hΛ m hm e P` directly on `Q(H_f) ∩ ⨅_μ D(P_{f,μ})`, its closedness for all
     `e : ℝ`, and its Friedrichs self-adjoint realization `sharpFiberHamiltonian Λ hΛ m hm e P`.
2. **Transversality, ultraviolet support, and `H_f` form bound of embedded strong limits**:
   - Passing to the `L → ∞` strong limit `ψ₀` of embedded lattice ground states yields a unit
     transverse state `ψ₀_⊥ ∈ FockSpace (TransversePhotonSpace 3)` supported in `{‖k‖ ≤ Λ}`
     and lying in `Q(H_f)` with `q_{H_f}[ψ₀_⊥] ≤ lim Re ⟪ψ_j, H_f^{L_j} ψ_j⟫`.
3. **Lattice-to-continuum convergence and weak-limit velocity identification**:
   - Continuous transverse core away from `{0}` and `{‖k‖ = Λ}`, strong convergence of lattice
     couplings and low-momentum projections, identification `ψ₀_⊥ ∈ D(P_{f,μ})` with
     `(-P_{f,μ} - e Φ(u_μ)) ψ₀_⊥ = w_{⊥,μ}`, upper bound `q_0[ψ₀_⊥] ≤ E_*`, and low-momentum
     diamagnetic lower bound `E_* ‖φ‖² ≤ q_P[φ]` for all `P ∈ ℝ³`.
4. **High-momentum Fock factorization and full spectral lower bound**:
   - Commuting-projection form approximation, `fockProdEquiv` factorization into `{‖k‖ ≤ Λ}` and
     `{‖k‖ > Λ}`, piecewise-constant high-momentum approximation, and `E_* ≤ q_0.formInf`.
5. **Main existence theorems**:
   - `sharpFiberHamiltonian_exists_ground_state` and the polymorphic form-coincidence bridge
     `exists_ground_state_of_fiberForm_eq`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Real

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Indicator Projections, Sharp Coupling Vector, and Continuum Fiber Hamiltonian -/

section ContinuumFiberHamiltonian

/-- Every Euclidean sphere `{k : Vec3 | ‖k‖ = r}` has 3D Lebesgue measure zero. -/
lemma volume_sphere_zero (r : ℝ) : (volume : Measure Vec3) {k : Vec3 | ‖k‖ = r} = 0 := by
  by_cases hr : 0 ≤ r
  · have hset : {k : Vec3 | ‖k‖ = r} = Metric.closedBall (0 : Vec3) r \ Metric.ball (0 : Vec3) r := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
    rw [hset, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne]
    rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, tsub_self]
  · have hempty : {k : Vec3 | ‖k‖ = r} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hr (h ▸ norm_nonneg k)
    rw [hempty, measure_empty]

/-! #### Indicator Multiplication Projections on `AmbientPhotonSpace` and `TransversePhotonSpace 3` -/

private lemma memLp_indicator_ambient (s : Set Vec3) (hs : MeasurableSet s)
    (f : AmbientPhotonSpace) :
    MemLp (s.indicator (f : Vec3 → Vec3C)) 2 (volume : Measure Vec3) :=
  (Lp.memLp f).indicator hs.nullMeasurableSet

/-- Orthogonal multiplication projection `f ↦ 1_s f` on `AmbientPhotonSpace = L²(ℝ³; ℂ³)`. -/
def ambientIndicatorCLM (s : Set Vec3) (hs : MeasurableSet s) :
    AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace := by
  let lin : AmbientPhotonSpace →ₗ[ℂ] AmbientPhotonSpace :=
    { toFun := fun f => (memLp_indicator_ambient s hs f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_indicator_ambient s hs (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_ambient s hs f).toLp _)
            ((memLp_indicator_ambient s hs g).toLp _),
          (memLp_indicator_ambient s hs f).coeFn_toLp,
          (memLp_indicator_ambient s hs g).coeFn_toLp,
          Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4]
        by_cases hk : k ∈ s
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Set.indicator_of_mem hk, h5]
        · simp [hk]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_indicator_ambient s hs (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_ambient s hs f).toLp _),
          (memLp_indicator_ambient s hs f).coeFn_toLp,
          Lp.coeFn_smul c f] with k h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3]
        by_cases hk : k ∈ s
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, h4]
        · simp [hk] }
  refine lin.mkContinuous 1 fun f => ?_
  rw [one_mul]
  change ‖(memLp_indicator_ambient s hs f).toLp _‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (memLp_indicator_ambient s hs f).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_))
  by_cases hk : k ∈ s
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, norm_zero]; exact norm_nonneg _

lemma ambientIndicatorCLM_coeFn_ae (s : Set Vec3) (hs : MeasurableSet s)
    (f : AmbientPhotonSpace) :
    (ambientIndicatorCLM s hs f : Vec3 → Vec3C) =ᵐ[volume] s.indicator (f : Vec3 → Vec3C) :=
  (memLp_indicator_ambient s hs f).coeFn_toLp

lemma norm_ambientIndicatorCLM_le (s : Set Vec3) (hs : MeasurableSet s) :
    ‖ambientIndicatorCLM s hs‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  change ‖(memLp_indicator_ambient s hs f).toLp _‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (memLp_indicator_ambient s hs f).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_))
  by_cases hk : k ∈ s
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, norm_zero]; exact norm_nonneg _

lemma ambientIndicatorCLM_isSelfAdjoint (s : Set Vec3) (hs : MeasurableSet s) :
    IsSelfAdjoint (ambientIndicatorCLM s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ambientIndicatorCLM_coeFn_ae s hs f, ambientIndicatorCLM_coeFn_ae s hs g] with k h1 h2
  change ⟪ambientIndicatorCLM s hs f k, g k⟫_ℂ = ⟪f k, ambientIndicatorCLM s hs g k⟫_ℂ
  rw [h1, h2]
  by_cases hk : k ∈ s <;> simp [hk]

lemma ambientIndicatorCLM_idem (s : Set Vec3) (hs : MeasurableSet s) :
    (ambientIndicatorCLM s hs).comp (ambientIndicatorCLM s hs) = ambientIndicatorCLM s hs := by
  ext1 f; apply Lp.ext
  filter_upwards [ambientIndicatorCLM_coeFn_ae s hs (ambientIndicatorCLM s hs f),
    ambientIndicatorCLM_coeFn_ae s hs f] with k h1 h2
  change ambientIndicatorCLM s hs (ambientIndicatorCLM s hs f) k = ambientIndicatorCLM s hs f k
  rw [h1, h2]
  by_cases hk : k ∈ s <;> simp [hk, h2]

lemma ambientIndicatorCLM_compl (s : Set Vec3) (hs : MeasurableSet s) :
    ambientIndicatorCLM sᶜ hs.compl =
      ContinuousLinearMap.id ℂ AmbientPhotonSpace - ambientIndicatorCLM s hs := by
  ext1 f; apply Lp.ext
  filter_upwards [ambientIndicatorCLM_coeFn_ae sᶜ hs.compl f,
    Lp.coeFn_sub f (ambientIndicatorCLM s hs f),
    ambientIndicatorCLM_coeFn_ae s hs f] with k h1 h2 h3
  change ambientIndicatorCLM sᶜ hs.compl f k = (f - ambientIndicatorCLM s hs f) k
  rw [h1, h2, Pi.sub_apply, h3]
  by_cases hk : k ∈ s
  · have hnot : k ∉ sᶜ := fun h => h hk
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hk, sub_self]
  · have hmem : k ∈ sᶜ := hk
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hk, sub_zero]

/-- Orthogonal multiplication projection `f ↦ 1_s f` on `TransversePhotonSpace 3`. -/
def transverseIndicatorCLM (s : Set Vec3) (hs : MeasurableSet s) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 := by
  let toFun : TransversePhotonSpace 3 → TransversePhotonSpace 3 := fun f =>
    TransversePhotonSpace.mk (ambientIndicatorCLM s hs f.toLp) (by
      filter_upwards [ambientIndicatorCLM_coeFn_ae s hs f.toLp, f.ae_transverse] with k hk htr
      rw [hk]
      by_cases hks : k ∈ s
      · rw [Set.indicator_of_mem hks]; exact htr
      · rw [Set.indicator_of_notMem hks]; simp)
  let lin : TransversePhotonSpace 3 →ₗ[ℂ] TransversePhotonSpace 3 :=
    { toFun := toFun
      map_add' := fun f g => TransversePhotonSpace.ext (map_add (ambientIndicatorCLM s hs) f.toLp g.toLp)
      map_smul' := fun c f => TransversePhotonSpace.ext (map_smul (ambientIndicatorCLM s hs) c f.toLp) }
  refine lin.mkContinuous 1 fun f => ?_
  rw [one_mul, ← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp]
  change ‖ambientIndicatorCLM s hs f.toLp‖ ≤ ‖f.toLp‖
  calc ‖ambientIndicatorCLM s hs f.toLp‖
      ≤ ‖ambientIndicatorCLM s hs‖ * ‖f.toLp‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f.toLp‖ := mul_le_mul_of_nonneg_right (norm_ambientIndicatorCLM_le s hs) (norm_nonneg _)
    _ = ‖f.toLp‖ := one_mul _

lemma transverseIndicatorCLM_toLp (s : Set Vec3) (hs : MeasurableSet s)
    (f : TransversePhotonSpace 3) :
    (transverseIndicatorCLM s hs f).toLp = ambientIndicatorCLM s hs f.toLp := rfl

lemma transverseIndicatorCLM_coeFn_ae (s : Set Vec3) (hs : MeasurableSet s)
    (f : TransversePhotonSpace 3) :
    ((transverseIndicatorCLM s hs f).toLp : Vec3 → Vec3C) =ᵐ[volume]
      s.indicator (f.toLp : Vec3 → Vec3C) :=
  ambientIndicatorCLM_coeFn_ae s hs f.toLp

lemma norm_transverseIndicatorCLM_le (s : Set Vec3) (hs : MeasurableSet s) :
    ‖transverseIndicatorCLM s hs‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp,
    transverseIndicatorCLM_toLp]
  exact ((ambientIndicatorCLM s hs).le_opNorm f.toLp).trans
    ((mul_le_mul_of_nonneg_right (norm_ambientIndicatorCLM_le s hs) (norm_nonneg _)).trans
      (by rw [one_mul]))

lemma transverseIndicatorCLM_isSelfAdjoint (s : Set Vec3) (hs : MeasurableSet s) :
    IsSelfAdjoint (transverseIndicatorCLM s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [← TransversePhotonSpace.inner_toLp, ← TransversePhotonSpace.inner_toLp]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (ambientIndicatorCLM_isSelfAdjoint s hs) f.toLp g.toLp

lemma transverseIndicatorCLM_idem (s : Set Vec3) (hs : MeasurableSet s) :
    (transverseIndicatorCLM s hs).comp (transverseIndicatorCLM s hs) =
      transverseIndicatorCLM s hs := by
  ext1 f
  apply TransversePhotonSpace.ext
  exact congrArg (fun T : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace => T f.toLp)
    (ambientIndicatorCLM_idem s hs)

lemma incl_comp_transverseIndicatorCLM (s : Set Vec3) (hs : MeasurableSet s) :
    (TransversePhotonSpace.incl 3).toContinuousLinearMap.comp (transverseIndicatorCLM s hs) =
      (ambientIndicatorCLM s hs).comp (TransversePhotonSpace.incl 3).toContinuousLinearMap := by
  ext1 f; rfl

lemma transverseProjLp_comp_ambientIndicatorCLM (s : Set Vec3) (hs : MeasurableSet s) :
    (transverseProjLp 3).comp (ambientIndicatorCLM s hs) =
      (transverseIndicatorCLM s hs).comp (transverseProjLp 3) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseProjLp_coeFn_ae (ambientIndicatorCLM s hs f),
    ambientIndicatorCLM_coeFn_ae s hs f,
    transverseIndicatorCLM_coeFn_ae s hs (transverseProjLp 3 f),
    transverseProjLp_coeFn_ae f] with k h1 h2 h3 h4
  change (transverseProjLp 3 (ambientIndicatorCLM s hs f)).toLp k =
    (transverseIndicatorCLM s hs (transverseProjLp 3 f)).toLp k
  rw [h1, h2, h3]
  by_cases hk : k ∈ s
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, h4]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
    simp [transverseProjC]

/-- Reusable Parseval-frame collapse for any mode-diagonal real weight `w : latModes Λ L → ℝ`. -/
private lemma latTransverse_parseval_collapse (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψHf : (latHf Λ L).toPMap.domain) (w : latModes Λ L → ℝ) (n : latModes Λ L) :
    (∑ α : Fin 3, ∑ m : latModes Λ L, ∑ β : Fin 3,
      (if m = n then
        (w n : ℂ) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
      else 0) *
      ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
        annihilate (latTransverseVec Λ L m β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ).re =
    w n * ∑ γ : Fin 3,
      ‖annihilate (latTransverseVec Λ L n γ) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩‖ ^ 2 := by
  have hinner_vec : ∀ α β : Fin 3,
      ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
        vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ =
      ∑ γ : Fin 3,
        ((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) *
          ((transverseProj (latMom L n.1) (stdBasis β) γ : ℝ) : ℂ) := fun α β => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun γ _ => by simp [vecToComplex, mul_comm]
  have hm_only : ∀ α : Fin 3,
      ∑ m : latModes Λ L, ∑ β : Fin 3,
        (if m = n then
          (w n : ℂ) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
        else 0) *
        ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          annihilate (latTransverseVec Λ L m β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      (w n : ℂ) *
        ∑ β : Fin 3,
          (∑ γ : Fin 3,
            ((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) *
              ((transverseProj (latMom L n.1) (stdBasis β) γ : ℝ) : ℂ)) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := fun α => by
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, hinner_vec]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact (hnot (Finset.mem_univ n)).elim
  have hcollapse :
      ∑ α : Fin 3, ∑ m : latModes Λ L, ∑ β : Fin 3,
        (if m = n then
          (w n : ℂ) *
            ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
              vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
        else 0) *
        ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          annihilate (latTransverseVec Λ L m β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
      (w n : ℂ) *
        ∑ γ : Fin 3,
          ⟪annihilate (latTransverseVec Λ L n γ) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n γ) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := by
    simp_rw [hm_only, ← Finset.mul_sum]
    congr 1
    have hγ_eq : ∀ γ : Fin 3,
        ⟪annihilate (latTransverseVec Λ L n γ) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
          annihilate (latTransverseVec Λ L n γ) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ =
        ∑ α : Fin 3, ∑ β : Fin 3,
          (((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) *
            ((transverseProj (latMom L n.1) (stdBasis β) γ : ℝ) : ℂ)) *
          ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
            annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ := fun γ => by
      have htr := sum_transverseProj_smul_annihilate_latTransverseVec Λ hL ψHf n γ
      conv_lhs => rw [← htr]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
    simp_rw [hγ_eq]
    calc ∑ α : Fin 3, ∑ β : Fin 3,
            (∑ γ : Fin 3,
              ((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) *
                ((transverseProj (latMom L n.1) (stdBasis β) γ : ℝ) : ℂ)) *
            ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ
        = ∑ α : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
            (((transverseProj (latMom L n.1) (stdBasis α) γ : ℝ) : ℂ) *
              ((transverseProj (latMom L n.1) (stdBasis β) γ : ℝ) : ℂ)) *
            ⟪annihilate (latTransverseVec Λ L n α) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩,
              annihilate (latTransverseVec Λ L n β) ⟨ψHf.1, latHf_domain_le_createDomain Λ hL _ ψHf.2⟩⟫_ℂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ α : Fin 3, ∑ γ : Fin 3, ∑ β : Fin 3, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ γ : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3, _ := Finset.sum_comm
  rw [hcollapse, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun γ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- Exact Parseval-frame formula for `Re ⟪Γ(ι_L) ψ, dΓ(1_E) Γ(ι_L) ψ⟫ = ∫_E ∑_γ ‖F_L(k, γ)‖² dk`. -/
theorem re_inner_dGamma_ambientIndicatorCLM (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (E : Set Vec3) (hE : MeasurableSet E) (ψHf : (latHf Λ L).toPMap.domain) :
    (⟪secondQuantIsometry (latEmbed Λ hL) ψHf.1,
        (dGamma (SelfAdjointOperator.ofCLM (ambientIndicatorCLM E hE)
          (ambientIndicatorCLM_isSelfAdjoint E hE))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψHf.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL (ambientIndicatorCLM E hE)
              (ambientIndicatorCLM_isSelfAdjoint E hE) ψHf.2⟩⟫_ℂ).re =
      ∫ k in E, ∑ γ : Fin 3, ‖latAnnField Λ hL ψHf k γ‖ ^ 2 := by
  rw [inner_secondQuantIsometry_dGamma_ofCLM hL (ambientIndicatorCLM E hE)
    (ambientIndicatorCLM_isSelfAdjoint E hE) ψHf, setIntegral_sum_norm_sq_latAnnField Λ hL ψHf hE]
  have hQ_inner : ∀ (n m : latModes Λ L) (α β : Fin 3),
      ⟪latEmbed Λ hL (latTransverseVec Λ L n α),
        ambientIndicatorCLM E hE (latEmbed Λ hL (latTransverseVec Λ L m β))⟫_ℂ =
      if m = n then
        (((volume : Measure Vec3).real (E ∩ latCube L n.1) * (latCubeScale L) ^ 2 : ℝ) : ℂ) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
      else 0 := fun n m α β => by
    rw [L2.inner_def]
    have hemb_n : latEmbed Λ hL (latTransverseVec Λ L n α) =
        indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))) :=
      latEmbed_apply_latModeVec Λ hL n _
    have hemb_m : latEmbed Λ hL (latTransverseVec Λ L m β) =
        indicatorConstLp 2 (measurableSet_latCube L m.1) (volume_latCube_ne_top hL m.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))) :=
      latEmbed_apply_latModeVec Λ hL m _
    have hL_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L n.1) (hμs := volume_latCube_ne_top hL n.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)))
    have hR_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L m.1) (hμs := volume_latCube_ne_top hL m.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)))
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hint : ∫ k : Vec3,
            ⟪(latEmbed Λ hL (latTransverseVec Λ L m α)) k,
              (ambientIndicatorCLM E hE (latEmbed Λ hL (latTransverseVec Λ L m β))) k⟫_ℂ =
          ∫ k : Vec3, (E ∩ latCube L m.1).indicator
            (fun _ => ((latCubeScale L : ℂ) ^ 2) *
              ⟪vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis α)),
                vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))⟫_ℂ) k := by
        refine integral_congr_ae ?_
        filter_upwards [hemb_n ▸ hL_ae,
          ambientIndicatorCLM_coeFn_ae E hE (latEmbed Λ hL (latTransverseVec Λ L m β)),
          hemb_m ▸ hR_ae] with k hkn hE_ae hkm
        rw [hE_ae, hkn]
        by_cases hk : k ∈ E ∩ latCube L m.1
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk.1, hkm,
            Set.indicator_of_mem hk.2, Set.indicator_of_mem hk.2,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          ring
        · rw [Set.indicator_of_notMem hk]
          by_cases hkE : k ∈ E
          · have hkC : k ∉ latCube L m.1 := fun hC => hk ⟨hkE, hC⟩
            simp [hkE, hkC]
          · simp [hkE]
      rw [hint, integral_indicator (hE.inter (measurableSet_latCube L m.1)), setIntegral_const,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    · rw [ite_eq_right_iff.mpr fun h => (hmn h).elim]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hemb_n ▸ hL_ae,
        ambientIndicatorCLM_coeFn_ae E hE (latEmbed Λ hL (latTransverseVec Λ L m β)),
        hemb_m ▸ hR_ae] with k hkn hE_ae hkm
      change ⟪(latEmbed Λ hL (latTransverseVec Λ L n α)) k,
        (ambientIndicatorCLM E hE (latEmbed Λ hL (latTransverseVec Λ L m β))) k⟫_ℂ = 0
      rw [hE_ae, hkn]
      by_cases hkC : k ∈ latCube L n.1
      · by_cases hkE : k ∈ E
        · have hnot : k ∉ latCube L m.1 :=
            Set.disjoint_left.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkC
          rw [Set.indicator_of_mem hkE, hkm, Set.indicator_of_notMem hnot, inner_zero_right]
        · rw [Set.indicator_of_notMem hkE, inner_zero_right]
      · rw [Set.indicator_of_notMem hkC, inner_zero_left]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hQ_inner]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [latTransverse_parseval_collapse Λ hL ψHf
    (fun m => (volume : Measure Vec3).real (E ∩ latCube L m.1) * (latCubeScale L) ^ 2) n,
    mul_assoc]

/-! #### Sharp-Cutoff Continuum Coupling Vector `sharpCouplingVec` -/

/-- Pointwise sharp-cutoff 3D coupling function `1_{0 < ‖k‖ ≤ Λ} (2 (2π)³ ‖k‖)^{-1/2} P_⊥(k) e_μ`. -/
def sharpCouplingFun (Λ : ℝ) (μ : Fin 3) (k : Vec3) : Vec3C :=
  if 0 < ‖k‖ ∧ ‖k‖ ≤ Λ then
    (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
      vecToComplex 3 (transverseProj k (stdBasis μ))
  else 0

lemma sharpCouplingFun_eq_transverseProjC (Λ : ℝ) (μ : Fin 3) (k : Vec3) :
    sharpCouplingFun Λ μ k =
      if 0 < ‖k‖ ∧ ‖k‖ ≤ Λ then
        (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
          transverseProjC k (vecToComplex 3 (stdBasis μ))
      else 0 := by
  unfold sharpCouplingFun
  rw [vecToComplex_transverseProj]

lemma measurable_sharpCouplingFun (Λ : ℝ) (μ : Fin 3) :
    Measurable (sharpCouplingFun Λ μ) := by
  have hcond : MeasurableSet {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ ≤ Λ} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have h1 : Measurable fun k : Vec3 =>
      (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.comp (continuous_const.mul continuous_norm).measurable).inv)
  have h2 : Measurable fun k : Vec3 => transverseProjC k (vecToComplex 3 (stdBasis μ)) :=
    (measurable_transverseProjC 3).comp (measurable_id.prodMk measurable_const)
  have heq : sharpCouplingFun Λ μ = fun k =>
      if k ∈ {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ ≤ Λ} then
        (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
          transverseProjC k (vecToComplex 3 (stdBasis μ))
      else 0 := funext fun k => sharpCouplingFun_eq_transverseProjC Λ μ k
  rw [heq]
  exact Measurable.ite hcond (h1.smul h2) measurable_const

lemma norm_sharpCouplingFun_le (Λ : ℝ) (μ : Fin 3) (k : Vec3) :
    ‖sharpCouplingFun Λ μ k‖ ≤
      if 0 < ‖k‖ ∧ ‖k‖ ≤ Λ then (Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ else 0 := by
  rw [sharpCouplingFun_eq_transverseProjC]
  split_ifs with h
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have htr : ‖transverseProjC k (vecToComplex 3 (stdBasis μ))‖ ≤ 1 := by
      refine (norm_transverseProjC_le k _).trans ?_
      have hsq : ‖vecToComplex 3 (stdBasis μ)‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vecToComplex_stdBasis]; simp
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    exact (mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      (by rw [mul_one])
  · simp

lemma memLp_sharpCouplingFun {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    MemLp (sharpCouplingFun Λ μ) 2 (volume : Measure Vec3) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_sharpCouplingFun Λ μ).aestronglyMeasurable]
  have ⟨hint_box, _⟩ := integrableOn_inv_norm_closedBox hΛ
  have hmeas_box : MeasurableSet (closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ)) :=
    (isClosed_Icc_pi_closedBox (fun _ => -Λ) (fun _ => Λ)).measurableSet
  have hint_dom : Integrable (fun k : Vec3 =>
      (closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ)).indicator
        (fun k => (2 * (2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹) k) volume := by
    rw [integrable_indicator_iff hmeas_box]
    exact hint_box.const_mul (2 * (2 * Real.pi) ^ 3)⁻¹
  refine hint_dom.mono'
    ((measurable_sharpCouplingFun Λ μ).aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hbd := norm_sharpCouplingFun_le Λ μ k
  by_cases hk : 0 < ‖k‖ ∧ ‖k‖ ≤ Λ
  · simp only [hk.1, hk.2, and_self, ↓reduceIte] at hbd
    have hbox : k ∈ closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ) := fun ν =>
      abs_le.mp ((PiLp.norm_apply_le k ν).trans hk.2)
    rw [Set.indicator_of_mem hbox]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mpr hbd
    rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv] at hsq
    exact hsq
  · simp only [hk, ↓reduceIte] at hbd
    have h0 : ‖sharpCouplingFun Λ μ k‖ = 0 := le_antisymm hbd (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) k
where
  isClosed_Icc_pi_closedBox (a b : Fin 3 → ℝ) : IsClosed (closedBox a b) := by
    have heq : closedBox a b = (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
        Set.univ.pi (fun μ => Set.Icc (a μ) (b μ)) := by
      ext k; simp [closedBox, Set.mem_Icc, Pi.le_def, forall_and]
    rw [heq]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))

/-- Sharp-cutoff continuum coupling vector `u_{Λ,μ} ∈ TransversePhotonSpace 3`. -/
def sharpCouplingVec {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) : TransversePhotonSpace 3 :=
  TransversePhotonSpace.mk
    ((memLp_sharpCouplingFun hΛ μ).toLp (sharpCouplingFun Λ μ))
    (by
      filter_upwards [(memLp_sharpCouplingFun hΛ μ).coeFn_toLp] with k hk
      rw [hk, sharpCouplingFun_eq_transverseProjC]
      split_ifs
      · have hpull : ∑ ν : Fin 3, (k ν : ℂ) *
            ((((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
              transverseProjC k (vecToComplex 3 (stdBasis μ))) ν =
            (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) *
              ∑ ν : Fin 3, (k ν : ℂ) * transverseProjC k (vecToComplex 3 (stdBasis μ)) ν := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, transverseProjC_ortho, mul_zero]
      · simp)

lemma sharpCouplingVec_coeFn_ae {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    ((sharpCouplingVec hΛ μ).toLp : Vec3 → Vec3C) =ᵐ[volume] sharpCouplingFun Λ μ :=
  (memLp_sharpCouplingFun hΛ μ).coeFn_toLp

/-- Auxiliary `ω^{-1/2}`-weighted sharp coupling function proving `Q(H_f) ≤ createDomain u_{Λ,μ}`. -/
private def sharpCouplingWeightFun (Λ : ℝ) (μ : Fin 3) (k : Vec3) : Vec3C :=
  if 0 < ‖k‖ ∧ ‖k‖ ≤ Λ then
    (((Real.sqrt (2 * (2 * Real.pi) ^ 3) * ‖k‖)⁻¹ : ℝ) : ℂ) •
      transverseProjC k (vecToComplex 3 (stdBasis μ))
  else 0

private lemma memLp_sharpCouplingWeightFun {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    MemLp (sharpCouplingWeightFun Λ μ) 2 (volume : Measure Vec3) := by
  have hcond : MeasurableSet {k : Vec3 | 0 < ‖k‖ ∧ ‖k‖ ≤ Λ} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeas : Measurable (sharpCouplingWeightFun Λ μ) := by
    have h1 : Measurable fun k : Vec3 =>
        (((Real.sqrt (2 * (2 * Real.pi) ^ 3) * ‖k‖)⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.inv)
    have h2 : Measurable fun k : Vec3 => transverseProjC k (vecToComplex 3 (stdBasis μ)) :=
      (measurable_transverseProjC 3).comp (measurable_id.prodMk measurable_const)
    exact Measurable.ite hcond (h1.smul h2) measurable_const
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have ⟨hint_box, _⟩ := integrableOn_inv_norm_sq_closedBox hΛ
  have hmeas_box : MeasurableSet (closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ)) := by
    have heq : closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ) =
        (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
          Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Λ) Λ) := by
      ext k; simp [closedBox, Set.mem_Icc, Pi.le_def, forall_and]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have hint_dom : Integrable (fun k : Vec3 =>
      (closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ)).indicator
        (fun k => (2 * (2 * Real.pi) ^ 3)⁻¹ * (‖k‖ ^ 2)⁻¹) k) volume := by
    rw [integrable_indicator_iff hmeas_box]
    exact hint_box.const_mul (2 * (2 * Real.pi) ^ 3)⁻¹
  refine hint_dom.mono' (hmeas.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold sharpCouplingWeightFun
  by_cases hk : 0 < ‖k‖ ∧ ‖k‖ ≤ Λ
  · simp only [hk.1, hk.2, and_self, ↓reduceIte]
    have hbox : k ∈ closedBox (fun _ : Fin 3 => -Λ) (fun _ : Fin 3 => Λ) := fun ν =>
      abs_le.mp ((PiLp.norm_apply_le k ν).trans hk.2)
    rw [Set.indicator_of_mem hbox, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
    have htr : ‖transverseProjC k (vecToComplex 3 (stdBasis μ))‖ ^ 2 ≤ 1 := by
      have h1 : ‖transverseProjC k (vecToComplex 3 (stdBasis μ))‖ ≤ 1 := by
        refine (norm_transverseProjC_le k _).trans ?_
        have hsq : ‖vecToComplex 3 (stdBasis μ)‖ ^ 2 = 1 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vecToComplex_stdBasis]; simp
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h1 |>.trans (by norm_num)
    have hcoeff : ((Real.sqrt (2 * (2 * Real.pi) ^ 3) * ‖k‖)⁻¹) ^ 2 =
        (2 * (2 * Real.pi) ^ 3)⁻¹ * (‖k‖ ^ 2)⁻¹ := by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity), mul_inv]
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans (by rw [mul_one])
  · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) k

/-- One-particle `ω`-relative inner-product bound for `sharpCouplingVec hΛ μ`. -/
lemma sharpCouplingVec_inner_sq_le {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : (photonEnergyOp 3).toPMap.domain,
        ‖⟪sharpCouplingVec hΛ μ, (x : TransversePhotonSpace 3)⟫_ℂ‖ ^ 2 ≤
          C ^ 2 * (⟪(x : TransversePhotonSpace 3), (photonEnergyOp 3).toPMap x⟫_ℂ).re := by
  let g : AmbientPhotonSpace := (memLp_sharpCouplingWeightFun hΛ μ).toLp (sharpCouplingWeightFun Λ μ)
  refine ⟨‖g‖, norm_nonneg g, fun x => ?_⟩
  have hfg : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖(sharpCouplingVec hΛ μ).toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g k‖ := by
    filter_upwards [sharpCouplingVec_coeFn_ae hΛ μ,
      (memLp_sharpCouplingWeightFun hΛ μ).coeFn_toLp] with k hf hg
    rw [hf, hg, sharpCouplingFun_eq_transverseProjC, sharpCouplingWeightFun]
    split_ifs with hk
    · rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsq : Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖) =
          Real.sqrt (2 * (2 * Real.pi) ^ 3) * Real.sqrt ‖k‖ :=
        Real.sqrt_mul (by positivity) ‖k‖
      have hs1 : 0 < Real.sqrt (2 * (2 * Real.pi) ^ 3) := Real.sqrt_pos.mpr (by positivity)
      have hs2 : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.mpr hk.1
      rw [hsq, mul_inv]
      have heq : Real.sqrt ‖k‖ * (Real.sqrt (2 * (2 * Real.pi) ^ 3) * ‖k‖)⁻¹ =
          (Real.sqrt (2 * (2 * Real.pi) ^ 3))⁻¹ * (Real.sqrt ‖k‖)⁻¹ := by
        have h2 : ‖k‖ = Real.sqrt ‖k‖ * Real.sqrt ‖k‖ := (Real.mul_self_sqrt hk.1.le).symm
        conv_lhs => rw [h2]
        field_simp [hs1.ne', hs2.ne']
        rw [Real.sqrt_sq hs2.le]
      rw [heq]
    · simp
  exact multOp_inner_sq_le (volume : Measure Vec3) Vec3C continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k) (sharpCouplingVec hΛ μ).toLp g hfg ⟨x.1.toLp, x.2⟩

/-- Explicit `ω`-relative constant for `sharpCouplingVec hΛ μ`. -/
def sharpCouplingRelConst {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) : ℝ :=
  Classical.choose (sharpCouplingVec_inner_sq_le hΛ μ)

lemma sharpCouplingRelConst_nonneg {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    0 ≤ sharpCouplingRelConst hΛ μ :=
  (Classical.choose_spec (sharpCouplingVec_inner_sq_le hΛ μ)).1

lemma sharpCouplingVec_inner_sq_le_const {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (x : (photonEnergyOp 3).toPMap.domain) :
    ‖⟪sharpCouplingVec hΛ μ, (x : TransversePhotonSpace 3)⟫_ℂ‖ ^ 2 ≤
      (sharpCouplingRelConst hΛ μ) ^ 2 *
        (⟪(x : TransversePhotonSpace 3), (photonEnergyOp 3).toPMap x⟫_ℂ).re :=
  (Classical.choose_spec (sharpCouplingVec_inner_sq_le hΛ μ)).2 x

lemma Hf_form_domain_le_createDomain {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    ((Hf 3).form (Hf_bddBelow 3)).domain ≤ createDomain (sharpCouplingVec hΛ μ) :=
  dGamma_form_domain_le_createDomain (photonEnergyOp 3)
    (photonEnergyOp_isSemiboundedBelow_zero 3) (sharpCouplingVec hΛ μ)
    (sharpCouplingVec_inner_sq_le_const hΛ μ)

lemma norm_fieldOp_sharpCoupling_sq_le {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    ‖fieldOp (sharpCouplingVec hΛ μ) ⟨ψ.1, Hf_form_domain_le_createDomain hΛ μ ψ.2⟩‖ ^ 2 ≤
      4 * (sharpCouplingRelConst hΛ μ) ^ 2 * ((Hf 3).form (Hf_bddBelow 3)).eval ψ +
        2 * ‖sharpCouplingVec hΛ μ‖ ^ 2 * ‖ψ.1‖ ^ 2 :=
  norm_fieldOp_sq_le_dGamma_form (photonEnergyOp 3)
    (photonEnergyOp_isSemiboundedBelow_zero 3) (sharpCouplingVec hΛ μ)
    (sharpCouplingVec_inner_sq_le_const hΛ μ) ψ

/-! #### Sharp-Cutoff Continuum Fiber Quadratic Form and Self-Adjoint Hamiltonian -/

/-- Natural form domain `Q(H_f) ∩ ⨅_μ D(P_{f,μ})` of the continuum sharp-cutoff fiber Hamiltonian. -/
def sharpFiberDomain : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
  ((Hf 3).form (Hf_bddBelow 3)).domain ⊓ ⨅ μ : Fin 3, (Pf 3 μ).toPMap.domain

lemma sharpFiberDomain_le_Hf_form :
    sharpFiberDomain ≤ ((Hf 3).form (Hf_bddBelow 3)).domain := inf_le_left

lemma sharpFiberDomain_le_Pf (μ : Fin 3) :
    sharpFiberDomain ≤ (Pf 3 μ).toPMap.domain :=
  inf_le_right.trans (iInf_le _ μ)

lemma sharpFiberDomain_le_createDomain {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    sharpFiberDomain ≤ createDomain (sharpCouplingVec hΛ μ) :=
  sharpFiberDomain_le_Hf_form.trans (Hf_form_domain_le_createDomain hΛ μ)

lemma sharpFiberDomain_le_fieldOpDomain {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    sharpFiberDomain ≤ (fieldOp (sharpCouplingVec hΛ μ)).domain :=
  sharpFiberDomain_le_createDomain hΛ μ

/-- Continuum kinetic velocity linear map `ψ ↦ P_μ ψ - P_{f,μ} ψ - e Φ(u_{Λ,μ}) ψ` on
`sharpFiberDomain`. -/
def contVel {Λ : ℝ} (hΛ : 0 < Λ) (e : ℝ) (P : Vec3) (μ : Fin 3) :
    sharpFiberDomain →ₗ[ℂ] FockSpace (TransversePhotonSpace 3) where
  toFun ψ :=
    (P μ : ℂ) • ψ.1 -
      (Pf 3 μ).toPMap ⟨ψ.1, sharpFiberDomain_le_Pf μ ψ.2⟩ -
      (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ ψ.2⟩
  map_add' ψ φ := by
    have hPf : (Pf 3 μ).toPMap ⟨(ψ + φ).1, sharpFiberDomain_le_Pf μ (ψ + φ).2⟩ =
        (Pf 3 μ).toPMap ⟨ψ.1, sharpFiberDomain_le_Pf μ ψ.2⟩ +
          (Pf 3 μ).toPMap ⟨φ.1, sharpFiberDomain_le_Pf μ φ.2⟩ :=
      (Pf 3 μ).toPMap.map_add ⟨ψ.1, sharpFiberDomain_le_Pf μ ψ.2⟩ ⟨φ.1, sharpFiberDomain_le_Pf μ φ.2⟩
    have hA : fieldOp (sharpCouplingVec hΛ μ) ⟨(ψ + φ).1, sharpFiberDomain_le_fieldOpDomain hΛ μ (ψ + φ).2⟩ =
        fieldOp (sharpCouplingVec hΛ μ) ⟨ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ ψ.2⟩ +
          fieldOp (sharpCouplingVec hΛ μ) ⟨φ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ φ.2⟩ :=
      (fieldOp (sharpCouplingVec hΛ μ)).map_add ⟨ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ ψ.2⟩
        ⟨φ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ φ.2⟩
    dsimp only
    rw [hPf, hA, Submodule.coe_add, smul_add, smul_add]
    abel
  map_smul' c ψ := by
    have hPf : (Pf 3 μ).toPMap ⟨(c • ψ).1, sharpFiberDomain_le_Pf μ (c • ψ).2⟩ =
        c • (Pf 3 μ).toPMap ⟨ψ.1, sharpFiberDomain_le_Pf μ ψ.2⟩ :=
      (Pf 3 μ).toPMap.map_smul c ⟨ψ.1, sharpFiberDomain_le_Pf μ ψ.2⟩
    have hA : fieldOp (sharpCouplingVec hΛ μ) ⟨(c • ψ).1, sharpFiberDomain_le_fieldOpDomain hΛ μ (c • ψ).2⟩ =
        c • fieldOp (sharpCouplingVec hΛ μ) ⟨ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ ψ.2⟩ :=
      (fieldOp (sharpCouplingVec hΛ μ)).map_smul c ⟨ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ ψ.2⟩
    dsimp only [RingHom.id_apply]
    rw [hPf, hA, Submodule.coe_smul_of_tower, smul_sub, smul_sub,
      smul_comm c (P μ : ℂ), smul_comm c (e : ℂ)]

lemma Hf_form_eval_nonneg (ψ : ((Hf 3).form (Hf_bddBelow 3)).domain) :
    0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval ψ := by
  have h0 : (Hf 3).toPMap.IsSemiboundedBelow 0 := Hf_isSemiboundedBelow_zero 3
  have hcore := (Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)
  obtain ⟨γ, hγ⟩ := ((Hf 3).form (Hf_bddBelow 3)).exists_coerciveShift
  have hmem := (hcore.2 γ hγ) (⟨ψ⟩ : SemiboundedForm.FormSpace _ γ hγ)
  obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  have htend_H : Tendsto (fun n => (z n).val.1) atTop (𝓝 ψ.1) :=
    ((SemiboundedForm.FormSpace.toHilbert _ γ hγ).continuous.tendsto ⟨ψ⟩).comp hz_lim
  have htend_eval : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval (z n).val)
      atTop (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval ψ)) := by
    have h1 := (hz_lim.norm.pow 2).sub ((htend_H.norm.pow 2).const_mul γ)
    have hpt : ∀ n, ‖z n‖ ^ 2 - γ * ‖(z n).val.1‖ ^ 2 = ((Hf 3).form (Hf_bddBelow 3)).eval (z n).val := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    have hpt0 : ‖(⟨ψ⟩ : SemiboundedForm.FormSpace _ γ hγ)‖ ^ 2 - γ * ‖ψ.1‖ ^ 2 =
        ((Hf 3).form (Hf_bddBelow 3)).eval ψ := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    rw [hpt0] at h1
    exact h1.congr hpt
  have hnn : ∀ n, 0 ≤ ((Hf 3).form (Hf_bddBelow 3)).eval (z n).val := fun n => by
    have heq_sub : (z n).val = ⟨(z n).val.1, hcore.le_domain (hz_mem n)⟩ := rfl
    rw [heq_sub, (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨(z n).val.1, hz_mem n⟩]
    simpa using h0.2 ⟨(z n).val.1, hz_mem n⟩
  exact ge_of_tendsto htend_eval (Eventually.of_forall hnn)

/-- Nonnegative closed quadratic form of the 3D sharp-cutoff Pauli–Fierz fiber Hamiltonian:
`q_P[ψ] = q_{H_f}[ψ] + (1 / (2 m)) ∑_μ ‖(P_μ - P_{f,μ} - e Φ(u_{Λ,μ})) ψ‖²`
on `sharpFiberDomain = Q(H_f) ∩ ⨅_μ D(P_{f,μ})`. -/
def sharpFiberForm {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) :
    SemiboundedForm (FockSpace (TransversePhotonSpace 3)) where
  domain := sharpFiberDomain
  toSesq :=
    { toFun := fun φ =>
        { toFun := fun ψ =>
            ((Hf 3).form (Hf_bddBelow 3)).toSesq
              ⟨φ.1, sharpFiberDomain_le_Hf_form φ.2⟩ ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩ +
            (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ μ : Fin 3, ⟪contVel hΛ e P μ φ, contVel hΛ e P μ ψ⟫_ℂ
          map_add' := fun ψ₁ ψ₂ => by
            have hsub : (⟨(ψ₁ + ψ₂).1, sharpFiberDomain_le_Hf_form (ψ₁ + ψ₂).2⟩ :
                ((Hf 3).form (Hf_bddBelow 3)).domain) =
                ⟨ψ₁.1, sharpFiberDomain_le_Hf_form ψ₁.2⟩ +
                  ⟨ψ₂.1, sharpFiberDomain_le_Hf_form ψ₂.2⟩ := rfl
            simp only [map_add, inner_add_right, Finset.sum_add_distrib, mul_add]
            rw [hsub, map_add]; ring
          map_smul' := fun c ψ => by
            have hsub : (⟨(c • ψ).1, sharpFiberDomain_le_Hf_form (c • ψ).2⟩ :
                ((Hf 3).form (Hf_bddBelow 3)).domain) =
                c • ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩ := rfl
            simp only [RingHom.id_apply, map_smul, inner_smul_right, ← Finset.mul_sum]
            rw [hsub, map_smul, smul_eq_mul]; ring }
      map_add' := fun φ₁ φ₂ => by
        ext ψ
        have hsub : (⟨(φ₁ + φ₂).1, sharpFiberDomain_le_Hf_form (φ₁ + φ₂).2⟩ :
            ((Hf 3).form (Hf_bddBelow 3)).domain) =
            ⟨φ₁.1, sharpFiberDomain_le_Hf_form φ₁.2⟩ +
              ⟨φ₂.1, sharpFiberDomain_le_Hf_form φ₂.2⟩ := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          inner_add_left, Finset.sum_add_distrib, mul_add]
        rw [hsub, map_add, LinearMap.add_apply]; ring
      map_smul' := fun c φ => by
        ext ψ
        have hsub : (⟨(c • φ).1, sharpFiberDomain_le_Hf_form (c • φ).2⟩ :
            ((Hf 3).form (Hf_bddBelow 3)).domain) =
            c • ⟨φ.1, sharpFiberDomain_le_Hf_form φ.2⟩ := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          map_smul, inner_smul_left, ← Finset.mul_sum]
        rw [hsub, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; ring }
  isHermitian := fun φ ψ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, Complex.conj_ofReal, map_sum,
      inner_conj_symm, ((Hf 3).form (Hf_bddBelow 3)).isHermitian]
  bddBelow := ⟨0, fun ψ => by
    change 0 * ‖ψ.1‖ ^ 2 ≤
      (((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩
          ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩ +
        (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ μ : Fin 3, ⟪contVel hΛ e P μ ψ, contVel hΛ e P μ ψ⟫_ℂ).re
    rw [zero_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 := Hf_form_eval_nonneg ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩
    have h2 : 0 ≤ ∑ μ : Fin 3, (⟪contVel hΛ e P μ ψ, contVel hΛ e P μ ψ⟫_ℂ).re :=
      Finset.sum_nonneg fun μ _ => by
        rw [show (⟪contVel hΛ e P μ ψ, contVel hΛ e P μ ψ⟫_ℂ).re = ‖contVel hΛ e P μ ψ‖ ^ 2 from
          inner_self_eq_norm_sq (𝕜 := ℂ) _]
        exact sq_nonneg _
    exact add_nonneg h1 (mul_nonneg (by positivity) h2)⟩

lemma sharpFiberForm_eval {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3)
    (ψ : (sharpFiberForm hΛ hm e P).domain) :
    (sharpFiberForm hΛ hm e P).eval ψ =
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩ +
        (2 * m)⁻¹ * ∑ μ : Fin 3, ‖contVel hΛ e P μ ψ‖ ^ 2 := by
  change (((Hf 3).form (Hf_bddBelow 3)).toSesq ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩
      ⟨ψ.1, sharpFiberDomain_le_Hf_form ψ.2⟩ +
    (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ μ : Fin 3, ⟪contVel hΛ e P μ ψ, contVel hΛ e P μ ψ⟫_ℂ).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  congr 2
  exact Finset.sum_congr rfl fun μ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma sharpFiberForm_eval_nonneg {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3)
    (ψ : (sharpFiberForm hΛ hm e P).domain) :
    0 ≤ (sharpFiberForm hΛ hm e P).eval ψ := by
  rw [sharpFiberForm_eval]
  exact add_nonneg (Hf_form_eval_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma sharpFiberForm_cauchy_Hf {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3)
    (hγ_q : (sharpFiberForm hΛ hm e P).IsCoerciveShift 1)
    (u : ℕ → SemiboundedForm.FormSpace (sharpFiberForm hΛ hm e P) 1 hγ_q) (hu : CauchySeq u) :
    ∃ (ψ : FockSpace (TransversePhotonSpace 3)) (hψ_Hf : ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain),
      Tendsto (fun n => (u n).val.1) atTop (𝓝 ψ) ∧
      Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩)
        atTop (𝓝 0) ∧
      ∀ μ : Fin 3,
        Tendsto (fun n => fieldOp (sharpCouplingVec hΛ μ)
            ⟨(u n).val.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (u n).val.2⟩)
          atTop (𝓝 (fieldOp (sharpCouplingVec hΛ μ)
            ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩)) := by
  have hγ_Hf : ((Hf 3).form (Hf_bddBelow 3)).IsCoerciveShift 1 := fun ψ => by
    have := Hf_form_eval_nonneg ψ; linarith
  have : CompleteSpace (SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1 hγ_Hf) :=
    ((Hf 3).form_isClosed (Hf_bddBelow 3)).completeSpace hγ_Hf
  let uHf : ℕ → SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1 hγ_Hf := fun n =>
    ⟨⟨(u n).val.1, sharpFiberDomain_le_Hf_form (u n).val.2⟩⟩
  have huHf_cauchy : CauchySeq uHf := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    have hlt := hN j hj k hk
    rw [dist_eq_norm] at hlt ⊢
    have hle : ‖uHf j - uHf k‖ ^ 2 ≤ ‖u j - u k‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
      have hev := sharpFiberForm_eval hΛ hm e P ((u j - u k).val)
      have hnn : 0 ≤ (2 * m)⁻¹ * ∑ μ : Fin 3, ‖contVel hΛ e P μ (u j - u k).val‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsub_eq : (uHf j - uHf k).val = ⟨(u j - u k).val.1, sharpFiberDomain_le_Hf_form (u j - u k).val.2⟩ := rfl
      rw [hsub_eq, hev]
      dsimp only
      linarith
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle).trans_lt hlt
  obtain ⟨zHf, hzHf⟩ := cauchySeq_tendsto_of_complete huHf_cauchy
  set ψ : FockSpace (TransversePhotonSpace 3) := zHf.val.1
  have hψ_Hf : ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain := zHf.val.2
  have hu_H : Tendsto (fun n => (u n).val.1) atTop (𝓝 ψ) :=
    ((SemiboundedForm.FormSpace.toHilbert _ 1 hγ_Hf).continuous.tendsto zHf).comp hzHf
  have hu_Hf_eval : Tendsto (fun n => ((Hf 3).form (Hf_bddBelow 3)).eval
      ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩)
      atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun n => ‖uHf n - zHf‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hzHf).pow 2
    refine squeeze_zero (fun n => Hf_form_eval_nonneg _) (fun n => ?_) hdist0
    rw [SemiboundedForm.FormSpace.norm_sq_eq]
    have hsub_eq : (uHf n - zHf).val =
        ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩ := rfl
    rw [hsub_eq]
    have hnn : 0 ≤ 1 * ‖(u n).val.1 - ψ‖ ^ 2 := by positivity
    linarith
  refine ⟨ψ, hψ_Hf, hu_H, hu_Hf_eval, fun μ => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n =>
      ‖fieldOp (sharpCouplingVec hΛ μ) ⟨(u n).val.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (u n).val.2⟩ -
        fieldOp (sharpCouplingVec hΛ μ) ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ‖(u n).val.1 - ψ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_H).pow 2
    have hlim_rhs : Tendsto (fun n =>
        4 * (sharpCouplingRelConst hΛ μ) ^ 2 *
            ((Hf 3).form (Hf_bddBelow 3)).eval
              ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩ +
          2 * ‖sharpCouplingVec hΛ μ‖ ^ 2 * ‖(u n).val.1 - ψ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hu_Hf_eval.const_mul (4 * (sharpCouplingRelConst hΛ μ) ^ 2)).add
        (h0.const_mul (2 * ‖sharpCouplingVec hΛ μ‖ ^ 2))
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hlim_rhs
    have hsub : fieldOp (sharpCouplingVec hΛ μ)
          ⟨(u n).val.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (u n).val.2⟩ -
        fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩ =
        fieldOp (sharpCouplingVec hΛ μ)
          ⟨(u n).val.1 - ψ, Submodule.sub_mem _
            (sharpFiberDomain_le_createDomain hΛ μ (u n).val.2)
            (Hf_form_domain_le_createDomain hΛ μ hψ_Hf)⟩ :=
      ((fieldOp (sharpCouplingVec hΛ μ)).map_sub _ _).symm
    rw [hsub]
    exact norm_fieldOp_sharpCoupling_sq_le hΛ μ
      ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma norm_contVel_sq_le_eval {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3) (d : sharpFiberDomain) (μ : Fin 3) :
    ‖contVel hΛ e P μ d‖ ^ 2 ≤ (2 * m) * ((sharpFiberForm hΛ hm e P).eval d + 1 * ‖d.1‖ ^ 2) := by
  have hterm : ‖contVel hΛ e P μ d‖ ^ 2 ≤ ∑ ν : Fin 3, ‖contVel hΛ e P ν d‖ ^ 2 :=
    Finset.single_le_sum (f := fun ν : Fin 3 => ‖contVel hΛ e P ν d‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
  have hev := sharpFiberForm_eval hΛ hm e P d
  have h1 : (2 * m)⁻¹ * ‖contVel hΛ e P μ d‖ ^ 2 ≤ (sharpFiberForm hΛ hm e P).eval d + 1 * ‖d.1‖ ^ 2 := by
    have h2 : (2 * m)⁻¹ * ‖contVel hΛ e P μ d‖ ^ 2 ≤
        (2 * m)⁻¹ * ∑ ν : Fin 3, ‖contVel hΛ e P ν d‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    rw [hev]
    have hHf_nn := Hf_form_eval_nonneg ⟨d.1, sharpFiberDomain_le_Hf_form d.2⟩
    have h3 : 0 ≤ 1 * ‖d.1‖ ^ 2 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * m)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * m : ℝ) ≠ 0), one_mul] at hmul

private lemma sharpFiberForm_cauchy_contVel {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3)
    (hγ_q : (sharpFiberForm hΛ hm e P).IsCoerciveShift 1)
    (u : ℕ → SemiboundedForm.FormSpace (sharpFiberForm hΛ hm e P) 1 hγ_q) (hu : CauchySeq u)
    (μ : Fin 3) :
    ∃ w : FockSpace (TransversePhotonSpace 3),
      Tendsto (fun n => contVel hΛ e P μ (u n).val) atTop (𝓝 w) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / Real.sqrt (2 * m)) (div_pos hε (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨N, fun j hj k hk => ?_⟩
  have hlt := hN j hj k hk
  rw [dist_eq_norm] at hlt ⊢
  have hsub : contVel hΛ e P μ (u j).val - contVel hΛ e P μ (u k).val =
      contVel hΛ e P μ (u j - u k).val :=
    (map_sub (contVel hΛ e P μ) (u j).val (u k).val).symm
  rw [hsub]
  have hsq : ‖contVel hΛ e P μ (u j - u k).val‖ ^ 2 ≤ (2 * m) * ‖u j - u k‖ ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq (u j - u k)]
    exact norm_contVel_sq_le_eval hΛ hm e P (u j - u k).val μ
  have hlt_sq : ‖u j - u k‖ ^ 2 < (ε / Real.sqrt (2 * m)) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hlt
  rw [div_pow, Real.sq_sqrt (by positivity)] at hlt_sq
  have hfin_sq : ‖contVel hΛ e P μ (u j - u k).val‖ ^ 2 < ε ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hlt_sq (by positivity : (0 : ℝ) < 2 * m)
    rw [mul_div_cancel₀ _ (by positivity : (2 * m : ℝ) ≠ 0)] at hmul
    exact lt_of_le_of_lt hsq hmul
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hfin_sq

/-- Direct closedness of `sharpFiberForm` for ALL `Λ > 0`, `m > 0`, `e : ℝ`, `P : Vec3`
(no restriction on `|e|`). -/
theorem sharpFiberForm_isClosed {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) :
    (sharpFiberForm hΛ hm e P).IsClosed := by
  have hγ_q : (sharpFiberForm hΛ hm e P).IsCoerciveShift 1 := fun ψ => by
    have := sharpFiberForm_eval_nonneg hΛ hm e P ψ; linarith
  refine ⟨1, hγ_q, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  obtain ⟨ψ, hψ_Hf, hu_H, hu_Hf_eval, hA_conv⟩ := sharpFiberForm_cauchy_Hf hΛ hm e P hγ_q u hu
  choose w hw using sharpFiberForm_cauchy_contVel hΛ hm e P hγ_q u hu
  have hPf_mem_eq : ∀ μ : Fin 3, ∃ hmem : ψ ∈ (Pf 3 μ).toPMap.domain,
      (Pf 3 μ).toPMap ⟨ψ, hmem⟩ =
        (P μ : ℂ) • ψ - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩ - w μ := fun μ => by
    have hPf_conv : Tendsto (fun n => (Pf 3 μ).toPMap ⟨(u n).val.1, sharpFiberDomain_le_Pf μ (u n).val.2⟩)
        atTop (𝓝 ((P μ : ℂ) • ψ - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩ - w μ)) := by
      have hlin := ((hu_H.const_smul (P μ : ℂ)).sub ((hA_conv μ).const_smul (e : ℂ))).sub (hw μ)
      refine hlin.congr fun n => ?_
      change (P μ : ℂ) • (u n).val.1 - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) _ -
          ((P μ : ℂ) • (u n).val.1 - (Pf 3 μ).toPMap _ - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) _) = _
      abel
    have hgraph_mem : (ψ, (P μ : ℂ) • ψ - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
        ⟨ψ, Hf_form_domain_le_createDomain hΛ μ hψ_Hf⟩ - w μ) ∈ ((Pf 3 μ).toPMap.graph : Set _) :=
      (Pf 3 μ).isClosed.mem_of_tendsto (hu_H.prodMk_nhds hPf_conv)
        (Eventually.of_forall fun n =>
          (Pf 3 μ).toPMap.mem_graph ⟨(u n).val.1, sharpFiberDomain_le_Pf μ (u n).val.2⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph_mem
    obtain ⟨x, hx1, hx2⟩ := hgraph_mem
    dsimp only at hx1 hx2
    refine ⟨hx1 ▸ x.2, ?_⟩
    have hx_eq : (⟨ψ, hx1 ▸ x.2⟩ : (Pf 3 μ).toPMap.domain) = x := Subtype.ext hx1.symm
    rw [hx_eq, hx2]
  have hψ_dom : ψ ∈ sharpFiberDomain :=
    ⟨hψ_Hf, by show ψ ∈ ⨅ μ, (Pf 3 μ).toPMap.domain; rw [Submodule.mem_iInf]; exact fun μ => (hPf_mem_eq μ).1⟩
  let z : SemiboundedForm.FormSpace (sharpFiberForm hΛ hm e P) 1 hγ_q := ⟨⟨ψ, hψ_dom⟩⟩
  refine ⟨z, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖u n - z‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n, ‖u n - z‖ ^ 2 =
        ((Hf 3).form (Hf_bddBelow 3)).eval
            ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩ +
          (2 * m)⁻¹ * ∑ μ : Fin 3, ‖contVel hΛ e P μ (u n).val - w μ‖ ^ 2 +
          1 * ‖(u n).val.1 - ψ‖ ^ 2 := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, sharpFiberForm_eval]
      have hw_eq : ∀ μ : Fin 3, contVel hΛ e P μ z.val = w μ := fun μ => by
        change (P μ : ℂ) • ψ - (Pf 3 μ).toPMap ⟨ψ, _⟩ -
          (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) _ = w μ
        rw [(hPf_mem_eq μ).2]; abel
      have hsub1 : (⟨(u n - z).val.1, sharpFiberDomain_le_Hf_form (u n - z).val.2⟩ :
          ((Hf 3).form (Hf_bddBelow 3)).domain) =
          ⟨(u n).val.1 - ψ, Submodule.sub_mem _ (sharpFiberDomain_le_Hf_form (u n).val.2) hψ_Hf⟩ := rfl
      have hsub2 : ((u n - z).val : FockSpace (TransversePhotonSpace 3)) = (u n).val.1 - ψ := rfl
      rw [hsub1, hsub2]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hlin : contVel hΛ e P μ (u n - z).val = contVel hΛ e P μ (u n).val - contVel hΛ e P μ z.val :=
        map_sub (contVel hΛ e P μ) (u n).val z.val
      rw [hlin, hw_eq μ]
    simp_rw [heq]
    have h1 : Tendsto (fun n => ∑ μ : Fin 3, ‖contVel hΛ e P μ (u n).val - w μ‖ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun μ _ =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hw μ)).pow 2
    have h2 : Tendsto (fun n => ‖(u n).val.1 - ψ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_H).pow 2
    simpa using (hu_Hf_eval.add (h1.const_mul (2 * m)⁻¹)).add (h2.const_mul (1 : ℝ))
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- Density of `sharpFiberDomain = Q(H_f) ∩ ⨅_μ D(P_{f,μ})`. -/
lemma sharpFiberForm_dense_domain {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) :
    Dense ((sharpFiberForm hΛ hm e P).domain : Set (FockSpace (TransversePhotonSpace 3))) := by
  let D : Submodule ℂ (TransversePhotonSpace 3) :=
    (photonEnergyOp 3).toPMap.domain ⊓ ⨅ μ : Fin 3, (photonMomentumOp 3 μ).toPMap.domain
  have hD_eq : D = ⨅ μ : Fin 3, (photonMomentumOp 3 μ).toPMap.domain := by
    refine le_antisymm inf_le_right (le_inf ?_ le_rfl)
    intro f hf
    rw [Submodule.mem_iInf] at hf
    change MemLp (fun k : Vec3 => (‖k‖ : ℂ) • f.toLp k) 2 (volume : Measure Vec3)
    have hsum : MemLp (fun k : Vec3 => ∑ μ : Fin 3, ‖(k μ : ℂ) • f.toLp k‖) 2 (volume : Measure Vec3) :=
      memLp_finsetSum Finset.univ fun μ _ => (hf μ).norm
    refine hsum.mono ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f.toLp)) (Eventually.of_forall fun k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    have hnorm_le : ‖k‖ ≤ ∑ μ : Fin 3, |k μ| := by
      have hsq : ‖k‖ ^ 2 ≤ (∑ μ : Fin 3, |k μ|) ^ 2 := by
        rw [norm_sq_vec]
        have hsum_sq : ∀ (a : Fin 3 → ℝ), (∀ μ, 0 ≤ a μ) →
            ∑ μ : Fin 3, (a μ) ^ 2 ≤ (∑ μ : Fin 3, a μ) ^ 2 := fun a ha => by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          nlinarith [ha 0, ha 1, ha 2]
        simpa [sq_abs] using hsum_sq (fun μ => |k μ|) (fun _ => abs_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hsq
    calc ‖k‖ * ‖f.toLp k‖
        ≤ (∑ μ : Fin 3, |k μ|) * ‖f.toLp k‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      _ = ∑ μ : Fin 3, ‖(k μ : ℂ) • f.toLp k‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsub : finiteParticleCore D ≤ sharpFiberDomain := by
    refine le_inf ?_ (le_iInf fun μ => ?_)
    · exact ((finiteParticleCore_mono inf_le_left).trans (finiteParticleCore_le_dGamma_domain _)).trans
        ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain
    · exact (finiteParticleCore_mono (inf_le_right.trans (iInf_le _ μ))).trans
        (finiteParticleCore_le_dGamma_domain _)
  rw [hD_eq] at hsub
  exact (dense_finiteParticleCore (dense_iInf_photonMomentumOp_domain 3)).mono hsub

/-- Self-adjoint sharp-cutoff 3D Pauli–Fierz fiber Hamiltonian `H_Λ(P)` defined via Friedrichs
representation of the closed nonnegative quadratic form `sharpFiberForm Λ hΛ m hm e P`. -/
def sharpFiberHamiltonian {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) :
    SelfAdjointOperator (FockSpace (TransversePhotonSpace 3)) :=
  (sharpFiberForm hΛ hm e P).toSelfAdjointOperator
    (sharpFiberForm_isClosed hΛ hm e P) (sharpFiberForm_dense_domain hΛ hm e P)

lemma sharpFiberHamiltonian_isSemiboundedBelow_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3) :
    (sharpFiberHamiltonian hΛ hm e P).toPMap.IsSemiboundedBelow 0 :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow (sharpFiberForm_dense_domain hΛ hm e P)
    fun ψ => by
      simpa using sharpFiberForm_eval_nonneg hΛ hm e P ψ

lemma sharpFiberHamiltonian_bddBelow {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3) :
    (sharpFiberHamiltonian hΛ hm e P).toPMap.BddBelow :=
  ⟨0, sharpFiberHamiltonian_isSemiboundedBelow_zero hΛ hm e P⟩

theorem sharpFiberHamiltonian_form_eq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3) :
    (sharpFiberHamiltonian hΛ hm e P).form (sharpFiberHamiltonian_bddBelow hΛ hm e P) =
      sharpFiberForm hΛ hm e P := by
  have hcl := sharpFiberForm_isClosed hΛ hm e P
  have hD := sharpFiberForm_dense_domain hΛ hm e P
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((sharpFiberHamiltonian hΛ hm e P).form_isClosed _) hcl
    ((sharpFiberHamiltonian hΛ hm e P).form_hasFormCore_domain _)
    (SemiboundedForm.hasFormCore_associatedDomain hcl hD) fun ψ => ?_
  rw [(sharpFiberHamiltonian hΛ hm e P).form_eval_domain]
  exact congrArg Complex.re
    (SemiboundedForm.associatedPMap_inner (sharpFiberForm hΛ hm e P) hD ψ
      ⟨ψ.1, (sharpFiberForm hΛ hm e P).associatedDomain_le ψ.2⟩)

theorem sharpFiberHamiltonian_infSpectrum_eq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (P : Vec3) :
    infSpectrum (sharpFiberHamiltonian hΛ hm e P).toPMap =
      (sharpFiberForm hΛ hm e P).formInf := by
  rw [(sharpFiberHamiltonian hΛ hm e P).infSpectrum_eq_formInf
    (sharpFiberHamiltonian_bddBelow hΛ hm e P), sharpFiberHamiltonian_form_eq]

end ContinuumFiberHamiltonian

/-! ### Section 2: Transversality, UV Support, and `H_f` Form Bound for Embedded Limits -/

section LimitRegularity

private lemma limit_transverse_defect_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀)) :
    ‖ψ₀ - secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le ψ₀‖ ^ 2 = 0 := by
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  refine le_antisymm ?_ (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  set C_pt := latPullthroughConst Λ m e
  have hC_nn : 0 ≤ C_pt := latPullthroughConst_nonneg hΛ hm e
  set ε₀ : ℝ := ε / ((C_pt + 1) * 864)
  have hε₀ : 0 < ε₀ := by positivity
  let Q_perp := ContinuousLinearMap.id ℂ AmbientPhotonSpace - ambientTransverseProj
  have hQ_sa : IsSelfAdjoint Q_perp := by
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _ - ambientTransverseProj) = _
    rw [map_sub, ContinuousLinearMap.adjoint_id]
    have hP : ContinuousLinearMap.adjoint ambientTransverseProj = ambientTransverseProj :=
      ambientTransverseProj_isSelfAdjoint
    rw [hP]
  have hbd_j : ∀ j,
      ‖secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1 -
        secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le
          (secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1)‖ ^ 2 ≤
      C_pt * (864 * (ε₀ + 2 * latSpacing (L j))) +
        (latSpacing (L j) / ε₀) ^ 2 * latNumberBound Λ m e := fun j => by
    have hmemQ := secondQuantIsometry_latEmbed_mem_dGamma_ofCLM (hL j) Q_perp hQ_sa
      (latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2)
    have h1 := norm_sub_secondQuant_proj_sq_le_dGamma ambientTransverseProj Q_perp rfl
      ambientTransverseProj_isSelfAdjoint ambientTransverseProj_idem
      norm_ambientTransverseProj_le hQ_sa ⟨secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1, hmemQ⟩
    have h2 := latGroundState_transverse_defect_le hΛ hm e (hL j) (ψ j) (hnorm j) (heig j) hε₀
    exact h1.trans h2
  have hlim_lhs : Tendsto (fun j =>
      ‖secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1 -
        secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le
          (secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1)‖ ^ 2)
      atTop (𝓝 (‖ψ₀ - secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le ψ₀‖ ^ 2)) :=
    ((hconv.sub ((secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le).continuous.tendsto ψ₀ |>.comp hconv)).norm).pow 2
  have hlim_rhs : Tendsto (fun j =>
      C_pt * (864 * (ε₀ + 2 * latSpacing (L j))) +
        (latSpacing (L j) / ε₀) ^ 2 * latNumberBound Λ m e)
      atTop (𝓝 (C_pt * (864 * ε₀))) := by
    have h1 : Tendsto (fun j => C_pt * (864 * (ε₀ + 2 * latSpacing (L j))))
        atTop (𝓝 (C_pt * (864 * (ε₀ + 2 * 0)))) :=
      ((hδ0.const_mul 2).const_add ε₀ |>.const_mul 864).const_mul C_pt
    have h2 : Tendsto (fun j => (latSpacing (L j) / ε₀) ^ 2 * latNumberBound Λ m e)
        atTop (𝓝 ((0 / ε₀) ^ 2 * latNumberBound Λ m e)) :=
      ((hδ0.div_const ε₀).pow 2).mul_const (latNumberBound Λ m e)
    simpa using h1.add h2
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hbd_j)
  have hε_bd : C_pt * (864 * ε₀) ≤ ε := by
    have hden : (0 : ℝ) < (C_pt + 1) * 864 := by positivity
    calc C_pt * (864 * ε₀)
        ≤ (C_pt + 1) * (864 * (ε / ((C_pt + 1) * 864))) := by
          have : C_pt ≤ C_pt + 1 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε := by field_simp [hden.ne']
  exact hle.trans hε_bd

/-- Any strong limit `ψ₀` of embedded lattice ground states `Γ(ι_{L_j}) ψ_j` is purely transverse:
`Γ(ambientTransverseProj) ψ₀ = ψ₀`, so `ψ₀_⊥ := Γ(transverseProjLp 3) ψ₀` satisfies
`Γ(incl 3) ψ₀_⊥ = ψ₀` and `‖ψ₀_⊥‖ = 1`. -/
theorem limit_is_transverse {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀)) :
    secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le ψ₀ = ψ₀ ∧
    secondQuantIsometry (TransversePhotonSpace.incl 3)
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀) = ψ₀ ∧
    ‖secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀‖ = 1 := by
  have hzero_sq := limit_transverse_defect_zero hΛ hm e L hL hL_top ψ hnorm heig hconv
  have hfix : secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le ψ₀ = ψ₀ := by
    have h0 : ‖ψ₀ - secondQuantContraction ambientTransverseProj norm_ambientTransverseProj_le ψ₀‖ = 0 :=
      sq_eq_zero_iff.mp hzero_sq
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hincl : secondQuantIsometry (TransversePhotonSpace.incl 3)
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀) = ψ₀ := by
    have hcomp := congrArg (fun T : FockSpace AmbientPhotonSpace →L[ℂ] FockSpace AmbientPhotonSpace => T ψ₀)
      (secondQuantContraction_comp (TransversePhotonSpace.incl 3).toContinuousLinearMap
        (TransversePhotonSpace.incl 3).norm_toContinuousLinearMap_le
        (transverseProjLp 3) (norm_transverseProjLp_le 3))
    change (secondQuantContraction (TransversePhotonSpace.incl 3).toContinuousLinearMap
        (TransversePhotonSpace.incl 3).norm_toContinuousLinearMap_le)
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀) = ψ₀
    rw [← ContinuousLinearMap.comp_apply, ← hcomp]
    exact hfix
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hnorm_lim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖ψ₀‖) :=
      hconv.norm.congr fun j => by
        rw [(secondQuantIsometry (latEmbed Λ (hL j))).norm_map, hnorm j]
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hnorm_tr : ‖secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀‖ = 1 := by
    rw [← (secondQuantIsometry (TransversePhotonSpace.incl 3)).norm_map, hincl, hψ₀_norm]
  exact ⟨hfix, hincl, hnorm_tr⟩

/-- Ultraviolet cutoff projection `1_{‖k‖ ≤ Λ}` on `TransversePhotonSpace 3`. -/
def transverseUVProj (Λ : ℝ) : TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 :=
  transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ}
    (isClosed_le continuous_norm continuous_const).measurableSet

lemma norm_transverseUVProj_le (Λ : ℝ) : ‖transverseUVProj Λ‖ ≤ 1 :=
  norm_transverseIndicatorCLM_le _ _

/-- Any strong limit `ψ₀` of embedded lattice ground states has pure ultraviolet support `{‖k‖ ≤ Λ}`:
`Γ(transverseUVProj Λ) ψ₀_⊥ = ψ₀_⊥`. -/
theorem limit_has_uv_support {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀)) :
    secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀) =
    secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀ := by
  let s : Set Vec3 := {k : Vec3 | ‖k‖ ≤ Λ}
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hs_compl : sᶜ = {k : Vec3 | Λ - 0 < ‖k‖} := by
    ext k; simp [s]
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  have hfix_amb : secondQuantContraction (ambientIndicatorCLM s hs)
      (norm_ambientIndicatorCLM_le s hs) ψ₀ = ψ₀ := by
    have hzero_sq : ‖ψ₀ - secondQuantContraction (ambientIndicatorCLM s hs)
        (norm_ambientIndicatorCLM_le s hs) ψ₀‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      have hev_small : ∀ᶠ j in atTop, 0 + 2 * latSpacing (L j) ≤ Λ / 2 := by
        have hlt : Tendsto (fun j => 0 + 2 * latSpacing (L j)) atTop (𝓝 0) := by
          simpa using (hδ0.const_mul 2).const_add (0 : ℝ)
        exact hlt.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < Λ / 2))
      have hbd_ev : ∀ᶠ j in atTop,
          ‖secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1 -
            secondQuantContraction (ambientIndicatorCLM s hs) (norm_ambientIndicatorCLM_le s hs)
              (secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1)‖ ^ 2 ≤
          latPullthroughConst Λ m e * (64 * Real.pi * (0 + 3 * latSpacing (L j))) := by
        filter_upwards [hev_small] with j hsmall
        have hmemQ := secondQuantIsometry_latEmbed_mem_dGamma_ofCLM (hL j)
          (ambientIndicatorCLM sᶜ hs.compl) (ambientIndicatorCLM_isSelfAdjoint sᶜ hs.compl)
          (latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2)
        have h1 := norm_sub_secondQuant_proj_sq_le_dGamma
          (ambientIndicatorCLM s hs) (ambientIndicatorCLM sᶜ hs.compl)
          (ambientIndicatorCLM_compl s hs)
          (ambientIndicatorCLM_isSelfAdjoint s hs) (ambientIndicatorCLM_idem s hs)
          (norm_ambientIndicatorCLM_le s hs) (ambientIndicatorCLM_isSelfAdjoint sᶜ hs.compl)
          ⟨secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1, hmemQ⟩
        have h2 := re_inner_dGamma_ambientIndicatorCLM Λ (hL j) sᶜ hs.compl
          ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩
        have h3 := latGroundState_uv_tail_le hΛ hm e (hL j) (ψ j) (hnorm j) (heig j)
          (ρ := 0) le_rfl hsmall
        have h3' : ∫ k in sᶜ, ∑ α : Fin 3,
              ‖latAnnField Λ (hL j) ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩ k α‖ ^ 2 ≤
            latPullthroughConst Λ m e * (64 * Real.pi * (0 + 3 * latSpacing (L j))) := by
          simpa only [hs_compl] using h3
        exact h1.trans (h2.le.trans h3')
      have hlim_lhs : Tendsto (fun j =>
          ‖secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1 -
            secondQuantContraction (ambientIndicatorCLM s hs) (norm_ambientIndicatorCLM_le s hs)
              (secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1)‖ ^ 2)
          atTop (𝓝 (‖ψ₀ - secondQuantContraction (ambientIndicatorCLM s hs)
            (norm_ambientIndicatorCLM_le s hs) ψ₀‖ ^ 2)) :=
        ((hconv.sub ((secondQuantContraction (ambientIndicatorCLM s hs)
          (norm_ambientIndicatorCLM_le s hs)).continuous.tendsto ψ₀ |>.comp hconv)).norm).pow 2
      have hlim_rhs : Tendsto (fun j =>
          latPullthroughConst Λ m e * (64 * Real.pi * (0 + 3 * latSpacing (L j))))
          atTop (𝓝 0) := by
        simpa using (((hδ0.const_mul 3).const_add (0 : ℝ)).const_mul (64 * Real.pi)).const_mul
          (latPullthroughConst Λ m e)
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hbd_ev
    have h0 : ‖ψ₀ - secondQuantContraction (ambientIndicatorCLM s hs)
        (norm_ambientIndicatorCLM_le s hs) ψ₀‖ = 0 :=
      sq_eq_zero_iff.mp hzero_sq
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hcomm := transverseProjLp_comp_ambientIndicatorCLM s hs
  have hΓ_comm :
      (secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)).comp
        (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3)) =
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3)).comp
        (secondQuantContraction (ambientIndicatorCLM s hs) (norm_ambientIndicatorCLM_le s hs)) := by
    rw [← secondQuantContraction_comp, ← secondQuantContraction_comp]
    congr 1
    exact hcomm.symm
  have happ := congrArg (fun T : FockSpace AmbientPhotonSpace →L[ℂ]
      FockSpace (TransversePhotonSpace 3) => T ψ₀) hΓ_comm
  simp only [ContinuousLinearMap.comp_apply] at happ
  rw [happ, hfix_amb]

/-! #### `H_f` Domain Bound and Form Lower Semicontinuity for `ψ₀_⊥` -/

private lemma memLp_ambientTruncEnergy (R : ℝ) (hR : 0 ≤ R) (f : AmbientPhotonSpace) :
    MemLp (fun k : Vec3 => if ‖k‖ ≤ R then ((‖k‖ : ℝ) : ℂ) • f k else 0) 2 (volume : Measure Vec3) := by
  have hs : MeasurableSet {k : Vec3 | ‖k‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      if ‖k‖ ≤ R then ((‖k‖ : ℝ) : ℂ) • f k else 0) (volume : Measure Vec3) :=
    (((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)).indicator hs).congr
      (Eventually.of_forall fun k => by by_cases h : ‖k‖ ≤ R <;> simp [h])
  refine ((Lp.memLp f).const_smul (R : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
  simp only [Pi.smul_apply]
  by_cases hk : ‖k‖ ≤ R
  · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg k), Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg (f k))
  · simp only [hk, ↓reduceIte, norm_zero]
    exact norm_nonneg _

/-- Bounded truncated dispersion operator `f ↦ 1_{‖k‖ ≤ R} ‖k‖ f` on `AmbientPhotonSpace`. -/
private def ambientTruncEnergyCLM (R : ℝ) (hR : 0 ≤ R) :
    AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace := by
  let lin : AmbientPhotonSpace →ₗ[ℂ] AmbientPhotonSpace :=
    { toFun := fun f => (memLp_ambientTruncEnergy R hR f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_ambientTruncEnergy R hR (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_ambientTruncEnergy R hR f).toLp _)
            ((memLp_ambientTruncEnergy R hR g).toLp _),
          (memLp_ambientTruncEnergy R hR f).coeFn_toLp,
          (memLp_ambientTruncEnergy R hR g).coeFn_toLp, Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4]
        by_cases hk : ‖k‖ ≤ R
        · simp only [hk, ↓reduceIte, h5, smul_add]
        · simp [hk]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_ambientTruncEnergy R hR (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_ambientTruncEnergy R hR f).toLp _),
          (memLp_ambientTruncEnergy R hR f).coeFn_toLp, Lp.coeFn_smul c f] with k h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3]
        by_cases hk : ‖k‖ ≤ R
        · simp only [hk, ↓reduceIte, h4]; exact smul_comm _ _ _
        · simp [hk] }
  refine lin.mkContinuous R fun f => ?_
  change ‖(memLp_ambientTruncEnergy R hR f).toLp _‖ ≤ R * ‖f‖
  have hle : ‖(memLp_ambientTruncEnergy R hR f).toLp _‖ ≤ ‖(R : ℂ) • f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (memLp_ambientTruncEnergy R hR f).aestronglyMeasurable ?_)
    filter_upwards [Lp.coeFn_smul (R : ℂ) f] with k hsm
    rw [hsm, Pi.smul_apply]
    by_cases hk : ‖k‖ ≤ R
    · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k), Real.norm_of_nonneg hR]
      exact mul_le_mul_of_nonneg_right hk (norm_nonneg (f k))
    · simp only [hk, ↓reduceIte, norm_zero]
      exact norm_nonneg _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR] at hle
  exact hle

private lemma ambientTruncEnergyCLM_coeFn_ae (R : ℝ) (hR : 0 ≤ R) (f : AmbientPhotonSpace) :
    (ambientTruncEnergyCLM R hR f : Vec3 → Vec3C) =ᵐ[volume]
      fun k => if ‖k‖ ≤ R then ((‖k‖ : ℝ) : ℂ) • f k else 0 :=
  (memLp_ambientTruncEnergy R hR f).coeFn_toLp

private lemma ambientTruncEnergyCLM_isSelfAdjoint (R : ℝ) (hR : 0 ≤ R) :
    IsSelfAdjoint (ambientTruncEnergyCLM R hR) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ambientTruncEnergyCLM_coeFn_ae R hR f,
    ambientTruncEnergyCLM_coeFn_ae R hR g] with k h1 h2
  change ⟪ambientTruncEnergyCLM R hR f k, g k⟫_ℂ = ⟪f k, ambientTruncEnergyCLM R hR g k⟫_ℂ
  rw [h1, h2]
  by_cases hk : ‖k‖ ≤ R
  · simp only [hk, ↓reduceIte, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · simp [hk]

/-- Bounded truncated dispersion operator on `TransversePhotonSpace 3`. -/
private def transverseTruncEnergyCLM (R : ℝ) (hR : 0 ≤ R) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 := by
  let toFun : TransversePhotonSpace 3 → TransversePhotonSpace 3 := fun f =>
    TransversePhotonSpace.mk (ambientTruncEnergyCLM R hR f.toLp) (by
      filter_upwards [ambientTruncEnergyCLM_coeFn_ae R hR f.toLp, f.ae_transverse] with k hk htr
      rw [hk]
      by_cases hkr : ‖k‖ ≤ R
      · simp only [hkr, ↓reduceIte]
        have hpull : ∑ μ : Fin 3, (k μ : ℂ) * (((‖k‖ : ℝ) : ℂ) • f.toLp k) μ =
            ((‖k‖ : ℝ) : ℂ) * ∑ μ : Fin 3, (k μ : ℂ) * f.toLp k μ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, htr, mul_zero]
      · simp [hkr])
  let lin : TransversePhotonSpace 3 →ₗ[ℂ] TransversePhotonSpace 3 :=
    { toFun := toFun
      map_add' := fun f g => TransversePhotonSpace.ext (map_add (ambientTruncEnergyCLM R hR) f.toLp g.toLp)
      map_smul' := fun c f => TransversePhotonSpace.ext (map_smul (ambientTruncEnergyCLM R hR) c f.toLp) }
  refine lin.mkContinuous ‖ambientTruncEnergyCLM R hR‖ fun f => ?_
  rw [← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp]
  exact ContinuousLinearMap.le_opNorm (ambientTruncEnergyCLM R hR) f.toLp

private lemma transverseTruncEnergyCLM_isSelfAdjoint (R : ℝ) (hR : 0 ≤ R) :
    IsSelfAdjoint (transverseTruncEnergyCLM R hR) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [← TransversePhotonSpace.inner_toLp, ← TransversePhotonSpace.inner_toLp]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (ambientTruncEnergyCLM_isSelfAdjoint R hR) f.toLp g.toLp

private lemma latEmbed_transverse_mem_photonEnergyOp {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L)
    (f : LatSpace Λ L) :
    let T_emb : LatSpace Λ L →L[ℂ] TransversePhotonSpace 3 :=
      (transverseProjLp 3).comp (latEmbed Λ hL).toContinuousLinearMap
    let R₀ : ℝ := Λ + 2 * Real.pi
    have hR₀ : 0 ≤ R₀ := by positivity
    ∃ hmem : T_emb f ∈ (photonEnergyOp 3).toPMap.domain,
      (photonEnergyOp 3).toPMap ⟨T_emb f, hmem⟩ = transverseTruncEnergyCLM R₀ hR₀ (T_emb f) := by
  intro T_emb R₀ hR₀
  have hT_supp : ∀ᵐ k ∂(volume : Measure Vec3), R₀ < ‖k‖ → (T_emb f).toLp k = 0 := by
    filter_upwards [transverseProjLp_coeFn_ae (latEmbed Λ hL f),
      latEmbed_coeFn_ae Λ hL f] with k htr hemb hk
    change (transverseProjLp 3 (latEmbed Λ hL f)).toLp k = 0
    rw [htr, hemb]
    have hsum0 : ∑ n : latModes Λ L,
        (latCube L n.1).indicator (fun _ => (latCubeScale L : ℂ) • (f.ofLp n).1) k = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      have hnot : k ∉ latCube L n.1 := fun hkc => by
        have hd := norm_sub_latMom_le_latSpacing hL hkc
        have hκ := ((mem_latModes_iff hL).mp n.2).2
        have hsp := latSpacing_le_two_pi hL
        have htri : ‖k‖ ≤ ‖latMom L n.1‖ + ‖k - latMom L n.1‖ := by
          have := norm_add_le (latMom L n.1) (k - latMom L n.1)
          rwa [add_sub_cancel] at this
        linarith
      exact Set.indicator_of_notMem hnot _
    rw [hsum0]; simp [transverseProjC]
  have hae : (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (T_emb f).toLp k) =ᵐ[volume]
      (transverseTruncEnergyCLM R₀ hR₀ (T_emb f)).toLp := by
    filter_upwards [hT_supp, ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ (T_emb f).toLp] with k hsup htr
    change _ = (ambientTruncEnergyCLM R₀ hR₀ (T_emb f).toLp) k
    rw [htr]
    by_cases hk : ‖k‖ ≤ R₀
    · simp [hk]
    · simp only [hk, ↓reduceIte, hsup (lt_of_not_ge hk), smul_zero]
  have hmem : T_emb f ∈ (photonEnergyOp 3).toPMap.domain :=
    (Lp.memLp (transverseTruncEnergyCLM R₀ hR₀ (T_emb f)).toLp).ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 continuous_norm.measurable ⟨T_emb f, hmem⟩).trans hae

private lemma dGammaSector_photonEnergyOp_latEmbed {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L)
    (k : ℕ) (u : SymHilbert k (LatSpace Λ L)) :
    let T_emb : LatSpace Λ L →L[ℂ] TransversePhotonSpace 3 :=
      (transverseProjLp 3).comp (latEmbed Λ hL).toContinuousLinearMap
    let R₀ : ℝ := Λ + 2 * Real.pi
    have hR₀ : 0 ≤ R₀ := by positivity
    ∃ hmem : SymHilbert.map k T_emb u ∈ (dGammaSector k (photonEnergyOp 3)).toPMap.domain,
      (dGammaSector k (photonEnergyOp 3)).toPMap ⟨SymHilbert.map k T_emb u, hmem⟩ =
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb u) := by
  intro T_emb R₀ hR₀
  have hT_dom_ω : ∀ f : LatSpace Λ L,
      ∃ hmem : T_emb f ∈ (photonEnergyOp 3).toPMap.domain,
        (photonEnergyOp 3).toPMap ⟨T_emb f, hmem⟩ = transverseTruncEnergyCLM R₀ hR₀ (T_emb f) :=
    latEmbed_transverse_mem_photonEnergyOp hΛ hL
  have hcore_u : ∀ v ∈ symCore k (⊤ : Submodule ℂ (LatSpace Λ L)),
      ∃ hmem : SymHilbert.map k T_emb v ∈ (dGammaSector k (photonEnergyOp 3)).toPMap.domain,
        (dGammaSector k (photonEnergyOp 3)).toPMap ⟨SymHilbert.map k T_emb v, hmem⟩ =
          dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, _, rfl⟩
      rw [SymHilbert.map_symTprod]
      have hmem_pre : SymHilbert.symTprod (fun i => T_emb (x i)) ∈
          (dGammaSectorPre k (photonEnergyOp 3).toPMap).domain :=
        Submodule.subset_span ⟨fun i => T_emb (x i), fun i => (hT_dom_ω (x i)).1, rfl⟩
      have hmem := (dGammaSectorPre_le_dGammaSector k (photonEnergyOp 3)).1 hmem_pre
      refine ⟨hmem, ?_⟩
      have hpre_eq : (dGammaSector k (photonEnergyOp 3)).toPMap ⟨SymHilbert.symTprod (fun i => T_emb (x i)), hmem⟩ =
          dGammaSectorPre k (photonEnergyOp 3).toPMap ⟨SymHilbert.symTprod (fun i => T_emb (x i)), hmem_pre⟩ :=
        ((dGammaSectorPre_le_dGammaSector k (photonEnergyOp 3)).2 (x := ⟨_, hmem_pre⟩) (y := ⟨_, hmem⟩) rfl).symm
      rw [hpre_eq, dGammaSectorPre_symTprod k (photonEnergyOp 3).toPMap (fun i => ⟨T_emb (x i), (hT_dom_ω (x i)).1⟩)]
      have hbd_eq : dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
          (SymHilbert.symTprod (fun i => T_emb (x i))) =
          ∑ i : Fin k, SymHilbert.symTprod
            (Function.update (fun j => T_emb (x j)) i (transverseTruncEnergyCLM R₀ hR₀ (T_emb (x i)))) :=
        dGammaSectorBounded_symTprod k (transverseTruncEnergyCLM R₀ hR₀) (fun i => T_emb (x i))
      rw [hbd_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp [(hT_dom_ω (x j)).2]
      · simp [hji]
    · refine ⟨by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
      simp only [map_zero]; exact LinearPMap.map_zero _
    · rintro v₁ v₂ _ _ ⟨h1, heq1⟩ ⟨h2, heq2⟩
      refine ⟨by rw [map_add]; exact Submodule.add_mem _ h1 h2, ?_⟩
      have hadd := (dGammaSector k (photonEnergyOp 3)).toPMap.map_add ⟨_, h1⟩ ⟨_, h2⟩
      simp only [map_add] at hadd ⊢
      exact hadd.trans (by rw [heq1, heq2])
    · rintro c v₁ _ ⟨h1, heq1⟩
      refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h1, ?_⟩
      have hsm := (dGammaSector k (photonEnergyOp 3)).toPMap.map_smul c ⟨_, h1⟩
      simp only [map_smul] at hsm ⊢
      exact hsm.trans (by rw [heq1])
  have hdense : Dense (symCore k (⊤ : Submodule ℂ (LatSpace Λ L)) : Set (SymHilbert k (LatSpace Λ L))) :=
    dense_symCore k dense_univ
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  have hlim1 : Tendsto (fun n => SymHilbert.map k T_emb (v n)) atTop (𝓝 (SymHilbert.map k T_emb u)) :=
    ((SymHilbert.map k T_emb).continuous.tendsto u).comp hv_lim
  have hlim2 : Tendsto (fun n => dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
      (SymHilbert.map k T_emb (v n))) atTop
      (𝓝 (dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb u))) :=
    ((dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)).continuous.tendsto _).comp hlim1
  have hgraph : (SymHilbert.map k T_emb u,
      dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb u)) ∈
      ((dGammaSector k (photonEnergyOp 3)).toPMap.graph : Set _) :=
    (dGammaSector k (photonEnergyOp 3)).isClosed.mem_of_tendsto (hlim1.prodMk_nhds hlim2)
      (Eventually.of_forall fun n => by
        obtain ⟨hm, heq⟩ := hcore_u (v n) (hv_mem n)
        rw [← heq]
        exact (dGammaSector k (photonEnergyOp 3)).toPMap.mem_graph ⟨SymHilbert.map k T_emb (v n), hm⟩)
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨x, hx1, hx2⟩ := hgraph
  dsimp only at hx1 hx2
  refine ⟨hx1 ▸ x.2, ?_⟩
  have hx_eq : (⟨SymHilbert.map k T_emb u, hx1 ▸ x.2⟩ :
      (dGammaSector k (photonEnergyOp 3)).toPMap.domain) = x := Subtype.ext hx1.symm
  rw [hx_eq, hx2]

private lemma incl_transverseTruncEnergyCLM (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (f : TransversePhotonSpace 3) :
    (TransversePhotonSpace.incl 3).toContinuousLinearMap (transverseTruncEnergyCLM R₀ hR₀ f) =
      ambientTruncEnergyCLM R₀ hR₀ ((TransversePhotonSpace.incl 3).toContinuousLinearMap f) := rfl

private lemma adjoint_transverseProjLp :
    ContinuousLinearMap.adjoint (transverseProjLp 3) =
      (TransversePhotonSpace.incl 3).toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [← TransversePhotonSpace.inner_toLp]
  change ⟪f.toLp, g⟫_ℂ = ⟪f.toLp, (transverseProjLp 3 g).toLp⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [transverseProjLp_coeFn_ae g, f.ae_transverse, ae_forall_coord_ne_zero] with p hgp htr hpne
  rw [hgp]
  have hp0 : p ≠ 0 := fun hz => hpne 0 (by simp [hz])
  simp only [transverseProjC, hp0, ↓reduceIte, inner_sub_right, inner_smul_right]
  have hortho : ⟪f.toLp p, vecToComplex 3 p⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_vecToComplex_left, htr, map_zero]
  rw [hortho, mul_zero, sub_zero]

private lemma ambientTruncEnergyCLM_comm_transverseProj (R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    (ambientTruncEnergyCLM R₀ hR₀).comp ambientTransverseProj =
      ambientTransverseProj.comp (ambientTruncEnergyCLM R₀ hR₀) := by
  ext1 f; apply Lp.ext
  filter_upwards [ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ (ambientTransverseProj f),
    ambientTransverseProj_coeFn_ae f,
    ambientTransverseProj_coeFn_ae (ambientTruncEnergyCLM R₀ hR₀ f),
    ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ f] with p h1 h2 h3 h4
  change ambientTruncEnergyCLM R₀ hR₀ (ambientTransverseProj f) p =
    ambientTransverseProj (ambientTruncEnergyCLM R₀ hR₀ f) p
  rw [h1, h3, h4]
  by_cases hp : ‖p‖ ≤ R₀
  · simp only [hp, ↓reduceIte, h2, transverseProjC_smul]
  · simp [hp, transverseProjC]

private lemma ambientTruncEnergyCLM_isSemiboundedBelow_zero (R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
      (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀)).toPMap.IsSemiboundedBelow 0 := by
  refine ⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun f => ?_⟩
  change 0 * ‖f.1‖ ^ 2 ≤ (⟪f.1, ambientTruncEnergyCLM R₀ hR₀ f.1⟫_ℂ).re
  rw [zero_mul, L2.inner_def]
  change 0 ≤ Complex.reCLM (∫ p : Vec3, ⟪f.1 p, ambientTruncEnergyCLM R₀ hR₀ f.1 p⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f.1 (ambientTruncEnergyCLM R₀ hR₀ f.1))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ f.1] with p hp
  change 0 ≤ (⟪f.1 p, ambientTruncEnergyCLM R₀ hR₀ f.1 p⟫_ℂ).re
  rw [hp]
  by_cases hpr : ‖p‖ ≤ R₀
  · simp only [hpr, ↓reduceIte, inner_smul_right, Complex.re_ofReal_mul]
    have hsq : (⟪f.1 p, f.1 p⟫_ℂ).re = ‖f.1 p‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (f.1 p)
    rw [hsq]
    positivity
  · simp [hpr]

private lemma re_inner_sector_transverseTruncEnergy_eq (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (k : ℕ)
    (v : SymHilbert k AmbientPhotonSpace) :
    ⟪SymHilbert.map k (transverseProjLp 3) v,
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k (transverseProjLp 3) v)⟫_ℂ =
      ⟪SymHilbert.map k ambientTransverseProj v,
        dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k ambientTransverseProj v)⟫_ℂ := by
  let J : TransversePhotonSpace 3 →L[ℂ] AmbientPhotonSpace :=
    (TransversePhotonSpace.incl 3).toContinuousLinearMap
  let P_tr : AmbientPhotonSpace →L[ℂ] TransversePhotonSpace 3 := transverseProjLp 3
  have hadj_P_tr : ContinuousLinearMap.adjoint P_tr = J := adjoint_transverseProjLp
  have hJP : J.comp P_tr = ambientTransverseProj := rfl
  have hQ_comm_P := ambientTruncEnergyCLM_comm_transverseProj R₀ hR₀
  have hincl_inter : (SymHilbert.map k J).comp (dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)) =
      (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)).comp (SymHilbert.map k J) := by
    apply SymHilbert.ext_symTprod; intro x
    simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod,
      dGammaSectorBounded_symTprod, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      exact incl_transverseTruncEnergyCLM R₀ hR₀ (x j)
    · simp [hji]
  have hPA_comm :
      (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)).comp (SymHilbert.map k ambientTransverseProj) =
      (SymHilbert.map k ambientTransverseProj).comp (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)) := by
    apply SymHilbert.ext_symTprod; intro x
    simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod,
      dGammaSectorBounded_symTprod, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      exact congrArg (fun T : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace => T (x j)) hQ_comm_P
    · simp [hji]
  have hP_adj : ContinuousLinearMap.adjoint (SymHilbert.map k ambientTransverseProj) =
      SymHilbert.map k ambientTransverseProj := by
    rw [SymHilbert.map_adjoint]; congr 1; exact ambientTransverseProj_isSelfAdjoint
  have hP_idem : (SymHilbert.map k ambientTransverseProj).comp (SymHilbert.map k ambientTransverseProj) =
      SymHilbert.map k ambientTransverseProj := by
    rw [← SymHilbert.map_comp, ambientTransverseProj_idem]
  have hstep1 : ⟪SymHilbert.map k P_tr v,
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k P_tr v)⟫_ℂ =
      ⟪v, SymHilbert.map k J (dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
        (SymHilbert.map k P_tr v))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (SymHilbert.map k P_tr) v _,
      SymHilbert.map_adjoint, hadj_P_tr]
  have hstep2 : SymHilbert.map k J (dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
        (SymHilbert.map k P_tr v)) =
      dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀) (SymHilbert.map k ambientTransverseProj v) := by
    have h1 := congrArg (fun T => T (SymHilbert.map k P_tr v)) hincl_inter
    simp only [ContinuousLinearMap.comp_apply] at h1
    have h2 : SymHilbert.map k J (SymHilbert.map k P_tr v) = SymHilbert.map k ambientTransverseProj v := by
      rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp, hJP]
    rw [h1, h2]
  have hstep3 : dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀) (SymHilbert.map k ambientTransverseProj v) =
      SymHilbert.map k ambientTransverseProj
        (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀) (SymHilbert.map k ambientTransverseProj v)) := by
    have h1 := congrArg (fun T => T (SymHilbert.map k ambientTransverseProj v)) hPA_comm
    have h2 := congrArg (fun T => T v) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [← h1, h2]
  calc ⟪SymHilbert.map k P_tr v,
          dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k P_tr v)⟫_ℂ
      = ⟪v, SymHilbert.map k J (dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k P_tr v))⟫_ℂ := hstep1
    _ = ⟪v, dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k ambientTransverseProj v)⟫_ℂ := congrArg (inner ℂ v) hstep2
    _ = ⟪v, SymHilbert.map k ambientTransverseProj
          (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)
            (SymHilbert.map k ambientTransverseProj v))⟫_ℂ := congrArg (inner ℂ v) hstep3
    _ = ⟪SymHilbert.map k ambientTransverseProj v,
          dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)
            (SymHilbert.map k ambientTransverseProj v)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left (SymHilbert.map k ambientTransverseProj), hP_adj]

private lemma dGammaSectorBounded_ambientTruncEnergy_nonneg (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (k : ℕ)
    (w : SymHilbert k AmbientPhotonSpace) :
    0 ≤ (⟪w, dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀) w⟫_ℂ).re := by
  let B := ambientTruncEnergyCLM R₀ hR₀
  have hB := ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀
  have hmem : sectorIncl k w ∈ (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap.domain :=
    finiteParticle_le_dGamma_ofCLM B hB (sectorIncl_mem_finiteParticle k w)
  have hge := (dGamma_isSemiboundedBelow_zero (SelfAdjointOperator.ofCLM B hB)
    (ambientTruncEnergyCLM_isSemiboundedBelow_zero R₀ hR₀)).2 ⟨sectorIncl k w, hmem⟩
  have hinner : ⟪sectorIncl k w, (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap ⟨sectorIncl k w, hmem⟩⟫_ℂ =
      ⟪w, dGammaSectorBounded k B w⟫_ℂ := by
    rw [inner_sectorIncl_left, dGamma_ofCLM_apply, sectorIncl_apply_same]
  rw [hinner, zero_mul] at hge
  exact hge

private lemma re_inner_proj_le_of_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P A : H →L[ℂ] H)
    (hP_adj : ContinuousLinearMap.adjoint P = P) (hP_idem : P.comp P = P)
    (hA_sa : IsSelfAdjoint A) (hPA : A.comp P = P.comp A)
    (hA_nn : ∀ w : H, 0 ≤ (⟪w, A w⟫_ℂ).re) (v : H) :
    (⟪P v, A (P v)⟫_ℂ).re ≤ (⟪v, A v⟫_ℂ).re := by
  have hcross1 : ⟪P v, A (v - P v)⟫_ℂ = 0 := by
    have hcomm_sub : A (v - P v) = A v - P (A v) := by
      rw [map_sub]
      have h2 := congrArg (fun T => T v) hPA
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [h2]
    rw [hcomm_sub, ← ContinuousLinearMap.adjoint_inner_right P, hP_adj, map_sub]
    have h3 := congrArg (fun T => T (A v)) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at h3
    rw [h3, sub_self, inner_zero_right]
  have hcross2 : ⟪v - P v, A (P v)⟫_ℂ = 0 := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa (v - P v) (P v)
    simp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← hsym, ← inner_conj_symm, hcross1, map_zero]
  have hexp : ⟪v, A v⟫_ℂ = ⟪P v, A (P v)⟫_ℂ + ⟪v - P v, A (v - P v)⟫_ℂ := by
    have hv_split : P v + (v - P v) = v := add_sub_cancel (P v) v
    have hAv : A (P v) + A (v - P v) = A v := by
      rw [← map_add, hv_split]
    calc ⟪v, A v⟫_ℂ
        = ⟪P v + (v - P v), A (P v) + A (v - P v)⟫_ℂ := by rw [hv_split, hAv]
      _ = ⟪P v, A (P v)⟫_ℂ + ⟪v - P v, A (v - P v)⟫_ℂ := by
          rw [inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2]; ring
  rw [hexp, Complex.add_re]
  linarith [hA_nn (v - P v)]

private lemma re_inner_sector_transverseTruncEnergy_le (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (k : ℕ)
    (v : SymHilbert k AmbientPhotonSpace) :
    (⟪SymHilbert.map k (transverseProjLp 3) v,
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k (transverseProjLp 3) v)⟫_ℂ).re ≤
      (⟪v, dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀) v⟫_ℂ).re := by
  rw [re_inner_sector_transverseTruncEnergy_eq R₀ hR₀ k v]
  have hQ_comm_P := ambientTruncEnergyCLM_comm_transverseProj R₀ hR₀
  refine re_inner_proj_le_of_comm
    (SymHilbert.map k ambientTransverseProj)
    (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀))
    (by rw [SymHilbert.map_adjoint]; congr 1; exact ambientTransverseProj_isSelfAdjoint)
    (by rw [← SymHilbert.map_comp, ambientTransverseProj_idem])
    (dGammaSectorBounded_isSelfAdjoint k (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))
    ?_ (dGammaSectorBounded_ambientTruncEnergy_nonneg R₀ hR₀ k) v
  apply SymHilbert.ext_symTprod; intro x
  simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod,
    dGammaSectorBounded_symTprod, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; funext j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    exact congrArg (fun T : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace => T (x j)) hQ_comm_P
  · simp [hji]

private lemma re_inner_dGamma_ambientTruncEnergy_latEmbed {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    let R₀ : ℝ := Λ + 2 * Real.pi
    have hR₀ : 0 ≤ R₀ := by positivity
    (⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
          (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1,
            secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL _
              (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀) ψ.2⟩⟫_ℂ).re =
      ∑ n : latModes Λ L,
        ((∫ k in latCube L n.1, ‖k‖) * (latCubeScale L) ^ 2) *
          ∑ γ : Fin 3,
            ‖annihilate (latTransverseVec Λ L n γ) ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
  intro R₀ hR₀
  rw [inner_secondQuantIsometry_dGamma_ofCLM hL (ambientTruncEnergyCLM R₀ hR₀)
    (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀) ψ]
  have hΩ_inner : ∀ (n m : latModes Λ L) (α β : Fin 3),
      ⟪latEmbed Λ hL (latTransverseVec Λ L n α),
        ambientTruncEnergyCLM R₀ hR₀ (latEmbed Λ hL (latTransverseVec Λ L m β))⟫_ℂ =
      if m = n then
        (((∫ k in latCube L n.1, ‖k‖) * (latCubeScale L) ^ 2 : ℝ) : ℂ) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
      else 0 := fun n m α β => by
    rw [L2.inner_def]
    have hemb_n : latEmbed Λ hL (latTransverseVec Λ L n α) =
        indicatorConstLp 2 (measurableSet_latCube L n.1) (volume_latCube_ne_top hL n.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α))) :=
      latEmbed_apply_latModeVec Λ hL n _
    have hemb_m : latEmbed Λ hL (latTransverseVec Λ L m β) =
        indicatorConstLp 2 (measurableSet_latCube L m.1) (volume_latCube_ne_top hL m.1)
          ((latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))) :=
      latEmbed_apply_latModeVec Λ hL m _
    have hL_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L n.1) (hμs := volume_latCube_ne_top hL n.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)))
    have hR_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
      (hs := measurableSet_latCube L m.1) (hμs := volume_latCube_ne_top hL m.1)
      (c := (latCubeScale L : ℂ) • vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β)))
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hint : ∫ k : Vec3,
            ⟪(latEmbed Λ hL (latTransverseVec Λ L m α)) k,
              (ambientTruncEnergyCLM R₀ hR₀ (latEmbed Λ hL (latTransverseVec Λ L m β))) k⟫_ℂ =
          ∫ k : Vec3, (latCube L m.1).indicator
            (fun k => ((‖k‖ : ℝ) : ℂ) * (((latCubeScale L : ℂ) ^ 2) *
              ⟪vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis α)),
                vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))⟫_ℂ)) k := by
        refine integral_congr_ae ?_
        filter_upwards [hemb_n ▸ hL_ae,
          ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ (latEmbed Λ hL (latTransverseVec Λ L m β)),
          hemb_m ▸ hR_ae] with k hkn hΩ_ae hkm
        rw [hΩ_ae, hkn]
        by_cases hk : k ∈ latCube L m.1
        · have hk_R₀ : ‖k‖ ≤ R₀ := by
            have hd := norm_sub_latMom_le_latSpacing hL hk
            have hκ := ((mem_latModes_iff hL).mp m.2).2
            have hsp := latSpacing_le_two_pi hL
            have htri : ‖k‖ ≤ ‖latMom L m.1‖ + ‖k - latMom L m.1‖ := by
              have := norm_add_le (latMom L m.1) (k - latMom L m.1); rwa [add_sub_cancel] at this
            dsimp only [R₀]; linarith
          simp only [hk, hk_R₀, Set.indicator_of_mem, ↓reduceIte]
          rw [hkm, Set.indicator_of_mem hk, inner_smul_left, inner_smul_right, inner_smul_right,
            Complex.conj_ofReal]
          ring
        · simp [hk]
      rw [hint, integral_indicator (measurableSet_latCube L m.1), integral_mul_const,
        integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    · rw [ite_eq_right_iff.mpr fun h => (hmn h).elim]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hemb_n ▸ hL_ae,
        ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ (latEmbed Λ hL (latTransverseVec Λ L m β)),
        hemb_m ▸ hR_ae] with k hkn hΩ_ae hkm
      change ⟪(latEmbed Λ hL (latTransverseVec Λ L n α)) k,
        (ambientTruncEnergyCLM R₀ hR₀ (latEmbed Λ hL (latTransverseVec Λ L m β))) k⟫_ℂ = 0
      rw [hΩ_ae, hkn]
      by_cases hk : k ∈ latCube L n.1
      · have hnot : k ∉ latCube L m.1 :=
          Set.disjoint_left.mp (disjoint_latCube hL (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hk
        rw [hkm, Set.indicator_of_notMem hnot]
        split_ifs <;> simp
      · rw [Set.indicator_of_notMem hk, inner_zero_left]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hΩ_inner]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact latTransverse_parseval_collapse Λ hL ψ
    (fun m => (∫ k in latCube L m.1, ‖k‖) * (latCubeScale L) ^ 2) n

private lemma re_inner_latHf_eq_sum_annihilate (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re =
      ∑ n : latModes Λ L, ‖latMom L n.1‖ *
        ∑ γ : Fin 3, ‖annihilate (latTransverseVec Λ L n γ)
          ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
  let idIso : LatSpace Λ L →ₗᵢ[ℂ] LatSpace Λ L := LinearIsometry.id
  have hparse := inner_secondQuantIsometry_dGamma_ofCLM_parseval
    (fun p : latModes Λ L × Fin 3 => latTransverseVec Λ L p.1 p.2)
    (fun f => by rw [Fintype.sum_prod_type]; exact latTransverseVec_parseval Λ hL f)
    idIso (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L)
    ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩
    (fun p => latHf_domain_le_createDomain Λ hL _ ψ.2)
  have h2 : secondQuantIsometry idIso ψ.1 = ψ.1 := by
    ext k; rw [secondQuantIsometry_apply]
    have hclm : idIso.toContinuousLinearMap = ContinuousLinearMap.id ℂ (LatSpace Λ L) := rfl
    rw [hclm, SymHilbert.map_id, ContinuousLinearMap.id_apply]
  have hlhs : ⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ =
      ⟪secondQuantIsometry idIso ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))).toPMap
          ⟨secondQuantIsometry idIso ψ.1,
            secondQuantIsometry_mem_dGamma_ofCLM idIso _ _ (latHf_domain_le_numberOp Λ hL ψ.2)⟩⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [dGamma_ofCLM_apply]
    have hsec_lat : ((latHf Λ L).toPMap ψ) k = dGammaSectorBounded k (latOmegaCLM Λ L) (ψ.1 k) :=
      dGamma_ofCLM_apply (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L) ψ k
    rw [hsec_lat]
    change ⟪ψ.1 k, dGammaSectorBounded k (latOmegaCLM Λ L) (ψ.1 k)⟫_ℂ =
      ⟪(secondQuantIsometry idIso ψ.1) k,
        dGammaSectorBounded k (latOmegaCLM Λ L) ((secondQuantIsometry idIso ψ.1) k)⟫_ℂ
    rw [h2]
  rw [hlhs, hparse, Fintype.sum_prod_type]
  have hω_inner : ∀ (n m : latModes Λ L) (α β : Fin 3),
      ⟪latTransverseVec Λ L n α, latOmegaCLM Λ L (latTransverseVec Λ L m β)⟫_ℂ =
      if m = n then
        ((‖latMom L n.1‖ : ℝ) : ℂ) *
          ⟪vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis α)),
            vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis β))⟫_ℂ
      else 0 := fun n m α β => by
    rw [inner_latTransverseVec_left Λ hL n α]
    change ((latOmegaCLM Λ L (latTransverseVec Λ L m β)).ofLp n).1 α = _
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, latOmegaCLM, latDiagCLM_apply]
      change ((‖latMom L m.1‖ : ℝ) : ℂ) * ((latTransverseVec Λ L m β).ofLp m).1 α = _
      rw [latTransverseVec_apply_same]
      congr 1
      have htr_inner : ⟪vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis α)),
          vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))⟫_ℂ =
          ((transverseProj (latMom L m.1) (stdBasis β) α : ℝ) : ℂ) := by
        rw [PiLp.inner_apply]
        have hsum_c : ∑ ν : Fin 3,
              ⟪(vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis α))).ofLp ν,
                (vecToComplex 3 (transverseProj (latMom L m.1) (stdBasis β))).ofLp ν⟫_ℂ =
            ((∑ ν : Fin 3,
                transverseProj (latMom L m.1) (stdBasis α) ν *
                  transverseProj (latMom L m.1) (stdBasis β) ν : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun ν _ => by simp [vecToComplex, mul_comm]
        rw [hsum_c]
        congr 1
        have h1 : ∑ ν : Fin 3,
            transverseProj (latMom L m.1) (stdBasis α) ν *
              transverseProj (latMom L m.1) (stdBasis β) ν =
            ⟪transverseProj (latMom L m.1) (stdBasis α),
              transverseProj (latMom L m.1) (stdBasis β)⟫_ℝ := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun ν _ => mul_comm _ _
        rw [h1, real_inner_comm, inner_transverseProj_symm, transverseProj_idempotent,
          PiLp.inner_apply, Finset.sum_eq_single α]
        · simp [stdBasis]
        · intro j _ hj; simp [stdBasis, hj]
        · intro hnot; exact (hnot (Finset.mem_univ α)).elim
      exact htr_inner.symm
    · rw [ite_eq_right_iff.mpr fun h => (hmn h).elim]
      change ((‖latMom L n.1‖ : ℝ) : ℂ) * ((latTransverseVec Λ L m β).ofLp n).1 α = 0
      rw [latTransverseVec_apply_ne Λ L (Ne.symm hmn), mul_zero]
  simp_rw [Fintype.sum_prod_type, idIso, LinearIsometry.id_apply, hω_inner]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact latTransverse_parseval_collapse Λ hL ψ (fun m => ‖latMom L m.1‖) n

private lemma latCube_norm_integral_le {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (∫ k in latCube L n, ‖k‖) * (latCubeScale L) ^ 2 ≤ ‖latMom L n‖ + latSpacing L := by
  have hint_norm : IntegrableOn (fun k : Vec3 => ‖k‖) (latCube L n) volume := by
    refine (integrableOn_const (hs := volume_latCube_ne_top hL n)
      (C := ‖latMom L n‖ + latSpacing L)).mono'
      continuous_norm.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_latCube L n)).mpr (Eventually.of_forall fun k hk => ?_))
    rw [Real.norm_of_nonneg (norm_nonneg k)]
    have hd := norm_sub_latMom_le_latSpacing hL hk
    have htri : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
      have := norm_add_le (latMom L n) (k - latMom L n); rwa [add_sub_cancel] at this
    linarith
  have hint_le : ∫ k in latCube L n, ‖k‖ ≤
      (latSpacing L) ^ 3 * (‖latMom L n‖ + latSpacing L) := by
    have hle := setIntegral_mono_on hint_norm
      (integrableOn_const (hs := volume_latCube_ne_top hL n) (C := ‖latMom L n‖ + latSpacing L))
      (measurableSet_latCube L n)
      fun k hk => by
        have hd := norm_sub_latMom_le_latSpacing hL hk
        have htri : ‖k‖ ≤ ‖latMom L n‖ + ‖k - latMom L n‖ := by
          have := norm_add_le (latMom L n) (k - latMom L n); rwa [add_sub_cancel] at this
        linarith
    rw [setIntegral_const, volume_real_latCube hL n, smul_eq_mul] at hle
    exact hle
  calc (∫ k in latCube L n, ‖k‖) * (latCubeScale L) ^ 2
      ≤ ((latSpacing L) ^ 3 * (‖latMom L n‖ + latSpacing L)) * (latCubeScale L) ^ 2 :=
        mul_le_mul_of_nonneg_right hint_le (sq_nonneg _)
    _ = ((latSpacing L) ^ 3 * (latCubeScale L) ^ 2) * (‖latMom L n‖ + latSpacing L) := by ring
    _ = ‖latMom L n‖ + latSpacing L := by rw [latCubeScale_sq_mul_vol hL, one_mul]

/-- For any lattice state `ψ ∈ D(H_f^L)`, its projected embedding
`u_⊥ := Γ(transverseProjLp 3 ∘ ι_L) ψ` lies in `D(H_f)` with
`Re ⟪u_⊥, H_f u_⊥⟫ ≤ Re ⟪ψ, H_f^L ψ⟫ + δ_L Re ⟪ψ, N_L ψ⟫`. -/
theorem re_inner_Hf_transverseProj_latEmbed_le {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    let T_emb : LatSpace Λ L →L[ℂ] TransversePhotonSpace 3 :=
      (transverseProjLp 3).comp (latEmbed Λ hL).toContinuousLinearMap
    have hT_norm : ‖T_emb‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_transverseProjLp_le 3) (latEmbed Λ hL).norm_toContinuousLinearMap_le
          (norm_nonneg _) zero_le_one).trans (by norm_num))
    ∃ hdom : secondQuantContraction T_emb hT_norm ψ.1 ∈ (Hf 3).toPMap.domain,
      (⟪secondQuantContraction T_emb hT_norm ψ.1,
        (Hf 3).toPMap ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩⟫_ℂ).re ≤
      (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
        latSpacing L * (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap
          ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ).re := by
  intro T_emb hT_norm
  set R₀ : ℝ := Λ + 2 * Real.pi
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hsec_eq := fun k => dGammaSector_photonEnergyOp_latEmbed hΛ hL k (ψ.1 k)
  have hnum := (numberOp_mem_domain_iff ψ.1).mp (latHf_domain_le_numberOp Λ hL ψ.2)
  have hdom_sec : ∀ k, (secondQuantContraction T_emb hT_norm ψ.1) k ∈
      (dGammaSector k (photonEnergyOp 3)).toPMap.domain := fun k => by
    rw [secondQuantContraction_apply]; exact (hsec_eq k).1
  have hval_sec : ∀ k,
      (dGammaSector k (photonEnergyOp 3)).toPMap ⟨(secondQuantContraction T_emb hT_norm ψ.1) k, hdom_sec k⟩ =
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb (ψ.1 k)) := fun k => by
    have hsub : (⟨(secondQuantContraction T_emb hT_norm ψ.1) k, hdom_sec k⟩ :
        (dGammaSector k (photonEnergyOp 3)).toPMap.domain) =
        ⟨SymHilbert.map k T_emb (ψ.1 k), (hsec_eq k).1⟩ :=
      Subtype.ext (secondQuantContraction_apply T_emb hT_norm ψ.1 k)
    rw [hsub]
    exact (hsec_eq k).2
  have hdom : secondQuantContraction T_emb hT_norm ψ.1 ∈ (Hf 3).toPMap.domain := by
    refine ⟨hdom_sec, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hnum.mul_left (‖transverseTruncEnergyCLM R₀ hR₀‖ ^ 2))
    rw [hval_sec k]
    have hnorm_u : ‖SymHilbert.map k T_emb (ψ.1 k)‖ ≤ ‖ψ.1 k‖ := by
      calc ‖SymHilbert.map k T_emb (ψ.1 k)‖
          ≤ ‖SymHilbert.map k T_emb‖ * ‖ψ.1 k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T_emb‖ ^ k) * ‖ψ.1 k‖ := mul_le_mul_of_nonneg_right (SymHilbert.norm_map_le k T_emb) (norm_nonneg _)
        _ ≤ 1 * ‖ψ.1 k‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hT_norm) (norm_nonneg _)
        _ = ‖ψ.1 k‖ := one_mul _
    have hbd : ‖dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb (ψ.1 k))‖ ≤
        (k : ℝ) * ‖transverseTruncEnergyCLM R₀ hR₀‖ * ‖ψ.1 k‖ := by
      calc _ ≤ ‖dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀)‖ * ‖SymHilbert.map k T_emb (ψ.1 k)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((k : ℝ) * ‖transverseTruncEnergyCLM R₀ hR₀‖) * ‖ψ.1 k‖ :=
            mul_le_mul (norm_dGammaSectorBounded_le k _) hnorm_u (norm_nonneg _) (by positivity)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hbd
    calc _ ≤ ((k : ℝ) * ‖transverseTruncEnergyCLM R₀ hR₀‖ * ‖ψ.1 k‖) ^ 2 := hsq
      _ = ‖transverseTruncEnergyCLM R₀ hR₀‖ ^ 2 * ((k : ℝ) ^ 2 * ‖ψ.1 k‖ ^ 2) := by ring
  refine ⟨hdom, ?_⟩
  have hmem_amb := secondQuantIsometry_latEmbed_mem_dGamma_ofCLM hL (ambientTruncEnergyCLM R₀ hR₀)
    (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀) ψ.2
  have hHf_eq_Q :
      (⟪secondQuantContraction T_emb hT_norm ψ.1,
        (Hf 3).toPMap ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩⟫_ℂ).re ≤
      (⟪secondQuantIsometry (latEmbed Λ hL) ψ.1,
        (dGamma (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
          (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmem_amb⟩⟫_ℂ).re := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) _ _),
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) _ _)]
    have h1 := (lp.summable_inner (𝕜 := ℂ) (secondQuantContraction T_emb hT_norm ψ.1)
      ((Hf 3).toPMap ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
    have h2 := (lp.summable_inner (𝕜 := ℂ) (secondQuantIsometry (latEmbed Λ hL) ψ.1)
      ((dGamma (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
        (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))).toPMap
        ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmem_amb⟩)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
    refine Summable.tsum_le_tsum (fun k => ?_) h1 h2
    have hlhs_k : ((Hf 3).toPMap ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩) k =
        dGammaSectorBounded k (transverseTruncEnergyCLM R₀ hR₀) (SymHilbert.map k T_emb (ψ.1 k)) :=
      (dGamma_apply (photonEnergyOp 3) ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩ k).trans
        (hval_sec k)
    have hrhs_k : ((dGamma (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
          (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmem_amb⟩) k =
        dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀)
          (SymHilbert.map k (latEmbed Λ hL).toContinuousLinearMap (ψ.1 k)) :=
      (dGamma_ofCLM_apply (ambientTruncEnergyCLM R₀ hR₀) (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀)
        ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmem_amb⟩ k).trans
        (congrArg (dGammaSectorBounded k (ambientTruncEnergyCLM R₀ hR₀))
          (secondQuantIsometry_apply (latEmbed Λ hL) ψ.1 k))
    change (⟪(secondQuantContraction T_emb hT_norm ψ.1) k,
        ((Hf 3).toPMap ⟨secondQuantContraction T_emb hT_norm ψ.1, hdom⟩) k⟫_ℂ).re ≤
      (⟪(secondQuantIsometry (latEmbed Λ hL) ψ.1) k,
        ((dGamma (SelfAdjointOperator.ofCLM (ambientTruncEnergyCLM R₀ hR₀)
          (ambientTruncEnergyCLM_isSelfAdjoint R₀ hR₀))).toPMap
          ⟨secondQuantIsometry (latEmbed Λ hL) ψ.1, hmem_amb⟩) k⟫_ℂ).re
    rw [hlhs_k, hrhs_k, secondQuantContraction_apply, secondQuantIsometry_apply]
    set v : SymHilbert k AmbientPhotonSpace := SymHilbert.map k (latEmbed Λ hL).toContinuousLinearMap (ψ.1 k)
    have hmap_split : SymHilbert.map k T_emb (ψ.1 k) = SymHilbert.map k (transverseProjLp 3) v := by
      dsimp only [T_emb, v]; rw [SymHilbert.map_comp, ContinuousLinearMap.comp_apply]
    rw [hmap_split]
    exact re_inner_sector_transverseTruncEnergy_le R₀ hR₀ k v
  refine hHf_eq_Q.trans ?_
  rw [re_inner_dGamma_ambientTruncEnergy_latEmbed hΛ hL ψ]
  have hlatHf_eq := re_inner_latHf_eq_sum_annihilate Λ hL ψ
  have hnum_eq := (re_inner_numberOp_eq_integral_latAnnField Λ hL ψ).1
  calc ∑ n : latModes Λ L,
        ((∫ k in latCube L n.1, ‖k‖) * (latCubeScale L) ^ 2) *
          ∑ γ : Fin 3,
            ‖annihilate (latTransverseVec Λ L n γ) ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2
      ≤ ∑ n : latModes Λ L,
          (‖latMom L n.1‖ + latSpacing L) *
            ∑ γ : Fin 3,
              ‖annihilate (latTransverseVec Λ L n γ) ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (latCube_norm_integral_le hL n.1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ n : latModes Λ L, ‖latMom L n.1‖ *
            ∑ γ : Fin 3,
              ‖annihilate (latTransverseVec Λ L n γ) ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2) +
          latSpacing L * ∑ n : latModes Λ L, ∑ γ : Fin 3,
              ‖annihilate (latTransverseVec Λ L n γ) ⟨ψ.1, latHf_domain_le_createDomain Λ hL _ ψ.2⟩‖ ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
          latSpacing L * (⟪ψ.1, (numberOp (LatSpace Λ L)).toPMap
            ⟨ψ.1, latHf_domain_le_numberOp Λ hL ψ.2⟩⟫_ℂ).re := by
        rw [hlatHf_eq, hnum_eq]

/-- Strong limit `ψ₀_⊥` lies in `Q(H_f)` with `q_{H_f}[ψ₀_⊥] ≤ a_*` whenever
`Re ⟪ψ_j, H_f^{L_j} ψ_j⟫ → a_*`. -/
theorem limit_mem_Hf_form_and_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀))
    {a_lim : ℝ}
    (ha_lim : Tendsto (fun j =>
      (⟪(ψ j).1, (latHf Λ (L j)).toPMap
        ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re)
      atTop (𝓝 a_lim)) :
    let ψ₀_tr := secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀
    ∃ hmem : ψ₀_tr ∈ ((Hf 3).form (Hf_bddBelow 3)).domain,
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀_tr, hmem⟩ ≤ a_lim := by
  intro ψ₀_tr
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  have hT_norm : ∀ j, ‖(transverseProjLp 3).comp (latEmbed Λ (hL j)).toContinuousLinearMap‖ ≤ 1 := fun j =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_transverseProjLp_le 3) (latEmbed Λ (hL j)).norm_toContinuousLinearMap_le
        (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hdom_j : ∀ j,
      ∃ hmem : secondQuantContraction
          ((transverseProjLp 3).comp (latEmbed Λ (hL j)).toContinuousLinearMap) (hT_norm j) (ψ j).1 ∈
          (Hf 3).toPMap.domain,
        (⟪secondQuantContraction
            ((transverseProjLp 3).comp (latEmbed Λ (hL j)).toContinuousLinearMap) (hT_norm j) (ψ j).1,
          (Hf 3).toPMap ⟨_, hmem⟩⟫_ℂ).re ≤
        (⟪(ψ j).1, (latHf Λ (L j)).toPMap
          ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re +
          latSpacing (L j) * latNumberBound Λ m e := fun j => by
    obtain ⟨hd, hle⟩ := re_inner_Hf_transverseProj_latEmbed_le hΛ (hL j)
      ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩
    refine ⟨hd, hle.trans ?_⟩
    have hnum := latGroundState_numberOp_le hΛ hm e (hL j) (ψ j) (hnorm j) (heig j)
    have hmul := mul_le_mul_of_nonneg_left hnum (latSpacing_pos (hL j)).le
    linarith
  let u_tr : ℕ → ((Hf 3).form (Hf_bddBelow 3)).domain := fun j =>
    ⟨secondQuantContraction
        ((transverseProjLp 3).comp (latEmbed Λ (hL j)).toContinuousLinearMap) (hT_norm j) (ψ j).1,
      ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (hdom_j j).1⟩
  have hu_conv : Tendsto (fun j => (u_tr j : FockSpace (TransversePhotonSpace 3))) atTop (𝓝 ψ₀_tr) := by
    have hcomp_eq : ∀ j, (u_tr j : FockSpace (TransversePhotonSpace 3)) =
        secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3)
          (secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) := fun j => by
      have h := congrArg (fun T : FockSpace (LatSpace Λ (L j)) →L[ℂ] FockSpace (TransversePhotonSpace 3) =>
          T (ψ j).1)
        (secondQuantContraction_comp (transverseProjLp 3) (norm_transverseProjLp_le 3)
          (latEmbed Λ (hL j)).toContinuousLinearMap (latEmbed Λ (hL j)).norm_toContinuousLinearMap_le)
      exact h
    simp_rw [hcomp_eq]
    exact ((secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3)).continuous.tendsto ψ₀).comp hconv
  have hlsc_eps : ∀ ε > 0, ∃ hmem : ψ₀_tr ∈ ((Hf 3).form (Hf_bddBelow 3)).domain,
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀_tr, hmem⟩ ≤ a_lim + ε := fun ε hε => by
    have hrhs_lim : Tendsto (fun j =>
        (⟪(ψ j).1, (latHf Λ (L j)).toPMap
          ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re +
          latSpacing (L j) * latNumberBound Λ m e) atTop (𝓝 a_lim) := by
      simpa using ha_lim.add (hδ0.mul_const (latNumberBound Λ m e))
    have hbd_ev : ∀ᶠ j in atTop, ((Hf 3).form (Hf_bddBelow 3)).eval (u_tr j) ≤ a_lim + ε := by
      filter_upwards [hrhs_lim.eventually (ge_mem_nhds (lt_add_of_pos_right a_lim hε))] with j hj
      have hev : ((Hf 3).form (Hf_bddBelow 3)).eval (u_tr j) =
          (⟪(u_tr j : FockSpace (TransversePhotonSpace 3)),
            (Hf 3).toPMap ⟨(u_tr j).1, (hdom_j j).1⟩⟫_ℂ).re :=
        (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨(u_tr j).1, (hdom_j j).1⟩
      rw [hev]
      exact (hdom_j j).2.trans hj
    exact form_weak_lsc ((Hf 3).form_isClosed (Hf_bddBelow 3)) u_tr hu_conv hbd_ev
  obtain ⟨hmem, _⟩ := hlsc_eps 1 zero_lt_one
  refine ⟨hmem, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨_, hle⟩ := hlsc_eps ε hε
  exact hle

end LimitRegularity

/-! ### Section 3: Continuous Annulus Core, Lattice-to-Continuum Convergence, and Weak Velocity Limit -/

section LatticeConvergence

/-! #### Continuous Transverse Annulus Core `smoothAnnulusSpace` -/

private lemma continuous_vecToComplex3 : Continuous (vecToComplex 3) := by
  have hcoord : ∀ μ : Fin 3, Continuous fun k : Vec3 => ((k μ : ℝ) : ℂ) := fun μ =>
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi hcoord)

private lemma continuousAt_transverseProjC {k : Vec3} (hk : k ≠ 0) (v : Vec3C) :
    ContinuousAt (fun p : Vec3 × Vec3C => transverseProjC p.1 p.2) (k, v) := by
  let F : Vec3 × Vec3C → Vec3C := fun p =>
    p.2 - (⟪vecToComplex 3 p.1, p.2⟫_ℂ / ((‖p.1‖ ^ 2 : ℝ) : ℂ)) • vecToComplex 3 p.1
  have hcontF : ContinuousAt F (k, v) := by
    have h1 : ContinuousAt (fun p : Vec3 × Vec3C => vecToComplex 3 p.1) (k, v) :=
      (continuous_vecToComplex3.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun p : Vec3 × Vec3C => p.2) (k, v) := continuous_snd.continuousAt
    have h3 : ContinuousAt (fun p : Vec3 × Vec3C => ⟪vecToComplex 3 p.1, p.2⟫_ℂ) (k, v) :=
      h1.inner h2
    have h4 : ContinuousAt (fun p : Vec3 × Vec3C => ((‖p.1‖ ^ 2 : ℝ) : ℂ)) (k, v) :=
      (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).pow 2)).continuousAt
    have h4_ne : (((‖k‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    exact h2.sub ((h3.div h4 h4_ne).smul h1)
  have hev : (fun p : Vec3 × Vec3C => transverseProjC p.1 p.2) =ᶠ[𝓝 (k, v)] F := by
    have hopen : IsOpen {p : Vec3 × Vec3C | p.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hk] with p hp
    simp only [transverseProjC, hp, ↓reduceIte, F]
  exact hcontF.congr hev.symm

/-- Low-momentum continuous transverse test functions strictly inside `{0 < ‖k‖ < Λ}`. -/
def lowAnnulusSpace (Λ : ℝ) : Submodule ℂ (TransversePhotonSpace 3) where
  carrier := {f | ∃ (g : Vec3 → Vec3C) (δ : ℝ), 0 < δ ∧ Continuous g ∧
    (∀ k, ‖k‖ < δ ∨ Λ - δ < ‖k‖ → g k = 0) ∧
    (∀ k, transverseProjC k (g k) = g k) ∧
    (f.toLp : Vec3 → Vec3C) =ᵐ[volume] g}
  zero_mem' := ⟨0, 1, zero_lt_one, continuous_const, fun _ _ => rfl,
    fun k => transverseProjC_zero_right k, Lp.coeFn_zero Vec3C 2 volume⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, δ₁, hδ₁, hcont₁, hsupp₁, htr₁, hae₁⟩
      ⟨g₂, δ₂, hδ₂, hcont₂, hsupp₂, htr₂, hae₂⟩
    refine ⟨g₁ + g₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, hcont₁.add hcont₂, ?_, ?_, ?_⟩
    · intro k hk
      simp only [Pi.add_apply]
      rcases hk with hlt | hgt
      · rw [hsupp₁ k (Or.inl (lt_of_lt_of_le hlt (min_le_left _ _))),
          hsupp₂ k (Or.inl (lt_of_lt_of_le hlt (min_le_right _ _))), add_zero]
      · rw [hsupp₁ k (Or.inr (by linarith [min_le_left δ₁ δ₂])),
          hsupp₂ k (Or.inr (by linarith [min_le_right δ₁ δ₂])), add_zero]
    · intro k
      simp only [Pi.add_apply, transverseProjC_add, htr₁ k, htr₂ k]
    · filter_upwards [Lp.coeFn_add f₁.toLp f₂.toLp, hae₁, hae₂] with k hadd h1 h2
      change (f₁.toLp + f₂.toLp) k = g₁ k + g₂ k
      rw [hadd, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c f ⟨g, δ, hδ, hcont, hsupp, htr, hae⟩
    refine ⟨fun k => c • g k, δ, hδ, hcont.const_smul c, ?_, ?_, ?_⟩
    · intro k hk; dsimp only; rw [hsupp k hk, smul_zero]
    · intro k; rw [transverseProjC_smul, htr k]
    · filter_upwards [Lp.coeFn_smul c f.toLp, hae] with k hsm h1
      change (c • f.toLp) k = c • g k
      rw [hsm, Pi.smul_apply, h1]

/-- High-momentum continuous transverse test functions strictly inside `{Λ < ‖k‖ < ∞}`. -/
def highAnnulusSpace (Λ : ℝ) : Submodule ℂ (TransversePhotonSpace 3) where
  carrier := {f | ∃ (g : Vec3 → Vec3C) (δ R : ℝ), 0 < δ ∧ Λ + δ < R ∧ Continuous g ∧
    (∀ k, ‖k‖ < Λ + δ ∨ R < ‖k‖ → g k = 0) ∧
    (∀ k, transverseProjC k (g k) = g k) ∧
    (f.toLp : Vec3 → Vec3C) =ᵐ[volume] g}
  zero_mem' := ⟨0, 1, Λ + 2, zero_lt_one, by linarith, continuous_const, fun _ _ => rfl,
    fun k => transverseProjC_zero_right k, Lp.coeFn_zero Vec3C 2 volume⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, δ₁, R₁, hδ₁, hR₁, hcont₁, hsupp₁, htr₁, hae₁⟩
      ⟨g₂, δ₂, R₂, hδ₂, hR₂, hcont₂, hsupp₂, htr₂, hae₂⟩
    refine ⟨g₁ + g₂, min δ₁ δ₂, max R₁ R₂, lt_min hδ₁ hδ₂,
      lt_of_lt_of_le (by linarith [min_le_left δ₁ δ₂]) (le_max_left R₁ R₂),
      hcont₁.add hcont₂, ?_, ?_, ?_⟩
    · intro k hk
      simp only [Pi.add_apply]
      rcases hk with hlt | hgt
      · rw [hsupp₁ k (Or.inl (by linarith [min_le_left δ₁ δ₂])),
          hsupp₂ k (Or.inl (by linarith [min_le_right δ₁ δ₂])), add_zero]
      · rw [hsupp₁ k (Or.inr (lt_of_le_of_lt (le_max_left _ _) hgt)),
          hsupp₂ k (Or.inr (lt_of_le_of_lt (le_max_right _ _) hgt)), add_zero]
    · intro k
      simp only [Pi.add_apply, transverseProjC_add, htr₁ k, htr₂ k]
    · filter_upwards [Lp.coeFn_add f₁.toLp f₂.toLp, hae₁, hae₂] with k hadd h1 h2
      change (f₁.toLp + f₂.toLp) k = g₁ k + g₂ k
      rw [hadd, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c f ⟨g, δ, R, hδ, hR, hcont, hsupp, htr, hae⟩
    refine ⟨fun k => c • g k, δ, R, hδ, hR, hcont.const_smul c, ?_, ?_, ?_⟩
    · intro k hk; dsimp only; rw [hsupp k hk, smul_zero]
    · intro k; rw [transverseProjC_smul, htr k]
    · filter_upwards [Lp.coeFn_smul c f.toLp, hae] with k hsm h1
      change (c • f.toLp) k = c • g k
      rw [hsm, Pi.smul_apply, h1]

/-- Combined continuous transverse annulus core `lowAnnulusSpace Λ ⊔ highAnnulusSpace Λ`,
vanishing in neighborhoods of `{0}`, `{‖k‖ = Λ}`, and `∞`. -/
def smoothAnnulusSpace (Λ : ℝ) : Submodule ℂ (TransversePhotonSpace 3) :=
  lowAnnulusSpace Λ ⊔ highAnnulusSpace Λ

private lemma memLp_of_continuous_vanishing_outside_ball {g : Vec3 → Vec3C} {R : ℝ} (_hR : 0 ≤ R)
    (hcont : Continuous g) (hsupp : ∀ k, R < ‖k‖ → g k = 0) :
    MemLp g 2 (volume : Measure Vec3) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Vec3) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hvol : (volume : Measure Vec3) (Metric.closedBall (0 : Vec3) R) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hdom : MemLp ((Metric.closedBall (0 : Vec3) R).indicator (fun _ => max M 0)) 2
      (volume : Measure Vec3) :=
    memLp_indicator_const (μ := (volume : Measure Vec3)) 2
      (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : Vec3) R)).nullMeasurableSet
      (max M 0) (Or.inr hvol)
  refine hdom.mono hcont.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  by_cases hk : k ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hk, Real.norm_of_nonneg hM0]
    exact (hM k hk).trans (le_max_left _ _)
  · have hgt : R < ‖k‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk; exact hk
    rw [hsupp k hgt, norm_zero, Set.indicator_of_notMem hk, norm_zero]

lemma lowAnnulusSpace_le_photonMomentumOp_domain (Λ : ℝ) (μ : Fin 3) :
    lowAnnulusSpace Λ ≤ (photonMomentumOp 3 μ).toPMap.domain := by
  rintro f ⟨g, δ, hδ, hcont, hsupp, _, hae⟩
  change MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.toLp k) 2 (volume : Measure Vec3)
  have hcont_m : Continuous (fun k : Vec3 => ((k μ : ℝ) : ℂ) • g k) :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).smul hcont
  have hmem : MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • g k) 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (le_max_right Λ 0) hcont_m fun k hk => by
      rw [hsupp k (Or.inr (by linarith [le_max_left Λ 0])), smul_zero]
  refine hmem.ae_eq ?_
  filter_upwards [hae] with k hk
  rw [hk]

lemma lowAnnulusSpace_le_photonEnergyOp_domain (Λ : ℝ) :
    lowAnnulusSpace Λ ≤ (photonEnergyOp 3).toPMap.domain := by
  rintro f ⟨g, δ, hδ, hcont, hsupp, _, hae⟩
  change MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • f.toLp k) 2 (volume : Measure Vec3)
  have hcont_m : Continuous (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • g k) :=
    (Complex.continuous_ofReal.comp continuous_norm).smul hcont
  have hmem : MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • g k) 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (le_max_right Λ 0) hcont_m fun k hk => by
      rw [hsupp k (Or.inr (by linarith [le_max_left Λ 0])), smul_zero]
  refine hmem.ae_eq ?_
  filter_upwards [hae] with k hk
  rw [hk]

lemma highAnnulusSpace_le_photonMomentumOp_domain (Λ : ℝ) (μ : Fin 3) :
    highAnnulusSpace Λ ≤ (photonMomentumOp 3 μ).toPMap.domain := by
  rintro f ⟨g, δ, R, hδ, hR, hcont, hsupp, _, hae⟩
  change MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.toLp k) 2 (volume : Measure Vec3)
  have hcont_m : Continuous (fun k : Vec3 => ((k μ : ℝ) : ℂ) • g k) :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).smul hcont
  have hmem : MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • g k) 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (le_max_right R 0) hcont_m fun k hk => by
      rw [hsupp k (Or.inr (by linarith [le_max_left R 0])), smul_zero]
  refine hmem.ae_eq ?_
  filter_upwards [hae] with k hk
  rw [hk]

lemma smoothAnnulusSpace_le_photonMomentumOp_domain (Λ : ℝ) (μ : Fin 3) :
    smoothAnnulusSpace Λ ≤ (photonMomentumOp 3 μ).toPMap.domain :=
  sup_le (lowAnnulusSpace_le_photonMomentumOp_domain Λ μ)
    (highAnnulusSpace_le_photonMomentumOp_domain Λ μ)

lemma highAnnulusSpace_transverseUVProj_eq_zero {Λ : ℝ} {f : TransversePhotonSpace 3}
    (hf : f ∈ highAnnulusSpace Λ) :
    transverseUVProj Λ f = 0 := by
  obtain ⟨g, δ, R, hδ, _, _, hsupp, _, hae⟩ := hf
  apply TransversePhotonSpace.ext_ae
  unfold transverseUVProj
  filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet f,
    hae, Lp.coeFn_zero Vec3C 2 volume] with k h1 h2 h0
  change (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ} _ f).toLp k = (0 : AmbientPhotonSpace) k
  rw [h1, h0]
  by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ Λ}
  · rw [Set.indicator_of_mem hk, h2, hsupp k (Or.inl (by change ‖k‖ ≤ Λ at hk; linarith))]; rfl
  · rw [Set.indicator_of_notMem hk]; rfl

lemma photonMomentumOp_mem_highAnnulusSpace {Λ : ℝ} (μ : Fin 3) {f : TransversePhotonSpace 3}
    (hf : f ∈ highAnnulusSpace Λ) :
    (photonMomentumOp 3 μ).toPMap ⟨f, highAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩ ∈
      highAnnulusSpace Λ := by
  obtain ⟨g, δ, R, hδ, hR, hcont, hsupp, htr, hae⟩ := id hf
  refine ⟨fun k => ((k μ : ℝ) : ℂ) • g k, δ, R, hδ, hR,
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).smul hcont,
    fun k hk => by dsimp only; rw [hsupp k hk, smul_zero],
    fun k => by dsimp only; rw [transverseProjC_smul, htr k], ?_⟩
  filter_upwards [transverseMultOp_coeFn_ae 3
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
      ⟨f, highAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩,
    hae] with k h1 h2
  change ((transverseMultOp 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).toPMap
      ⟨f, highAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩).toLp k = _
  rw [h1, h2]

private def linRamp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

private lemma continuous_linRamp (a b : ℝ) : Continuous (linRamp a b) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma linRamp_nonneg (a b x : ℝ) : 0 ≤ linRamp a b x := le_max_left _ _

private lemma linRamp_le_one (a b x : ℝ) : linRamp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma linRamp_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : linRamp a b x = 0 := by
  unfold linRamp
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma linRamp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : linRamp a b x = 1 := by
  unfold linRamp
  have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith : 0 < b - a)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma L2_norm_sq_eq_integral (u : AmbientPhotonSpace) :
    ‖u‖ ^ 2 = ∫ k : Vec3, ‖u k‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [h1, L2.inner_def]
  change Complex.reCLM (∫ k : Vec3, ⟪u k, u k⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (u k)

/-- Every continuous transverse function vanishing near `{0}`, `{‖k‖ = Λ}`, and `∞` splits as
a sum in `smoothAnnulusSpace Λ = lowAnnulusSpace Λ ⊔ highAnnulusSpace Λ`. -/
private lemma mem_smoothAnnulusSpace_of_annulus_rep {Λ : ℝ} {f : TransversePhotonSpace 3}
    {g : Vec3 → Vec3C} {δ R : ℝ} (hδ : 0 < δ) (hR : Λ + δ < R) (hcont : Continuous g)
    (hsupp : ∀ k, ‖k‖ < δ ∨ |‖k‖ - Λ| < δ ∨ R < ‖k‖ → g k = 0)
    (htr : ∀ k, transverseProjC k (g k) = g k)
    (hae : (f.toLp : Vec3 → Vec3C) =ᵐ[volume] g) :
    f ∈ smoothAnnulusSpace Λ := by
  let gL : Vec3 → Vec3C := fun k => if ‖k‖ ≤ Λ then g k else 0
  let gH : Vec3 → Vec3C := fun k => if Λ < ‖k‖ then g k else 0
  have hcontL : Continuous gL := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : ‖k‖ < Λ + δ
    · have hev : gL =ᶠ[𝓝 k] g := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with q hq
        dsimp only [gL]
        by_cases hqL : ‖q‖ ≤ Λ
        · simp [hqL]
        · simp only [hqL, ↓reduceIte]
          have habs : |‖q‖ - Λ| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          exact (hsupp q (Or.inr (Or.inl habs))).symm
      exact hcont.continuousAt.congr hev.symm
    · have hkgt : Λ - δ < ‖k‖ := by linarith
      have hev : gL =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hkgt] with q hq
        dsimp only [gL]
        by_cases hqL : ‖q‖ ≤ Λ
        · simp only [hqL, ↓reduceIte]
          have habs : |‖q‖ - Λ| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          exact hsupp q (Or.inr (Or.inl habs))
        · simp [hqL]
      exact continuousAt_const.congr hev.symm
  have hcontH : Continuous gH := by
    have heq : gH = fun k => g k - gL k := funext fun k => by
      dsimp only [gH, gL]
      by_cases hk : ‖k‖ ≤ Λ
      · simp [hk, not_lt.mpr hk]
      · simp [hk, lt_of_not_ge hk]
    rw [heq]; exact hcont.sub hcontL
  have hsuppL : ∀ k, ‖k‖ < δ ∨ Λ - δ < ‖k‖ → gL k = 0 := fun k hk => by
    dsimp only [gL]
    by_cases hle : ‖k‖ ≤ Λ
    · simp only [hle, ↓reduceIte]
      rcases hk with hlt | hgt
      · exact hsupp k (Or.inl hlt)
      · exact hsupp k (Or.inr (Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)))
    · simp [hle]
  have hsuppH : ∀ k, ‖k‖ < Λ + δ ∨ R < ‖k‖ → gH k = 0 := fun k hk => by
    dsimp only [gH]
    by_cases hgt : Λ < ‖k‖
    · simp only [hgt, ↓reduceIte]
      rcases hk with hlt | hbig
      · exact hsupp k (Or.inr (Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)))
      · exact hsupp k (Or.inr (Or.inr hbig))
    · simp [hgt]
  have htrL : ∀ k, transverseProjC k (gL k) = gL k := fun k => by
    dsimp only [gL]; split_ifs; exact htr k; exact transverseProjC_zero_right k
  have htrH : ∀ k, transverseProjC k (gH k) = gH k := fun k => by
    dsimp only [gH]; split_ifs; exact htr k; exact transverseProjC_zero_right k
  have hmemL : MemLp gL 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (le_max_right Λ 0) hcontL fun k hk =>
      hsuppL k (Or.inr (by linarith [le_max_left Λ 0]))
  have hmemH : MemLp gH 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (le_max_right R 0) hcontH fun k hk =>
      hsuppH k (Or.inr (by linarith [le_max_left R 0]))
  let fL : TransversePhotonSpace 3 := TransversePhotonSpace.mk (hmemL.toLp gL) (by
    filter_upwards [hmemL.coeFn_toLp] with k hk
    rw [hk, ← htrL k]; exact transverseProjC_ortho k (gL k))
  let fH : TransversePhotonSpace 3 := TransversePhotonSpace.mk (hmemH.toLp gH) (by
    filter_upwards [hmemH.coeFn_toLp] with k hk
    rw [hk, ← htrH k]; exact transverseProjC_ortho k (gH k))
  have hf_eq : f = fL + fH := by
    apply TransversePhotonSpace.ext_ae
    filter_upwards [hae, Lp.coeFn_add fL.toLp fH.toLp, hmemL.coeFn_toLp, hmemH.coeFn_toLp] with k h1 hadd hL hH
    change f.toLp k = (fL.toLp + fH.toLp) k
    rw [h1, hadd, Pi.add_apply]
    change g k = (hmemL.toLp gL) k + (hmemH.toLp gH) k
    rw [hL, hH]
    dsimp only [gL, gH]
    by_cases hk : ‖k‖ ≤ Λ
    · simp [hk, not_lt.mpr hk]
    · simp [hk, lt_of_not_ge hk]
  rw [hf_eq]
  exact Submodule.add_mem_sup
    ⟨gL, δ, hδ, hcontL, hsuppL, htrL, hmemL.coeFn_toLp⟩
    ⟨gH, δ, R, hδ, hR, hcontH, hsuppH, htrH, hmemH.coeFn_toLp⟩

/-- `smoothAnnulusSpace Λ` is graph-dense in `photonMomentumOp 3 μ` for every `Λ > 0` and `μ : Fin 3`. -/
theorem smoothAnnulusSpace_approx_photonMomentumOp {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (f : (photonMomentumOp 3 μ).toPMap.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : TransversePhotonSpace 3) (hh : h ∈ smoothAnnulusSpace Λ),
      ‖h - f.1‖ < ε ∧
      ‖(photonMomentumOp 3 μ).toPMap ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh⟩ -
        (photonMomentumOp 3 μ).toPMap f‖ < ε := by
  let A : ℕ → Set Vec3 := fun n =>
    {k : Vec3 | 1 / ((n : ℝ) + 1) ≤ ‖k‖ ∧ 1 / ((n : ℝ) + 1) ≤ |‖k‖ - Λ| ∧ ‖k‖ ≤ (n : ℝ) + Λ + 2}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      ((isClosed_le continuous_const (continuous_abs.comp (continuous_norm.sub continuous_const))).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet)
  have hae_avoid : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ ≠ 0 ∧ ‖k‖ ≠ Λ := by
    have h0 : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = 0} :=
      compl_mem_ae_iff.mpr (volume_sphere_zero 0)
    have hL : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = Λ} :=
      compl_mem_ae_iff.mpr (volume_sphere_zero Λ)
    filter_upwards [h0, hL] with k hk0 hkL
    exact ⟨hk0, hkL⟩
  have hnorm1_lim : Tendsto (fun n => ∫ k : Vec3, ‖(A n)ᶜ.indicator (f.1.toLp : Vec3 → Vec3C) k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖f.1.toLp k‖ ^ 2)
      (fun n => ((Lp.aestronglyMeasurable f.1.toLp).indicator (hA_meas n).compl).norm.pow 2)
      ((Lp.memLp f.1.toLp).norm.integrable_sq)
      (fun n => Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hk : k ∈ (A n)ᶜ
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
      ?_
    filter_upwards [hae_avoid] with k ⟨hk0, hkL⟩
    have hpos1 : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk0)
    have hpos2 : 0 < |‖k‖ - Λ| := abs_pos.mpr (sub_ne_zero.mpr hkL)
    obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / ‖k‖)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / |‖k‖ - Λ|)
    obtain ⟨N3, hN3⟩ := exists_nat_gt ‖k‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max (max N1 N2) N3)] with n hn
    have h1 : 1 / ((n : ℝ) + 1) ≤ ‖k‖ := by
      have hN1_le : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      have hgt : 1 / ‖k‖ < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hpos1).mp hgt; linarith
    have h2 : 1 / ((n : ℝ) + 1) ≤ |‖k‖ - Λ| := by
      have hN2_le : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hgt : 1 / |‖k‖ - Λ| < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hpos2).mp hgt; linarith
    have h3 : ‖k‖ ≤ (n : ℝ) + Λ + 2 := by
      have hN3_le : (N3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
      linarith
    have hmemA : k ∈ A n := ⟨h1, h2, h3⟩
    have hnot : k ∉ (A n)ᶜ := fun h => h hmemA
    simp [hnot]
  have hf_mom : MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.1.toLp k) 2 (volume : Measure Vec3) := f.2
  have hnorm2_lim : Tendsto (fun n => ∫ k : Vec3,
        ‖(A n)ᶜ.indicator (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.1.toLp k) k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖((k μ : ℝ) : ℂ) • f.1.toLp k‖ ^ 2)
      (fun n => (hf_mom.aestronglyMeasurable.indicator (hA_meas n).compl).norm.pow 2)
      hf_mom.norm.integrable_sq
      (fun n => Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hk : k ∈ (A n)ᶜ
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
      ?_
    filter_upwards [hae_avoid] with k ⟨hk0, hkL⟩
    have hpos1 : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk0)
    have hpos2 : 0 < |‖k‖ - Λ| := abs_pos.mpr (sub_ne_zero.mpr hkL)
    obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / ‖k‖)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / |‖k‖ - Λ|)
    obtain ⟨N3, hN3⟩ := exists_nat_gt ‖k‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max (max N1 N2) N3)] with n hn
    have h1 : 1 / ((n : ℝ) + 1) ≤ ‖k‖ := by
      have hN1_le : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      have hgt : 1 / ‖k‖ < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hpos1).mp hgt; linarith
    have h2 : 1 / ((n : ℝ) + 1) ≤ |‖k‖ - Λ| := by
      have hN2_le : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hgt : 1 / |‖k‖ - Λ| < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hpos2).mp hgt; linarith
    have h3 : ‖k‖ ≤ (n : ℝ) + Λ + 2 := by
      have hN3_le : (N3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
      linarith
    have hmemA : k ∈ A n := ⟨h1, h2, h3⟩
    have hnot : k ∉ (A n)ᶜ := fun h => h hmemA
    simp [hnot]
  have hev1 := hnorm1_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))
  have hev2 := hnorm2_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  let f1 : TransversePhotonSpace 3 := transverseIndicatorCLM (A n) (hA_meas n) f.1
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  let R : ℝ := (n : ℝ) + Λ + 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hR_gt : Λ + δ < R := by
    have hle1 : δ ≤ 1 := by
      dsimp only [δ]; rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    dsimp only [R]; linarith
  have hf1_dom : f1 ∈ (photonMomentumOp 3 μ).toPMap.domain := by
    change MemLp (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f1.toLp k) 2 (volume : Measure Vec3)
    have hmem_ind : MemLp ((A n).indicator (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.1.toLp k)) 2
        (volume : Measure Vec3) := hf_mom.indicator (hA_meas n).nullMeasurableSet
    refine hmem_ind.ae_eq ?_
    filter_upwards [transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) f.1] with k hk
    rw [hk]
    by_cases hka : k ∈ A n <;> simp [hka]
  have hdiff1 : ‖f1 - f.1‖ < ε / 2 := by
    have hsq : ‖f1 - f.1‖ ^ 2 = ∫ k : Vec3, ‖(A n)ᶜ.indicator (f.1.toLp : Vec3 → Vec3C) k‖ ^ 2 := by
      rw [← TransversePhotonSpace.norm_toLp, L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f1.toLp f.1.toLp,
        transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) f.1] with k hsub hind
      change ‖(f1.toLp - f.1.toLp) k‖ ^ 2 = _
      rw [hsub, Pi.sub_apply, hind]
      by_cases hka : k ∈ A n
      · have hnot : k ∉ (A n)ᶜ := fun h => h hka
        simp [hka, hnot]
      · have hmemc : k ∈ (A n)ᶜ := hka
        simp [hka, hmemc]
    have hsq_lt : ‖f1 - f.1‖ ^ 2 < (ε / 2) ^ 2 := hsq.symm ▸ hn1
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq_lt
  have hdiff2 : ‖(photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩ - (photonMomentumOp 3 μ).toPMap f‖ < ε / 2 := by
    have hsq : ‖(photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩ - (photonMomentumOp 3 μ).toPMap f‖ ^ 2 =
        ∫ k : Vec3, ‖(A n)ᶜ.indicator (fun k : Vec3 => ((k μ : ℝ) : ℂ) • f.1.toLp k) k‖ ^ 2 := by
      rw [← TransversePhotonSpace.norm_toLp, L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩).toLp
          ((photonMomentumOp 3 μ).toPMap f).toLp,
        transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable ⟨f1, hf1_dom⟩,
        transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable f,
        transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) f.1] with k hsub h1 h2 hind
      change ‖(((photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩).toLp - ((photonMomentumOp 3 μ).toPMap f).toLp) k‖ ^ 2 = _
      rw [hsub, Pi.sub_apply]
      change ‖((transverseMultOp 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).toPMap
          ⟨f1, hf1_dom⟩).toLp k -
        ((transverseMultOp 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).toPMap f).toLp k‖ ^ 2 = _
      rw [h1, h2, hind]
      by_cases hka : k ∈ A n
      · have hnot : k ∉ (A n)ᶜ := fun h => h hka
        simp [hka, hnot]
      · have hmemc : k ∈ (A n)ᶜ := hka
        simp [hka, hmemc]
    have hsq_lt : ‖(photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩ - (photonMomentumOp 3 μ).toPMap f‖ ^ 2 < (ε / 2) ^ 2 :=
      hsq.symm ▸ hn2
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq_lt
  let η : ℝ := ε / (4 * (R + 2))
  have hη : 0 < η := by dsimp only [η, R]; positivity
  obtain ⟨g₀, _, hg₀_err, hg₀_cont, hg₀_memLp⟩ :=
    (Lp.memLp f1.toLp).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hη).ne'
  let χ : Vec3 → ℝ := fun k =>
    linRamp (δ / 2) δ ‖k‖ * linRamp (δ / 2) δ |‖k‖ - Λ| * linRamp (-(R + 1)) (-R) (-‖k‖)
  have hχ_cont : Continuous χ :=
    (((continuous_linRamp _ _).comp continuous_norm).mul
      ((continuous_linRamp _ _).comp (continuous_abs.comp (continuous_norm.sub continuous_const)))).mul
      ((continuous_linRamp _ _).comp continuous_norm.neg)
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k =>
    mul_nonneg (mul_nonneg (linRamp_nonneg _ _ _) (linRamp_nonneg _ _ _)) (linRamp_nonneg _ _ _)
  have hχ_le1 : ∀ k, χ k ≤ 1 := fun k => by
    have h1 := linRamp_le_one (δ / 2) δ ‖k‖
    have h2 := linRamp_le_one (δ / 2) δ |‖k‖ - Λ|
    have h3 := linRamp_le_one (-(R + 1)) (-R) (-‖k‖)
    have h12 : linRamp (δ / 2) δ ‖k‖ * linRamp (δ / 2) δ |‖k‖ - Λ| ≤ 1 :=
      (mul_le_mul h1 h2 (linRamp_nonneg _ _ _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul h12 h3 (linRamp_nonneg _ _ _) zero_le_one).trans (by norm_num)
  have hχ_one_on_A : ∀ k ∈ A n, χ k = 1 := fun k ⟨hk1, hk2, hk3⟩ => by
    dsimp only [χ]
    rw [linRamp_eq_one (by linarith) hk1, linRamp_eq_one (by linarith) hk2,
      linRamp_eq_one (by linarith) (by linarith : -R ≤ -‖k‖)]
    ring
  have hχ_zero : ∀ k, ‖k‖ < δ / 2 ∨ |‖k‖ - Λ| < δ / 2 ∨ R + 1 < ‖k‖ → χ k = 0 := fun k hk => by
    dsimp only [χ]
    rcases hk with h1 | h2 | h3
    · rw [linRamp_eq_zero (by linarith) h1.le]; ring
    · rw [linRamp_eq_zero (by linarith) h2.le]; ring
    · rw [linRamp_eq_zero (by linarith) (by linarith : -‖k‖ ≤ -(R + 1))]; ring
  let g : Vec3 → Vec3C := fun k => (χ k : ℂ) • transverseProjC k (g₀ k)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : ‖k‖ < δ / 2
    · have hev : g =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with q hq
        dsimp only [g]; rw [hχ_zero q (Or.inl hq)]; simp
      exact continuousAt_const.congr hev.symm
    · have hk_ne : k ≠ 0 := fun h0 => hk (by rw [h0, norm_zero]; positivity)
      have hproj_at : ContinuousAt (fun q : Vec3 => transverseProjC q (g₀ q)) k := by
        have hpair : ContinuousAt (fun q : Vec3 => (q, g₀ q)) k :=
          continuousAt_id.prodMk hg₀_cont.continuousAt
        exact (continuousAt_transverseProjC hk_ne (g₀ k)).comp (f := fun q : Vec3 => (q, g₀ q)) hpair
      exact (Complex.continuous_ofReal.comp hχ_cont).continuousAt.smul hproj_at
  have hg_supp : ∀ k, ‖k‖ < δ / 2 ∨ |‖k‖ - Λ| < δ / 2 ∨ R + 1 < ‖k‖ → g k = 0 := fun k hk => by
    dsimp only [g]; rw [hχ_zero k hk]; simp
  have hg_tr : ∀ k, transverseProjC k (g k) = g k := fun k => by
    dsimp only [g]
    by_cases hk : k = 0
    · rw [hk, transverseProjC_zero_left, transverseProjC_zero_left, smul_zero]
    · rw [transverseProjC_smul]
      congr 1
      exact transverseProjC_eq_self_of_ortho hk (transverseProjC_ortho k (g₀ k))
  have hg_memLp : MemLp g 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (by dsimp only [R]; positivity : 0 ≤ R + 1)
      hg_cont fun k hk => hg_supp k (Or.inr (Or.inr hk))
  let h : TransversePhotonSpace 3 := TransversePhotonSpace.mk (hg_memLp.toLp g) (by
    filter_upwards [hg_memLp.coeFn_toLp] with k hk
    rw [hk, ← hg_tr k]; exact transverseProjC_ortho k (g k))
  have hh_mem : h ∈ smoothAnnulusSpace Λ :=
    mem_smoothAnnulusSpace_of_annulus_rep (by positivity : 0 < δ / 2) (by dsimp only [R]; linarith)
      hg_cont hg_supp hg_tr hg_memLp.coeFn_toLp
  have hpt_bound : ∀ᵐ k ∂(volume : Measure Vec3),
      ‖h.toLp k - f1.toLp k‖ ≤ ‖f1.toLp k - g₀ k‖ ∧
      (R + 1 < ‖k‖ → h.toLp k - f1.toLp k = 0) := by
    filter_upwards [hg_memLp.coeFn_toLp, transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) f.1,
      f1.ae_transverse, ae_forall_coord_ne_zero] with k hg_k hf1_ind hf1_tr hkne
    have hk_ne : k ≠ 0 := fun hz => hkne 0 (by simp [hz])
    have hf1_proj : transverseProjC k (f1.toLp k) = f1.toLp k :=
      transverseProjC_eq_self_of_ortho hk_ne hf1_tr
    have hf1_eq : f1.toLp k = (χ k : ℂ) • transverseProjC k (f1.toLp k) := by
      rw [hf1_proj]
      by_cases hka : k ∈ A n
      · rw [hχ_one_on_A k hka]; simp
      · rw [hf1_ind, Set.indicator_of_notMem hka, smul_zero]
    have hdiff_eq : h.toLp k - f1.toLp k = (χ k : ℂ) • transverseProjC k (g₀ k - f1.toLp k) := by
      change (hg_memLp.toLp g) k - f1.toLp k = _
      rw [hg_k]
      conv_lhs => rw [hf1_eq]
      dsimp only [g]
      rw [← smul_sub, show transverseProjC k (g₀ k) - transverseProjC k (f1.toLp k) =
        transverseProjC k (g₀ k - f1.toLp k) by
        rw [sub_eq_add_neg, sub_eq_add_neg, transverseProjC_add]
        congr 1; simpa using (transverseProjC_smul k (-1 : ℂ) (f1.toLp k)).symm]
    refine ⟨?_, fun hkbig => ?_⟩
    · rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn k)]
      calc χ k * ‖transverseProjC k (g₀ k - f1.toLp k)‖
          ≤ 1 * ‖g₀ k - f1.toLp k‖ := mul_le_mul (hχ_le1 k) (norm_transverseProjC_le k _) (norm_nonneg _) zero_le_one
        _ = ‖f1.toLp k - g₀ k‖ := by rw [one_mul, norm_sub_rev]
    · rw [hdiff_eq, hχ_zero k (Or.inr (Or.inr hkbig))]; simp
  have hg₀_norm : ‖f1.toLp - hg₀_memLp.toLp g₀‖ ≤ η := by
    have heq : eLpNorm (f1.toLp - hg₀_memLp.toLp g₀) 2 volume =
        eLpNorm ((f1.toLp : Vec3 → Vec3C) - g₀) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f1.toLp (hg₀_memLp.toLp g₀), hg₀_memLp.coeFn_toLp] with k h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    rw [Lp.norm_def, heq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_err).trans_eq (ENNReal.toReal_ofReal hη.le)
  have hh_f1 : ‖h - f1‖ ≤ η := by
    rw [← TransversePhotonSpace.norm_toLp]
    change ‖h.toLp - f1.toLp‖ ≤ η
    refine le_trans ?_ hg₀_norm
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub h.toLp f1.toLp, Lp.coeFn_sub f1.toLp (hg₀_memLp.toLp g₀),
      hg₀_memLp.coeFn_toLp, hpt_bound] with k h1 h2 h3 ⟨hbd, _⟩
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3]
    exact hbd
  have hh_f1_mom : ‖(photonMomentumOp 3 μ).toPMap
        ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh_mem⟩ -
      (photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩‖ ≤ (R + 1) * η := by
    rw [← TransversePhotonSpace.norm_toLp]
    have hR1 : 0 ≤ R + 1 := by dsimp only [R]; positivity
    have hscale : ‖((R + 1 : ℝ) : ℂ) • (f1.toLp - hg₀_memLp.toLp g₀)‖ ≤ (R + 1) * η := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR1]
      exact mul_le_mul_of_nonneg_left hg₀_norm hR1
    refine le_trans ?_ hscale
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub
        ((photonMomentumOp 3 μ).toPMap ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh_mem⟩).toLp
        ((photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩).toLp,
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
        ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh_mem⟩,
      transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable ⟨f1, hf1_dom⟩,
      Lp.coeFn_smul ((R + 1 : ℝ) : ℂ) (f1.toLp - hg₀_memLp.toLp g₀),
      Lp.coeFn_sub f1.toLp (hg₀_memLp.toLp g₀), hg₀_memLp.coeFn_toLp, hpt_bound]
      with k hsub h1 h2 hsm hsub2 hg0 ⟨hbd, hzero⟩
    change ‖(((photonMomentumOp 3 μ).toPMap ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh_mem⟩).toLp -
        ((photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩).toLp) k‖ ≤ _
    rw [hsub, Pi.sub_apply]
    dsimp only [photonMomentumOp]
    rw [h1, h2, ← smul_sub, hsm, Pi.smul_apply, hsub2, Pi.sub_apply, hg0,
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hR1]
    by_cases hk : R + 1 < ‖k‖
    · rw [hzero hk, norm_zero, mul_zero]; positivity
    · have hle : |k μ| ≤ R + 1 := (PiLp.norm_apply_le k μ).trans (le_of_not_gt hk)
      exact mul_le_mul hle hbd (norm_nonneg _) hR1
  have hη_lt : η < ε / 2 := by
    dsimp only [η, R]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hRη_lt : (R + 1) * η < ε / 2 := by
    dsimp only [η]
    have hden : 0 < 4 * (R + 2) := by dsimp only [R]; positivity
    have h1 : (R + 1) * (ε / (4 * (R + 2))) = ((R + 1) / (2 * (R + 2))) * (ε / 2) := by
      field_simp [hden.ne']; ring
    rw [h1]
    have hfrac : (R + 1) / (2 * (R + 2)) < 1 := by
      rw [div_lt_one (by dsimp only [R]; positivity)]; dsimp only [R]; linarith
    nlinarith
  refine ⟨h, hh_mem, ?_, ?_⟩
  · calc ‖h - f.1‖ = ‖(h - f1) + (f1 - f.1)‖ := by congr 1; abel
      _ ≤ ‖h - f1‖ + ‖f1 - f.1‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hh_f1.trans_lt hη_lt) hdiff1
      _ = ε := add_halves ε
  · calc ‖(photonMomentumOp 3 μ).toPMap ⟨h, _⟩ - (photonMomentumOp 3 μ).toPMap f‖
        = ‖((photonMomentumOp 3 μ).toPMap ⟨h, _⟩ - (photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩) +
            ((photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩ - (photonMomentumOp 3 μ).toPMap f)‖ := by
          congr 1; abel
      _ ≤ ‖(photonMomentumOp 3 μ).toPMap ⟨h, _⟩ - (photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩‖ +
          ‖(photonMomentumOp 3 μ).toPMap ⟨f1, hf1_dom⟩ - (photonMomentumOp 3 μ).toPMap f‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hh_f1_mom.trans_lt hRη_lt) hdiff2
      _ = ε := add_halves ε

/-! #### Lattice-to-Continuum One-Particle Convergence -/

private lemma norm_latMom_ge_latSpacing {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    latSpacing L ≤ ‖latMom L n‖ := by
  have hex : ∃ μ : Fin 3, n μ ≠ 0 := by
    by_contra h; push Not at h; exact hn (funext h)
  obtain ⟨μ, hμ⟩ := hex
  have h1 : (1 : ℝ) ≤ |(n μ : ℝ)| := by
    have : (1 : ℤ) ≤ |n μ| := Int.one_le_abs hμ
    exact_mod_cast this
  have hcoord : latSpacing L ≤ |latMom L n μ| := by
    rw [latMom_apply, abs_mul, abs_of_pos (latSpacing_pos hL)]
    nlinarith [latSpacing_pos hL]
  exact hcoord.trans (PiLp.norm_apply_le (latMom L n) μ)

/-- Strong `L²` convergence of embedded lattice coupling vectors `ι_{L_j} u_{L_j,μ} → incl u_{Λ,μ}`. -/
theorem tendsto_latEmbed_latCouplingVec {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    Tendsto (fun j => latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ)) atTop
      (𝓝 (TransversePhotonSpace.incl 3 (sharpCouplingVec hΛ μ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  let F : ℕ → Vec3 → Vec3C := fun j k =>
    ∑ n : latModes Λ (L j),
      (latCube (L j) n.1).indicator
        (fun _ => (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖))⁻¹ : ℝ) : ℂ) •
          vecToComplex 3 (transverseProj (latMom (L j) n.1) (stdBasis μ))) k
  have hF_ae : ∀ j, (latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ) : Vec3 → Vec3C) =ᵐ[volume] F j :=
    fun j => latEmbed_latCouplingVec_ae Λ (hL j) μ
  have hsq_eq : ∀ j, ‖latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ) -
      TransversePhotonSpace.incl 3 (sharpCouplingVec hΛ μ)‖ ^ 2 =
      ∫ k : Vec3, ‖F j k - sharpCouplingFun Λ μ k‖ ^ 2 := fun j => by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ))
        (sharpCouplingVec hΛ μ).toLp, hF_ae j, sharpCouplingVec_coeFn_ae hΛ μ] with k hsub h1 h2
    change ‖(latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ) - (sharpCouplingVec hΛ μ).toLp) k‖ ^ 2 = _
    rw [hsub, Pi.sub_apply, h1, h2]
  -- Dominated convergence on `∫ k, ‖F j k - sharpCouplingFun Λ μ k‖²`.
  let Rbox : ℝ := Λ + 2 * Real.pi
  have hRbox : 0 < Rbox := by dsimp only [Rbox]; positivity
  have ⟨hint_box, _⟩ := integrableOn_inv_norm_closedBox hRbox
  have hmeas_box : MeasurableSet (closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)) := by
    have heq : closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox) =
        (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) ⁻¹'
          Set.univ.pi (fun _ : Fin 3 => Set.Icc (-Rbox) Rbox) := by
      ext k; simp [closedBox, Set.mem_Icc, Pi.le_def, forall_and]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
  let dom : Vec3 → ℝ :=
    (closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)).indicator
      (fun k => 4 * ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹)
  have hdom_int : Integrable dom volume := by
    rw [integrable_indicator_iff hmeas_box]
    exact hint_box.const_mul (4 * ((2 * Real.pi) ^ 3)⁻¹)
  have hF_bd : ∀ j k, ‖F j k‖ ^ 2 ≤
      (closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)).indicator
        (fun k => ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹) k := fun j k => by
    by_cases hex : ∃ n : latModes Λ (L j), k ∈ latCube (L j) n.1
    · obtain ⟨n, hkn⟩ := hex
      have hF_val : F j k =
          (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖))⁻¹ : ℝ) : ℂ) •
            vecToComplex 3 (transverseProj (latMom (L j) n.1) (stdBasis μ)) := by
        dsimp only [F]
        rw [Finset.sum_eq_single n]
        · exact Set.indicator_of_mem hkn _
        · intro m _ hmn
          have hnot : k ∉ latCube (L j) m.1 :=
            Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn
          exact Set.indicator_of_notMem hnot _
        · intro hnot; exact (hnot (Finset.mem_univ n)).elim
      have hn_ne : n.1 ≠ 0 := ((mem_latModes_iff (hL j)).mp n.2).1
      have hn_le : ‖latMom (L j) n.1‖ ≤ Λ := ((mem_latModes_iff (hL j)).mp n.2).2
      have hκ_ge : latSpacing (L j) ≤ ‖latMom (L j) n.1‖ := norm_latMom_ge_latSpacing (hL j) hn_ne
      have hd : ‖k - latMom (L j) n.1‖ ≤ (Real.sqrt 3 / 2) * latSpacing (L j) :=
        norm_sub_latMom_le_of_mem_latCube (hL j) hkn
      have htri1 : ‖k‖ ≤ ‖latMom (L j) n.1‖ + ‖k - latMom (L j) n.1‖ := by
        have := norm_add_le (latMom (L j) n.1) (k - latMom (L j) n.1); rwa [add_sub_cancel] at this
      have htri2 : ‖latMom (L j) n.1‖ ≤ ‖k‖ + ‖k - latMom (L j) n.1‖ := by
        have := norm_add_le k (latMom (L j) n.1 - k)
        rwa [add_sub_cancel, norm_sub_rev] at this
      have hsq3 : Real.sqrt 3 < 2 := by
        have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using this
      have hk_pos : 0 < ‖k‖ := by
        have h1 : 0 < (1 - Real.sqrt 3 / 2) * latSpacing (L j) :=
          mul_pos (by linarith) (latSpacing_pos (hL j))
        linarith
      have hk_le_2κ : ‖k‖ ≤ 2 * ‖latMom (L j) n.1‖ := by
        have h1 : (Real.sqrt 3 / 2) * latSpacing (L j) ≤ ‖latMom (L j) n.1‖ := by
          nlinarith [latSpacing_pos (hL j)]
        linarith
      have hk_box : k ∈ closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox) := fun ν => by
        have hsp := latSpacing_le_two_pi (hL j)
        have hd1 := norm_sub_latMom_le_latSpacing (hL j) hkn
        have hkR : ‖k‖ ≤ Rbox := by dsimp only [Rbox]; linarith
        exact abs_le.mp ((PiLp.norm_apply_le k ν).trans hkR)
      rw [Set.indicator_of_mem hk_box, hF_val, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity)]
      have htr_norm : ‖vecToComplex 3 (transverseProj (latMom (L j) n.1) (stdBasis μ))‖ ^ 2 ≤ 1 := by
        rw [vecToComplex_transverseProj]
        have h1 : ‖transverseProjC (latMom (L j) n.1) (vecToComplex 3 (stdBasis μ))‖ ≤ 1 := by
          refine (norm_transverseProjC_le _ _).trans ?_
          have hsq : ‖vecToComplex 3 (stdBasis μ)‖ ^ 2 = 1 := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vecToComplex_stdBasis]; simp
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
        exact ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h1).trans (by norm_num)
      have hinv_le : (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖)⁻¹ ≤ ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹ := by
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have hpos_c : 0 < (2 * Real.pi) ^ 3 := by positivity
        nlinarith
      calc (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖)⁻¹ *
              ‖vecToComplex 3 (transverseProj (latMom (L j) n.1) (stdBasis μ))‖ ^ 2
          ≤ (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left htr_norm (by positivity)
        _ = (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) n.1‖)⁻¹ := mul_one _
        _ ≤ ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹ := hinv_le
    · push Not at hex
      have hF0 : F j k = 0 := Finset.sum_eq_zero fun n _ => Set.indicator_of_notMem (hex n) _
      rw [hF0, norm_zero, zero_pow two_ne_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) k
  have hsq_tend : Tendsto (fun j => ∫ k : Vec3, ‖F j k - sharpCouplingFun Λ μ k‖ ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence dom
      (fun j => ((Lp.aestronglyMeasurable (latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ))).congr
        (hF_ae j) |>.sub (measurable_sharpCouplingFun Λ μ).aestronglyMeasurable).norm.pow 2)
      hdom_int
      (fun j => Eventually.of_forall fun k => ?_)
      ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖F j k - sharpCouplingFun Λ μ k‖ ^ 2 ≤
          2 * ‖F j k‖ ^ 2 + 2 * ‖sharpCouplingFun Λ μ k‖ ^ 2 := by
        have h1 : ‖F j k - sharpCouplingFun Λ μ k‖ ≤ ‖F j k‖ + ‖sharpCouplingFun Λ μ k‖ :=
          norm_sub_le _ _
        have h2 : (‖F j k - sharpCouplingFun Λ μ k‖) ^ 2 ≤ (‖F j k‖ + ‖sharpCouplingFun Λ μ k‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
        nlinarith [sq_nonneg (‖F j k‖ - ‖sharpCouplingFun Λ μ k‖)]
      have hu_bd : ‖sharpCouplingFun Λ μ k‖ ^ 2 ≤
          (closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)).indicator
            (fun k => ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹) k := by
        have hb := norm_sharpCouplingFun_le Λ μ k
        by_cases hk : 0 < ‖k‖ ∧ ‖k‖ ≤ Λ
        · simp only [hk.1, hk.2, and_self, ↓reduceIte] at hb
          have hbox : k ∈ closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox) := fun ν =>
            abs_le.mp ((PiLp.norm_apply_le k ν).trans (by dsimp only [Rbox]; linarith [Real.pi_pos]))
          rw [Set.indicator_of_mem hbox]
          have hsq := (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mpr hb
          rw [inv_pow, Real.sq_sqrt (by positivity)] at hsq
          refine hsq.trans ?_
          rw [← mul_inv]
          refine inv_anti₀ (mul_pos (by positivity) hk.1) ?_
          have hpos_c : 0 < (2 * Real.pi) ^ 3 * ‖k‖ := mul_pos (by positivity) hk.1
          linarith
        · simp only [hk, ↓reduceIte] at hb
          have h0 : ‖sharpCouplingFun Λ μ k‖ = 0 := le_antisymm hb (norm_nonneg _)
          rw [h0, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) k
      have hsum_ind : 2 * ((closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)).indicator
            (fun k => ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹) k) +
          2 * ((closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)).indicator
            (fun k => ((2 * Real.pi) ^ 3)⁻¹ * ‖k‖⁻¹) k) = dom k := by
        dsimp only [dom]
        by_cases hbox : k ∈ closedBox (fun _ : Fin 3 => -Rbox) (fun _ : Fin 3 => Rbox)
        · simp only [hbox, Set.indicator_of_mem]; ring
        · simp only [hbox, not_false_eq_true, Set.indicator_of_notMem]; ring
      linarith [hF_bd j k]
    · have h0 : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = 0} :=
        compl_mem_ae_iff.mpr (volume_sphere_zero 0)
      have hL_sp : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = Λ} :=
        compl_mem_ae_iff.mpr (volume_sphere_zero Λ)
      filter_upwards [h0, hL_sp] with k hk0 hkL
      have hk_pos : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk0)
      have hk_ne : k ≠ 0 := norm_ne_zero_iff.mp hk0
      choose nj hnj_mem hnj_uniq using fun j => latCube_exists_unique (hL j) k
      have hκ_lim : Tendsto (fun j => latMom (L j) (nj j)) atTop (𝓝 k) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hδ0
        rw [norm_sub_rev]
        exact norm_sub_latMom_le_latSpacing (hL j) (hnj_mem j)
      by_cases hk_lt : ‖k‖ < Λ
      · have hev_in : ∀ᶠ j in atTop, nj j ∈ latModes Λ (L j) := by
          have hev_pos := hκ_lim.norm.eventually (lt_mem_nhds hk_pos)
          have hev_lt := hκ_lim.norm.eventually (gt_mem_nhds hk_lt)
          filter_upwards [hev_pos, hev_lt] with j hj1 hj2
          rw [mem_latModes_iff (hL j)]
          refine ⟨fun hzero => ?_, hj2.le⟩
          have hlat0 : latMom (L j) 0 = 0 := by ext ν; simp [latMom_apply]
          have : ‖latMom (L j) (nj j)‖ = 0 := by rw [hzero, hlat0, norm_zero]
          linarith
        have hF_ev : ∀ᶠ j in atTop,
            F j k = (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) (nj j)‖))⁻¹ : ℝ) : ℂ) •
              transverseProjC (latMom (L j) (nj j)) (vecToComplex 3 (stdBasis μ)) := by
          filter_upwards [hev_in] with j hmem
          dsimp only [F]
          rw [Finset.sum_eq_single ⟨nj j, hmem⟩]
          · rw [Set.indicator_of_mem (hnj_mem j), vecToComplex_transverseProj]
          · intro m _ hmn
            have hne : m.1 ≠ nj j := fun heq => hmn (Subtype.ext heq)
            have hnot : k ∉ latCube (L j) m.1 :=
              Set.disjoint_left.mp (disjoint_latCube (hL j) hne.symm) (hnj_mem j)
            exact Set.indicator_of_notMem hnot _
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hcont_coeff : ContinuousAt (fun q : Vec3 =>
            (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖q‖))⁻¹ : ℝ) : ℂ)) k :=
          (Complex.continuous_ofReal.continuousAt).comp
            (((Real.continuous_sqrt.continuousAt.comp
              ((continuous_const.mul continuous_norm).continuousAt)).inv₀
              (Real.sqrt_pos.mpr (mul_pos (by positivity) hk_pos)).ne'))
        have hcont_proj : ContinuousAt (fun q : Vec3 =>
            transverseProjC q (vecToComplex 3 (stdBasis μ))) k := by
          have hpair : ContinuousAt (fun q : Vec3 => (q, vecToComplex 3 (stdBasis μ))) k :=
            continuousAt_id.prodMk continuousAt_const
          exact (continuousAt_transverseProjC hk_ne (vecToComplex 3 (stdBasis μ))).comp
            (f := fun q : Vec3 => (q, vecToComplex 3 (stdBasis μ))) hpair
        have hF_lim : Tendsto (fun j => F j k) atTop (𝓝 (sharpCouplingFun Λ μ k)) := by
          have hlim : Tendsto (fun j =>
              (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖latMom (L j) (nj j)‖))⁻¹ : ℝ) : ℂ) •
                transverseProjC (latMom (L j) (nj j)) (vecToComplex 3 (stdBasis μ))) atTop
              (𝓝 ((((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
                transverseProjC k (vecToComplex 3 (stdBasis μ)))) :=
            (hcont_coeff.smul hcont_proj).tendsto.comp hκ_lim
          have hval : (((Real.sqrt (2 * (2 * Real.pi) ^ 3 * ‖k‖))⁻¹ : ℝ) : ℂ) •
              transverseProjC k (vecToComplex 3 (stdBasis μ)) = sharpCouplingFun Λ μ k := by
            rw [sharpCouplingFun_eq_transverseProjC]
            simp only [hk_pos, hk_lt.le, and_self, ↓reduceIte]
          rw [hval] at hlim
          exact hlim.congr' (hF_ev.mono fun j hj => hj.symm)
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF_lim).pow 2
      · have hk_gt : Λ < ‖k‖ := lt_of_le_of_ne (le_of_not_gt hk_lt) (Ne.symm hkL)
        have hev_out : ∀ᶠ j in atTop, F j k = 0 := by
          filter_upwards [hκ_lim.norm.eventually (lt_mem_nhds hk_gt)] with j hj
          dsimp only [F]
          refine Finset.sum_eq_zero fun m _ => ?_
          have hne : m.1 ≠ nj j := fun heq => by
            have hle := ((mem_latModes_iff (hL j)).mp m.2).2
            rw [heq] at hle; linarith
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (disjoint_latCube (hL j) hne.symm) (hnj_mem j)) _
        have hu0 : sharpCouplingFun Λ μ k = 0 := by
          rw [sharpCouplingFun, ite_eq_right_iff.mpr (fun h => (not_lt.mpr h.2 hk_gt).elim)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_out] with j hj
        rw [hj, hu0, sub_zero, norm_zero, zero_pow two_ne_zero]
  have hsq_tend' : Tendsto (fun j =>
      ‖latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ) -
        TransversePhotonSpace.incl 3 (sharpCouplingVec hΛ μ)‖ ^ 2) atTop (𝓝 0) :=
    hsq_tend.congr fun j => (hsq_eq j).symm
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend'.sqrt

/-- Adjoint lattice projection `π_L := ι_L† ∘ incl : TransversePhotonSpace 3 →L[ℂ] LatSpace Λ L`. -/
def latProj (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    TransversePhotonSpace 3 →L[ℂ] LatSpace Λ L :=
  (ContinuousLinearMap.adjoint (latEmbed Λ hL).toContinuousLinearMap).comp
    (TransversePhotonSpace.incl 3).toContinuousLinearMap

lemma norm_latProj_le (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) : ‖latProj Λ hL‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.adjoint (latEmbed Λ hL).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact (latEmbed Λ hL).norm_toContinuousLinearMap_le
  exact (mul_le_mul h1 (TransversePhotonSpace.incl 3).norm_toContinuousLinearMap_le
    (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- Explicit cube-average formula for `(latProj Λ hL f).ofLp n`. -/
lemma latProj_apply_mode (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (f : TransversePhotonSpace 3) (n : latModes Λ L) :
    ((latProj Λ hL f).ofLp n).1 =
      (latCubeScale L : ℂ) •
        transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k) := by
  have : IsFiniteMeasure ((volume : Measure Vec3).restrict (latCube L n.1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (volume_latCube_ne_top hL n.1)⟩
  have hint : IntegrableOn (f.toLp : Vec3 → Vec3C) (latCube L n.1) volume :=
    ((Lp.memLp f.toLp).restrict (latCube L n.1)).integrable one_le_two
  have hval_inner : ∀ v : LatFiber L n.1,
      ⟪v.1, ((latProj Λ hL f).ofLp n).1⟫_ℂ =
      ⟪v.1, (latCubeScale L : ℂ) •
        transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k)⟫_ℂ := fun v => by
    have h1 : ⟪v.1, ((latProj Λ hL f).ofLp n).1⟫_ℂ =
        ⟪latModeVec Λ L n v, latProj Λ hL f⟫_ℂ :=
      (inner_latModeVec_left Λ L n v (latProj Λ hL f)).symm
    have h2 : ⟪latModeVec Λ L n v, latProj Λ hL f⟫_ℂ =
        ⟪latEmbed Λ hL (latModeVec Λ L n v), f.toLp⟫_ℂ := by
      change ⟪latModeVec Λ L n v,
        ContinuousLinearMap.adjoint (latEmbed Λ hL).toContinuousLinearMap f.toLp⟫_ℂ = _
      exact ContinuousLinearMap.adjoint_inner_right _ _ _
    have h3 : ⟪latEmbed Λ hL (latModeVec Λ L n v), f.toLp⟫_ℂ =
        (latCubeScale L : ℂ) * ∫ k in latCube L n.1, ⟪v.1, f.toLp k⟫_ℂ := by
      rw [latEmbed_apply_latModeVec, L2.inner_def]
      have h_ae := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure Vec3))
        (hs := measurableSet_latCube L n.1) (hμs := volume_latCube_ne_top hL n.1)
        (c := (latCubeScale L : ℂ) • v.1)
      have heq : ∫ k : Vec3, ⟪indicatorConstLp 2 (measurableSet_latCube L n.1)
            (volume_latCube_ne_top hL n.1) ((latCubeScale L : ℂ) • v.1) k, f.toLp k⟫_ℂ =
          ∫ k : Vec3, (latCube L n.1).indicator (fun k => (latCubeScale L : ℂ) * ⟪v.1, f.toLp k⟫_ℂ) k := by
        refine integral_congr_ae ?_
        filter_upwards [h_ae] with k hk
        rw [hk]
        by_cases hkn : k ∈ latCube L n.1
        · rw [Set.indicator_of_mem hkn, Set.indicator_of_mem hkn, inner_smul_left, Complex.conj_ofReal]
        · rw [Set.indicator_of_notMem hkn, Set.indicator_of_notMem hkn, inner_zero_left]
      rw [heq, integral_indicator (measurableSet_latCube L n.1), integral_const_mul]
    have h4 : ∫ k in latCube L n.1, ⟪v.1, f.toLp k⟫_ℂ =
        ⟪v.1, ∫ k in latCube L n.1, f.toLp k⟫_ℂ :=
      (innerSL ℂ v.1).integral_comp_comm hint
    have h5 : ⟪v.1, transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k)⟫_ℂ =
        ⟪v.1, ∫ k in latCube L n.1, f.toLp k⟫_ℂ := by
      have hκ : latMom L n.1 ≠ 0 := latMom_ne_zero hL ((mem_latModes_iff hL).mp n.2).1
      simp only [transverseProjC, hκ, ↓reduceIte, inner_sub_right, inner_smul_right]
      have horth : ⟪v.1, vecToComplex 3 (latMom L n.1)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_vecToComplex_left, v.2, map_zero]
      rw [horth, mul_zero, sub_zero]
    rw [h1, h2, h3, h4, inner_smul_right, h5]
  let w : LatFiber L n.1 :=
    ⟨(latCubeScale L : ℂ) • transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k), by
      change ∑ ν : Fin 3, (latMom L n.1 ν : ℂ) *
          ((latCubeScale L : ℂ) • transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k)) ν = 0
      have hpull : ∑ ν : Fin 3, (latMom L n.1 ν : ℂ) *
          ((latCubeScale L : ℂ) • transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k)) ν =
          (latCubeScale L : ℂ) * ∑ ν : Fin 3, (latMom L n.1 ν : ℂ) *
            transverseProjC (latMom L n.1) (∫ k in latCube L n.1, f.toLp k) ν := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by simp [PiLp.smul_apply]; ring
      rw [hpull, transverseProjC_ortho, mul_zero]⟩
  let u : LatFiber L n.1 := (latProj Λ hL f).ofLp n
  have hdiff : u - w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪(u - w).1, u.1 - w.1⟫_ℂ = 0
    rw [inner_sub_right, hval_inner (u - w), sub_self]
  exact congrArg Subtype.val (sub_eq_zero.mp hdiff)

/-- High-momentum annulus test vectors are annihilated identically by `latProj Λ (hL j)` once
`latSpacing (L j)` is smaller than their spectral gap above `Λ`. -/
lemma latProj_high_eq_zero {Λ : ℝ} {f : TransversePhotonSpace 3} (hf : f ∈ highAnnulusSpace Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    ∀ᶠ j in atTop, latProj Λ (hL j) f = 0 := by
  obtain ⟨g, δ, R, hδ, _, _, hsupp, _, hae⟩ := hf
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  filter_upwards [hδ0.eventually (gt_mem_nhds hδ)] with j hj
  apply PiLp.ext
  intro n
  apply Subtype.ext
  rw [latProj_apply_mode]
  have hint0 : ∫ k in latCube (L j) n.1, f.toLp k = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hae_r : (f.toLp : Vec3 → Vec3C) =ᵐ[volume.restrict (latCube (L j) n.1)] g :=
      ae_restrict_of_ae hae
    filter_upwards [hae_r, ae_restrict_mem (measurableSet_latCube (L j) n.1)] with k hfg hkc
    change f.toLp k = 0
    rw [hfg]
    have hd := norm_sub_latMom_le_latSpacing (hL j) hkc
    have hκ := ((mem_latModes_iff (hL j)).mp n.2).2
    have htri : ‖k‖ ≤ ‖latMom (L j) n.1‖ + ‖k - latMom (L j) n.1‖ := by
      have := norm_add_le (latMom (L j) n.1) (k - latMom (L j) n.1); rwa [add_sub_cancel] at this
    exact hsupp k (Or.inl (by linarith))
  rw [hint0, transverseProjC_zero_right, smul_zero]; rfl

/-- Strong `L²` convergence `ι_{L_j} (π_{L_j} f) → incl f` for low-momentum annulus vectors `f`. -/
theorem tendsto_latEmbed_latProj_low {Λ : ℝ} (_hΛ : 0 < Λ) {f : TransversePhotonSpace 3}
    (hf : f ∈ lowAnnulusSpace Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    Tendsto (fun j => latEmbed Λ (hL j) (latProj Λ (hL j) f)) atTop
      (𝓝 (TransversePhotonSpace.incl 3 f)) := by
  rcases hf with ⟨g, δ, hδ, hcont, hsupp, htr, hae⟩
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  -- `g` vanishes outside `closedBall 0 Λ`, hence is globally bounded by some `M ≥ 0`.
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Vec3) Λ).exists_bound_of_continuousOn hcont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_bd : ∀ k : Vec3, ‖g k‖ ≤ M := fun k => by
    by_cases hk : k ∈ Metric.closedBall (0 : Vec3) Λ
    · exact (hM₀ k hk).trans (le_max_left _ _)
    · have hgt : Λ < ‖k‖ := by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk; exact hk
      rw [hsupp k (Or.inr (by linarith)), norm_zero]; exact hM_nn
  let avg : ∀ j, latModes Λ (L j) → Vec3C := fun j n =>
    ((latSpacing (L j)) ^ 3)⁻¹ • ∫ q in latCube (L j) n.1, g q
  have havg_bd : ∀ j (n : latModes Λ (L j)), ‖avg j n‖ ≤ M := fun j n => by
    dsimp only [avg]
    have hvol_pos : 0 < (latSpacing (L j)) ^ 3 := pow_pos (latSpacing_pos (hL j)) 3
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    have hint_norm : IntegrableOn (fun q : Vec3 => ‖g q‖) (latCube (L j) n.1) volume :=
      (integrableOn_const (hs := volume_latCube_ne_top (hL j) n.1) (C := M)).mono'
        hcont.norm.aestronglyMeasurable
        ((ae_restrict_iff' (measurableSet_latCube (L j) n.1)).mpr
          (Eventually.of_forall fun q _ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg_bd q))
    have hle1 : ‖∫ q in latCube (L j) n.1, g q‖ ≤ ∫ q in latCube (L j) n.1, ‖g q‖ :=
      norm_integral_le_integral_norm _
    have hle2 : ∫ q in latCube (L j) n.1, ‖g q‖ ≤ (latSpacing (L j)) ^ 3 * M := by
      have h := setIntegral_mono_on hint_norm
        (integrableOn_const (hs := volume_latCube_ne_top (hL j) n.1) (C := M))
        (measurableSet_latCube (L j) n.1) (fun q _ => hg_bd q)
      rwa [setIntegral_const, volume_real_latCube (hL j) n.1, smul_eq_mul] at h
    calc ((latSpacing (L j)) ^ 3)⁻¹ * ‖∫ q in latCube (L j) n.1, g q‖
        ≤ ((latSpacing (L j)) ^ 3)⁻¹ * ((latSpacing (L j)) ^ 3 * M) :=
          mul_le_mul_of_nonneg_left (hle1.trans hle2) (inv_nonneg.mpr hvol_pos.le)
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  let F : ℕ → Vec3 → Vec3C := fun j k =>
    ∑ n : latModes Λ (L j),
      (latCube (L j) n.1).indicator (fun _ => transverseProjC (latMom (L j) n.1) (avg j n)) k
  have hF_ae : ∀ j, (latEmbed Λ (hL j) (latProj Λ (hL j) f) : Vec3 → Vec3C) =ᵐ[volume] F j := fun j => by
    filter_upwards [latEmbed_coeFn_ae Λ (hL j) (latProj Λ (hL j) f)] with k hk
    rw [hk]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hkn : k ∈ latCube (L j) n.1
    · rw [Set.indicator_of_mem hkn, Set.indicator_of_mem hkn, latProj_apply_mode, smul_smul,
        ← Complex.ofReal_mul, ← sq, ← transverseProjC_smul]
      congr 1
      have hvol_eq : (latCubeScale (L j)) ^ 2 = ((latSpacing (L j)) ^ 3)⁻¹ := by
        have h1 := latCubeScale_sq_mul_vol (hL j)
        exact eq_inv_of_mul_eq_one_right h1
      have hint_eq : ∫ q in latCube (L j) n.1, f.toLp q = ∫ q in latCube (L j) n.1, g q :=
        setIntegral_congr_ae (measurableSet_latCube (L j) n.1) (hae.mono fun _ h _ => h)
      rw [hvol_eq, hint_eq]
      change (((((latSpacing (L j)) ^ 3)⁻¹ : ℝ) : ℂ) • _) = _
      rw [Complex.coe_smul]
    · rw [Set.indicator_of_notMem hkn, Set.indicator_of_notMem hkn]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_eq : ∀ j, ‖latEmbed Λ (hL j) (latProj Λ (hL j) f) - TransversePhotonSpace.incl 3 f‖ ^ 2 =
      ∫ k : Vec3, ‖F j k - g k‖ ^ 2 := fun j => by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (latEmbed Λ (hL j) (latProj Λ (hL j) f)) f.toLp,
      hF_ae j, hae] with k hsub h1 h2
    change ‖(latEmbed Λ (hL j) (latProj Λ (hL j) f) - f.toLp) k‖ ^ 2 = _
    rw [hsub, Pi.sub_apply, h1, h2]
  let Rbox : ℝ := Λ + 2 * Real.pi
  let dom : Vec3 → ℝ := (Metric.closedBall (0 : Vec3) Rbox).indicator (fun _ => (2 * M) ^ 2)
  have hdom_int : Integrable dom volume :=
    integrable_indicator_iff measurableSet_closedBall |>.mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hsq_tend : Tendsto (fun j => ∫ k : Vec3, ‖F j k - g k‖ ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence dom
      (fun j => ((Lp.aestronglyMeasurable (latEmbed Λ (hL j) (latProj Λ (hL j) f))).congr (hF_ae j) |>.sub
        hcont.aestronglyMeasurable).norm.pow 2)
      hdom_int
      (fun j => Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [dom]
      by_cases hk : k ∈ Metric.closedBall (0 : Vec3) Rbox
      · rw [Set.indicator_of_mem hk]
        have hF_norm : ‖F j k‖ ≤ M := by
          by_cases hex : ∃ n : latModes Λ (L j), k ∈ latCube (L j) n.1
          · obtain ⟨n, hkn⟩ := hex
            have hval : F j k = transverseProjC (latMom (L j) n.1) (avg j n) := by
              dsimp only [F]
              rw [Finset.sum_eq_single n]
              · exact Set.indicator_of_mem hkn _
              · intro m _ hmn
                exact Set.indicator_of_notMem
                  (Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn) _
              · intro hnot; exact (hnot (Finset.mem_univ n)).elim
            rw [hval]
            exact (norm_transverseProjC_le _ _).trans (havg_bd j n)
          · push Not at hex
            have hF0 : F j k = 0 := Finset.sum_eq_zero fun n _ => Set.indicator_of_notMem (hex n) _
            rw [hF0, norm_zero]; exact hM_nn
        have htri : ‖F j k - g k‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hg_bd k])
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
      · have hgt : Rbox < ‖k‖ := by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk; exact hk
        have hF0 : F j k = 0 := Finset.sum_eq_zero fun n _ => by
          have hnot : k ∉ latCube (L j) n.1 := fun hkc => by
            have hd := norm_sub_latMom_le_latSpacing (hL j) hkc
            have hκ := ((mem_latModes_iff (hL j)).mp n.2).2
            have hsp := latSpacing_le_two_pi (hL j)
            have htri : ‖k‖ ≤ ‖latMom (L j) n.1‖ + ‖k - latMom (L j) n.1‖ := by
              have := norm_add_le (latMom (L j) n.1) (k - latMom (L j) n.1); rwa [add_sub_cancel] at this
            dsimp only [Rbox] at hgt; linarith
          exact Set.indicator_of_notMem hnot _
        have hg0 : g k = 0 := hsupp k (Or.inr (by dsimp only [Rbox] at hgt; linarith [Real.pi_pos]))
        rw [hF0, hg0, sub_zero, norm_zero, zero_pow two_ne_zero]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
    · choose nj hnj_mem _ using fun j => latCube_exists_unique (hL j) k
      have hκ_lim : Tendsto (fun j => latMom (L j) (nj j)) atTop (𝓝 k) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hδ0
        rw [norm_sub_rev]; exact norm_sub_latMom_le_latSpacing (hL j) (hnj_mem j)
      by_cases hband : δ / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ Λ - δ / 2
      · have hk_pos : 0 < ‖k‖ := by linarith
        have hk_ne : k ≠ 0 := norm_ne_zero_iff.mp hk_pos.ne'
        have hev_in : ∀ᶠ j in atTop, nj j ∈ latModes Λ (L j) := by
          filter_upwards [hδ0.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))] with j hj
          have hd := norm_sub_latMom_le_latSpacing (hL j) (hnj_mem j)
          have htri1 : ‖latMom (L j) (nj j)‖ ≤ ‖k‖ + ‖k - latMom (L j) (nj j)‖ := by
            have := norm_add_le k (latMom (L j) (nj j) - k); rwa [add_sub_cancel, norm_sub_rev] at this
          have htri2 : ‖k‖ ≤ ‖latMom (L j) (nj j)‖ + ‖k - latMom (L j) (nj j)‖ := by
            have := norm_add_le (latMom (L j) (nj j)) (k - latMom (L j) (nj j)); rwa [add_sub_cancel] at this
          rw [mem_latModes_iff (hL j)]
          refine ⟨fun h0 => ?_, by linarith⟩
          have hlat0 : latMom (L j) 0 = 0 := by ext ν; simp [latMom_apply]
          have : ‖latMom (L j) (nj j)‖ = 0 := by rw [h0, hlat0, norm_zero]
          linarith
        have havg_lim : Tendsto (fun j => ((latSpacing (L j)) ^ 3)⁻¹ • ∫ q in latCube (L j) (nj j), g q)
            atTop (𝓝 (g k)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := k)) (ε / 2) (by positivity)
          obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hδ0) (r / 2) (by positivity)
          refine ⟨J, fun j hj => ?_⟩
          have hδ_lt : latSpacing (L j) < r / 2 := by
            simpa [Real.dist_eq, abs_of_pos (latSpacing_pos (hL j))] using hJ j hj
          have hvol_pos : 0 < (latSpacing (L j)) ^ 3 := pow_pos (latSpacing_pos (hL j)) 3
          have hconst_int : ((latSpacing (L j)) ^ 3)⁻¹ • ∫ _q in latCube (L j) (nj j), g k = g k := by
            rw [setIntegral_const, volume_real_latCube (hL j) (nj j), smul_smul,
              inv_mul_cancel₀ hvol_pos.ne', one_smul]
          have hint_g : IntegrableOn g (latCube (L j) (nj j)) volume :=
            (integrableOn_const (hs := volume_latCube_ne_top (hL j) (nj j)) (C := M)).mono'
              hcont.aestronglyMeasurable
              ((ae_restrict_iff' (measurableSet_latCube (L j) (nj j))).mpr
                (Eventually.of_forall fun q _ => hg_bd q))
          have hint_diff : IntegrableOn (fun q => ‖g q - g k‖) (latCube (L j) (nj j)) volume :=
            (integrableOn_const (hs := volume_latCube_ne_top (hL j) (nj j)) (C := ε / 2)).mono'
              (hcont.sub continuous_const).norm.aestronglyMeasurable
              ((ae_restrict_iff' (measurableSet_latCube (L j) (nj j))).mpr
                (Eventually.of_forall fun q hq => by
                  rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
                  have hdist : dist q k < r := by
                    rw [dist_eq_norm]
                    have h1 := norm_sub_latMom_le_latSpacing (hL j) hq
                    have h2 := norm_sub_latMom_le_latSpacing (hL j) (hnj_mem j)
                    have htri : ‖q - k‖ ≤ ‖q - latMom (L j) (nj j)‖ + ‖latMom (L j) (nj j) - k‖ := by
                      have := norm_add_le (q - latMom (L j) (nj j)) (latMom (L j) (nj j) - k)
                      rwa [sub_add_sub_cancel] at this
                    rw [norm_sub_rev (latMom (L j) (nj j)) k] at htri
                    linarith
                  exact (hr hdist).le))
          rw [dist_eq_norm]
          conv_lhs => arg 1; arg 2; rw [← hconst_int]
          rw [← smul_sub, ← integral_sub hint_g (integrableOn_const (hs := volume_latCube_ne_top (hL j) (nj j))),
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
          have hle1 : ‖∫ q in latCube (L j) (nj j), (g q - g k)‖ ≤ ∫ q in latCube (L j) (nj j), ‖g q - g k‖ :=
            norm_integral_le_integral_norm _
          have hle2 : ∫ q in latCube (L j) (nj j), ‖g q - g k‖ ≤ (latSpacing (L j)) ^ 3 * (ε / 2) := by
            have h := setIntegral_mono_on hint_diff
              (integrableOn_const (hs := volume_latCube_ne_top (hL j) (nj j)) (C := ε / 2))
              (measurableSet_latCube (L j) (nj j)) fun q hq => by
                rw [← dist_eq_norm]
                have hdist : dist q k < r := by
                  rw [dist_eq_norm]
                  have h1 := norm_sub_latMom_le_latSpacing (hL j) hq
                  have h2 := norm_sub_latMom_le_latSpacing (hL j) (hnj_mem j)
                  have htri : ‖q - k‖ ≤ ‖q - latMom (L j) (nj j)‖ + ‖latMom (L j) (nj j) - k‖ := by
                    have := norm_add_le (q - latMom (L j) (nj j)) (latMom (L j) (nj j) - k)
                    rwa [sub_add_sub_cancel] at this
                  rw [norm_sub_rev (latMom (L j) (nj j)) k] at htri
                  linarith
                exact (hr hdist).le
            rwa [setIntegral_const, volume_real_latCube (hL j) (nj j), smul_eq_mul] at h
          calc ((latSpacing (L j)) ^ 3)⁻¹ * ‖∫ q in latCube (L j) (nj j), (g q - g k)‖
              ≤ ((latSpacing (L j)) ^ 3)⁻¹ * ((latSpacing (L j)) ^ 3 * (ε / 2)) :=
                mul_le_mul_of_nonneg_left (hle1.trans hle2) (inv_nonneg.mpr hvol_pos.le)
            _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
            _ < ε := by linarith
        have hF_lim : Tendsto (fun j => F j k) atTop (𝓝 (g k)) := by
          have hcomp := (continuousAt_transverseProjC hk_ne (g k)).tendsto.comp
            (hκ_lim.prodMk_nhds havg_lim)
          rw [htr k] at hcomp
          refine hcomp.congr' ?_
          filter_upwards [hev_in] with j hmem
          dsimp only [F, avg, Function.comp_def]
          rw [Finset.sum_eq_single ⟨nj j, hmem⟩]
          · rw [Set.indicator_of_mem (hnj_mem j)]
          · intro m _ hmn
            have hne : m.1 ≠ nj j := fun heq => hmn (Subtype.ext heq)
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_latCube (hL j) hne.symm) (hnj_mem j)) _
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF_lim).pow 2
      · -- Outside `[δ/2, Λ - δ/2]`: both `g k = 0` and eventually `F j k = 0`.
        have hg0 : g k = 0 := by
          rw [not_and_or, not_le, not_le] at hband
          rcases hband with hlt | hgt
          · exact hsupp k (Or.inl (by linarith))
          · exact hsupp k (Or.inr (by linarith))
        have hev_F0 : ∀ᶠ j in atTop, F j k = 0 := by
          filter_upwards [hδ0.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))] with j hj
          dsimp only [F]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hkm : k ∈ latCube (L j) m.1
          · rw [Set.indicator_of_mem hkm]
            have hint0 : ∫ q in latCube (L j) m.1, g q = 0 := by
              refine integral_eq_zero_of_ae ?_
              filter_upwards [ae_restrict_mem (measurableSet_latCube (L j) m.1)] with q hq
              change g q = 0
              have h1 := norm_sub_latMom_le_latSpacing (hL j) hkm
              have h2 := norm_sub_latMom_le_latSpacing (hL j) hq
              have hqk : ‖q - k‖ ≤ 2 * latSpacing (L j) := by
                have htri : ‖q - k‖ ≤ ‖q - latMom (L j) m.1‖ + ‖latMom (L j) m.1 - k‖ := by
                  have := norm_add_le (q - latMom (L j) m.1) (latMom (L j) m.1 - k)
                  rwa [sub_add_sub_cancel] at this
                rw [norm_sub_rev (latMom (L j) m.1) k] at htri
                linarith
              have htri_q1 : ‖q‖ ≤ ‖k‖ + ‖q - k‖ := by
                have := norm_add_le k (q - k); rwa [add_sub_cancel] at this
              have htri_q2 : ‖k‖ ≤ ‖q‖ + ‖q - k‖ := by
                have := norm_add_le q (k - q); rwa [add_sub_cancel, norm_sub_rev] at this
              rw [not_and_or, not_le, not_le] at hband
              rcases hband with hlt | hgt
              · exact hsupp q (Or.inl (by linarith))
              · exact hsupp q (Or.inr (by linarith))
            dsimp only [avg]
            rw [hint0, smul_zero, transverseProjC_zero_right]
          · exact Set.indicator_of_notMem hkm _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_F0] with j hj
        rw [hj, hg0, sub_zero, norm_zero, zero_pow two_ne_zero]
  have hsq_tend' : Tendsto (fun j =>
      ‖latEmbed Λ (hL j) (latProj Λ (hL j) f) - TransversePhotonSpace.incl 3 f‖ ^ 2) atTop (𝓝 0) :=
    hsq_tend.congr fun j => (hsq_eq j).symm
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend'.sqrt

/-- Strong `L²` convergence `ι_{L_j} (latMomCLM μ (π_{L_j} f)) → incl (k_μ f)` for `f ∈ lowAnnulusSpace Λ`. -/
theorem tendsto_latEmbed_latMom_latProj_low {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    {f : TransversePhotonSpace 3} (hf : f ∈ lowAnnulusSpace Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    Tendsto (fun j => latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f))) atTop
      (𝓝 (TransversePhotonSpace.incl 3
        ((photonMomentumOp 3 μ).toPMap ⟨f, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩))) := by
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  have hbase := tendsto_latEmbed_latProj_low hΛ hf L hL hL_top
  let R₀ : ℝ := Λ + 2 * Real.pi
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  -- Bounded multiplication operator `M_μ : g ↦ 1_{‖k‖ ≤ R₀} k_μ g` on `AmbientPhotonSpace`.
  have hmemM : ∀ g : AmbientPhotonSpace,
      MemLp (fun k : Vec3 => if ‖k‖ ≤ R₀ then ((k μ : ℝ) : ℂ) • g k else 0) 2 (volume : Measure Vec3) := fun g => by
    have hs : MeasurableSet {k : Vec3 | ‖k‖ ≤ R₀} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
        if ‖k‖ ≤ R₀ then ((k μ : ℝ) : ℂ) • g k else 0) (volume : Measure Vec3) :=
      (((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable g)).indicator hs).congr
        (Eventually.of_forall fun k => by by_cases h : ‖k‖ ≤ R₀ <;> simp [h])
    refine ((Lp.memLp g).const_smul (R₀ : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
    simp only [Pi.smul_apply]
    by_cases hk : ‖k‖ ≤ R₀
    · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR₀]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k μ).trans hk) (norm_nonneg (g k))
    · simp only [hk, ↓reduceIte, norm_zero]; exact norm_nonneg _
  let Mμ_lin : AmbientPhotonSpace →ₗ[ℂ] AmbientPhotonSpace :=
    { toFun := fun g => (hmemM g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(hmemM (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add ((hmemM g₁).toLp _) ((hmemM g₂).toLp _),
          (hmemM g₁).coeFn_toLp, (hmemM g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4]
        by_cases hk : ‖k‖ ≤ R₀
        · simp only [hk, ↓reduceIte, h5, smul_add]
        · simp [hk]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(hmemM (c • g)).coeFn_toLp, Lp.coeFn_smul c ((hmemM g).toLp _),
          (hmemM g).coeFn_toLp, Lp.coeFn_smul c g] with k h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3]
        by_cases hk : ‖k‖ ≤ R₀
        · simp only [hk, ↓reduceIte, h4]; exact smul_comm _ _ _
        · simp [hk] }
  let Mμ : AmbientPhotonSpace →L[ℂ] AmbientPhotonSpace := Mμ_lin.mkContinuous R₀ fun g => by
    change ‖(hmemM g).toLp _‖ ≤ R₀ * ‖g‖
    have hle : ‖(hmemM g).toLp _‖ ≤ ‖(R₀ : ℂ) • g‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (hmemM g).aestronglyMeasurable ?_)
      filter_upwards [Lp.coeFn_smul (R₀ : ℂ) g] with k hsm
      rw [hsm, Pi.smul_apply]
      by_cases hk : ‖k‖ ≤ R₀
      · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR₀]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k μ).trans hk) (norm_nonneg (g k))
      · simp only [hk, ↓reduceIte, norm_zero]; exact norm_nonneg _
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR₀] at hle
  have hMμ_lim : Tendsto (fun j => Mμ (latEmbed Λ (hL j) (latProj Λ (hL j) f))) atTop
      (𝓝 (TransversePhotonSpace.incl 3
        ((photonMomentumOp 3 μ).toPMap ⟨f, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩))) := by
    have hMμ_f : Mμ (TransversePhotonSpace.incl 3 f) =
        TransversePhotonSpace.incl 3
          ((photonMomentumOp 3 μ).toPMap ⟨f, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩) := by
      obtain ⟨g, δ, hδ, _, hsupp, _, hae⟩ := id hf
      apply Lp.ext
      filter_upwards [(hmemM f.toLp).coeFn_toLp, hae,
        transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
          ⟨f, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩] with k h1 h2 h3
      change ((hmemM f.toLp).toLp _) k =
        ((transverseMultOp 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).toPMap
          ⟨f, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hf⟩).toLp k
      rw [h1, h3]
      by_cases hk : ‖k‖ ≤ R₀
      · simp [hk]
      · simp only [hk, ↓reduceIte, h2, hsupp k (Or.inr (by dsimp only [R₀] at hk; linarith [Real.pi_pos])), smul_zero]
    rw [← hMμ_f]
    exact (Mμ.continuous.tendsto _).comp hbase
  -- Show `‖ι_{L_j} (latMomCLM μ (π_{L_j} f)) - Mμ (ι_{L_j} (π_{L_j} f))‖ ≤ latSpacing (L j) * ‖f‖ → 0`.
  have hdiff_zero : Tendsto (fun j =>
      latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f)) -
        Mμ (latEmbed Λ (hL j) (latProj Λ (hL j) f))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hδ0.mul_const ‖f‖)
    have hle_scale : ‖latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f)) -
          Mμ (latEmbed Λ (hL j) (latProj Λ (hL j) f))‖ ≤
        ‖(latSpacing (L j) : ℂ) • latEmbed Λ (hL j) (latProj Λ (hL j) f)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f)))
          (Mμ (latEmbed Λ (hL j) (latProj Λ (hL j) f))),
        latEmbed_coeFn_ae Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f)),
        (hmemM (latEmbed Λ (hL j) (latProj Λ (hL j) f))).coeFn_toLp,
        latEmbed_coeFn_ae Λ (hL j) (latProj Λ (hL j) f),
        Lp.coeFn_smul (latSpacing (L j) : ℂ) (latEmbed Λ (hL j) (latProj Λ (hL j) f))]
        with k hsub hemb1 hM_ae hemb2 hsm
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply]
      change ‖(latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) f))) k -
          ((hmemM (latEmbed Λ (hL j) (latProj Λ (hL j) f))).toLp _) k‖ ≤ _
      rw [hM_ae, hemb1, hemb2]
      by_cases hex : ∃ n : latModes Λ (L j), k ∈ latCube (L j) n.1
      · obtain ⟨n, hkn⟩ := hex
        have hkR₀ : ‖k‖ ≤ R₀ := by
          have hd := norm_sub_latMom_le_latSpacing (hL j) hkn
          have hκ := ((mem_latModes_iff (hL j)).mp n.2).2
          have hsp := latSpacing_le_two_pi (hL j)
          have htri : ‖k‖ ≤ ‖latMom (L j) n.1‖ + ‖k - latMom (L j) n.1‖ := by
            have := norm_add_le (latMom (L j) n.1) (k - latMom (L j) n.1); rwa [add_sub_cancel] at this
          dsimp only [R₀]; linarith
        have hsum1 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
              (fun _ => (latCubeScale (L j) : ℂ) • ((latMomCLM Λ (L j) μ (latProj Λ (hL j) f)).ofLp m).1) k =
            ((latMom (L j) n.1 μ : ℝ) : ℂ) • ((latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1) := by
          rw [Finset.sum_eq_single n]
          · rw [Set.indicator_of_mem hkn]
            change (latCubeScale (L j) : ℂ) • (((latMom (L j) n.1 μ : ℝ) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1) = _
            exact smul_comm _ _ _
          · intro m _ hmn
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn) _
          · intro hnot; exact (hnot (Finset.mem_univ n)).elim
        have hsum2 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
              (fun _ => (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp m).1) k =
            (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1 := by
          rw [Finset.sum_eq_single n]
          · exact Set.indicator_of_mem hkn _
          · intro m _ hmn
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn) _
          · intro hnot; exact (hnot (Finset.mem_univ n)).elim
        rw [hsum1, hsum2]
        simp only [hkR₀, ↓reduceIte, ← sub_smul, ← Complex.ofReal_sub, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (latSpacing_pos (hL j)).le]
        have hcoord : |latMom (L j) n.1 μ - k μ| ≤ latSpacing (L j) := by
          have hd := norm_sub_latMom_le_latSpacing (hL j) hkn
          rw [abs_sub_comm]
          exact (PiLp.norm_apply_le (k - latMom (L j) n.1) μ).trans hd
        exact mul_le_mul_of_nonneg_right hcoord (by positivity)
      · push Not at hex
        have h01 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
            (fun _ => (latCubeScale (L j) : ℂ) • ((latMomCLM Λ (L j) μ (latProj Λ (hL j) f)).ofLp m).1) k = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (hex m) _
        have h02 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
            (fun _ => (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp m).1) k = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (hex m) _
        rw [h01, h02]; split_ifs <;> simp
    refine hle_scale.trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (latSpacing_pos (hL j)).le,
      (latEmbed Λ (hL j)).norm_map]
    exact mul_le_mul_of_nonneg_left
      (((latProj Λ (hL j)).le_opNorm f).trans
        ((mul_le_mul_of_nonneg_right (norm_latProj_le Λ (hL j)) (norm_nonneg f)).trans (by rw [one_mul])))
      (latSpacing_pos (hL j)).le
  have hsum := hdiff_zero.add hMμ_lim
  simpa using hsum

/-- Strong `L²` convergence `ι_{L_j} (latOmegaCLM (π_{L_j} f)) → incl (‖k‖ f)` for `f ∈ lowAnnulusSpace Λ`. -/
theorem tendsto_latEmbed_latOmega_latProj_low {Λ : ℝ} (hΛ : 0 < Λ)
    {f : TransversePhotonSpace 3} (hf : f ∈ lowAnnulusSpace Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop) :
    Tendsto (fun j => latEmbed Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) f))) atTop
      (𝓝 (TransversePhotonSpace.incl 3
        ((photonEnergyOp 3).toPMap ⟨f, lowAnnulusSpace_le_photonEnergyOp_domain Λ hf⟩))) := by
  have hδ0 : Tendsto (fun j => latSpacing (L j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => ((L j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    simpa [latSpacing, div_eq_mul_inv] using hinv.const_mul (2 * Real.pi)
  have hbase := tendsto_latEmbed_latProj_low hΛ hf L hL hL_top
  let R₀ : ℝ := Λ + 2 * Real.pi
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let Mω := ambientTruncEnergyCLM R₀ hR₀
  have hMω_lim : Tendsto (fun j => Mω (latEmbed Λ (hL j) (latProj Λ (hL j) f))) atTop
      (𝓝 (TransversePhotonSpace.incl 3
        ((photonEnergyOp 3).toPMap ⟨f, lowAnnulusSpace_le_photonEnergyOp_domain Λ hf⟩))) := by
    have hMω_f : Mω (TransversePhotonSpace.incl 3 f) =
        TransversePhotonSpace.incl 3
          ((photonEnergyOp 3).toPMap ⟨f, lowAnnulusSpace_le_photonEnergyOp_domain Λ hf⟩) := by
      obtain ⟨g, δ, hδ, _, hsupp, _, hae⟩ := id hf
      apply Lp.ext
      filter_upwards [ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ f.toLp, hae,
        transverseMultOp_coeFn_ae 3 continuous_norm.measurable
          ⟨f, lowAnnulusSpace_le_photonEnergyOp_domain Λ hf⟩] with k h1 h2 h3
      change (ambientTruncEnergyCLM R₀ hR₀ f.toLp) k =
        ((transverseMultOp 3 continuous_norm.measurable).toPMap
          ⟨f, lowAnnulusSpace_le_photonEnergyOp_domain Λ hf⟩).toLp k
      rw [h1, h3]
      by_cases hk : ‖k‖ ≤ R₀
      · simp [hk]
      · simp only [hk, ↓reduceIte, h2, hsupp k (Or.inr (by dsimp only [R₀] at hk; linarith [Real.pi_pos])), smul_zero]
    rw [← hMω_f]
    exact (Mω.continuous.tendsto _).comp hbase
  have hdiff_zero : Tendsto (fun j =>
      latEmbed Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) f)) -
        Mω (latEmbed Λ (hL j) (latProj Λ (hL j) f))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hδ0.mul_const ‖f‖)
    have hle_scale : ‖latEmbed Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) f)) -
          Mω (latEmbed Λ (hL j) (latProj Λ (hL j) f))‖ ≤
        ‖(latSpacing (L j) : ℂ) • latEmbed Λ (hL j) (latProj Λ (hL j) f)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (latEmbed Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) f)))
          (Mω (latEmbed Λ (hL j) (latProj Λ (hL j) f))),
        latEmbed_coeFn_ae Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) f)),
        ambientTruncEnergyCLM_coeFn_ae R₀ hR₀ (latEmbed Λ (hL j) (latProj Λ (hL j) f)),
        latEmbed_coeFn_ae Λ (hL j) (latProj Λ (hL j) f),
        Lp.coeFn_smul (latSpacing (L j) : ℂ) (latEmbed Λ (hL j) (latProj Λ (hL j) f))]
        with k hsub hemb1 hM_ae hemb2 hsm
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hM_ae, hemb1, hemb2]
      by_cases hex : ∃ n : latModes Λ (L j), k ∈ latCube (L j) n.1
      · obtain ⟨n, hkn⟩ := hex
        have hkR₀ : ‖k‖ ≤ R₀ := by
          have hd := norm_sub_latMom_le_latSpacing (hL j) hkn
          have hκ := ((mem_latModes_iff (hL j)).mp n.2).2
          have hsp := latSpacing_le_two_pi (hL j)
          have htri : ‖k‖ ≤ ‖latMom (L j) n.1‖ + ‖k - latMom (L j) n.1‖ := by
            have := norm_add_le (latMom (L j) n.1) (k - latMom (L j) n.1); rwa [add_sub_cancel] at this
          dsimp only [R₀]; linarith
        have hsum1 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
              (fun _ => (latCubeScale (L j) : ℂ) • ((latOmegaCLM Λ (L j) (latProj Λ (hL j) f)).ofLp m).1) k =
            ((‖latMom (L j) n.1‖ : ℝ) : ℂ) • ((latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1) := by
          rw [Finset.sum_eq_single n]
          · rw [Set.indicator_of_mem hkn]
            change (latCubeScale (L j) : ℂ) • (((‖latMom (L j) n.1‖ : ℝ) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1) = _
            exact smul_comm _ _ _
          · intro m _ hmn
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn) _
          · intro hnot; exact (hnot (Finset.mem_univ n)).elim
        have hsum2 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
              (fun _ => (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp m).1) k =
            (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp n).1 := by
          rw [Finset.sum_eq_single n]
          · exact Set.indicator_of_mem hkn _
          · intro m _ hmn
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_latCube (hL j) (Subtype.coe_ne_coe.mpr (Ne.symm hmn))) hkn) _
          · intro hnot; exact (hnot (Finset.mem_univ n)).elim
        rw [hsum1, hsum2]
        simp only [hkR₀, ↓reduceIte, ← sub_smul, ← Complex.ofReal_sub, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (latSpacing_pos (hL j)).le]
        have hdiff_norm : |‖latMom (L j) n.1‖ - ‖k‖| ≤ latSpacing (L j) := by
          have hd := norm_sub_latMom_le_latSpacing (hL j) hkn
          rw [abs_sub_comm]
          exact (abs_norm_sub_norm_le k (latMom (L j) n.1)).trans hd
        exact mul_le_mul_of_nonneg_right hdiff_norm (by positivity)
      · push Not at hex
        have h01 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
            (fun _ => (latCubeScale (L j) : ℂ) • ((latOmegaCLM Λ (L j) (latProj Λ (hL j) f)).ofLp m).1) k = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (hex m) _
        have h02 : ∑ m : latModes Λ (L j), (latCube (L j) m.1).indicator
            (fun _ => (latCubeScale (L j) : ℂ) • ((latProj Λ (hL j) f).ofLp m).1) k = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (hex m) _
        rw [h01, h02]; split_ifs <;> simp
    refine hle_scale.trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (latSpacing_pos (hL j)).le,
      (latEmbed Λ (hL j)).norm_map]
    exact mul_le_mul_of_nonneg_left
      (((latProj Λ (hL j)).le_opNorm f).trans
        ((mul_le_mul_of_nonneg_right (norm_latProj_le Λ (hL j)) (norm_nonneg f)).trans (by rw [one_mul])))
      (latSpacing_pos (hL j)).le
  have hsum := hdiff_zero.add hMω_lim
  simpa using hsum

/-! #### Part 3C: Fixed-Sector Convergence, Low-Core Lower Bound, and Weak Velocity Identification -/

private lemma symTprod_eq_zero_of_exists_zero {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] {n : ℕ} {x : Fin n → ℌ} (h : ∃ i, x i = 0) :
    SymHilbert.symTprod x = 0 := by
  obtain ⟨i, hi⟩ := h
  have hnorm0 : ‖TensorPowerHilbert.tprodH x‖ = 0 := by
    rw [TensorPowerHilbert.norm_tprodH]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero])
  have ht0 : TensorPowerHilbert.tprodH x = 0 := norm_eq_zero.mp hnorm0
  rw [SymHilbert.symTprod, ht0, map_zero]

private lemma symTprod_update_add {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] {n : ℕ} (x : Fin n → ℌ) (i : Fin n) (u v : ℌ) :
    SymHilbert.symTprod (Function.update x i (u + v)) =
      SymHilbert.symTprod (Function.update x i u) + SymHilbert.symTprod (Function.update x i v) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i (u + v)))) =
    SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i u))) +
    SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i v)))
  rw [MultilinearMap.map_update_add, map_add, map_add]

private lemma secondQuantContraction_sectorIncl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) (n : ℕ) (u : SymHilbert n ℌ₁) :
    secondQuantContraction T hT (sectorIncl n u) = sectorIncl n (SymHilbert.map n T u) := by
  apply lp.ext; funext m
  rw [secondQuantContraction_apply]
  by_cases hmn : m = n
  · subst hmn; rw [sectorIncl_apply_same, sectorIncl_apply_same]
  · rw [sectorIncl_apply_ne hmn, sectorIncl_apply_ne hmn, map_zero]

private lemma secondQuantIsometry_sectorIncl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (n : ℕ) (u : SymHilbert n ℌ₁) :
    secondQuantIsometry U (sectorIncl n u) =
      sectorIncl n (SymHilbert.map n U.toContinuousLinearMap u) :=
  secondQuantContraction_sectorIncl U.toContinuousLinearMap U.norm_toContinuousLinearMap_le n u

private lemma secondQuantContraction_mem_finiteParticle {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (T : ℌ₁ →L[ℂ] ℌ₂) (hT : ‖T‖ ≤ 1) {ψ : FockSpace ℌ₁} (hψ : ψ ∈ finiteParticle ℌ₁) :
    secondQuantContraction T hT ψ ∈ finiteParticle ℌ₂ := by
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
  rw [mem_finiteParticle_iff_exists_bound]
  refine ⟨N, fun n hn => ?_⟩
  rw [secondQuantContraction_apply, hN n hn, map_zero]

private lemma secondQuantIsometry_mem_finiteParticle {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) {ψ : FockSpace ℌ₁} (hψ : ψ ∈ finiteParticle ℌ₁) :
    secondQuantIsometry U ψ ∈ finiteParticle ℌ₂ :=
  secondQuantContraction_mem_finiteParticle U.toContinuousLinearMap U.norm_toContinuousLinearMap_le hψ

private lemma symHilbert_map_createSector {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (f : ℌ₁) (u : SymHilbert n ℌ₁) :
    SymHilbert.map (n + 1) T (createSector n f u) =
      createSector n (T f) (SymHilbert.map n T u) := by
  have hclm : (SymHilbert.map (n + 1) T).comp (createSector n f) =
      (createSector n (T f)).comp (SymHilbert.map n T) := by
    refine SymHilbert.ext_symTprod fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, createSector_symTprod, map_smul,
      SymHilbert.map_symTprod]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl
  exact congrArg (fun L : SymHilbert n ℌ₁ →L[ℂ] SymHilbert (n + 1) ℌ₂ => L u) hclm

private lemma symHilbert_map_annihilateSector_isometry {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (v : SymHilbert (n + 1) ℌ₁) :
    SymHilbert.map n U.toContinuousLinearMap (annihilateSector n f v) =
      annihilateSector n (U f) (SymHilbert.map (n + 1) U.toContinuousLinearMap v) := by
  have hadj_U : ContinuousLinearMap.adjoint U.toContinuousLinearMap (U f) = f := by
    refine ext_inner_right ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact U.inner_map_map f g
  refine ext_inner_left ℂ fun w => ?_
  rw [← inner_createSector_left n (U f) w _,
    ← ContinuousLinearMap.adjoint_inner_left (SymHilbert.map (n + 1) U.toContinuousLinearMap),
    SymHilbert.map_adjoint, symHilbert_map_createSector, hadj_U, inner_createSector_left,
    ← SymHilbert.map_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma secondQuantIsometry_fieldOp_finiteParticle {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) {η : FockSpace ℌ₁} (hη : η ∈ finiteParticle ℌ₁) :
    secondQuantIsometry U (fieldOp f ⟨η, finiteParticle_le_createDomain f hη⟩) =
      fieldOp (U f) ⟨secondQuantIsometry U η,
        finiteParticle_le_createDomain (U f) (secondQuantIsometry_mem_finiteParticle U hη)⟩ := by
  apply lp.ext; funext n
  rw [secondQuantIsometry_apply]
  change SymHilbert.map n U.toContinuousLinearMap
      ((create f ⟨η, finiteParticle_le_createDomain f hη⟩ +
        annihilate f ⟨η, finiteParticle_le_createDomain f hη⟩) n) =
    (create (U f) ⟨secondQuantIsometry U η, _⟩ + annihilate (U f) ⟨secondQuantIsometry U η, _⟩) n
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, map_add]
  congr 1
  · cases n with
    | zero =>
      rw [create_apply_zero, create_apply_zero, map_zero]
    | succ k =>
      rw [create_apply_succ, create_apply_succ, secondQuantIsometry_apply]
      exact symHilbert_map_createSector k U.toContinuousLinearMap f (η k)
  · rw [annihilate_apply, annihilate_apply, secondQuantIsometry_apply]
    exact symHilbert_map_annihilateSector_isometry n U f (η (n + 1))

private lemma tendsto_createSector {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (n : ℕ) {f : ℕ → ℌ} {f₀ : ℌ} (hf : Tendsto f atTop (𝓝 f₀))
    {u : ℕ → SymHilbert n ℌ} {u₀ : SymHilbert n ℌ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j => createSector n (f j) (u j)) atTop (𝓝 (createSector n f₀ u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j => Real.sqrt ((n : ℝ) + 1) * ‖f j - f₀‖ * ‖u j‖) atTop (𝓝 0) := by
    have hf0 := tendsto_iff_norm_sub_tendsto_zero.mp hf
    simpa using ((hf0.const_mul (Real.sqrt ((n : ℝ) + 1))).mul hu.norm)
  have h2 : Tendsto (fun j => ‖createSector n f₀ (u j) - createSector n f₀ u₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((createSector n f₀).continuous.tendsto u₀).comp hu)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using h1.add h2)
  have hsplit : createSector n (f j) (u j) - createSector n f₀ u₀ =
      createSector n (f j - f₀) (u j) + (createSector n f₀ (u j) - createSector n f₀ u₀) := by
    have hsub : createSector n (f j - f₀) = createSector n (f j) - createSector n f₀ := by
      have := createSector_add n (f j - f₀) f₀
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    rw [hsub, sub_apply]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc ‖createSector n (f j - f₀) (u j)‖
      ≤ ‖createSector n (f j - f₀)‖ * ‖u j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Real.sqrt ((n : ℝ) + 1) * ‖f j - f₀‖) * ‖u j‖ :=
        mul_le_mul_of_nonneg_right (norm_createSector_le n (f j - f₀)) (norm_nonneg _)

private lemma tendsto_annihilateSector {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) {f : ℕ → ℌ} {f₀ : ℌ} (hf : Tendsto f atTop (𝓝 f₀))
    {u : ℕ → SymHilbert (n + 1) ℌ} {u₀ : SymHilbert (n + 1) ℌ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j => annihilateSector n (f j) (u j)) atTop (𝓝 (annihilateSector n f₀ u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j => Real.sqrt ((n : ℝ) + 1) * ‖f j - f₀‖ * ‖u j‖) atTop (𝓝 0) := by
    have hf0 := tendsto_iff_norm_sub_tendsto_zero.mp hf
    simpa using ((hf0.const_mul (Real.sqrt ((n : ℝ) + 1))).mul hu.norm)
  have h2 : Tendsto (fun j => ‖annihilateSector n f₀ (u j) - annihilateSector n f₀ u₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((annihilateSector n f₀).continuous.tendsto u₀).comp hu)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using h1.add h2)
  have hsplit : annihilateSector n (f j) (u j) - annihilateSector n f₀ u₀ =
      annihilateSector n (f j - f₀) (u j) + (annihilateSector n f₀ (u j) - annihilateSector n f₀ u₀) := by
    have hsub : annihilateSector n (f j - f₀) = annihilateSector n (f j) - annihilateSector n f₀ := by
      have := annihilateSector_add n (f j - f₀) f₀
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    rw [hsub, sub_apply]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc ‖annihilateSector n (f j - f₀) (u j)‖
      ≤ ‖annihilateSector n (f j - f₀)‖ * ‖u j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Real.sqrt ((n : ℝ) + 1) * ‖f j - f₀‖) * ‖u j‖ :=
        mul_le_mul_of_nonneg_right (norm_annihilateSector_le n (f j - f₀)) (norm_nonneg _)

private lemma fieldOp_sectorIncl_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (f : ℌ) (u : SymHilbert 0 ℌ) :
    fieldOp f ⟨sectorIncl 0 u, finiteParticle_le_createDomain f (sectorIncl_mem_finiteParticle 0 u)⟩ =
      sectorIncl 1 (createSector 0 f u) := by
  apply lp.ext; funext m
  change (create f ⟨sectorIncl 0 u, _⟩ + annihilate f ⟨sectorIncl 0 u, _⟩) m = sectorIncl 1 (createSector 0 f u) m
  rw [lp.coeFn_add, Pi.add_apply]
  cases m with
  | zero =>
    rw [create_apply_zero, annihilate_apply, sectorIncl_apply_ne (by omega : (1 : ℕ) ≠ 0),
      map_zero, add_zero, sectorIncl_apply_ne (by omega : (0 : ℕ) ≠ 1)]
  | succ k =>
    rw [create_apply_succ, annihilate_apply, sectorIncl_apply_ne (by omega : k + 2 ≠ 0),
      map_zero, add_zero]
    cases k with
    | zero => rw [sectorIncl_apply_same, sectorIncl_apply_same]
    | succ r => rw [sectorIncl_apply_ne (by omega : r + 1 ≠ 0), map_zero,
        sectorIncl_apply_ne (by omega : r + 2 ≠ 1)]

private lemma fieldOp_sectorIncl_succ {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) (f : ℌ) (u : SymHilbert (n + 1) ℌ) :
    fieldOp f ⟨sectorIncl (n + 1) u,
        finiteParticle_le_createDomain f (sectorIncl_mem_finiteParticle (n + 1) u)⟩ =
      sectorIncl (n + 2) (createSector (n + 1) f u) + sectorIncl n (annihilateSector n f u) := by
  apply lp.ext; funext m
  change (create f ⟨sectorIncl (n + 1) u, _⟩ + annihilate f ⟨sectorIncl (n + 1) u, _⟩) m =
    (sectorIncl (n + 2) (createSector (n + 1) f u) + sectorIncl n (annihilateSector n f u)) m
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply]
  congr 1
  · cases m with
    | zero => rw [create_apply_zero, sectorIncl_apply_ne (by omega : (0 : ℕ) ≠ n + 2)]
    | succ k =>
      rw [create_apply_succ]
      by_cases hk : k = n + 1
      · subst hk; rw [sectorIncl_apply_same, sectorIncl_apply_same]
      · rw [sectorIncl_apply_ne hk, map_zero, sectorIncl_apply_ne (by omega : k + 1 ≠ n + 2)]
  · rw [annihilate_apply]
    by_cases hm : m = n
    · subst hm; rw [sectorIncl_apply_same, sectorIncl_apply_same]
    · rw [sectorIncl_apply_ne (by omega : m + 1 ≠ n + 1), map_zero, sectorIncl_apply_ne hm]

private lemma tendsto_fieldOp_sectorIncl {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (N : ℕ) {f : ℕ → ℌ} {f₀ : ℌ} (hf : Tendsto f atTop (𝓝 f₀))
    {u : ℕ → SymHilbert N ℌ} {u₀ : SymHilbert N ℌ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j => fieldOp (f j) ⟨sectorIncl N (u j),
        finiteParticle_le_createDomain (f j) (sectorIncl_mem_finiteParticle N (u j))⟩)
      atTop (𝓝 (fieldOp f₀ ⟨sectorIncl N u₀,
        finiteParticle_le_createDomain f₀ (sectorIncl_mem_finiteParticle N u₀)⟩)) := by
  cases N with
  | zero =>
    simp_rw [fieldOp_sectorIncl_zero]
    exact ((sectorIncl 1).continuous.tendsto _).comp (tendsto_createSector 0 hf hu)
  | succ n =>
    simp_rw [fieldOp_sectorIncl_succ]
    exact (((sectorIncl (n + 2)).continuous.tendsto _).comp (tendsto_createSector (n + 1) hf hu)).add
      (((sectorIncl n).continuous.tendsto _).comp (tendsto_annihilateSector n hf hu))

private lemma dGamma_sectorIncl_symTprod {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) (n : ℕ) (x : Fin n → T.toPMap.domain) :
    let u := SymHilbert.symTprod (fun i => (x i : ℌ))
    have hmem : sectorIncl n u ∈ (dGamma T).toPMap.domain :=
      sectorIncl_mem_dGamma T n ((dGammaSectorPre_le_dGammaSector n T).1 (symTprod_mem_symCore x))
    (dGamma T).toPMap ⟨sectorIncl n u, hmem⟩ =
      sectorIncl n (∑ j : Fin n, SymHilbert.symTprod (Function.update (fun i => (x i : ℌ)) j (T.toPMap (x j)))) := by
  intro u hmem
  rw [dGamma_sectorIncl T n ⟨u, (dGammaSectorPre_le_dGammaSector n T).1 (symTprod_mem_symCore x)⟩]
  congr 1
  have hpre : (dGammaSector n T).toPMap ⟨u, (dGammaSectorPre_le_dGammaSector n T).1 (symTprod_mem_symCore x)⟩ =
      dGammaSectorPre n T.toPMap ⟨u, symTprod_mem_symCore x⟩ :=
    ((dGammaSectorPre_le_dGammaSector n T).2 (x := ⟨u, symTprod_mem_symCore x⟩) (y := ⟨u, _⟩) rfl).symm
  rw [hpre]
  exact dGammaSectorPre_symTprod n T.toPMap x

private lemma dGamma_ofCLM_sectorIncl_symTprod {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) (n : ℕ) (x : Fin n → ℌ) :
    (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap
        ⟨sectorIncl n (SymHilbert.symTprod x),
          finiteParticle_le_dGamma_ofCLM B hB (sectorIncl_mem_finiteParticle n _)⟩ =
      sectorIncl n (∑ j : Fin n, SymHilbert.symTprod (Function.update x j (B (x j)))) := by
  apply lp.ext; funext m
  rw [dGamma_ofCLM_apply]
  by_cases hmn : m = n
  · subst hmn
    rw [sectorIncl_apply_same, sectorIncl_apply_same, dGammaSectorBounded_symTprod]
  · rw [sectorIncl_apply_ne hmn, map_zero, sectorIncl_apply_ne hmn]

lemma lowAnnulusSpace_core_le_Hf_domain (Λ : ℝ) :
    finiteParticleCore (lowAnnulusSpace Λ) ≤ (Hf 3).toPMap.domain :=
  (finiteParticleCore_mono (lowAnnulusSpace_le_photonEnergyOp_domain Λ)).trans
    (finiteParticleCore_le_dGamma_domain (photonEnergyOp 3))

lemma lowAnnulusSpace_core_le_Pf_domain (Λ : ℝ) (μ : Fin 3) :
    finiteParticleCore (lowAnnulusSpace Λ) ≤ (Pf 3 μ).toPMap.domain :=
  (finiteParticleCore_mono (lowAnnulusSpace_le_photonMomentumOp_domain Λ μ)).trans
    (finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ))

lemma lowAnnulusSpace_core_le_sharpFiberDomain (Λ : ℝ) :
    finiteParticleCore (lowAnnulusSpace Λ) ≤ sharpFiberDomain :=
  le_inf
    ((lowAnnulusSpace_core_le_Hf_domain Λ).trans ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain)
    (le_iInf fun μ => lowAnnulusSpace_core_le_Pf_domain Λ μ)

private lemma finiteParticleCore_induction {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {D : Submodule ℂ ℌ} (P : FockSpace ℌ → Prop)
    (hgen : ∀ (n : ℕ) (x : Fin n → ℌ), (∀ i, x i ∈ D) → P (sectorIncl n (SymHilbert.symTprod x)))
    (hzero : P 0)
    (hadd : ∀ u v, u ∈ finiteParticleCore D → v ∈ finiteParticleCore D → P u → P v → P (u + v))
    (hsmul : ∀ (c : ℂ) u, u ∈ finiteParticleCore D → P u → P (c • u))
    {η : FockSpace ℌ} (hη : η ∈ finiteParticleCore D) : P η := by
  let S : Submodule ℂ (FockSpace ℌ) :=
    { carrier := {u | u ∈ finiteParticleCore D ∧ P u}
      zero_mem' := ⟨Submodule.zero_mem _, hzero⟩
      add_mem' := fun ⟨hu, hPu⟩ ⟨hv, hPv⟩ => ⟨Submodule.add_mem _ hu hv, hadd _ _ hu hv hPu hPv⟩
      smul_mem' := fun c _ ⟨hu, hPu⟩ => ⟨Submodule.smul_mem _ c hu, hsmul c _ hu hPu⟩ }
  suffices hle : finiteParticleCore D ≤ S from (hle hη).2
  refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr ?_
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Submodule.mem_iSup_of_mem n ⟨SymHilbert.symTprod x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩,
    hgen n x hx⟩

/-- Strong convergence `Γ(ι_{L_j} ∘ π_{L_j}) η → Γ(incl) η` on `finiteParticleCore (lowAnnulusSpace Λ)`. -/
theorem tendsto_latEmbed_secondQuant_latProj_low {Λ : ℝ} (hΛ : 0 < Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {η : FockSpace (TransversePhotonSpace 3)} (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η)) atTop
      (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3) η)) := by
  refine finiteParticleCore_induction (D := lowAnnulusSpace Λ)
    (fun u => Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) u)) atTop
      (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3) u)))
    ?_ ?_ ?_ ?_ hη
  · intro n x hx
    have hbase : Tendsto (fun j =>
        SymHilbert.symTprod (fun i : Fin n => latEmbed Λ (hL j) (latProj Λ (hL j) (x i))))
        atTop (𝓝 (SymHilbert.symTprod (fun i : Fin n => TransversePhotonSpace.incl 3 (x i)))) :=
      ((continuous_symTprod n).tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => tendsto_latEmbed_latProj_low hΛ (hx i) L hL hL_top)
    have heq_j : ∀ j, secondQuantIsometry (latEmbed Λ (hL j))
          (secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
            (sectorIncl n (SymHilbert.symTprod x))) =
        sectorIncl n (SymHilbert.symTprod (fun i => latEmbed Λ (hL j) (latProj Λ (hL j) (x i)))) := fun j => by
      rw [secondQuantContraction_sectorIncl, secondQuantIsometry_sectorIncl,
        SymHilbert.map_symTprod, SymHilbert.map_symTprod]; rfl
    have heq_0 : secondQuantIsometry (TransversePhotonSpace.incl 3) (sectorIncl n (SymHilbert.symTprod x)) =
        sectorIncl n (SymHilbert.symTprod (fun i => TransversePhotonSpace.incl 3 (x i))) := by
      rw [secondQuantIsometry_sectorIncl, SymHilbert.map_symTprod]; rfl
    simp_rw [heq_j, heq_0]
    exact ((sectorIncl n).continuous.tendsto _).comp hbase
  · simpa only [map_zero] using tendsto_const_nhds (x := (0 : FockSpace AmbientPhotonSpace))
  · intro u v _ _ ihu ihv
    simpa only [map_add] using ihu.add ihv
  · intro c u _ ihu
    simpa only [map_smul] using ihu.const_smul c

/-- Strong convergence `Γ(ι_{L_j}) (H_f^{L_j} (Γ(π_{L_j}) η)) → Γ(incl) (H_f η)` on `finiteParticleCore (lowAnnulusSpace Λ)`. -/
theorem tendsto_latEmbed_latHf_latProj_low {Λ : ℝ} (hΛ : 0 < Λ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {η : FockSpace (TransversePhotonSpace 3)} (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        ((latHf Λ (L j)).toPMap
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
            finiteParticle_le_dGamma_ofCLM _ _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        ((Hf 3).toPMap ⟨η, lowAnnulusSpace_core_le_Hf_domain Λ hη⟩))) := by
  refine finiteParticleCore_induction (D := lowAnnulusSpace Λ)
    (fun u => ∀ hu : u ∈ finiteParticleCore (lowAnnulusSpace Λ),
      Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
          ((latHf Λ (L j)).toPMap
            ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) u,
              finiteParticle_le_dGamma_ofCLM _ _
                (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩))
        atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((Hf 3).toPMap ⟨u, lowAnnulusSpace_core_le_Hf_domain Λ hu⟩))))
    ?_ ?_ ?_ ?_ hη hη
  · intro n x hx hu
    have heq_j : ∀ j, secondQuantIsometry (latEmbed Λ (hL j))
          ((latHf Λ (L j)).toPMap
            ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
              (sectorIncl n (SymHilbert.symTprod x)),
              finiteParticle_le_dGamma_ofCLM _ _
                (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩) =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod
          (Function.update (fun i => latEmbed Λ (hL j) (latProj Λ (hL j) (x i))) r
            (latEmbed Λ (hL j) (latOmegaCLM Λ (L j) (latProj Λ (hL j) (x r)))))) := fun j => by
      have hsub : (⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
            (sectorIncl n (SymHilbert.symTprod x)),
            finiteParticle_le_dGamma_ofCLM _ _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩ :
            (latHf Λ (L j)).toPMap.domain) =
          ⟨sectorIncl n (SymHilbert.symTprod (fun i => latProj Λ (hL j) (x i))),
            finiteParticle_le_dGamma_ofCLM _ _ (sectorIncl_mem_finiteParticle n _)⟩ := by
        apply Subtype.ext; dsimp only
        rw [secondQuantContraction_sectorIncl, SymHilbert.map_symTprod]
      rw [hsub]
      dsimp only [latHf, latOmegaOp]
      rw [dGamma_ofCLM_sectorIncl_symTprod, secondQuantIsometry_sectorIncl, map_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      by_cases hir : i = r <;> simp [hir]
    have heq_0 : secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((Hf 3).toPMap ⟨sectorIncl n (SymHilbert.symTprod x), lowAnnulusSpace_core_le_Hf_domain Λ hu⟩) =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod
          (Function.update (fun i => TransversePhotonSpace.incl 3 (x i)) r
            (TransversePhotonSpace.incl 3 ((photonEnergyOp 3).toPMap
              ⟨x r, lowAnnulusSpace_le_photonEnergyOp_domain Λ (hx r)⟩)))) := by
      have h := dGamma_sectorIncl_symTprod (photonEnergyOp 3) n
        (fun i => ⟨x i, lowAnnulusSpace_le_photonEnergyOp_domain Λ (hx i)⟩)
      change secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((dGamma (photonEnergyOp 3)).toPMap ⟨sectorIncl n (SymHilbert.symTprod x), _⟩) = _
      rw [h, secondQuantIsometry_sectorIncl, map_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      by_cases hir : i = r <;> simp [hir]
    simp_rw [heq_j, heq_0]
    refine ((sectorIncl n).continuous.tendsto _).comp (tendsto_finsetSum Finset.univ fun r _ => ?_)
    refine ((continuous_symTprod n).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
    by_cases hir : i = r
    · subst hir
      simpa only [Function.update_self] using tendsto_latEmbed_latOmega_latProj_low hΛ (hx i) L hL hL_top
    · simpa only [Function.update_of_ne hir] using tendsto_latEmbed_latProj_low hΛ (hx i) L hL hL_top
  · intro hu0
    have hz0 : (⟨0, lowAnnulusSpace_core_le_Hf_domain Λ hu0⟩ : (Hf 3).toPMap.domain) = 0 := rfl
    rw [hz0, LinearPMap.map_zero, LinearIsometry.map_zero]
    refine tendsto_const_nhds.congr fun j => ?_
    have hz : (⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) 0,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu0))⟩ :
        (latHf Λ (L j)).toPMap.domain) = 0 := Subtype.ext (map_zero _)
    rw [hz, LinearPMap.map_zero, LinearIsometry.map_zero]
  · intro u v hu hv ihu ihv huv
    have hadd0 : (⟨u + v, lowAnnulusSpace_core_le_Hf_domain Λ huv⟩ : (Hf 3).toPMap.domain) =
        ⟨u, lowAnnulusSpace_core_le_Hf_domain Λ hu⟩ + ⟨v, lowAnnulusSpace_core_le_Hf_domain Λ hv⟩ := rfl
    rw [hadd0, ((Hf 3).toPMap).map_add, LinearIsometry.map_add]
    refine ((ihu hu).add (ihv hv)).congr fun j => ?_
    rw [← LinearIsometry.map_add]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) → (latHf Λ (L j)).toPMap.domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hw))⟩
    have hsub : mk huv = mk hu + mk hv := Subtype.ext (map_add _ u v)
    exact (((latHf Λ (L j)).toPMap).map_add (mk hu) (mk hv)).symm.trans (congrArg ((latHf Λ (L j)).toPMap) hsub.symm)
  · intro c u hu ihu hcu
    have hsm0 : (⟨c • u, lowAnnulusSpace_core_le_Hf_domain Λ hcu⟩ : (Hf 3).toPMap.domain) =
        c • ⟨u, lowAnnulusSpace_core_le_Hf_domain Λ hu⟩ := rfl
    rw [hsm0, ((Hf 3).toPMap).map_smul, LinearIsometry.map_smul]
    refine ((ihu hu).const_smul c).congr fun j => ?_
    rw [← LinearIsometry.map_smul]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) → (latHf Λ (L j)).toPMap.domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hw))⟩
    have hsub : mk hcu = c • mk hu := Subtype.ext (map_smul _ c u)
    exact (((latHf Λ (L j)).toPMap).map_smul c (mk hu)).symm.trans (congrArg ((latHf Λ (L j)).toPMap) hsub.symm)

/-- Strong convergence `Γ(ι_{L_j}) (P_{f,μ}^{L_j} (Γ(π_{L_j}) η)) → Γ(incl) (P_{f,μ} η)` on `finiteParticleCore (lowAnnulusSpace Λ)`. -/
theorem tendsto_latEmbed_latPf_latProj_low {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {η : FockSpace (TransversePhotonSpace 3)} (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        ((latPf Λ (L j) μ).toPMap
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
            finiteParticle_le_dGamma_ofCLM _ _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        ((Pf 3 μ).toPMap ⟨η, lowAnnulusSpace_core_le_Pf_domain Λ μ hη⟩))) := by
  refine finiteParticleCore_induction (D := lowAnnulusSpace Λ)
    (fun u => ∀ hu : u ∈ finiteParticleCore (lowAnnulusSpace Λ),
      Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
          ((latPf Λ (L j) μ).toPMap
            ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) u,
              finiteParticle_le_dGamma_ofCLM _ _
                (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩))
        atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((Pf 3 μ).toPMap ⟨u, lowAnnulusSpace_core_le_Pf_domain Λ μ hu⟩))))
    ?_ ?_ ?_ ?_ hη hη
  · intro n x hx hu
    have heq_j : ∀ j, secondQuantIsometry (latEmbed Λ (hL j))
          ((latPf Λ (L j) μ).toPMap
            ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
              (sectorIncl n (SymHilbert.symTprod x)),
              finiteParticle_le_dGamma_ofCLM _ _
                (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩) =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod
          (Function.update (fun i => latEmbed Λ (hL j) (latProj Λ (hL j) (x i))) r
            (latEmbed Λ (hL j) (latMomCLM Λ (L j) μ (latProj Λ (hL j) (x r)))))) := fun j => by
      have hsub : (⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
            (sectorIncl n (SymHilbert.symTprod x)),
            finiteParticle_le_dGamma_ofCLM _ _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩ :
            (latPf Λ (L j) μ).toPMap.domain) =
          ⟨sectorIncl n (SymHilbert.symTprod (fun i => latProj Λ (hL j) (x i))),
            finiteParticle_le_dGamma_ofCLM _ _ (sectorIncl_mem_finiteParticle n _)⟩ := by
        apply Subtype.ext; dsimp only
        rw [secondQuantContraction_sectorIncl, SymHilbert.map_symTprod]
      rw [hsub]
      dsimp only [latPf, latMomOp]
      rw [dGamma_ofCLM_sectorIncl_symTprod, secondQuantIsometry_sectorIncl, map_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      by_cases hir : i = r <;> simp [hir]
    have heq_0 : secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((Pf 3 μ).toPMap ⟨sectorIncl n (SymHilbert.symTprod x), lowAnnulusSpace_core_le_Pf_domain Λ μ hu⟩) =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod
          (Function.update (fun i => TransversePhotonSpace.incl 3 (x i)) r
            (TransversePhotonSpace.incl 3 ((photonMomentumOp 3 μ).toPMap
              ⟨x r, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ (hx r)⟩)))) := by
      have h := dGamma_sectorIncl_symTprod (photonMomentumOp 3 μ) n
        (fun i => ⟨x i, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ (hx i)⟩)
      change secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨sectorIncl n (SymHilbert.symTprod x), _⟩) = _
      rw [h, secondQuantIsometry_sectorIncl, map_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      by_cases hir : i = r <;> simp [hir]
    simp_rw [heq_j, heq_0]
    refine ((sectorIncl n).continuous.tendsto _).comp (tendsto_finsetSum Finset.univ fun r _ => ?_)
    refine ((continuous_symTprod n).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
    by_cases hir : i = r
    · subst hir
      simpa only [Function.update_self] using tendsto_latEmbed_latMom_latProj_low hΛ μ (hx i) L hL hL_top
    · simpa only [Function.update_of_ne hir] using tendsto_latEmbed_latProj_low hΛ (hx i) L hL hL_top
  · intro hu0
    have hz0 : (⟨0, lowAnnulusSpace_core_le_Pf_domain Λ μ hu0⟩ : (Pf 3 μ).toPMap.domain) = 0 := rfl
    rw [hz0, LinearPMap.map_zero, LinearIsometry.map_zero]
    refine tendsto_const_nhds.congr fun j => ?_
    have hz : (⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) 0,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu0))⟩ :
        (latPf Λ (L j) μ).toPMap.domain) = 0 := Subtype.ext (map_zero _)
    rw [hz, LinearPMap.map_zero, LinearIsometry.map_zero]
  · intro u v hu hv ihu ihv huv
    have hadd0 : (⟨u + v, lowAnnulusSpace_core_le_Pf_domain Λ μ huv⟩ : (Pf 3 μ).toPMap.domain) =
        ⟨u, lowAnnulusSpace_core_le_Pf_domain Λ μ hu⟩ + ⟨v, lowAnnulusSpace_core_le_Pf_domain Λ μ hv⟩ := rfl
    rw [hadd0, ((Pf 3 μ).toPMap).map_add, LinearIsometry.map_add]
    refine ((ihu hu).add (ihv hv)).congr fun j => ?_
    rw [← LinearIsometry.map_add]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) → (latPf Λ (L j) μ).toPMap.domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hw))⟩
    have hsub : mk huv = mk hu + mk hv := Subtype.ext (map_add _ u v)
    exact (((latPf Λ (L j) μ).toPMap).map_add (mk hu) (mk hv)).symm.trans
      (congrArg ((latPf Λ (L j) μ).toPMap) hsub.symm)
  · intro c u hu ihu hcu
    have hsm0 : (⟨c • u, lowAnnulusSpace_core_le_Pf_domain Λ μ hcu⟩ : (Pf 3 μ).toPMap.domain) =
        c • ⟨u, lowAnnulusSpace_core_le_Pf_domain Λ μ hu⟩ := rfl
    rw [hsm0, ((Pf 3 μ).toPMap).map_smul, LinearIsometry.map_smul]
    refine ((ihu hu).const_smul c).congr fun j => ?_
    rw [← LinearIsometry.map_smul]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) → (latPf Λ (L j) μ).toPMap.domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hw))⟩
    have hsub : mk hcu = c • mk hu := Subtype.ext (map_smul _ c u)
    exact (((latPf Λ (L j) μ).toPMap).map_smul c (mk hu)).symm.trans
      (congrArg ((latPf Λ (L j) μ).toPMap) hsub.symm)

private lemma linearIsometry_map_smul_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E →ₗᵢ[ℂ] F) (c : ℂ) (x : E) :
    U (c • x) = c • U x := U.map_smul c x

private lemma linearIsometry_map_add_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E →ₗᵢ[ℂ] F) (x y : E) :
    U (x + y) = U x + U y := U.map_add x y

private lemma tendsto_latEmbed_latField_latProj_low_gen {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (n : ℕ) (x : Fin n → TransversePhotonSpace 3) (hx : ∀ i, x i ∈ lowAnnulusSpace Λ)
    (hu : sectorIncl n (SymHilbert.symTprod x) ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (fieldOp (latCouplingVec Λ (L j) μ)
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
              (sectorIncl n (SymHilbert.symTprod x)),
            finiteParticle_le_createDomain _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        (fieldOp (sharpCouplingVec hΛ μ)
          ⟨sectorIncl n (SymHilbert.symTprod x),
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hu)⟩))) := by
  have hbase : Tendsto (fun j =>
      SymHilbert.symTprod (fun i : Fin n => latEmbed Λ (hL j) (latProj Λ (hL j) (x i))))
      atTop (𝓝 (SymHilbert.symTprod (fun i : Fin n => TransversePhotonSpace.incl 3 (x i)))) :=
    ((continuous_symTprod n).tendsto _).comp
      (tendsto_pi_nhds.mpr fun i => tendsto_latEmbed_latProj_low hΛ (hx i) L hL hL_top)
  have heq_j : ∀ j, secondQuantIsometry (latEmbed Λ (hL j))
        (fieldOp (latCouplingVec Λ (L j) μ)
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j))
            (sectorIncl n (SymHilbert.symTprod x)),
            finiteParticle_le_createDomain _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩) =
      fieldOp (latEmbed Λ (hL j) (latCouplingVec Λ (L j) μ))
        ⟨sectorIncl n (SymHilbert.symTprod (fun i => latEmbed Λ (hL j) (latProj Λ (hL j) (x i)))),
          finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := fun j => by
    rw [secondQuantIsometry_fieldOp_finiteParticle (latEmbed Λ (hL j)) (latCouplingVec Λ (L j) μ)
      (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))]
    congr 1; apply Subtype.ext; dsimp only
    rw [secondQuantContraction_sectorIncl, secondQuantIsometry_sectorIncl,
      SymHilbert.map_symTprod, SymHilbert.map_symTprod]; rfl
  have heq_0 : secondQuantIsometry (TransversePhotonSpace.incl 3)
        (fieldOp (sharpCouplingVec hΛ μ)
          ⟨sectorIncl n (SymHilbert.symTprod x),
            finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hu)⟩) =
      fieldOp (TransversePhotonSpace.incl 3 (sharpCouplingVec hΛ μ))
        ⟨sectorIncl n (SymHilbert.symTprod (fun i => TransversePhotonSpace.incl 3 (x i))),
          finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := by
    rw [secondQuantIsometry_fieldOp_finiteParticle (TransversePhotonSpace.incl 3) (sharpCouplingVec hΛ μ)
      (finiteParticleCore_le_finiteParticle _ hu)]
    congr 1; apply Subtype.ext; dsimp only
    rw [secondQuantIsometry_sectorIncl, SymHilbert.map_symTprod]; rfl
  simp_rw [heq_j, heq_0]
  exact tendsto_fieldOp_sectorIncl n (tendsto_latEmbed_latCouplingVec hΛ μ L hL hL_top) hbase

/-- Strong convergence `Γ(ι_{L_j}) (Φ(u_{L_j,μ}) (Γ(π_{L_j}) η)) → Γ(incl) (Φ(u_{Λ,μ}) η)` on `finiteParticleCore (lowAnnulusSpace Λ)`. -/
theorem tendsto_latEmbed_latField_latProj_low {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {η : FockSpace (TransversePhotonSpace 3)} (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (fieldOp (latCouplingVec Λ (L j) μ)
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
            finiteParticle_le_createDomain _
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        (fieldOp (sharpCouplingVec hΛ μ)
          ⟨η, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hη)⟩))) := by
  refine finiteParticleCore_induction (D := lowAnnulusSpace Λ)
    (fun u => ∀ hu : u ∈ finiteParticleCore (lowAnnulusSpace Λ),
      Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
          (fieldOp (latCouplingVec Λ (L j) μ)
            ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) u,
              finiteParticle_le_createDomain _
                (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hu))⟩))
        atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
          (fieldOp (sharpCouplingVec hΛ μ)
            ⟨u, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hu)⟩))))
    ?_ ?_ ?_ ?_ hη hη
  · intro n x hx hu
    exact tendsto_latEmbed_latField_latProj_low_gen hΛ μ L hL hL_top n x hx hu
  · intro hu0
    have hz0 : (⟨0, finiteParticle_le_createDomain (sharpCouplingVec hΛ μ)
          (finiteParticleCore_le_finiteParticle (lowAnnulusSpace Λ) hu0)⟩ :
        (fieldOp (sharpCouplingVec hΛ μ)).domain) = 0 := rfl
    rw [hz0, LinearPMap.map_zero, LinearIsometry.map_zero]
    refine tendsto_const_nhds.congr fun j => ?_
    have hz : (⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) 0,
        finiteParticle_le_createDomain (latCouplingVec Λ (L j) μ)
          (secondQuantContraction_mem_finiteParticle _ _
            (finiteParticleCore_le_finiteParticle (lowAnnulusSpace Λ) hu0))⟩ :
        (fieldOp (latCouplingVec Λ (L j) μ)).domain) = 0 := Subtype.ext (map_zero _)
    rw [hz, LinearPMap.map_zero, LinearIsometry.map_zero]
  · intro u v hu hv ihu ihv huv
    have hadd0 : (⟨u + v, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ huv)⟩ :
        (fieldOp (sharpCouplingVec hΛ μ)).domain) =
        ⟨u, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hu)⟩ +
        ⟨v, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hv)⟩ := rfl
    rw [hadd0, (fieldOp (sharpCouplingVec hΛ μ)).map_add,
      linearIsometry_map_add_eq (secondQuantIsometry (TransversePhotonSpace.incl 3))]
    refine ((ihu hu).add (ihv hv)).congr fun j => ?_
    rw [← linearIsometry_map_add_eq (secondQuantIsometry (latEmbed Λ (hL j)))]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) →
        (fieldOp (latCouplingVec Λ (L j) μ)).domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_createDomain (latCouplingVec Λ (L j) μ)
          (secondQuantContraction_mem_finiteParticle _ _
            (finiteParticleCore_le_finiteParticle (lowAnnulusSpace Λ) hw))⟩
    have hsub : mk huv = mk hu + mk hv := Subtype.ext (map_add _ u v)
    exact ((fieldOp (latCouplingVec Λ (L j) μ)).map_add (mk hu) (mk hv)).symm.trans
      (congrArg (fieldOp (latCouplingVec Λ (L j) μ)) hsub.symm)
  · intro c u hu ihu hcu
    have hsm0 : (⟨c • u, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hcu)⟩ :
        (fieldOp (sharpCouplingVec hΛ μ)).domain) =
        c • ⟨u, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hu)⟩ := rfl
    rw [hsm0, (fieldOp (sharpCouplingVec hΛ μ)).map_smul,
      linearIsometry_map_smul_eq (secondQuantIsometry (TransversePhotonSpace.incl 3))]
    refine ((ihu hu).const_smul c).congr fun j => ?_
    rw [← linearIsometry_map_smul_eq (secondQuantIsometry (latEmbed Λ (hL j)))]; congr 1
    let mk : ∀ {w}, w ∈ finiteParticleCore (lowAnnulusSpace Λ) →
        (fieldOp (latCouplingVec Λ (L j) μ)).domain :=
      fun hw => ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) _,
        finiteParticle_le_createDomain (latCouplingVec Λ (L j) μ)
          (secondQuantContraction_mem_finiteParticle _ _
            (finiteParticleCore_le_finiteParticle (lowAnnulusSpace Λ) hw))⟩
    have hsub : mk hcu = c • mk hu := Subtype.ext (map_smul _ c u)
    exact ((fieldOp (latCouplingVec Λ (L j) μ)).map_smul c (mk hu)).symm.trans
      (congrArg (fieldOp (latCouplingVec Λ (L j) μ)) hsub.symm)

private lemma linearIsometry_sub_sub_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E →ₗᵢ[ℂ] F) (a b : ℂ) (x y z : E) :
    a • U x - U y - b • U z = U (a • x - y - b • z) := by
  rw [U.map_sub, U.map_sub, U.map_smul, U.map_smul]

/-- Strong convergence `Γ(ι_{L_j}) (latVel_j P μ (Γ(π_{L_j}) η)) → Γ(incl) (contVel P μ η)` on `finiteParticleCore (lowAnnulusSpace Λ)`. -/
theorem tendsto_latEmbed_latVel_latProj_low {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ) (P : Vec3) (μ : Fin 3)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {η : FockSpace (TransversePhotonSpace 3)} (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (latVel hΛ hm e (hL j) P.ofLp μ
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
            (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        (contVel hΛ e P μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩))) := by
  have h1 := tendsto_latEmbed_secondQuant_latProj_low hΛ L hL hL_top hη
  have h3 := tendsto_latEmbed_latPf_latProj_low hΛ μ L hL hL_top hη
  have h4 := tendsto_latEmbed_latField_latProj_low hΛ μ L hL hL_top hη
  have hcomb := ((h1.const_smul (P μ : ℂ)).sub h3).sub (h4.const_smul (e : ℂ))
  have hlim_eq : (P μ : ℂ) • secondQuantIsometry (TransversePhotonSpace.incl 3) η -
        secondQuantIsometry (TransversePhotonSpace.incl 3)
          ((Pf 3 μ).toPMap ⟨η, lowAnnulusSpace_core_le_Pf_domain Λ μ hη⟩) -
        (e : ℂ) • secondQuantIsometry (TransversePhotonSpace.incl 3)
          (fieldOp (sharpCouplingVec hΛ μ)
            ⟨η, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hη)⟩) =
      secondQuantIsometry (TransversePhotonSpace.incl 3)
        (contVel hΛ e P μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩) :=
    linearIsometry_sub_sub_smul (secondQuantIsometry (TransversePhotonSpace.incl 3))
      (P μ : ℂ) (e : ℂ) η
      ((Pf 3 μ).toPMap ⟨η, lowAnnulusSpace_core_le_Pf_domain Λ μ hη⟩)
      (fieldOp (sharpCouplingVec hΛ μ)
        ⟨η, finiteParticle_le_createDomain _ (finiteParticleCore_le_finiteParticle _ hη)⟩)
  rw [hlim_eq] at hcomb
  refine hcomb.congr fun j => ?_
  exact linearIsometry_sub_sub_smul (secondQuantIsometry (latEmbed Λ (hL j)))
    (P μ : ℂ) (e : ℂ)
    (secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η)
    ((latPf Λ (L j) μ).toPMap
      ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
        finiteParticle_le_dGamma_ofCLM _ _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩)
    (fieldOp (latCouplingVec Λ (L j) μ)
      ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
        finiteParticle_le_createDomain _
          (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩)

/-- **Low-Core Spectral Lower Bound at Arbitrary Momentum `P`**:
if `E_{L_j}(0) → E_lim`, then for EVERY `P : Vec3` and EVERY `η ∈ finiteParticleCore (lowAnnulusSpace Λ)`,
`E_lim * ‖η‖² ≤ sharpFiberForm hΛ hm e P η`. -/
theorem energy_lower_bound_on_lowCore {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {E_lim : ℝ}
    (hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap) atTop (𝓝 E_lim))
    (P : Vec3) {η : FockSpace (TransversePhotonSpace 3)}
    (hη : η ∈ finiteParticleCore (lowAnnulusSpace Λ)) :
    E_lim * ‖η‖ ^ 2 ≤
      (sharpFiberForm hΛ hm e P).eval ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩ := by
  have h1 := tendsto_latEmbed_secondQuant_latProj_low hΛ L hL hL_top hη
  have h2 := tendsto_latEmbed_latHf_latProj_low hΛ L hL hL_top hη
  have h5 : ∀ μ : Fin 3, Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j))
        (latVel hΛ hm e (hL j) P.ofLp μ
          ⟨secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η,
            (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1
              (secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη))⟩))
      atTop (𝓝 (secondQuantIsometry (TransversePhotonSpace.incl 3)
        (contVel hΛ e P μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩))) := fun μ =>
    tendsto_latEmbed_latVel_latProj_low hΛ hm e P μ L hL hL_top hη
  let η_j : ∀ j, FockSpace (LatSpace Λ (L j)) := fun j =>
    secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η
  have hη_j_fin : ∀ j, η_j j ∈ finiteParticle (LatSpace Λ (L j)) := fun j =>
    secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη)
  have hle_j : ∀ j,
      infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap * ‖η_j j‖ ^ 2 ≤
        (⟪η_j j, (latHf Λ (L j)).toPMap ⟨η_j j, finiteParticle_le_dGamma_ofCLM _ _ (hη_j_fin j)⟩⟫_ℂ).re +
          (2 * m)⁻¹ * ∑ μ : Fin 3,
            ‖latVel hΛ hm e (hL j) P.ofLp μ
              ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩‖ ^ 2 := fun j => by
    have hdiam := lat_diamagnetic_inequality hΛ hm e (hL j) P.ofLp
    have hdomP : η_j j ∈ (latFiberHam Λ hm e (hL j) P.ofLp).toPMap.domain :=
      (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) P.ofLp).1 (hη_j_fin j)
    have hH0 := latFiberHam_isSemiboundedBelow_zero hΛ hm e (hL j) P.ofLp
    have : Nontrivial (FockSpace (LatSpace Λ (L j))) := nontrivial_fockSpace
    have hspec := (isSemiboundedBelow_infSpectrum (latFiberHam Λ hm e (hL j) P.ofLp).isSelfAdjoint ⟨0, hH0⟩).2
      ⟨η_j j, hdomP⟩
    have hre := latFiberHam_re_inner_eq hΛ hm e (hL j) P.ofLp ⟨η_j j, hdomP⟩
    have hstep1 : infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap * ‖η_j j‖ ^ 2 ≤
        infSpectrum (latFiberHam Λ hm e (hL j) P.ofLp).toPMap * ‖η_j j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hdiam (sq_nonneg _)
    refine hstep1.trans (hspec.trans ?_)
    rw [hre, one_div, add_comm]
    rfl
  have hlhs_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap * ‖η_j j‖ ^ 2)
      atTop (𝓝 (E_lim * ‖η‖ ^ 2)) := by
    have hnorm_lim : Tendsto (fun j => ‖η_j j‖ ^ 2) atTop (𝓝 (‖η‖ ^ 2)) := by
      have h := h1.norm.pow 2
      rw [(secondQuantIsometry (TransversePhotonSpace.incl 3)).norm_map] at h
      exact h.congr fun j => by rw [(secondQuantIsometry (latEmbed Λ (hL j))).norm_map]
    exact hE_lim.mul hnorm_lim
  have hrhs_lim : Tendsto (fun j =>
      (⟪η_j j, (latHf Λ (L j)).toPMap ⟨η_j j, finiteParticle_le_dGamma_ofCLM _ _ (hη_j_fin j)⟩⟫_ℂ).re +
        (2 * m)⁻¹ * ∑ μ : Fin 3,
          ‖latVel hΛ hm e (hL j) P.ofLp μ
            ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩‖ ^ 2)
      atTop (𝓝 ((sharpFiberForm hΛ hm e P).eval ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩)) := by
    have hHf_lim : Tendsto (fun j =>
        (⟪η_j j, (latHf Λ (L j)).toPMap ⟨η_j j, finiteParticle_le_dGamma_ofCLM _ _ (hη_j_fin j)⟩⟫_ℂ).re)
        atTop (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval
          ⟨η, sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ hη)⟩)) := by
      have hinner := (Complex.continuous_re.tendsto _).comp (h1.inner h2)
      rw [(secondQuantIsometry (TransversePhotonSpace.incl 3)).inner_map_map] at hinner
      have hev_eq : (⟪η, (Hf 3).toPMap ⟨η, lowAnnulusSpace_core_le_Hf_domain Λ hη⟩⟫_ℂ).re =
          ((Hf 3).form (Hf_bddBelow 3)).eval
            ⟨η, sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ hη)⟩ :=
        ((Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨η, lowAnnulusSpace_core_le_Hf_domain Λ hη⟩).symm
      rw [hev_eq] at hinner
      exact hinner.congr fun j => by
        dsimp only [Function.comp_def]
        rw [(secondQuantIsometry (latEmbed Λ (hL j))).inner_map_map]
    have hvel_lim : Tendsto (fun j => ∑ μ : Fin 3,
        ‖latVel hΛ hm e (hL j) P.ofLp μ
          ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩‖ ^ 2)
        atTop (𝓝 (∑ μ : Fin 3,
          ‖contVel hΛ e P μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη⟩‖ ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun μ _ => ?_
      have h := (h5 μ).norm.pow 2
      rw [(secondQuantIsometry (TransversePhotonSpace.incl 3)).norm_map] at h
      exact h.congr fun j => by rw [(secondQuantIsometry (latEmbed Λ (hL j))).norm_map]
    rw [sharpFiberForm_eval]
    exact hHf_lim.add (hvel_lim.const_mul (2 * m)⁻¹)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hle_j)

private lemma transverseUVProj_isSelfAdjoint (Λ : ℝ) : IsSelfAdjoint (transverseUVProj Λ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [← TransversePhotonSpace.inner_toLp, ← TransversePhotonSpace.inner_toLp, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  unfold transverseUVProj
  filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet f,
    transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet g] with k h1 h2
  change ⟪(transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ} _ f).toLp k, g.toLp k⟫_ℂ =
    ⟪f.toLp k, (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ} _ g).toLp k⟫_ℂ
  rw [h1, h2]
  by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ Λ}
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, inner_zero_left, inner_zero_right]

private lemma transverseUVProj_sharpCouplingVec {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3) :
    transverseUVProj Λ (sharpCouplingVec hΛ μ) = sharpCouplingVec hΛ μ := by
  apply TransversePhotonSpace.ext_ae
  unfold transverseUVProj
  filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet (sharpCouplingVec hΛ μ),
    (memLp_sharpCouplingFun hΛ μ).coeFn_toLp] with k h1 h2
  rw [h1]
  by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ Λ}
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk]
    change (0 : Vec3C) = ((memLp_sharpCouplingFun hΛ μ).toLp _) k
    rw [h2]
    dsimp only [sharpCouplingFun]
    have hnot : ¬(0 < ‖k‖ ∧ ‖k‖ ≤ Λ) := fun h => hk h.2
    rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]

private lemma secondQuant_transverseUVProj_annihilate_zero {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (n : ℕ) {v : SymHilbert (n + 1) (TransversePhotonSpace 3)}
    (hv : SymHilbert.map (n + 1) (transverseUVProj Λ) v = 0) :
    SymHilbert.map n (transverseUVProj Λ) (annihilateSector n (sharpCouplingVec hΛ μ) v) = 0 := by
  have hadjQ : ContinuousLinearMap.adjoint (transverseUVProj Λ) = transverseUVProj Λ :=
    transverseUVProj_isSelfAdjoint Λ
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left (SymHilbert.map n (transverseUVProj Λ)),
    SymHilbert.map_adjoint, hadjQ, ← inner_createSector_left]
  have hcr : createSector n (sharpCouplingVec hΛ μ) (SymHilbert.map n (transverseUVProj Λ) w) =
      SymHilbert.map (n + 1) (transverseUVProj Λ) (createSector n (sharpCouplingVec hΛ μ) w) := by
    rw [symHilbert_map_createSector, transverseUVProj_sharpCouplingVec hΛ μ]
  rw [hcr, ← ContinuousLinearMap.adjoint_inner_right (SymHilbert.map (n + 1) (transverseUVProj Λ)),
    SymHilbert.map_adjoint, hadjQ, hv, inner_zero_right]

private lemma inner_secondQuant_transverseProjLp (η : FockSpace (TransversePhotonSpace 3))
    (w : FockSpace AmbientPhotonSpace) :
    ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η, w⟫_ℂ =
      ⟪η, secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [secondQuantIsometry_apply, secondQuantContraction_apply,
    ← ContinuousLinearMap.adjoint_inner_left (SymHilbert.map k (transverseProjLp 3)),
    SymHilbert.map_adjoint, adjoint_transverseProjLp]

private lemma inner_secondQuant_incl_latEmbed {Λ : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (η : FockSpace (TransversePhotonSpace 3)) (v : FockSpace (LatSpace Λ L)) :
    ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η,
      secondQuantIsometry (latEmbed Λ hL) v⟫_ℂ =
    ⟪secondQuantContraction (latProj Λ hL) (norm_latProj_le Λ hL) η, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [secondQuantIsometry_apply, secondQuantIsometry_apply, secondQuantContraction_apply,
    ← ContinuousLinearMap.adjoint_inner_left (SymHilbert.map k (latEmbed Λ hL).toContinuousLinearMap),
    SymHilbert.map_adjoint, ← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
  rfl

private lemma inner_Pf_eq_of_highAnnulus_slot {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (μ : Fin 3) (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    {ψ₀_tr : FockSpace (TransversePhotonSpace 3)}
    (huv_ψ₀ : secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ) ψ₀_tr = ψ₀_tr)
    (hψ₀_Hf : ψ₀_tr ∈ ((Hf 3).form (Hf_bddBelow 3)).domain)
    {wμ : FockSpace AmbientPhotonSpace}
    (hw_weak : ∀ y : FockSpace AmbientPhotonSpace,
      Tendsto (fun j => ⟪y, secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ) atTop (𝓝 ⟪y, wμ⟫_ℂ))
    {n : ℕ} {x : Fin n → TransversePhotonSpace 3}
    (hx_dom : ∀ i, x i ∈ (photonMomentumOp 3 μ).toPMap.domain)
    {i₀ : Fin n} (hi₀ : x i₀ ∈ highAnnulusSpace Λ) :
    let η := sectorIncl n (SymHilbert.symTprod x)
    have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
      sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
        ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
          (symTprod_mem_symCore (fun i => ⟨x i, hx_dom i⟩)))
    ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ =
      ⟪η, -(secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) wμ) -
        (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ := by
  intro η hη_dom
  have hQ_adj : ContinuousLinearMap.adjoint
      (secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)) =
      secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ) := by
    rw [secondQuantContraction_adjoint]
    congr 1; exact transverseUVProj_isSelfAdjoint Λ
  have hQ_Pf : secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)
      ((Pf 3 μ).toPMap ⟨η, hη_dom⟩) = 0 := by
    have hval := dGamma_sectorIncl_symTprod (photonMomentumOp 3 μ) n (fun i => ⟨x i, hx_dom i⟩)
    change secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)
      ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨η, hη_dom⟩) = 0
    rw [hval, secondQuantContraction_sectorIncl, map_sum]
    have hsum0 : ∑ r : Fin n, SymHilbert.map n (transverseUVProj Λ)
        (SymHilbert.symTprod (Function.update x r ((photonMomentumOp 3 μ).toPMap ⟨x r, hx_dom r⟩))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [SymHilbert.map_symTprod]
      refine symTprod_eq_zero_of_exists_zero ⟨i₀, ?_⟩
      by_cases hri : i₀ = r
      · subst hri
        simp only [Function.update_self]
        exact highAnnulusSpace_transverseUVProj_eq_zero (photonMomentumOp_mem_highAnnulusSpace μ hi₀)
      · simp only [Function.update_of_ne hri]
        exact highAnnulusSpace_transverseUVProj_eq_zero hi₀
    rw [hsum0, map_zero]
  have hQ_field : secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)
      (fieldOp (sharpCouplingVec hΛ μ)
        ⟨η, finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩) = 0 := by
    have hQ_sym : SymHilbert.map n (transverseUVProj Λ) (SymHilbert.symTprod x) = 0 := by
      rw [SymHilbert.map_symTprod]
      exact symTprod_eq_zero_of_exists_zero ⟨i₀, highAnnulusSpace_transverseUVProj_eq_zero hi₀⟩
    cases n with
    | zero => exact Fin.elim0 i₀
    | succ k =>
      dsimp only [η]
      rw [fieldOp_sectorIncl_succ, map_add, secondQuantContraction_sectorIncl,
        secondQuantContraction_sectorIncl, symHilbert_map_createSector, hQ_sym, map_zero,
        map_zero, secondQuant_transverseUVProj_annihilate_zero hΛ μ k hQ_sym, map_zero, add_zero]
  have hlhs0 : ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = 0 := by
    rw [← huv_ψ₀, ← ContinuousLinearMap.adjoint_inner_left
      (secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)),
      hQ_adj, hQ_Pf, inner_zero_left]
  have hA0 : ⟪η, fieldOp (sharpCouplingVec hΛ μ)
      ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ = 0 := by
    have hsym : ⟪fieldOp (sharpCouplingVec hΛ μ)
          ⟨η, finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩, ψ₀_tr⟫_ℂ =
        ⟪η, fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ :=
      fieldOp_isFormalAdjoint (sharpCouplingVec hΛ μ)
        ⟨η, finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩
        ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩
    rw [← hsym, ← huv_ψ₀, ← ContinuousLinearMap.adjoint_inner_left
      (secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ)),
      hQ_adj, hQ_field, inner_zero_left]
  have hw0 : ⟪η, secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) wμ⟫_ℂ = 0 := by
    rw [← inner_secondQuant_transverseProjLp]
    have hlim := hw_weak (secondQuantIsometry (TransversePhotonSpace.incl 3) η)
    have hev0 : ∀ᶠ j in atTop,
        ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η,
          secondQuantIsometry (latEmbed Λ (hL j)) (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ = 0 := by
      filter_upwards [latProj_high_eq_zero hi₀ L hL hL_top] with j hj
      rw [inner_secondQuant_incl_latEmbed (hL j)]
      have hη0 : secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η = 0 := by
        dsimp only [η]
        rw [secondQuantContraction_sectorIncl, SymHilbert.map_symTprod,
          symTprod_eq_zero_of_exists_zero ⟨i₀, hj⟩, map_zero]
      rw [hη0, inner_zero_left]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  rw [hlhs0, inner_sub_right, inner_neg_right, inner_smul_right, hw0, hA0]; ring

private lemma inner_Pf_eq_of_all_lowAnnulus {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (μ : Fin 3) (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀))
    (hincl_ψ₀ : secondQuantIsometry (TransversePhotonSpace.incl 3)
      (secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀) = ψ₀)
    (hψ₀_Hf : secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀ ∈
      ((Hf 3).form (Hf_bddBelow 3)).domain)
    {wμ : FockSpace AmbientPhotonSpace}
    (hw_weak : ∀ y : FockSpace AmbientPhotonSpace,
      Tendsto (fun j => ⟪y, secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ) atTop (𝓝 ⟪y, wμ⟫_ℂ))
    {n : ℕ} {x : Fin n → TransversePhotonSpace 3}
    (hx_low : ∀ i, x i ∈ lowAnnulusSpace Λ) :
    let ψ₀_tr := secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀
    let η := sectorIncl n (SymHilbert.symTprod x)
    have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
      sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
        ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
          (symTprod_mem_symCore (fun i => ⟨x i, lowAnnulusSpace_le_photonMomentumOp_domain Λ μ (hx_low i)⟩)))
    ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ =
      ⟪η, -(secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) wμ) -
        (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ := by
  intro ψ₀_tr η hη_dom
  have hη_low : η ∈ finiteParticleCore (lowAnnulusSpace Λ) :=
    Submodule.mem_iSup_of_mem n ⟨SymHilbert.symTprod x, Submodule.subset_span ⟨x, hx_low, rfl⟩, rfl⟩
  have hvel_lim := tendsto_latEmbed_latVel_latProj_low hΛ hm e 0 μ L hL hL_top hη_low
  let η_j : ∀ j, FockSpace (LatSpace Λ (L j)) := fun j =>
    secondQuantContraction (latProj Λ (hL j)) (norm_latProj_le Λ (hL j)) η
  have hη_j_fin : ∀ j, η_j j ∈ finiteParticle (LatSpace Λ (L j)) := fun j =>
    secondQuantContraction_mem_finiteParticle _ _ (finiteParticleCore_le_finiteParticle _ hη_low)
  have hlim_L : Tendsto (fun j =>
      ⟪secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ
            ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩),
        secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1⟫_ℂ) atTop
      (𝓝 ⟪secondQuantIsometry (TransversePhotonSpace.incl 3)
            (contVel hΛ e 0 μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low⟩),
          ψ₀⟫_ℂ) :=
    hvel_lim.inner hconv
  have hlim_R : Tendsto (fun j =>
      ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η,
        secondQuantIsometry (latEmbed Λ (hL j)) (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ) atTop
      (𝓝 ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η, wμ⟫_ℂ) :=
    hw_weak (secondQuantIsometry (TransversePhotonSpace.incl 3) η)
  have heq_j : ∀ j,
      ⟪secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ
            ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩),
        secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1⟫_ℂ =
      ⟪secondQuantIsometry (TransversePhotonSpace.incl 3) η,
        secondQuantIsometry (latEmbed Λ (hL j)) (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ := fun j => by
    rw [(secondQuantIsometry (latEmbed Λ (hL j))).inner_map_map,
      latVel_sym hΛ hm e (hL j) 0 μ
        ⟨η_j j, (latFiberHam_hasCore_finiteParticle Λ hm e (hL j) 0).1 (hη_j_fin j)⟩ (ψ j)]
    exact (inner_secondQuant_incl_latEmbed (hL j) η (latVel hΛ hm e (hL j) 0 μ (ψ j))).symm
  have hkey := tendsto_nhds_unique (hlim_L.congr heq_j) hlim_R
  have hL_simpl : ⟪secondQuantIsometry (TransversePhotonSpace.incl 3)
        (contVel hΛ e 0 μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low⟩), ψ₀⟫_ℂ =
      ⟪contVel hΛ e 0 μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low⟩, ψ₀_tr⟫_ℂ := by
    rw [← hincl_ψ₀, (secondQuantIsometry (TransversePhotonSpace.incl 3)).inner_map_map]
  rw [hL_simpl, inner_secondQuant_transverseProjLp] at hkey
  have hcont_exp : ⟪contVel hΛ e 0 μ ⟨η, lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low⟩, ψ₀_tr⟫_ℂ =
      -⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ -
        (e : ℂ) * ⟪η, fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ := by
    have h0 : ((0 : Vec3) μ : ℂ) = 0 := by simp
    change ⟪((0 : Vec3) μ : ℂ) • η - (Pf 3 μ).toPMap ⟨η, _⟩ -
        (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
          ⟨η, sharpFiberDomain_le_fieldOpDomain hΛ μ (lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low)⟩,
        ψ₀_tr⟫_ℂ = _
    rw [h0, zero_smul, zero_sub, inner_sub_left, inner_neg_left, inner_smul_left, Complex.conj_ofReal]
    have hsym : ⟪fieldOp (sharpCouplingVec hΛ μ)
          ⟨η, sharpFiberDomain_le_fieldOpDomain hΛ μ (lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low)⟩,
          ψ₀_tr⟫_ℂ =
        ⟪η, fieldOp (sharpCouplingVec hΛ μ)
          ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩⟫_ℂ :=
      fieldOp_isFormalAdjoint (sharpCouplingVec hΛ μ)
        ⟨η, sharpFiberDomain_le_createDomain hΛ μ (lowAnnulusSpace_core_le_sharpFiberDomain Λ hη_low)⟩
        ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩
    rw [hsym]
  rw [hcont_exp] at hkey
  rw [inner_sub_right, inner_neg_right, inner_smul_right]
  linear_combination -hkey

private lemma inner_Pf_eq_of_smoothAnnulus_gen {Λ : ℝ} (μ : Fin 3)
    (ψ₀_tr ζ : FockSpace (TransversePhotonSpace 3))
    (hgen_or : ∀ (n : ℕ) (x : Fin n → TransversePhotonSpace 3)
        (hx : ∀ i, x i ∈ lowAnnulusSpace Λ ∨ x i ∈ highAnnulusSpace Λ),
        let η := sectorIncl n (SymHilbert.symTprod x)
        have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
          sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
            ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
              (symTprod_mem_symCore (fun i => ⟨x i, (hx i).elim
                (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
                (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)⟩)))
        ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ)
    (n : ℕ) (x : Fin n → TransversePhotonSpace 3) (hx : ∀ i, x i ∈ smoothAnnulusSpace Λ) :
    let η := sectorIncl n (SymHilbert.symTprod x)
    have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
      sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
        ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
          (symTprod_mem_symCore (fun i => ⟨x i, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hx i)⟩)))
    ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ := by
  suffices hind : ∀ k : ℕ, ∀ (y : Fin n → TransversePhotonSpace 3)
      (hy : ∀ i : Fin n, (i.1 < k → y i ∈ smoothAnnulusSpace Λ) ∧
        (k ≤ i.1 → y i ∈ lowAnnulusSpace Λ ∨ y i ∈ highAnnulusSpace Λ)),
      let η := sectorIncl n (SymHilbert.symTprod y)
      have hη_dom : η ∈ (Pf 3 μ).toPMap.domain := by
        have hy_dom : ∀ i, y i ∈ (photonMomentumOp 3 μ).toPMap.domain := fun i => by
          by_cases hik : i.1 < k
          · exact smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ ((hy i).1 hik)
          · exact ((hy i).2 (Nat.le_of_not_lt hik)).elim
              (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
              (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
        exact sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
          ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
            (symTprod_mem_symCore (fun i => ⟨y i, hy_dom i⟩)))
      ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ by
    exact hind n x (fun i => ⟨fun _ => hx i, fun h => (not_lt.mpr h i.2).elim⟩)
  intro k
  induction k with
  | zero =>
    intro y hy
    exact hgen_or n y (fun i => (hy i).2 (Nat.zero_le _))
  | succ k ih =>
    intro y hy η hη_dom
    by_cases hkn : k < n
    · let i₀ : Fin n := ⟨k, hkn⟩
      have hi₀_sm : y i₀ ∈ lowAnnulusSpace Λ ⊔ highAnnulusSpace Λ := (hy i₀).1 (Nat.lt_succ_self k)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hi₀_sm
      let x1 : Fin n → TransversePhotonSpace 3 := Function.update y i₀ u
      let x2 : Fin n → TransversePhotonSpace 3 := Function.update y i₀ v
      have hx1 : ∀ i : Fin n, (i.1 < k → x1 i ∈ smoothAnnulusSpace Λ) ∧
          (k ≤ i.1 → x1 i ∈ lowAnnulusSpace Λ ∨ x1 i ∈ highAnnulusSpace Λ) := fun i => by
        by_cases hi : i = i₀
        · subst hi
          exact ⟨fun h => (Nat.lt_irrefl _ h).elim, fun _ => Or.inl (by simp [x1, hu])⟩
        · have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          exact ⟨fun h => by simp [x1, hi]; exact (hy i).1 (Nat.lt_succ_of_lt h),
            fun h => by simp [x1, hi]; exact (hy i).2 (by omega)⟩
      have hx2 : ∀ i : Fin n, (i.1 < k → x2 i ∈ smoothAnnulusSpace Λ) ∧
          (k ≤ i.1 → x2 i ∈ lowAnnulusSpace Λ ∨ x2 i ∈ highAnnulusSpace Λ) := fun i => by
        by_cases hi : i = i₀
        · subst hi
          exact ⟨fun h => (Nat.lt_irrefl _ h).elim, fun _ => Or.inr (by simp [x2, hv])⟩
        · have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          exact ⟨fun h => by simp [x2, hi]; exact (hy i).1 (Nat.lt_succ_of_lt h),
            fun h => by simp [x2, hi]; exact (hy i).2 (by omega)⟩
      have h1 := ih x1 hx1
      have h2 := ih x2 hx2
      have h1_dom : sectorIncl n (SymHilbert.symTprod x1) ∈ (Pf 3 μ).toPMap.domain := by
        have hx1_dom : ∀ i, x1 i ∈ (photonMomentumOp 3 μ).toPMap.domain := fun i => by
          by_cases hik : i.1 < k
          · exact smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ ((hx1 i).1 hik)
          · exact ((hx1 i).2 (Nat.le_of_not_lt hik)).elim
              (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
              (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
        exact sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
          ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
            (symTprod_mem_symCore (fun i => ⟨x1 i, hx1_dom i⟩)))
      have h2_dom : sectorIncl n (SymHilbert.symTprod x2) ∈ (Pf 3 μ).toPMap.domain := by
        have hx2_dom : ∀ i, x2 i ∈ (photonMomentumOp 3 μ).toPMap.domain := fun i => by
          by_cases hik : i.1 < k
          · exact smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ ((hx2 i).1 hik)
          · exact ((hx2 i).2 (Nat.le_of_not_lt hik)).elim
              (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
              (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
        exact sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
          ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
            (symTprod_mem_symCore (fun i => ⟨x2 i, hx2_dom i⟩)))
      have hη_eq : η = sectorIncl n (SymHilbert.symTprod x1) + sectorIncl n (SymHilbert.symTprod x2) := by
        have hy_upd : y = Function.update y i₀ (u + v) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [huv]
          · simp [hi]
        dsimp only [η, x1, x2]
        rw [← map_add, ← symTprod_update_add, ← hy_upd]
      have hη_dom_eq : (⟨η, hη_dom⟩ : (Pf 3 μ).toPMap.domain) =
          ⟨sectorIncl n (SymHilbert.symTprod x1), h1_dom⟩ +
          ⟨sectorIncl n (SymHilbert.symTprod x2), h2_dom⟩ :=
        Subtype.ext hη_eq
      rw [hη_dom_eq, ((Pf 3 μ).toPMap).map_add, inner_add_left, h1, h2, ← inner_add_left, ← hη_eq]
    · exact ih y fun i => ⟨fun h => (hy i).1 (Nat.lt_succ_of_lt h), fun h => (hkn (lt_of_le_of_lt h i.2)).elim⟩

private lemma inner_Pf_eq_of_dom_gen {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (ψ₀_tr ζ : FockSpace (TransversePhotonSpace 3))
    (hgen_smooth : ∀ (n : ℕ) (x : Fin n → TransversePhotonSpace 3)
        (hx : ∀ i, x i ∈ smoothAnnulusSpace Λ),
        let η := sectorIncl n (SymHilbert.symTprod x)
        have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
          sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
            ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
              (symTprod_mem_symCore (fun i => ⟨x i, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hx i)⟩)))
        ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ)
    (n : ℕ) (x : Fin n → (photonMomentumOp 3 μ).toPMap.domain) :
    let η := sectorIncl n (SymHilbert.symTprod (fun i => (x i : TransversePhotonSpace 3)))
    have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
      sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
        ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1 (symTprod_mem_symCore x))
    ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ := by
  intro η hη_dom
  have hex_seq : ∀ (k : ℕ) (i : Fin n),
      ∃ (h : TransversePhotonSpace 3) (hh : h ∈ smoothAnnulusSpace Λ),
        ‖h - (x i).1‖ < 1 / ((k : ℝ) + 1) ∧
        ‖(photonMomentumOp 3 μ).toPMap ⟨h, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ hh⟩ -
          (photonMomentumOp 3 μ).toPMap (x i)‖ < 1 / ((k : ℝ) + 1) := fun k i =>
    smoothAnnulusSpace_approx_photonMomentumOp hΛ μ (x i) (by positivity)
  choose y hy_mem hy_d1 hy_d2 using hex_seq
  have hy_lim : ∀ i : Fin n, Tendsto (fun k => y k i) atTop (𝓝 (x i).1) := fun i => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hy_d1 k i).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hyP_lim : ∀ i : Fin n,
      Tendsto (fun k => (photonMomentumOp 3 μ).toPMap
          ⟨y k i, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hy_mem k i)⟩)
        atTop (𝓝 ((photonMomentumOp 3 μ).toPMap (x i))) := fun i => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hy_d2 k i).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let η_k : ℕ → FockSpace (TransversePhotonSpace 3) := fun k =>
    sectorIncl n (SymHilbert.symTprod (y k))
  have hη_k_dom : ∀ k, η_k k ∈ (Pf 3 μ).toPMap.domain := fun k =>
    sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
      ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
        (symTprod_mem_symCore (fun i => ⟨y k i, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hy_mem k i)⟩)))
  have hη_lim : Tendsto η_k atTop (𝓝 η) :=
    ((sectorIncl n).continuous.tendsto _).comp
      (((continuous_symTprod n).tendsto _).comp (tendsto_pi_nhds.mpr hy_lim))
  have hPf_lim : Tendsto (fun k => (Pf 3 μ).toPMap ⟨η_k k, hη_k_dom k⟩) atTop
      (𝓝 ((Pf 3 μ).toPMap ⟨η, hη_dom⟩)) := by
    have hval_k : ∀ k, (Pf 3 μ).toPMap ⟨η_k k, hη_k_dom k⟩ =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod (Function.update (y k) r
          ((photonMomentumOp 3 μ).toPMap ⟨y k r, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hy_mem k r)⟩))) :=
      fun k => dGamma_sectorIncl_symTprod (photonMomentumOp 3 μ) n
        (fun i => ⟨y k i, smoothAnnulusSpace_le_photonMomentumOp_domain Λ μ (hy_mem k i)⟩)
    have hval_0 : (Pf 3 μ).toPMap ⟨η, hη_dom⟩ =
        sectorIncl n (∑ r : Fin n, SymHilbert.symTprod (Function.update (fun i => (x i).1) r
          ((photonMomentumOp 3 μ).toPMap (x r)))) :=
      dGamma_sectorIncl_symTprod (photonMomentumOp 3 μ) n x
    simp_rw [hval_k, hval_0]
    refine ((sectorIncl n).continuous.tendsto _).comp (tendsto_finsetSum Finset.univ fun r _ => ?_)
    refine ((continuous_symTprod n).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
    by_cases hir : i = r
    · subst hir; simpa only [Function.update_self] using hyP_lim i
    · simpa only [Function.update_of_ne hir] using hy_lim i
  have hL : Tendsto (fun k => ⟪(Pf 3 μ).toPMap ⟨η_k k, hη_k_dom k⟩, ψ₀_tr⟫_ℂ) atTop
      (𝓝 ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) hPf_lim (tendsto_const_nhds (x := ψ₀_tr))
  have hR : Tendsto (fun k => ⟪η_k k, ζ⟫_ℂ) atTop (𝓝 ⟪η, ζ⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) hη_lim (tendsto_const_nhds (x := ζ))
  exact tendsto_nhds_unique (hL.congr fun k => hgen_smooth n (y k) (hy_mem k)) hR

private lemma inner_eq_of_hasCore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : SelfAdjointOperator H) (S : Submodule ℂ H) (hcore : T.toPMap.HasCore S)
    (ψ ζ : H) (hS : ∀ u : S, ⟪T.toPMap ⟨u.1, hcore.le_domain u.2⟩, ψ⟫_ℂ = ⟪u.1, ζ⟫_ℂ)
    (η : T.toPMap.domain) :
    ⟪T.toPMap η, ψ⟫_ℂ = ⟪η.1, ζ⟫_ℂ := by
  have hmem_cl : (η.1, T.toPMap η) ∈ closure ((T.toPMap.domRestrict S).graph : Set (H × H)) := by
    have h1 : (η.1, T.toPMap η) ∈ (T.toPMap.domRestrict S).closure.graph := by
      rw [hcore.closure_eq]
      exact T.toPMap.mem_graph η
    have hcl : (T.toPMap.domRestrict S).IsClosable :=
      T.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    rw [← hcl.graph_closure_eq_closure_graph] at h1
    exact h1
  have hclosed : IsClosed {p : H × H | ⟪p.2, ψ⟫_ℂ = ⟪p.1, ζ⟫_ℂ} := by
    have h1 : Continuous (fun p : H × H => ⟪p.2, ψ⟫_ℂ) := by
      have heq : (fun p : H × H => ⟪p.2, ψ⟫_ℂ) = fun p => starRingEnd ℂ (innerSL ℂ ψ p.2) := by
        ext p; exact (inner_conj_symm p.2 ψ).symm
      rw [heq]
      exact continuous_star.comp ((innerSL ℂ ψ).continuous.comp continuous_snd)
    have h2 : Continuous (fun p : H × H => ⟪p.1, ζ⟫_ℂ) := by
      have heq : (fun p : H × H => ⟪p.1, ζ⟫_ℂ) = fun p => starRingEnd ℂ (innerSL ℂ ζ p.1) := by
        ext p; exact (inner_conj_symm p.1 ζ).symm
      rw [heq]
      exact continuous_star.comp ((innerSL ℂ ζ).continuous.comp continuous_fst)
    exact isClosed_eq h1 h2
  have hsub : ((T.toPMap.domRestrict S).graph : Set (H × H)) ⊆ {p : H × H | ⟪p.2, ψ⟫_ℂ = ⟪p.1, ζ⟫_ℂ} := by
    rintro ⟨u, v⟩ huv
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv
    obtain ⟨x, hx1, hx2⟩ := huv
    dsimp only at hx1 hx2
    change ⟪v, ψ⟫_ℂ = ⟪u, ζ⟫_ℂ
    rw [← hx2, ← hx1]
    exact hS ⟨x.1, x.2.1⟩
  exact hclosed.closure_subset_iff.mpr hsub hmem_cl

private lemma inner_Pf_eq_of_lowOrHigh {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    (ψ₀_tr ζ : FockSpace (TransversePhotonSpace 3))
    (hgen_or : ∀ (n : ℕ) (x : Fin n → TransversePhotonSpace 3)
        (hx : ∀ i, x i ∈ lowAnnulusSpace Λ ∨ x i ∈ highAnnulusSpace Λ),
        let η := sectorIncl n (SymHilbert.symTprod x)
        have hη_dom : η ∈ (Pf 3 μ).toPMap.domain :=
          sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
            ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
              (symTprod_mem_symCore (fun i => ⟨x i, (hx i).elim
                (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
                (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)⟩)))
        ⟪(Pf 3 μ).toPMap ⟨η, hη_dom⟩, ψ₀_tr⟫_ℂ = ⟪η, ζ⟫_ℂ) :
    ∀ η : (Pf 3 μ).toPMap.domain, ⟪(Pf 3 μ).toPMap η, ψ₀_tr⟫_ℂ = ⟪η.1, ζ⟫_ℂ := by
  have hgen_dom := inner_Pf_eq_of_dom_gen hΛ μ ψ₀_tr ζ
    (inner_Pf_eq_of_smoothAnnulus_gen μ ψ₀_tr ζ hgen_or)
  refine inner_eq_of_hasCore (Pf 3 μ) (finiteParticleCore (photonMomentumOp 3 μ).toPMap.domain)
    (dGamma_hasCore_finiteParticleCore (photonMomentumOp 3 μ)) ψ₀_tr ζ fun u => ?_
  refine finiteParticleCore_induction (D := (photonMomentumOp 3 μ).toPMap.domain)
    (fun v => ∀ hv : v ∈ finiteParticleCore (photonMomentumOp 3 μ).toPMap.domain,
      ⟪(Pf 3 μ).toPMap ⟨v, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hv⟩, ψ₀_tr⟫_ℂ =
        ⟪v, ζ⟫_ℂ)
    ?_ ?_ ?_ ?_ u.2 u.2
  · intro n x hx _
    exact hgen_dom n (fun i => ⟨x i, hx i⟩)
  · intro hu0
    have hz : (⟨0, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hu0⟩ :
        (Pf 3 μ).toPMap.domain) = 0 := rfl
    rw [hz, LinearPMap.map_zero, inner_zero_left, inner_zero_left]
  · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu₁₂
    have hadd : (⟨u₁ + u₂, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hu₁₂⟩ :
        (Pf 3 μ).toPMap.domain) =
        ⟨u₁, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hu₁⟩ +
        ⟨u₂, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hu₂⟩ := rfl
    rw [hadd, ((Pf 3 μ).toPMap).map_add, inner_add_left, ih₁ hu₁, ih₂ hu₂, inner_add_left]
  · intro c u₁ hu₁ ih₁ hcu₁
    have hsm : (⟨c • u₁, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hcu₁⟩ :
        (Pf 3 μ).toPMap.domain) =
        c • ⟨u₁, finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ) hu₁⟩ := rfl
    rw [hsm, ((Pf 3 μ).toPMap).map_smul, inner_smul_left, ih₁ hu₁, inner_smul_left]

/-- **Weak Velocity Identification and Continuum Energy Upper Bound**:
given a strongly convergent sequence of embedded lattice ground states `Γ(ι_{L_j}) ψ_j → ψ₀`
with converging lattice energies `E_{L_j}(0) → E_lim`, photon energies `Re ⟪ψ_j, H_f^{L_j} ψ_j⟫ → a_lim`,
and weakly convergent embedded kinetic velocities `Γ(ι_{L_j}) (latVel_j 0 μ ψ_j) ⇀ w μ` with
`‖latVel_j 0 μ ψ_j‖ → b μ` and `‖w μ‖ ≤ b μ`, the transverse limit `ψ₀_tr := Γ(transverseProjLp 3) ψ₀`
is a unit vector in `sharpFiberDomain` with `contVel hΛ e 0 μ ψ₀_tr = Γ(transverseProjLp 3) (w μ)` and
`(sharpFiberForm hΛ hm e 0).eval ψ₀_tr ≤ E_lim`. -/
theorem limit_mem_sharpFiberForm_and_le {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    (ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain)
    (hnorm : ∀ j, ‖(ψ j).1‖ = 1)
    (heig : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap (ψ j) =
      (infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap : ℂ) • (ψ j).1)
    {ψ₀ : FockSpace AmbientPhotonSpace}
    (hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ₀))
    {E_lim a_lim : ℝ}
    (hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap) atTop (𝓝 E_lim))
    (ha_lim : Tendsto (fun j =>
      (⟪(ψ j).1, (latHf Λ (L j)).toPMap
        ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re)
      atTop (𝓝 a_lim))
    (w : Fin 3 → FockSpace AmbientPhotonSpace) (b : Fin 3 → ℝ)
    (hw_weak : ∀ μ : Fin 3, ∀ y : FockSpace AmbientPhotonSpace,
      Tendsto (fun j => ⟪y, secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ) atTop (𝓝 ⟪y, w μ⟫_ℂ))
    (hb_lim : ∀ μ : Fin 3,
      Tendsto (fun j => ‖latVel hΛ hm e (hL j) 0 μ (ψ j)‖) atTop (𝓝 (b μ)))
    (hw_norm : ∀ μ : Fin 3, ‖w μ‖ ≤ b μ) :
    let ψ₀_tr := secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ₀
    ‖ψ₀_tr‖ = 1 ∧
    ∃ hmem : ψ₀_tr ∈ sharpFiberDomain,
      (∀ μ : Fin 3, contVel hΛ e 0 μ ⟨ψ₀_tr, hmem⟩ =
        secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) (w μ)) ∧
      (sharpFiberForm hΛ hm e 0).eval ⟨ψ₀_tr, hmem⟩ ≤ E_lim := by
  intro ψ₀_tr
  obtain ⟨_, hincl_ψ₀, hnorm_tr⟩ := limit_is_transverse hΛ hm e L hL hL_top ψ hnorm heig hconv
  have huv_ψ₀ : secondQuantContraction (transverseUVProj Λ) (norm_transverseUVProj_le Λ) ψ₀_tr = ψ₀_tr :=
    limit_has_uv_support hΛ hm e L hL hL_top ψ hnorm heig hconv
  obtain ⟨hψ₀_Hf, hHf_le⟩ := limit_mem_Hf_form_and_le hΛ hm e L hL hL_top ψ hnorm heig hconv ha_lim
  let w_tr : Fin 3 → FockSpace (TransversePhotonSpace 3) := fun μ =>
    secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) (w μ)
  let ζ : Fin 3 → FockSpace (TransversePhotonSpace 3) := fun μ =>
    -(w_tr μ) - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ)
      ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩
  have hPf_id : ∀ μ : Fin 3, ∀ η : (Pf 3 μ).toPMap.domain,
      ⟪(Pf 3 μ).toPMap η, ψ₀_tr⟫_ℂ = ⟪η.1, ζ μ⟫_ℂ := fun μ => by
    refine inner_Pf_eq_of_lowOrHigh hΛ μ ψ₀_tr (ζ μ) fun n x hx => ?_
    by_cases hhigh : ∃ i₀ : Fin n, x i₀ ∈ highAnnulusSpace Λ
    · obtain ⟨i₀, hi₀⟩ := hhigh
      have hx_dom : ∀ i, x i ∈ (photonMomentumOp 3 μ).toPMap.domain := fun i =>
        (hx i).elim (fun h => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
          (fun h => highAnnulusSpace_le_photonMomentumOp_domain Λ μ h)
      exact inner_Pf_eq_of_highAnnulus_slot hΛ hm e μ L hL hL_top ψ huv_ψ₀ hψ₀_Hf
        (hw_weak μ) hx_dom hi₀
    · push Not at hhigh
      have hx_low : ∀ i, x i ∈ lowAnnulusSpace Λ := fun i => (hx i).resolve_right (hhigh i)
      exact inner_Pf_eq_of_all_lowAnnulus hΛ hm e μ L hL hL_top ψ hconv hincl_ψ₀ hψ₀_Hf
        (hw_weak μ) hx_low
  have hPf_mem_eq : ∀ μ : Fin 3, ∃ hmem : ψ₀_tr ∈ (Pf 3 μ).toPMap.domain,
      (Pf 3 μ).toPMap ⟨ψ₀_tr, hmem⟩ = ζ μ := fun μ => by
    have hconj : ∀ x : (Pf 3 μ).toPMap.domain, ⟪ζ μ, x.1⟫_ℂ = ⟪ψ₀_tr, (Pf 3 μ).toPMap x⟫_ℂ := fun x => by
      rw [← inner_conj_symm (ζ μ) x.1, ← hPf_id μ x, inner_conj_symm]
    have hmem_adj : ψ₀_tr ∈ (Pf 3 μ).toPMap.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists ψ₀_tr ⟨ζ μ, hconj⟩
    have hmem : ψ₀_tr ∈ (Pf 3 μ).toPMap.domain := by
      rw [← (Pf 3 μ).isSelfAdjoint]; exact hmem_adj
    refine ⟨hmem, ?_⟩
    have hadj_eq : (Pf 3 μ).toPMap.adjoint ⟨ψ₀_tr, hmem_adj⟩ = ζ μ :=
      LinearPMap.adjoint_apply_eq (Pf 3 μ).dense_domain ⟨ψ₀_tr, hmem_adj⟩ hconj
    have heq_sa : (Pf 3 μ).toPMap.adjoint ⟨ψ₀_tr, hmem_adj⟩ = (Pf 3 μ).toPMap ⟨ψ₀_tr, hmem⟩ := by
      have hle : (Pf 3 μ).toPMap.adjoint ≤ (Pf 3 μ).toPMap := (Pf 3 μ).isSelfAdjoint.le
      exact hle.2 (x := ⟨ψ₀_tr, hmem_adj⟩) (y := ⟨ψ₀_tr, hmem⟩) rfl
    rw [← heq_sa, hadj_eq]
  have hψ₀_dom : ψ₀_tr ∈ sharpFiberDomain :=
    ⟨hψ₀_Hf, by show ψ₀_tr ∈ ⨅ μ, (Pf 3 μ).toPMap.domain; rw [Submodule.mem_iInf]; exact fun μ => (hPf_mem_eq μ).1⟩
  have hvel_eq : ∀ μ : Fin 3, contVel hΛ e 0 μ ⟨ψ₀_tr, hψ₀_dom⟩ = w_tr μ := fun μ => by
    have h0 : ((0 : Vec3) μ : ℂ) = 0 := by simp
    have hA_eq : fieldOp (sharpCouplingVec hΛ μ) ⟨ψ₀_tr, sharpFiberDomain_le_fieldOpDomain hΛ μ hψ₀_dom⟩ =
        fieldOp (sharpCouplingVec hΛ μ) ⟨ψ₀_tr, Hf_form_domain_le_createDomain hΛ μ hψ₀_Hf⟩ := rfl
    change ((0 : Vec3) μ : ℂ) • ψ₀_tr - (Pf 3 μ).toPMap ⟨ψ₀_tr, (hPf_mem_eq μ).1⟩ -
      (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨ψ₀_tr, sharpFiberDomain_le_fieldOpDomain hΛ μ hψ₀_dom⟩ = w_tr μ
    rw [h0, zero_smul, (hPf_mem_eq μ).2, hA_eq]
    dsimp only [ζ]
    abel
  have hE_eq : E_lim = a_lim + (2 * m)⁻¹ * ∑ μ : Fin 3, (b μ) ^ 2 := by
    have hEj : ∀ j, infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap =
        (⟪(ψ j).1, (latHf Λ (L j)).toPMap
          ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re +
        (2 * m)⁻¹ * ∑ μ : Fin 3, ‖latVel hΛ hm e (hL j) 0 μ (ψ j)‖ ^ 2 := fun j => by
      have hre := latFiberHam_re_inner_eq hΛ hm e (hL j) 0 (ψ j)
      rw [heig j, inner_smul_right, Complex.re_ofReal_mul,
        show (⟪(ψ j).1, (ψ j).1⟫_ℂ).re = ‖(ψ j).1‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
        hnorm j, one_pow, mul_one] at hre
      rw [hre, one_div, add_comm]
      rfl
    have hrhs_lim : Tendsto (fun j =>
        (⟪(ψ j).1, (latHf Λ (L j)).toPMap
          ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re +
        (2 * m)⁻¹ * ∑ μ : Fin 3, ‖latVel hΛ hm e (hL j) 0 μ (ψ j)‖ ^ 2)
        atTop (𝓝 (a_lim + (2 * m)⁻¹ * ∑ μ : Fin 3, (b μ) ^ 2)) :=
      ha_lim.add ((tendsto_finsetSum Finset.univ fun μ _ => (hb_lim μ).pow 2).const_mul (2 * m)⁻¹)
    exact tendsto_nhds_unique (hE_lim.congr hEj) hrhs_lim
  refine ⟨hnorm_tr, hψ₀_dom, hvel_eq, ?_⟩
  rw [sharpFiberForm_eval, hE_eq]
  have hHf_le' : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ψ₀_tr, sharpFiberDomain_le_Hf_form hψ₀_dom⟩ ≤ a_lim :=
    hHf_le
  have hvel_le : ∑ μ : Fin 3, ‖contVel hΛ e 0 μ ⟨ψ₀_tr, hψ₀_dom⟩‖ ^ 2 ≤ ∑ μ : Fin 3, (b μ) ^ 2 := by
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [hvel_eq μ]
    have hnorm_wtr : ‖w_tr μ‖ ≤ b μ := by
      calc ‖w_tr μ‖
          ≤ ‖secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3)‖ * ‖w μ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖w μ‖ := mul_le_mul_of_nonneg_right (norm_secondQuantContraction_le _ _) (norm_nonneg _)
        _ = ‖w μ‖ := one_mul _
        _ ≤ b μ := hw_norm μ
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm_wtr)).mpr hnorm_wtr
  have hterm2 := mul_le_mul_of_nonneg_left hvel_le (by positivity : (0 : ℝ) ≤ (2 * m)⁻¹)
  exact add_le_add hHf_le' hterm2

end LatticeConvergence

/-! ### Section 4: Full Continuum Spectral Lower Bound via Fock Factorization -/

section SpectralLowerBound

/-! #### Part 4A: Form-Norm Density of `finiteParticleCore (smoothAnnulusSpace Λ)` -/

private lemma transverseIndicatorCLM_comm_multOp (s : Set Vec3) (hs : MeasurableSet s)
    {m : Vec3 → ℝ} (hm : Measurable m) (f : (transverseMultOp 3 hm).toPMap.domain) :
    ∃ hmem : transverseIndicatorCLM s hs f.1 ∈ (transverseMultOp 3 hm).toPMap.domain,
      (transverseMultOp 3 hm).toPMap ⟨transverseIndicatorCLM s hs f.1, hmem⟩ =
        transverseIndicatorCLM s hs ((transverseMultOp 3 hm).toPMap f) := by
  have hmem_ind : MemLp (s.indicator (fun k => ((m k : ℝ) : ℂ) • f.1.toLp k)) 2 (volume : Measure Vec3) :=
    f.2.indicator hs.nullMeasurableSet
  have hae : (fun k : Vec3 => ((m k : ℝ) : ℂ) • (transverseIndicatorCLM s hs f.1).toLp k) =ᵐ[volume]
      s.indicator (fun k => ((m k : ℝ) : ℂ) • f.1.toLp k) := by
    filter_upwards [transverseIndicatorCLM_coeFn_ae s hs f.1] with k hk
    rw [hk]
    by_cases hks : k ∈ s <;> simp [hks]
  have hmem : transverseIndicatorCLM s hs f.1 ∈ (transverseMultOp 3 hm).toPMap.domain :=
    hmem_ind.ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  filter_upwards [transverseMultOp_coeFn_ae 3 hm ⟨transverseIndicatorCLM s hs f.1, hmem⟩,
    transverseIndicatorCLM_coeFn_ae s hs ((transverseMultOp 3 hm).toPMap f),
    transverseMultOp_coeFn_ae 3 hm f, hae] with k h1 h2 h3 h4
  rw [h1, h2, h4]
  by_cases hks : k ∈ s
  · rw [Set.indicator_of_mem hks, Set.indicator_of_mem hks, h3]
  · rw [Set.indicator_of_notMem hks, Set.indicator_of_notMem hks]

private lemma secondQuant_comm_dGamma_of_oneParticle {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) (P : ℌ →L[ℂ] ℌ) (hP : ‖P‖ ≤ 1)
    (hcomm : ∀ f : T.toPMap.domain,
      ∃ hmem : P f.1 ∈ T.toPMap.domain, T.toPMap ⟨P f.1, hmem⟩ = P (T.toPMap f))
    (ψ : (dGamma T).toPMap.domain) :
    ∃ hmem : secondQuantContraction P hP ψ.1 ∈ (dGamma T).toPMap.domain,
      (dGamma T).toPMap ⟨secondQuantContraction P hP ψ.1, hmem⟩ =
        secondQuantContraction P hP ((dGamma T).toPMap ψ) := by
  let ΓP := secondQuantContraction P hP
  let S := finiteParticleCore T.toPMap.domain
  have hS : ∀ u : S, (ΓP u.1, ΓP ((dGamma T).toPMap ⟨u.1, finiteParticleCore_le_dGamma_domain T u.2⟩)) ∈
      ((dGamma T).toPMap.graph : Set (FockSpace ℌ × FockSpace ℌ)) := fun u => by
    refine finiteParticleCore_induction (D := T.toPMap.domain)
      (fun v => ∀ hv : v ∈ S,
        (ΓP v, ΓP ((dGamma T).toPMap ⟨v, finiteParticleCore_le_dGamma_domain T hv⟩)) ∈
          ((dGamma T).toPMap.graph : Set (FockSpace ℌ × FockSpace ℌ)))
      ?_ ?_ ?_ ?_ u.2 u.2
    · intro n x hx hv
      have hmemP : ΓP (sectorIncl n (SymHilbert.symTprod x)) ∈ (dGamma T).toPMap.domain := by
        rw [show ΓP (sectorIncl n (SymHilbert.symTprod x)) =
            sectorIncl n (SymHilbert.symTprod (fun i => P (x i))) from by
          dsimp only [ΓP]; rw [secondQuantContraction_sectorIncl, SymHilbert.map_symTprod]]
        exact sectorIncl_mem_dGamma T n
          ((dGammaSectorPre_le_dGammaSector n T).1
            (symTprod_mem_symCore (fun i => ⟨P (x i), (hcomm ⟨x i, hx i⟩).1⟩)))
      have heq : (dGamma T).toPMap ⟨ΓP (sectorIncl n (SymHilbert.symTprod x)), hmemP⟩ =
          ΓP ((dGamma T).toPMap ⟨sectorIncl n (SymHilbert.symTprod x), finiteParticleCore_le_dGamma_domain T hv⟩) := by
        have h1 : (⟨ΓP (sectorIncl n (SymHilbert.symTprod x)), hmemP⟩ : (dGamma T).toPMap.domain) =
            ⟨sectorIncl n (SymHilbert.symTprod (fun i => P (x i))),
              sectorIncl_mem_dGamma T n ((dGammaSectorPre_le_dGammaSector n T).1
                (symTprod_mem_symCore (fun i => ⟨P (x i), (hcomm ⟨x i, hx i⟩).1⟩)))⟩ :=
          Subtype.ext (by dsimp only [ΓP]; rw [secondQuantContraction_sectorIncl, SymHilbert.map_symTprod])
        rw [h1, dGamma_sectorIncl_symTprod T n (fun i => ⟨P (x i), (hcomm ⟨x i, hx i⟩).1⟩),
          dGamma_sectorIncl_symTprod T n (fun i => ⟨x i, hx i⟩)]
        dsimp only [ΓP]
        rw [secondQuantContraction_sectorIncl]
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [SymHilbert.map_symTprod]
        congr 1; funext i
        by_cases hir : i = r
        · subst hir; simp only [Function.update_self]; exact (hcomm ⟨x i, hx i⟩).2
        · simp [hir]
      rw [← heq]
      exact (dGamma T).toPMap.mem_graph ⟨ΓP (sectorIncl n (SymHilbert.symTprod x)), hmemP⟩
    · intro hv0
      have hz : (⟨0, finiteParticleCore_le_dGamma_domain T hv0⟩ : (dGamma T).toPMap.domain) = 0 := rfl
      rw [hz, LinearPMap.map_zero, map_zero]
      exact Submodule.zero_mem (dGamma T).toPMap.graph
    · intro v₁ v₂ hv₁ hv₂ ih₁ ih₂ hv₁₂
      have hadd : (⟨v₁ + v₂, finiteParticleCore_le_dGamma_domain T hv₁₂⟩ : (dGamma T).toPMap.domain) =
          ⟨v₁, finiteParticleCore_le_dGamma_domain T hv₁⟩ +
          ⟨v₂, finiteParticleCore_le_dGamma_domain T hv₂⟩ := rfl
      rw [hadd, (dGamma T).toPMap.map_add, map_add, map_add]
      exact Submodule.add_mem (dGamma T).toPMap.graph (ih₁ hv₁) (ih₂ hv₂)
    · intro c v₁ hv₁ ih₁ hcv₁
      have hsm : (⟨c • v₁, finiteParticleCore_le_dGamma_domain T hcv₁⟩ : (dGamma T).toPMap.domain) =
          c • ⟨v₁, finiteParticleCore_le_dGamma_domain T hv₁⟩ := rfl
      rw [hsm, (dGamma T).toPMap.map_smul, map_smul, map_smul]
      exact Submodule.smul_mem (dGamma T).toPMap.graph c (ih₁ hv₁)
  have hcore : (dGamma T).toPMap.HasCore S := dGamma_hasCore_finiteParticleCore T
  have hmem_cl : (ψ.1, (dGamma T).toPMap ψ) ∈
      closure (((dGamma T).toPMap.domRestrict S).graph : Set (FockSpace ℌ × FockSpace ℌ)) := by
    have h1 : (ψ.1, (dGamma T).toPMap ψ) ∈ ((dGamma T).toPMap.domRestrict S).closure.graph := by
      rw [hcore.closure_eq]
      exact (dGamma T).toPMap.mem_graph ψ
    have hcl : ((dGamma T).toPMap.domRestrict S).IsClosable :=
      (dGamma T).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    rw [← hcl.graph_closure_eq_closure_graph] at h1
    exact h1
  have hclosed : IsClosed {p : FockSpace ℌ × FockSpace ℌ |
      (ΓP p.1, ΓP p.2) ∈ ((dGamma T).toPMap.graph : Set (FockSpace ℌ × FockSpace ℌ))} :=
    (dGamma T).isClosed.preimage (ΓP.continuous.prodMap ΓP.continuous)
  have hsub : (((dGamma T).toPMap.domRestrict S).graph : Set (FockSpace ℌ × FockSpace ℌ)) ⊆
      {p | (ΓP p.1, ΓP p.2) ∈ ((dGamma T).toPMap.graph : Set (FockSpace ℌ × FockSpace ℌ))} := by
    rintro ⟨u, v⟩ huv
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv
    obtain ⟨x, hx1, hx2⟩ := huv
    dsimp only at hx1 hx2
    change (ΓP u, ΓP v) ∈ ((dGamma T).toPMap.graph : Set _)
    rw [← hx2, ← hx1]
    exact hS ⟨x.1, x.2.1⟩
  have hgraph := hclosed.closure_subset_iff.mpr hsub hmem_cl
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨z, hz1, hz2⟩ := hgraph
  dsimp only at hz1 hz2
  refine ⟨hz1 ▸ z.2, ?_⟩
  have hz_eq : (⟨ΓP ψ.1, hz1 ▸ z.2⟩ : (dGamma T).toPMap.domain) = z := Subtype.ext hz1.symm
  rw [hz_eq, hz2]

private lemma sectorCutoffCLM_isSelfAdjoint {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (N : ℕ) :
    IsSelfAdjoint (sectorCutoffCLM (ℌ := ℌ) N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪sectorCutoffCLM N φ k, ψ k⟫_ℂ = ⟪φ k, sectorCutoffCLM N ψ k⟫_ℂ
  rw [sectorCutoffCLM_apply_sector, sectorCutoffCLM_apply_sector]
  split_ifs <;> simp

private lemma sectorCutoffCLM_idem {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (N : ℕ) :
    (sectorCutoffCLM (ℌ := ℌ) N).comp (sectorCutoffCLM N) = sectorCutoffCLM N := by
  ext1 ψ; apply lp.ext; funext k
  change sectorCutoffCLM N (sectorCutoffCLM N ψ) k = sectorCutoffCLM N ψ k
  rw [sectorCutoffCLM_apply_sector, sectorCutoffCLM_apply_sector]
  split_ifs <;> rfl

private lemma sectorCutoffCLM_comm_secondQuant {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (N : ℕ) (P : ℌ →L[ℂ] ℌ) (hP : ‖P‖ ≤ 1) :
    (sectorCutoffCLM N).comp (secondQuantContraction P hP) =
      (secondQuantContraction P hP).comp (sectorCutoffCLM N) := by
  ext1 ψ; apply lp.ext; funext k
  change sectorCutoffCLM N (secondQuantContraction P hP ψ) k =
    secondQuantContraction P hP (sectorCutoffCLM N ψ) k
  rw [sectorCutoffCLM_apply_sector, secondQuantContraction_apply,
    secondQuantContraction_apply, sectorCutoffCLM_apply_sector]
  split_ifs <;> simp

private lemma sectorCutoffCLM_comm_dGamma {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ)
    (N : ℕ) (ψ : (dGamma T).toPMap.domain) :
    ∃ hmem : sectorCutoffCLM N ψ.1 ∈ (dGamma T).toPMap.domain,
      (dGamma T).toPMap ⟨sectorCutoffCLM N ψ.1, hmem⟩ =
        sectorCutoffCLM N ((dGamma T).toPMap ψ) := by
  have hmem_sec : ∀ k, (sectorCutoffCLM N ψ.1) k ∈ (dGammaSector k T).toPMap.domain := fun k => by
    rw [sectorCutoffCLM_apply_sector]
    split_ifs
    · exact ψ.2.1 k
    · exact Submodule.zero_mem _
  have hval_sec : ∀ k, (dGammaSector k T).toPMap ⟨(sectorCutoffCLM N ψ.1) k, hmem_sec k⟩ =
      sectorCutoffCLM N ((dGamma T).toPMap ψ) k := fun k => by
    by_cases hle : k ≤ N
    · have heq : (⟨(sectorCutoffCLM N ψ.1) k, hmem_sec k⟩ : (dGammaSector k T).toPMap.domain) =
          ⟨ψ.1 k, ψ.2.1 k⟩ := by
        apply Subtype.ext; dsimp only; rw [sectorCutoffCLM_apply_sector]; simp [hle]
      rw [heq, sectorCutoffCLM_apply_sector, ite_eq_left_iff.mpr (fun h => (h hle).elim), dGamma_apply]
    · have hz : (⟨(sectorCutoffCLM N ψ.1) k, hmem_sec k⟩ : (dGammaSector k T).toPMap.domain) = 0 := by
        apply Subtype.ext; dsimp only; rw [sectorCutoffCLM_apply_sector]; simp [hle]
      rw [hz, LinearPMap.map_zero, sectorCutoffCLM_apply_sector,
        ite_eq_right_iff.mpr (fun h => (hle h).elim)]
  have hmem : sectorCutoffCLM N ψ.1 ∈ (dGamma T).toPMap.domain := by
    refine ⟨hmem_sec, ?_⟩
    simp_rw [hval_sec]
    exact ((lp.memℓp (sectorCutoffCLM N ((dGamma T).toPMap ψ))).summable
      (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun k => by simp
  refine ⟨hmem, lp.ext (funext fun k => ?_)⟩
  rw [dGamma_apply]
  exact hval_sec k

/-- Generic form-norm convergence under a strongly convergent sequence of orthogonal projections
commuting with a nonnegative self-adjoint operator `T`. -/
private lemma tendsto_form_of_commuting_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (hq0 : ∀ x : (T.form hB).domain, 0 ≤ (T.form hB).eval x)
    (S : ℕ → H →L[ℂ] H)
    (hS_sa : ∀ k, IsSelfAdjoint (S k))
    (hS_idem : ∀ k, (S k).comp (S k) = S k)
    (hS_strong : ∀ x : H, Tendsto (fun k => S k x) atTop (𝓝 x))
    (hS_comm : ∀ k (x : T.toPMap.domain),
      ∃ hmem : S k x.1 ∈ T.toPMap.domain, T.toPMap ⟨S k x.1, hmem⟩ = S k (T.toPMap x))
    (Ψ : (T.form hB).domain) :
    ∃ hmem : ∀ k, S k Ψ.1 ∈ (T.form hB).domain,
      Tendsto (fun k => (T.form hB).eval ⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hmem k) Ψ.2⟩)
        atTop (𝓝 0) := by
  let q := T.form hB
  have hγ : q.IsCoerciveShift 1 := fun x => by have := hq0 x; linarith
  have : CompleteSpace (SemiboundedForm.FormSpace q 1 hγ) := (T.form_isClosed hB).completeSpace hγ
  have hS_dom_le : ∀ k (u : T.toPMap.domain),
      let hu := ((T.form_hasFormCore_domain hB).le_domain u.2)
      let hSu := ((T.form_hasFormCore_domain hB).le_domain (hS_comm k u).1)
      ‖(⟨⟨S k u.1, hSu⟩⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ≤
        ‖(⟨⟨u.1, hu⟩⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ := fun k u => by
    have hsq : ‖(⟨⟨S k u.1, (T.form_hasFormCore_domain hB).le_domain (hS_comm k u).1⟩⟩ :
          SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 ≤
        ‖(⟨⟨u.1, (T.form_hasFormCore_domain hB).le_domain u.2⟩⟩ :
          SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
      have hadj : ContinuousLinearMap.adjoint (S k) = S k := hS_sa k
      have hnorm_S : ‖S k u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
        have h0 : 0 ≤ ‖u.1 - S k u.1‖ ^ 2 := sq_nonneg _
        have hexp : ‖u.1‖ ^ 2 = ‖S k u.1‖ ^ 2 + ‖u.1 - S k u.1‖ ^ 2 := by
          have horth : ⟪S k u.1, u.1 - S k u.1⟫_ℂ = 0 := by
            rw [← ContinuousLinearMap.adjoint_inner_right (S k), hadj, map_sub,
              show S k (S k u.1) = S k u.1 from congrArg (fun L => L u.1) (hS_idem k),
              sub_self, inner_zero_right]
          have hadd : u.1 = S k u.1 + (u.1 - S k u.1) := by abel
          conv_lhs => rw [hadd]
          rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.re_to_complex, Complex.zero_re]; ring
        linarith
      have hq_S : q.eval ⟨S k u.1, (T.form_hasFormCore_domain hB).le_domain (hS_comm k u).1⟩ ≤
          q.eval ⟨u.1, (T.form_hasFormCore_domain hB).le_domain u.2⟩ := by
        rw [T.form_eval_domain hB ⟨S k u.1, (hS_comm k u).1⟩, T.form_eval_domain hB u, (hS_comm k u).2]
        have hrem_dom : u.1 - S k u.1 ∈ T.toPMap.domain := Submodule.sub_mem _ u.2 (hS_comm k u).1
        have hrem_nn : 0 ≤ (⟪u.1 - S k u.1, T.toPMap ⟨u.1 - S k u.1, hrem_dom⟩⟫_ℂ).re := by
          rw [← T.form_eval_domain hB ⟨u.1 - S k u.1, hrem_dom⟩]; exact hq0 _
        have hrem_val : T.toPMap ⟨u.1 - S k u.1, hrem_dom⟩ = T.toPMap u - S k (T.toPMap u) := by
          have hsub : (⟨u.1 - S k u.1, hrem_dom⟩ : T.toPMap.domain) = u - ⟨S k u.1, (hS_comm k u).1⟩ := rfl
          rw [hsub, T.toPMap.map_sub, (hS_comm k u).2]
        rw [hrem_val] at hrem_nn
        have horth1 : ⟪S k u.1, T.toPMap u - S k (T.toPMap u)⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right (S k), hadj, map_sub,
            show S k (S k (T.toPMap u)) = S k (T.toPMap u) from congrArg (fun L => L (T.toPMap u)) (hS_idem k),
            sub_self, inner_zero_right]
        have horth2 : ⟪u.1 - S k u.1, S k (T.toPMap u)⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left (S k), hadj, map_sub,
            show S k (S k u.1) = S k u.1 from congrArg (fun L => L u.1) (hS_idem k),
            sub_self, inner_zero_left]
        have hsplit : ⟪u.1, T.toPMap u⟫_ℂ =
            ⟪S k u.1, S k (T.toPMap u)⟫_ℂ + ⟪u.1 - S k u.1, T.toPMap u - S k (T.toPMap u)⟫_ℂ := by
          have hu_eq : u.1 = S k u.1 + (u.1 - S k u.1) := by abel
          have hTu_eq : T.toPMap u = S k (T.toPMap u) + (T.toPMap u - S k (T.toPMap u)) := by abel
          conv_lhs => rw [hu_eq, hTu_eq]
          rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero, zero_add]
        have hre := congrArg Complex.re hsplit
        rw [Complex.add_re] at hre
        linarith
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Extend `S k` as a contraction on `FormSpace q 1 hγ` by density of `T.toPMap.domain`.
  have hS_form : ∀ k (x : q.domain), ∃ hmem : S k x.1 ∈ q.domain,
      ‖(⟨⟨S k x.1, hmem⟩⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ≤
        ‖(⟨x⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ := fun k x => by
    have hdense := (T.form_hasFormCore_domain hB).2 1 hγ
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense ⟨x⟩)
    have hSu_cauchy : CauchySeq (fun j =>
        (⟨⟨S k (u j).val.1, (T.form_hasFormCore_domain hB).le_domain (hS_comm k ⟨(u j).val.1, hu_mem j⟩).1⟩⟩ :
          SemiboundedForm.FormSpace q 1 hγ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
      refine ⟨N, fun i hi j hj => ?_⟩
      have hdist := hN i hi j hj
      rw [dist_eq_norm] at hdist ⊢
      have hle := hS_dom_le k (⟨(u i).val.1, hu_mem i⟩ - ⟨(u j).val.1, hu_mem j⟩)
      have hdiff_eq : (⟨⟨S k (u i).val.1, (T.form_hasFormCore_domain hB).le_domain (hS_comm k ⟨(u i).val.1, hu_mem i⟩).1⟩⟩ :
            SemiboundedForm.FormSpace q 1 hγ) -
          ⟨⟨S k (u j).val.1, (T.form_hasFormCore_domain hB).le_domain (hS_comm k ⟨(u j).val.1, hu_mem j⟩).1⟩⟩ =
          ⟨⟨S k ((u i).val.1 - (u j).val.1),
            (T.form_hasFormCore_domain hB).le_domain
              (hS_comm k (⟨(u i).val.1, hu_mem i⟩ - ⟨(u j).val.1, hu_mem j⟩)).1⟩⟩ := by
        apply SemiboundedForm.FormSpace.ext; apply Subtype.ext; exact (map_sub (S k) _ _).symm
      rw [hdiff_eq]
      exact hle.trans_lt hdist
    obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hSu_cauchy
    have hz_eq : z.val.1 = S k x.1 := by
      have h1 : Tendsto (fun j => S k (u j).val.1) atTop (𝓝 z.val.1) :=
        ((SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.tendsto z).comp hz_lim
      have h2 : Tendsto (fun j => S k (u j).val.1) atTop (𝓝 (S k x.1)) :=
        ((S k).continuous.tendsto x.1).comp
          (((SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.tendsto ⟨x⟩).comp hu_lim)
      exact tendsto_nhds_unique h1 h2
    refine ⟨hz_eq ▸ z.val.2, ?_⟩
    have hzeq_fs : (⟨⟨S k x.1, hz_eq ▸ z.val.2⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) = z := by
      apply SemiboundedForm.FormSpace.ext; exact Subtype.ext hz_eq.symm
    rw [hzeq_fs]
    exact le_of_tendsto_of_tendsto hz_lim.norm hu_lim.norm
      (Eventually.of_forall fun j => hS_dom_le k ⟨(u j).val.1, hu_mem j⟩)
  refine ⟨fun k => (hS_form k Ψ).1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense := (T.form_hasFormCore_domain hB).2 1 hγ
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hdense ⟨Ψ⟩) (Real.sqrt ε / 3) (by positivity)
  have hu_lim : Tendsto (fun k =>
      ‖(⟨⟨S k u.val.1 - u.val.1, Submodule.sub_mem _ (hS_form k u.val).1 u.val.2⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ)‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k =>
        ‖(⟨⟨S k u.val.1 - u.val.1, Submodule.sub_mem _ (hS_form k u.val).1 u.val.2⟩⟩ :
          SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => S k u.val.1 - u.val.1) atTop (𝓝 0) := by
        simpa using (hS_strong u.val.1).sub (tendsto_const_nhds (x := u.val.1))
      have h2 : Tendsto (fun k => S k (T.toPMap ⟨u.val.1, hu_mem⟩) - T.toPMap ⟨u.val.1, hu_mem⟩) atTop (𝓝 0) := by
        simpa using (hS_strong (T.toPMap ⟨u.val.1, hu_mem⟩)).sub (tendsto_const_nhds (x := T.toPMap ⟨u.val.1, hu_mem⟩))
      have hinner : Tendsto (fun k =>
          (⟪S k u.val.1 - u.val.1, S k (T.toPMap ⟨u.val.1, hu_mem⟩) - T.toPMap ⟨u.val.1, hu_mem⟩⟫_ℂ).re)
          atTop (𝓝 0) := by
        have h0 := (Complex.continuous_re.tendsto ⟪(0 : H), 0⟫_ℂ).comp (Filter.Tendsto.inner (𝕜 := ℂ) h1 h2)
        simpa [Function.comp_def] using h0
      have hcomb : Tendsto (fun k =>
          (⟪S k u.val.1 - u.val.1, S k (T.toPMap ⟨u.val.1, hu_mem⟩) - T.toPMap ⟨u.val.1, hu_mem⟩⟫_ℂ).re +
            1 * ‖S k u.val.1 - u.val.1‖ ^ 2) atTop (𝓝 0) := by
        simpa using hinner.add ((h1.norm.pow 2).const_mul (1 : ℝ))
      refine hcomb.congr fun k => ?_
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      congr 1
      have hdom_d : S k u.val.1 - u.val.1 ∈ T.toPMap.domain := Submodule.sub_mem _ (hS_comm k ⟨u.val.1, hu_mem⟩).1 hu_mem
      rw [T.form_eval_domain hB ⟨S k u.val.1 - u.val.1, hdom_d⟩]
      have hsub_val : T.toPMap ⟨S k u.val.1 - u.val.1, hdom_d⟩ =
          S k (T.toPMap ⟨u.val.1, hu_mem⟩) - T.toPMap ⟨u.val.1, hu_mem⟩ := by
        have hsub : (⟨S k u.val.1 - u.val.1, hdom_d⟩ : T.toPMap.domain) =
            ⟨S k u.val.1, (hS_comm k ⟨u.val.1, hu_mem⟩).1⟩ - ⟨u.val.1, hu_mem⟩ := rfl
        rw [hsub, T.toPMap.map_sub, (hS_comm k ⟨u.val.1, hu_mem⟩).2]
      rw [hsub_val]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.sqrt ε / 3)))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq0 _)]
  have htri : ‖(⟨⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hS_form k Ψ).1 Ψ.2⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ)‖ < Real.sqrt ε := by
    let a : SemiboundedForm.FormSpace q 1 hγ := ⟨⟨S k (Ψ.1 - u.val.1), (hS_form k (Ψ - u.val)).1⟩⟩
    let b : SemiboundedForm.FormSpace q 1 hγ := ⟨⟨S k u.val.1 - u.val.1, Submodule.sub_mem _ (hS_form k u.val).1 u.val.2⟩⟩
    let c : SemiboundedForm.FormSpace q 1 hγ := u - ⟨Ψ⟩
    have hdecomp : (⟨⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hS_form k Ψ).1 Ψ.2⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ) = a + b + c := by
      apply SemiboundedForm.FormSpace.ext; apply Subtype.ext
      change S k Ψ.1 - Ψ.1 = S k (Ψ.1 - u.val.1) + (S k u.val.1 - u.val.1) + (u.val.1 - Ψ.1)
      rw [map_sub]; abel
    have ha : ‖a‖ < Real.sqrt ε / 3 := by
      refine (hS_form k (Ψ - u.val)).2.trans_lt ?_
      have heq : (⟨Ψ - u.val⟩ : SemiboundedForm.FormSpace q 1 hγ) = ⟨Ψ⟩ - u := rfl
      rw [heq, ← dist_eq_norm]
      exact hu_dist
    have hb : ‖b‖ < Real.sqrt ε / 3 := hN k hk
    have hc : ‖c‖ < Real.sqrt ε / 3 := by
      dsimp only [c]; rw [← dist_eq_norm, dist_comm]; exact hu_dist
    rw [hdecomp]
    calc ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < Real.sqrt ε / 3 + Real.sqrt ε / 3 + Real.sqrt ε / 3 := by linarith
      _ = Real.sqrt ε := by ring
  have hsq_le : q.eval ⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hS_form k Ψ).1 Ψ.2⟩ ≤
      ‖(⟨⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hS_form k Ψ).1 Ψ.2⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq]; linarith [sq_nonneg ‖S k Ψ.1 - Ψ.1‖]
  have hlt_sq : ‖(⟨⟨S k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hS_form k Ψ).1 Ψ.2⟩⟩ :
      SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 < ε := by
    have := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr htri
    rwa [Real.sq_sqrt hε.le] at this
  exact hsq_le.trans_lt hlt_sq

private def transverseBallProj (R : ℝ) : TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 :=
  transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ R} (isClosed_le continuous_norm continuous_const).measurableSet

private lemma norm_transverseBallProj_le (R : ℝ) : ‖transverseBallProj R‖ ≤ 1 :=
  norm_transverseIndicatorCLM_le _ _

private lemma tendsto_transverseBallProj (f : TransversePhotonSpace 3) :
    Tendsto (fun R : ℕ => transverseBallProj (R : ℝ) f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun R : ℕ => ‖transverseBallProj (R : ℝ) f - f‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ R : ℕ, ‖transverseBallProj (R : ℝ) f - f‖ ^ 2 =
        ∫ k : Vec3, ‖({k : Vec3 | ‖k‖ ≤ (R : ℝ)}ᶜ).indicator (f.toLp : Vec3 → Vec3C) k‖ ^ 2 := fun R => by
      rw [← TransversePhotonSpace.norm_toLp, L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (transverseBallProj (R : ℝ) f).toLp f.toLp,
        transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
          (isClosed_le continuous_norm continuous_const).measurableSet f] with k hsub hind
      change ‖((transverseBallProj (R : ℝ) f).toLp - f.toLp) k‖ ^ 2 = _
      rw [hsub, Pi.sub_apply]
      dsimp only [transverseBallProj]
      rw [hind]
      by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
      · have hnot : k ∉ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}ᶜ := fun h => h hk
        simp [hk, hnot]
      · have hmemc : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}ᶜ := hk
        simp [hk, hmemc]
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖f.toLp k‖ ^ 2)
      (fun R => ((Lp.aestronglyMeasurable f.toLp).indicator
        (isClosed_le continuous_norm continuous_const).measurableSet.compl).norm.pow 2)
      ((Lp.memLp f.toLp).norm.integrable_sq)
      (fun R => Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}ᶜ
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun k => by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖k‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with R hR
        have hle : ‖k‖ ≤ (R : ℝ) := hN.le.trans (Nat.cast_le.mpr hR)
        have hnot : k ∉ {k : Vec3 | ‖k‖ ≤ (R : ℝ)}ᶜ := fun h => h hle
        simp [hnot])
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma tendsto_secondQuant_of_strong {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (P : ℕ → ℌ →L[ℂ] ℌ) (hP : ∀ k, ‖P k‖ ≤ 1)
    (hstrong : ∀ f : ℌ, Tendsto (fun k => P k f) atTop (𝓝 f)) (ψ : FockSpace ℌ) :
    Tendsto (fun k => secondQuantContraction (P k) (hP k) ψ) atTop (𝓝 ψ) := by
  have hsec : ∀ (n : ℕ) (u : SymHilbert n ℌ),
      Tendsto (fun k => SymHilbert.map n (P k) u) atTop (𝓝 u) := fun n u => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdense : Dense (symCore n (⊤ : Submodule ℂ ℌ) : Set (SymHilbert n ℌ)) :=
      dense_symCore n dense_univ
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp (hdense u) (ε / 3) (by positivity)
    have hv_lim : Tendsto (fun k => SymHilbert.map n (P k) v) atTop (𝓝 v) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
      · rintro _ ⟨x, _, rfl⟩
        simp_rw [SymHilbert.map_symTprod]
        exact ((continuous_symTprod n).tendsto x).comp (tendsto_pi_nhds.mpr fun i => hstrong (x i))
      · simp
      · intro a b _ _ iha ihb; simpa only [map_add] using iha.add ihb
      · intro c a _ iha; simpa only [map_smul] using iha.const_smul c
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_lim (ε / 3) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hsplit : SymHilbert.map n (P k) u - u =
        SymHilbert.map n (P k) (u - v) + (SymHilbert.map n (P k) v - v) + (v - u) := by
      rw [map_sub]; abel
    have hnorm_map : ‖SymHilbert.map n (P k)‖ ≤ 1 :=
      (SymHilbert.norm_map_le n (P k)).trans (pow_le_one₀ (norm_nonneg _) (hP k))
    have h1 : ‖SymHilbert.map n (P k) (u - v)‖ < ε / 3 := by
      calc ‖SymHilbert.map n (P k) (u - v)‖
          ≤ ‖SymHilbert.map n (P k)‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hnorm_map (norm_nonneg _)
        _ = dist u v := by rw [one_mul, dist_eq_norm]
        _ < ε / 3 := hv_dist
    have h2 : ‖SymHilbert.map n (P k) v - v‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN k hk
    have h3 : ‖v - u‖ < ε / 3 := by rw [← dist_eq_norm, dist_comm]; exact hv_dist
    rw [hsplit]
    calc ‖SymHilbert.map n (P k) (u - v) + (SymHilbert.map n (P k) v - v) + (v - u)‖
        ≤ ‖SymHilbert.map n (P k) (u - v) + (SymHilbert.map n (P k) v - v)‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖SymHilbert.map n (P k) (u - v)‖ + ‖SymHilbert.map n (P k) v - v‖ + ‖v - u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ_fin, hφ_dist⟩ := Metric.mem_closure_iff.mp (dense_finiteParticle ℌ ψ) (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := mem_finiteParticle_iff_exists_bound.mp hφ_fin
  have hφ_sum : φ = ∑ n ∈ Finset.range M, sectorIncl n (φ n) := by
    refine (hasSum_sectorIncl φ).unique ?_
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [hM n hn, map_zero]
  have hφ_lim : Tendsto (fun k => secondQuantContraction (P k) (hP k) φ) atTop (𝓝 φ) := by
    have heq : ∀ k, secondQuantContraction (P k) (hP k) φ =
        ∑ n ∈ Finset.range M, sectorIncl n (SymHilbert.map n (P k) (φ n)) := fun k => by
      conv_lhs => rw [hφ_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => secondQuantContraction_sectorIncl (P k) (hP k) n (φ n)
    simp_rw [heq]
    conv_rhs => rw [hφ_sum]
    exact tendsto_finsetSum (Finset.range M) fun n _ => ((sectorIncl n).continuous.tendsto _).comp (hsec n (φ n))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hsplit : secondQuantContraction (P k) (hP k) ψ - ψ =
      secondQuantContraction (P k) (hP k) (ψ - φ) +
        (secondQuantContraction (P k) (hP k) φ - φ) + (φ - ψ) := by
    rw [map_sub]; abel
  have h1 : ‖secondQuantContraction (P k) (hP k) (ψ - φ)‖ < ε / 3 := by
    calc ‖secondQuantContraction (P k) (hP k) (ψ - φ)‖
        ≤ ‖secondQuantContraction (P k) (hP k)‖ * ‖ψ - φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ψ - φ‖ := mul_le_mul_of_nonneg_right (norm_secondQuantContraction_le _ _) (norm_nonneg _)
      _ = dist ψ φ := by rw [one_mul, dist_eq_norm]
      _ < ε / 3 := hφ_dist
  have h2 : ‖secondQuantContraction (P k) (hP k) φ - φ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN k hk
  have h3 : ‖φ - ψ‖ < ε / 3 := by rw [← dist_eq_norm, dist_comm]; exact hφ_dist
  rw [hsplit]
  calc ‖secondQuantContraction (P k) (hP k) (ψ - φ) +
          (secondQuantContraction (P k) (hP k) φ - φ) + (φ - ψ)‖
      ≤ ‖secondQuantContraction (P k) (hP k) (ψ - φ) +
          (secondQuantContraction (P k) (hP k) φ - φ)‖ + ‖φ - ψ‖ := norm_add_le _ _
    _ ≤ ‖secondQuantContraction (P k) (hP k) (ψ - φ)‖ +
          ‖secondQuantContraction (P k) (hP k) φ - φ‖ + ‖φ - ψ‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma memLp_ambientTruncMom (R : ℝ) (hR : 0 ≤ R) (μ : Fin 3) (f : AmbientPhotonSpace) :
    MemLp (fun k : Vec3 => if ‖k‖ ≤ R then ((k μ : ℝ) : ℂ) • f k else 0) 2 (volume : Measure Vec3) := by
  have hs : MeasurableSet {k : Vec3 | ‖k‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      if ‖k‖ ≤ R then ((k μ : ℝ) : ℂ) • f k else 0) (volume : Measure Vec3) :=
    (((Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)).indicator hs).congr
      (Eventually.of_forall fun k => by by_cases h : ‖k‖ ≤ R <;> simp [h])
  refine ((Lp.memLp f).const_smul (R : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
  simp only [Pi.smul_apply]
  by_cases hk : ‖k‖ ≤ R
  · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k μ).trans hk) (norm_nonneg (f k))
  · simp only [hk, ↓reduceIte, norm_zero]
    exact norm_nonneg _

private def transverseTruncMomCLM (R : ℝ) (hR : 0 ≤ R) (μ : Fin 3) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 := by
  let toFun : TransversePhotonSpace 3 → TransversePhotonSpace 3 := fun f =>
    TransversePhotonSpace.mk ((memLp_ambientTruncMom R hR μ f.toLp).toLp _) (by
      filter_upwards [(memLp_ambientTruncMom R hR μ f.toLp).coeFn_toLp, f.ae_transverse] with k hk htr
      rw [hk]
      by_cases hkr : ‖k‖ ≤ R
      · simp only [hkr, ↓reduceIte]
        have hpull : ∑ ν : Fin 3, (k ν : ℂ) * (((k μ : ℝ) : ℂ) • f.toLp k) ν =
            ((k μ : ℝ) : ℂ) * ∑ ν : Fin 3, (k ν : ℂ) * f.toLp k ν := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, htr, mul_zero]
      · simp [hkr])
  let lin : TransversePhotonSpace 3 →ₗ[ℂ] TransversePhotonSpace 3 :=
    { toFun := toFun
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_ambientTruncMom R hR μ (f + g).toLp).coeFn_toLp,
          Lp.coeFn_add ((memLp_ambientTruncMom R hR μ f.toLp).toLp _)
            ((memLp_ambientTruncMom R hR μ g.toLp).toLp _),
          (memLp_ambientTruncMom R hR μ f.toLp).coeFn_toLp,
          (memLp_ambientTruncMom R hR μ g.toLp).coeFn_toLp, Lp.coeFn_add f.toLp g.toLp] with k h1 h2 h3 h4 h5
        change ((memLp_ambientTruncMom R hR μ (f + g).toLp).toLp _) k =
          (((memLp_ambientTruncMom R hR μ f.toLp).toLp _) +
            ((memLp_ambientTruncMom R hR μ g.toLp).toLp _)) k
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hk : ‖k‖ ≤ R
        · simp only [hk, ↓reduceIte]
          change ((k μ : ℝ) : ℂ) • (f.toLp + g.toLp) k = _
          rw [h5, Pi.add_apply, smul_add]
        · simp [hk]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_ambientTruncMom R hR μ (c • f).toLp).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_ambientTruncMom R hR μ f.toLp).toLp _),
          (memLp_ambientTruncMom R hR μ f.toLp).coeFn_toLp, Lp.coeFn_smul c f.toLp] with k h1 h2 h3 h4
        change ((memLp_ambientTruncMom R hR μ (c • f).toLp).toLp _) k =
          (c • ((memLp_ambientTruncMom R hR μ f.toLp).toLp _)) k
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hk : ‖k‖ ≤ R
        · simp only [hk, ↓reduceIte]
          change ((k μ : ℝ) : ℂ) • (c • f.toLp) k = _
          rw [h4, Pi.smul_apply]; exact smul_comm _ _ _
        · simp [hk] }
  refine lin.mkContinuous R fun f => ?_
  rw [← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp]
  change ‖(memLp_ambientTruncMom R hR μ f.toLp).toLp _‖ ≤ R * ‖f.toLp‖
  have hle : ‖(memLp_ambientTruncMom R hR μ f.toLp).toLp _‖ ≤ ‖(R : ℂ) • f.toLp‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (memLp_ambientTruncMom R hR μ f.toLp).aestronglyMeasurable ?_)
    filter_upwards [Lp.coeFn_smul (R : ℂ) f.toLp] with k hsm
    rw [hsm, Pi.smul_apply]
    by_cases hk : ‖k‖ ≤ R
    · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k μ).trans hk) (norm_nonneg (f.toLp k))
    · simp only [hk, ↓reduceIte, norm_zero]
      exact norm_nonneg _
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR] at hle

private lemma transverseBallProj_mem_photonEnergyOp (R : ℝ) (hR : 0 ≤ R) (f : TransversePhotonSpace 3) :
    ∃ hmem : transverseBallProj R f ∈ (photonEnergyOp 3).toPMap.domain,
      (photonEnergyOp 3).toPMap ⟨transverseBallProj R f, hmem⟩ =
        transverseTruncEnergyCLM R hR (transverseBallProj R f) := by
  have hae : (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • (transverseBallProj R f).toLp k) =ᵐ[volume]
      (transverseTruncEnergyCLM R hR (transverseBallProj R f)).toLp := by
    filter_upwards [ambientTruncEnergyCLM_coeFn_ae R hR (transverseBallProj R f).toLp,
      transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ R}
        (isClosed_le continuous_norm continuous_const).measurableSet f] with k h1 h2
    change _ = ambientTruncEnergyCLM R hR (transverseBallProj R f).toLp k
    rw [h1]
    by_cases hk : ‖k‖ ≤ R
    · simp [hk]
    · have hnot : k ∉ {k : Vec3 | ‖k‖ ≤ R} := hk
      simp only [hk, ↓reduceIte]
      change ((‖k‖ : ℝ) : ℂ) • (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ R} _ f).toLp k = 0
      rw [h2, Set.indicator_of_notMem hnot, smul_zero]
  have hmem : transverseBallProj R f ∈ (photonEnergyOp 3).toPMap.domain :=
    (Lp.memLp (transverseTruncEnergyCLM R hR (transverseBallProj R f)).toLp).ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 continuous_norm.measurable ⟨transverseBallProj R f, hmem⟩).trans hae

private lemma transverseBallProj_mem_photonMomentumOp (R : ℝ) (hR : 0 ≤ R) (μ : Fin 3)
    (f : TransversePhotonSpace 3) :
    ∃ hmem : transverseBallProj R f ∈ (photonMomentumOp 3 μ).toPMap.domain,
      (photonMomentumOp 3 μ).toPMap ⟨transverseBallProj R f, hmem⟩ =
        transverseTruncMomCLM R hR μ (transverseBallProj R f) := by
  have hae : (fun k : Vec3 => ((k μ : ℝ) : ℂ) • (transverseBallProj R f).toLp k) =ᵐ[volume]
      (transverseTruncMomCLM R hR μ (transverseBallProj R f)).toLp := by
    filter_upwards [(memLp_ambientTruncMom R hR μ (transverseBallProj R f).toLp).coeFn_toLp,
      transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ R}
        (isClosed_le continuous_norm continuous_const).measurableSet f] with k h1 h2
    change _ = ((memLp_ambientTruncMom R hR μ (transverseBallProj R f).toLp).toLp _) k
    rw [h1]
    by_cases hk : ‖k‖ ≤ R
    · simp [hk]
    · have hnot : k ∉ {k : Vec3 | ‖k‖ ≤ R} := hk
      simp only [hk, ↓reduceIte]
      change ((k μ : ℝ) : ℂ) • (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ R} _ f).toLp k = 0
      rw [h2, Set.indicator_of_notMem hnot, smul_zero]
  have hmem : transverseBallProj R f ∈ (photonMomentumOp 3 μ).toPMap.domain :=
    (Lp.memLp (transverseTruncMomCLM R hR μ (transverseBallProj R f)).toLp).ae_eq hae.symm
  refine ⟨hmem, TransversePhotonSpace.ext_ae ?_⟩
  exact (transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
    ⟨transverseBallProj R f, hmem⟩).trans hae

private lemma dGammaSector_of_ballProj_eq {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : SelfAdjointOperator ℌ) (P B : ℌ →L[ℂ] ℌ)
    (hPB : ∀ f : ℌ, ∃ hmem : P f ∈ T.toPMap.domain, T.toPMap ⟨P f, hmem⟩ = B (P f))
    (n : ℕ) (u : SymHilbert n ℌ) :
    ∃ hmem : SymHilbert.map n P u ∈ (dGammaSector n T).toPMap.domain,
      (dGammaSector n T).toPMap ⟨SymHilbert.map n P u, hmem⟩ =
        dGammaSectorBounded n B (SymHilbert.map n P u) := by
  have hcore_u : ∀ v ∈ symCore n (⊤ : Submodule ℂ ℌ),
      ∃ hmem : SymHilbert.map n P v ∈ (dGammaSector n T).toPMap.domain,
        (dGammaSector n T).toPMap ⟨SymHilbert.map n P v, hmem⟩ =
          dGammaSectorBounded n B (SymHilbert.map n P v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, _, rfl⟩
      rw [SymHilbert.map_symTprod]
      have hmem_pre : SymHilbert.symTprod (fun i => P (x i)) ∈ (dGammaSectorPre n T.toPMap).domain :=
        Submodule.subset_span ⟨fun i => P (x i), fun i => (hPB (x i)).1, rfl⟩
      have hmem := (dGammaSectorPre_le_dGammaSector n T).1 hmem_pre
      refine ⟨hmem, ?_⟩
      have hpre_eq : (dGammaSector n T).toPMap ⟨SymHilbert.symTprod (fun i => P (x i)), hmem⟩ =
          dGammaSectorPre n T.toPMap ⟨SymHilbert.symTprod (fun i => P (x i)), hmem_pre⟩ :=
        ((dGammaSectorPre_le_dGammaSector n T).2 (x := ⟨_, hmem_pre⟩) (y := ⟨_, hmem⟩) rfl).symm
      rw [hpre_eq, dGammaSectorPre_symTprod n T.toPMap (fun i => ⟨P (x i), (hPB (x i)).1⟩),
        dGammaSectorBounded_symTprod]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp [(hPB (x j)).2]
      · simp [hji]
    · refine ⟨by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
      simp only [map_zero]; exact LinearPMap.map_zero _
    · rintro v₁ v₂ _ _ ⟨h1, heq1⟩ ⟨h2, heq2⟩
      refine ⟨by rw [map_add]; exact Submodule.add_mem _ h1 h2, ?_⟩
      have hadd := (dGammaSector n T).toPMap.map_add ⟨_, h1⟩ ⟨_, h2⟩
      simp only [map_add] at hadd ⊢
      exact hadd.trans (by rw [heq1, heq2])
    · rintro c v₁ _ ⟨h1, heq1⟩
      refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h1, ?_⟩
      have hsm := (dGammaSector n T).toPMap.map_smul c ⟨_, h1⟩
      simp only [map_smul] at hsm ⊢
      exact hsm.trans (by rw [heq1])
  have hdense : Dense (symCore n (⊤ : Submodule ℂ ℌ) : Set (SymHilbert n ℌ)) :=
    dense_symCore n dense_univ
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  have hlim1 : Tendsto (fun j => SymHilbert.map n P (v j)) atTop (𝓝 (SymHilbert.map n P u)) :=
    ((SymHilbert.map n P).continuous.tendsto u).comp hv_lim
  have hlim2 : Tendsto (fun j => dGammaSectorBounded n B (SymHilbert.map n P (v j))) atTop
      (𝓝 (dGammaSectorBounded n B (SymHilbert.map n P u))) :=
    ((dGammaSectorBounded n B).continuous.tendsto _).comp hlim1
  have hgraph : (SymHilbert.map n P u, dGammaSectorBounded n B (SymHilbert.map n P u)) ∈
      ((dGammaSector n T).toPMap.graph : Set _) :=
    (dGammaSector n T).isClosed.mem_of_tendsto (hlim1.prodMk_nhds hlim2)
      (Eventually.of_forall fun j => by
        obtain ⟨hm, heq⟩ := hcore_u (v j) (hv_mem j)
        rw [← heq]
        exact (dGammaSector n T).toPMap.mem_graph ⟨SymHilbert.map n P (v j), hm⟩)
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨x, hx1, hx2⟩ := hgraph
  dsimp only at hx1 hx2
  refine ⟨hx1 ▸ x.2, ?_⟩
  have hx_eq : (⟨SymHilbert.map n P u, hx1 ▸ x.2⟩ : (dGammaSector n T).toPMap.domain) = x :=
    Subtype.ext hx1.symm
  rw [hx_eq, hx2]

private lemma smoothAnnulusSpace_approx_ball {Λ : ℝ} (hΛ : 0 < Λ) (R : ℕ)
    (f : TransversePhotonSpace 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : TransversePhotonSpace 3,
      h ∈ smoothAnnulusSpace Λ ∧
      transverseBallProj ((R : ℝ) + Λ + 3) h = h ∧
      ‖h - transverseBallProj (R : ℝ) f‖ < ε := by
  let R₀ : ℝ := (R : ℝ) + Λ + 2
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  let A : ℕ → Set Vec3 := fun n =>
    {k : Vec3 | 1 / ((n : ℝ) + 1) ≤ ‖k‖ ∧ 1 / ((n : ℝ) + 1) ≤ |‖k‖ - Λ| ∧ ‖k‖ ≤ (R : ℝ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      ((isClosed_le continuous_const (continuous_abs.comp (continuous_norm.sub continuous_const))).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet)
  let fB := transverseBallProj (R : ℝ) f
  have hae_avoid : ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ ≠ 0 ∧ ‖k‖ ≠ Λ := by
    have h0 : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = 0} :=
      compl_mem_ae_iff.mpr (volume_sphere_zero 0)
    have hL : ∀ᵐ k ∂(volume : Measure Vec3), k ∉ {k : Vec3 | ‖k‖ = Λ} :=
      compl_mem_ae_iff.mpr (volume_sphere_zero Λ)
    filter_upwards [h0, hL] with k hk0 hkL
    exact ⟨hk0, hkL⟩
  have hnorm_lim : Tendsto (fun n => ∫ k : Vec3, ‖(A n)ᶜ.indicator (fB.toLp : Vec3 → Vec3C) k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖fB.toLp k‖ ^ 2)
      (fun n => ((Lp.aestronglyMeasurable fB.toLp).indicator (hA_meas n).compl).norm.pow 2)
      ((Lp.memLp fB.toLp).norm.integrable_sq)
      (fun n => Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hk : k ∈ (A n)ᶜ
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _)
      ?_
    filter_upwards [hae_avoid,
      transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ (R : ℝ)}
        (isClosed_le continuous_norm continuous_const).measurableSet f] with k ⟨hk0, hkL⟩ hB_k
    by_cases hkR : ‖k‖ ≤ (R : ℝ)
    · have hpos1 : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk0)
      have hpos2 : 0 < |‖k‖ - Λ| := abs_pos.mpr (sub_ne_zero.mpr hkL)
      obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / ‖k‖)
      obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / |‖k‖ - Λ|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
      have h1 : 1 / ((n : ℝ) + 1) ≤ ‖k‖ := by
        have hN1_le : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
        have hlt : 1 / ‖k‖ < (n : ℝ) + 1 := lt_of_lt_of_le hN1 (by linarith)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have := (div_lt_iff₀ hpos1).mp hlt; linarith
      have h2 : 1 / ((n : ℝ) + 1) ≤ |‖k‖ - Λ| := by
        have hN2_le : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
        have hlt : 1 / |‖k‖ - Λ| < (n : ℝ) + 1 := lt_of_lt_of_le hN2 (by linarith)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have := (div_lt_iff₀ hpos2).mp hlt; linarith
      have hnot : k ∉ (A n)ᶜ := fun h => h ⟨h1, h2, hkR⟩
      simp [hnot]
    · have hfB0 : fB.toLp k = 0 := by
        have hnotR : k ∉ {k : Vec3 | ‖k‖ ≤ (R : ℝ)} := hkR
        change (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ (R : ℝ)} _ f).toLp k = 0
        rw [hB_k, Set.indicator_of_notMem hnotR]
      refine tendsto_const_nhds.congr fun n => ?_
      by_cases hkc : k ∈ (A n)ᶜ
      · rw [Set.indicator_of_mem hkc, hfB0, norm_zero, zero_pow two_ne_zero]
      · rw [Set.indicator_of_notMem hkc, norm_zero, zero_pow two_ne_zero]
  obtain ⟨n, hn⟩ := (hnorm_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))).exists
  let f1 := transverseIndicatorCLM (A n) (hA_meas n) fB
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hdiff1 : ‖f1 - fB‖ < ε / 2 := by
    have hsq : ‖f1 - fB‖ ^ 2 = ∫ k : Vec3, ‖(A n)ᶜ.indicator (fB.toLp : Vec3 → Vec3C) k‖ ^ 2 := by
      rw [← TransversePhotonSpace.norm_toLp, L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f1.toLp fB.toLp,
        transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) fB] with k hsub hind
      change ‖(f1.toLp - fB.toLp) k‖ ^ 2 = _
      rw [hsub, Pi.sub_apply, hind]
      by_cases hka : k ∈ A n
      · have hnot : k ∉ (A n)ᶜ := fun h => h hka
        simp [hka, hnot]
      · have hmemc : k ∈ (A n)ᶜ := hka
        simp [hka, hmemc]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.symm ▸ hn)
  obtain ⟨g₀, _, hg₀_err, hg₀_cont, hg₀_memLp⟩ :=
    (Lp.memLp f1.toLp).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε / 4)).ne'
  let χ : Vec3 → ℝ := fun k =>
    linRamp (δ / 2) δ ‖k‖ * linRamp (δ / 2) δ |‖k‖ - Λ| * linRamp (-(R₀ + 1)) (-R₀) (-‖k‖)
  have hχ_cont : Continuous χ :=
    (((continuous_linRamp _ _).comp continuous_norm).mul
      ((continuous_linRamp _ _).comp (continuous_abs.comp (continuous_norm.sub continuous_const)))).mul
      ((continuous_linRamp _ _).comp continuous_norm.neg)
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k =>
    mul_nonneg (mul_nonneg (linRamp_nonneg _ _ _) (linRamp_nonneg _ _ _)) (linRamp_nonneg _ _ _)
  have hχ_le1 : ∀ k, χ k ≤ 1 := fun k => by
    have h12 : linRamp (δ / 2) δ ‖k‖ * linRamp (δ / 2) δ |‖k‖ - Λ| ≤ 1 :=
      (mul_le_mul (linRamp_le_one _ _ _) (linRamp_le_one _ _ _) (linRamp_nonneg _ _ _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul h12 (linRamp_le_one _ _ _) (linRamp_nonneg _ _ _) zero_le_one).trans (by norm_num)
  have hχ_one_on_A : ∀ k ∈ A n, χ k = 1 := fun k ⟨hk1, hk2, hk3⟩ => by
    dsimp only [χ]
    rw [linRamp_eq_one (by linarith) hk1, linRamp_eq_one (by linarith) hk2,
      linRamp_eq_one (by linarith) (by dsimp only [R₀]; linarith : -R₀ ≤ -‖k‖)]
    ring
  have hχ_zero : ∀ k, ‖k‖ < δ / 2 ∨ |‖k‖ - Λ| < δ / 2 ∨ R₀ + 1 < ‖k‖ → χ k = 0 := fun k hk => by
    dsimp only [χ]
    rcases hk with h1 | h2 | h3
    · rw [linRamp_eq_zero (by linarith) h1.le]; ring
    · rw [linRamp_eq_zero (by linarith) h2.le]; ring
    · rw [linRamp_eq_zero (by linarith) (by linarith : -‖k‖ ≤ -(R₀ + 1))]; ring
  let g : Vec3 → Vec3C := fun k => (χ k : ℂ) • transverseProjC k (g₀ k)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : ‖k‖ < δ / 2
    · have hev : g =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with q hq
        dsimp only [g]; rw [hχ_zero q (Or.inl hq)]; simp
      exact continuousAt_const.congr hev.symm
    · have hk_ne : k ≠ 0 := fun h0 => hk (by rw [h0, norm_zero]; positivity)
      have hproj_at : ContinuousAt (fun q : Vec3 => transverseProjC q (g₀ q)) k := by
        have hpair : ContinuousAt (fun q : Vec3 => (q, g₀ q)) k :=
          continuousAt_id.prodMk hg₀_cont.continuousAt
        exact (continuousAt_transverseProjC hk_ne (g₀ k)).comp (f := fun q : Vec3 => (q, g₀ q)) hpair
      exact (Complex.continuous_ofReal.comp hχ_cont).continuousAt.smul hproj_at
  have hg_supp : ∀ k, ‖k‖ < δ / 2 ∨ |‖k‖ - Λ| < δ / 2 ∨ R₀ + 1 < ‖k‖ → g k = 0 := fun k hk => by
    dsimp only [g]; rw [hχ_zero k hk]; simp
  have hg_tr : ∀ k, transverseProjC k (g k) = g k := fun k => by
    dsimp only [g]
    by_cases hk : k = 0
    · rw [hk, transverseProjC_zero_left, transverseProjC_zero_left, smul_zero]
    · rw [transverseProjC_smul]; congr 1
      exact transverseProjC_eq_self_of_ortho hk (transverseProjC_ortho k (g₀ k))
  have hg_memLp : MemLp g 2 (volume : Measure Vec3) :=
    memLp_of_continuous_vanishing_outside_ball (by positivity : 0 ≤ R₀ + 1)
      hg_cont fun k hk => hg_supp k (Or.inr (Or.inr hk))
  let h : TransversePhotonSpace 3 := TransversePhotonSpace.mk (hg_memLp.toLp g) (by
    filter_upwards [hg_memLp.coeFn_toLp] with k hk
    rw [hk, ← hg_tr k]; exact transverseProjC_ortho k (g k))
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
  have hh_mem : h ∈ smoothAnnulusSpace Λ :=
    mem_smoothAnnulusSpace_of_annulus_rep (by positivity : 0 < δ / 2)
      (by dsimp only [R₀]; linarith) hg_cont hg_supp hg_tr hg_memLp.coeFn_toLp
  have hh_ball : transverseBallProj ((R : ℝ) + Λ + 3) h = h := by
    apply TransversePhotonSpace.ext_ae
    filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ (R : ℝ) + Λ + 3}
        (isClosed_le continuous_norm continuous_const).measurableSet h,
      hg_memLp.coeFn_toLp] with k h1 h2
    dsimp only [transverseBallProj]
    rw [h1]
    by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ (R : ℝ) + Λ + 3}
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk]
      change (0 : Vec3C) = (hg_memLp.toLp g) k
      rw [h2, hg_supp k (Or.inr (Or.inr (by change ¬‖k‖ ≤ (R : ℝ) + Λ + 3 at hk; dsimp only [R₀]; linarith)))]
  have hdiff2 : ‖h - f1‖ ≤ ε / 4 := by
    have hpt : ∀ᵐ k ∂(volume : Measure Vec3), ‖(h.toLp - f1.toLp) k‖ ≤ ‖f1.toLp k - g₀ k‖ := by
      filter_upwards [Lp.coeFn_sub h.toLp f1.toLp, hg_memLp.coeFn_toLp,
        transverseIndicatorCLM_coeFn_ae (A n) (hA_meas n) fB,
        f1.ae_transverse, ae_forall_coord_ne_zero] with k hsub hg_k hf1_ind hf1_tr hkne
      rw [hsub, Pi.sub_apply]
      change ‖(hg_memLp.toLp g) k - f1.toLp k‖ ≤ _
      rw [hg_k]
      have hk0 : k ≠ 0 := fun hz => hkne 0 (by simp [hz])
      by_cases hka : k ∈ A n
      · have hχ1 : χ k = 1 := hχ_one_on_A k hka
        have hf1_eq : transverseProjC k (f1.toLp k) = f1.toLp k :=
          transverseProjC_eq_self_of_ortho hk0 hf1_tr
        have htr_sub : transverseProjC k (g₀ k) - transverseProjC k (f1.toLp k) =
            transverseProjC k (g₀ k - f1.toLp k) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (f1.toLp k),
            transverseProjC_add, transverseProjC_smul, neg_one_smul]
        dsimp only [g]
        rw [hχ1, Complex.ofReal_one, one_smul]
        conv_lhs => rw [← hf1_eq, htr_sub]
        exact (norm_transverseProjC_le k (g₀ k - f1.toLp k)).trans (by rw [norm_sub_rev])
      · have hf1_zero : f1.toLp k = 0 := by
          change (transverseIndicatorCLM (A n) (hA_meas n) fB).toLp k = 0
          rw [hf1_ind, Set.indicator_of_notMem hka]
        dsimp only [g]
        rw [hf1_zero, sub_zero, zero_sub, norm_neg, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (hχ_nn k)]
        calc χ k * ‖transverseProjC k (g₀ k)‖
            ≤ 1 * ‖g₀ k‖ := mul_le_mul (hχ_le1 k) (norm_transverseProjC_le k (g₀ k)) (norm_nonneg _) zero_le_one
          _ = ‖g₀ k‖ := one_mul _
    rw [← TransversePhotonSpace.norm_toLp]
    change ‖h.toLp - f1.toLp‖ ≤ ε / 4
    rw [Lp.norm_def]
    have hne : eLpNorm ((f1.toLp : Vec3 → Vec3C) - g₀) 2 (volume : Measure Vec3) ≠ ⊤ :=
      ((Lp.memLp f1.toLp).sub hg₀_memLp).eLpNorm_ne_top
    have hle_e : eLpNorm (h.toLp - f1.toLp) 2 (volume : Measure Vec3) ≤
        eLpNorm ((f1.toLp : Vec3 → Vec3C) - g₀) 2 (volume : Measure Vec3) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt
    calc (eLpNorm (h.toLp - f1.toLp) 2 volume).toReal
        ≤ (eLpNorm ((f1.toLp : Vec3 → Vec3C) - g₀) 2 volume).toReal := ENNReal.toReal_mono hne hle_e
      _ ≤ (ENNReal.ofReal (ε / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_err
      _ = ε / 4 := ENNReal.toReal_ofReal (by positivity)
  refine ⟨h, hh_mem, hh_ball, ?_⟩
  have htri : ‖h - fB‖ ≤ ‖h - f1‖ + ‖f1 - fB‖ := by
    have := norm_add_le (h - f1) (f1 - fB); rwa [sub_add_sub_cancel] at this
  linarith

private lemma smoothAnnulusCore_le_sharpFiberDomain (Λ : ℝ) :
    finiteParticleCore (smoothAnnulusSpace Λ) ≤ sharpFiberDomain :=
  (finiteParticleCore_mono (sup_le
    (le_inf (lowAnnulusSpace_le_photonEnergyOp_domain Λ)
      (le_iInf fun μ => lowAnnulusSpace_le_photonMomentumOp_domain Λ μ))
    (le_inf (fun f hf => by
      rcases hf with ⟨g, δ, R, hδ, hR, hcont, hsupp, _, hae⟩
      change MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • f.toLp k) 2 (volume : Measure Vec3)
      have hmem : MemLp (fun k : Vec3 => ((‖k‖ : ℝ) : ℂ) • g k) 2 (volume : Measure Vec3) :=
        memLp_of_continuous_vanishing_outside_ball (le_max_right R 0)
          ((Complex.continuous_ofReal.comp continuous_norm).smul hcont) fun k hk => by
            rw [hsupp k (Or.inr (by linarith [le_max_left R 0])), smul_zero]
      exact hmem.ae_eq (hae.mono fun k hk => by dsimp only; rw [hk]))
      (le_iInf fun μ => highAnnulusSpace_le_photonMomentumOp_domain Λ μ)))).trans
    (le_inf ((finiteParticleCore_mono inf_le_left).trans
      ((finiteParticleCore_le_dGamma_domain (photonEnergyOp 3)).trans
        ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain))
      (le_iInf fun μ => (finiteParticleCore_mono (inf_le_right.trans (iInf_le _ μ))).trans
        (finiteParticleCore_le_dGamma_domain (photonMomentumOp 3 μ))))

private def ballSectorCutoff (k : ℕ) :
    FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (TransversePhotonSpace 3) :=
  (sectorCutoffCLM k).comp (secondQuantContraction (transverseBallProj (k : ℝ))
    (norm_transverseBallProj_le (k : ℝ)))

private lemma ballSectorCutoff_isSelfAdjoint (k : ℕ) : IsSelfAdjoint (ballSectorCutoff k) := by
  change ContinuousLinearMap.adjoint (ballSectorCutoff k) = ballSectorCutoff k
  dsimp only [ballSectorCutoff]
  have hsc : ContinuousLinearMap.adjoint (sectorCutoffCLM (ℌ := TransversePhotonSpace 3) k) =
      sectorCutoffCLM k := sectorCutoffCLM_isSelfAdjoint k
  have hbp : ContinuousLinearMap.adjoint (transverseBallProj (k : ℝ)) = transverseBallProj (k : ℝ) :=
    transverseIndicatorCLM_isSelfAdjoint _ _
  rw [ContinuousLinearMap.adjoint_comp, secondQuantContraction_adjoint, hsc]
  have hΓ : secondQuantContraction (ContinuousLinearMap.adjoint (transverseBallProj (k : ℝ)))
      (by rw [LinearIsometryEquiv.norm_map]; exact norm_transverseBallProj_le (k : ℝ)) =
      secondQuantContraction (transverseBallProj (k : ℝ)) (norm_transverseBallProj_le (k : ℝ)) := by
    congr 1
  rw [hΓ]
  exact (sectorCutoffCLM_comm_secondQuant k _ _).symm

private lemma ballSectorCutoff_idem (k : ℕ) :
    (ballSectorCutoff k).comp (ballSectorCutoff k) = ballSectorCutoff k := by
  dsimp only [ballSectorCutoff]
  let Γk := secondQuantContraction (transverseBallProj (k : ℝ)) (norm_transverseBallProj_le (k : ℝ))
  let Ck := sectorCutoffCLM (ℌ := TransversePhotonSpace 3) k
  have hP_idem : (transverseBallProj (k : ℝ)).comp (transverseBallProj (k : ℝ)) = transverseBallProj (k : ℝ) :=
    transverseIndicatorCLM_idem _ _
  have hΓ_idem : Γk.comp Γk = Γk := by
    dsimp only [Γk]; rw [← secondQuantContraction_comp]; congr 1
  have hcomm : Γk.comp Ck = Ck.comp Γk := (sectorCutoffCLM_comm_secondQuant k _ _).symm
  change (Ck.comp Γk).comp (Ck.comp Γk) = Ck.comp Γk
  calc (Ck.comp Γk).comp (Ck.comp Γk)
      = Ck.comp ((Γk.comp Ck).comp Γk) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Ck.comp ((Ck.comp Γk).comp Γk) := by rw [hcomm]
    _ = (Ck.comp Ck).comp (Γk.comp Γk) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Ck.comp Γk := by rw [sectorCutoffCLM_idem, hΓ_idem]

private lemma ballSectorCutoff_tendsto (ψ : FockSpace (TransversePhotonSpace 3)) :
    Tendsto (fun k => ballSectorCutoff k ψ) atTop (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_secondQuant_of_strong (fun k => transverseBallProj (k : ℝ))
      (fun k => norm_transverseBallProj_le (k : ℝ)) tendsto_transverseBallProj ψ)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (sectorCutoffCLM_tendsto_self ψ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (by simpa using h1.add h2)
  let Γk := secondQuantContraction (transverseBallProj (k : ℝ)) (norm_transverseBallProj_le (k : ℝ))
  let Ck := sectorCutoffCLM (ℌ := TransversePhotonSpace 3) k
  have hsplit : ballSectorCutoff k ψ - ψ = Ck (Γk ψ - ψ) + (Ck ψ - ψ) := by
    change Ck (Γk ψ) - ψ = _; rw [map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc ‖Ck (Γk ψ - ψ)‖
      ≤ ‖Ck‖ * ‖Γk ψ - ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖Γk ψ - ψ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        have hsq : ‖Ck v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
          have hs1 : Summable fun n : ℕ => ‖Ck v n‖ ^ 2 :=
            ((lp.memℓp (Ck v)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
          have hs2 : Summable fun n : ℕ => ‖v n‖ ^ 2 :=
            ((lp.memℓp v).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
          refine Summable.tsum_le_tsum (fun n => ?_) hs1 hs2
          dsimp only [Ck]; rw [sectorCutoffCLM_apply_sector]; split_ifs <;> simp
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    _ = ‖Γk ψ - ψ‖ := one_mul _

private lemma tendsto_sharpFiberForm_ballSectorCutoff {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (Ψ : sharpFiberDomain) :
    ∃ hdom : ∀ k, ballSectorCutoff k Ψ.1 ∈ sharpFiberDomain,
      Tendsto (fun k => (sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hdom k⟩)
        atTop (𝓝 ((sharpFiberForm hΛ hm e 0).eval Ψ)) := by
  have hS_comm_Hf : ∀ k (x : (Hf 3).toPMap.domain),
      ∃ hmem : ballSectorCutoff k x.1 ∈ (Hf 3).toPMap.domain,
        (Hf 3).toPMap ⟨ballSectorCutoff k x.1, hmem⟩ = ballSectorCutoff k ((Hf 3).toPMap x) := fun k x => by
    obtain ⟨h1, heq1⟩ := secondQuant_comm_dGamma_of_oneParticle (photonEnergyOp 3)
      (transverseBallProj (k : ℝ)) (norm_transverseBallProj_le (k : ℝ))
      (transverseIndicatorCLM_comm_multOp _ _ continuous_norm.measurable) x
    obtain ⟨h2, heq2⟩ := sectorCutoffCLM_comm_dGamma (photonEnergyOp 3) k ⟨_, h1⟩
    exact ⟨h2, heq2.trans (congrArg (sectorCutoffCLM k) heq1)⟩
  have hS_comm_Pf : ∀ k (μ : Fin 3) (x : (Pf 3 μ).toPMap.domain),
      ∃ hmem : ballSectorCutoff k x.1 ∈ (Pf 3 μ).toPMap.domain,
        (Pf 3 μ).toPMap ⟨ballSectorCutoff k x.1, hmem⟩ = ballSectorCutoff k ((Pf 3 μ).toPMap x) := fun k μ x => by
    obtain ⟨h1, heq1⟩ := secondQuant_comm_dGamma_of_oneParticle (photonMomentumOp 3 μ)
      (transverseBallProj (k : ℝ)) (norm_transverseBallProj_le (k : ℝ))
      (transverseIndicatorCLM_comm_multOp _ _ (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable) x
    obtain ⟨h2, heq2⟩ := sectorCutoffCLM_comm_dGamma (photonMomentumOp 3 μ) k ⟨_, h1⟩
    exact ⟨h2, heq2.trans (congrArg (sectorCutoffCLM k) heq1)⟩
  obtain ⟨hSk_Hf, hSk_Hf_lim⟩ := tendsto_form_of_commuting_proj (Hf 3) (Hf_bddBelow 3)
    Hf_form_eval_nonneg ballSectorCutoff ballSectorCutoff_isSelfAdjoint ballSectorCutoff_idem
    ballSectorCutoff_tendsto hS_comm_Hf ⟨Ψ.1, sharpFiberDomain_le_Hf_form Ψ.2⟩
  have hSk_dom : ∀ k, ballSectorCutoff k Ψ.1 ∈ sharpFiberDomain := fun k =>
    ⟨hSk_Hf k, by
      show ballSectorCutoff k Ψ.1 ∈ ⨅ μ, (Pf 3 μ).toPMap.domain
      rw [Submodule.mem_iInf]
      exact fun μ => (hS_comm_Pf k μ ⟨Ψ.1, sharpFiberDomain_le_Pf μ Ψ.2⟩).1⟩
  have hSk_vel_lim : ∀ μ : Fin 3,
      Tendsto (fun k => contVel hΛ e 0 μ ⟨ballSectorCutoff k Ψ.1, hSk_dom k⟩)
        atTop (𝓝 (contVel hΛ e 0 μ Ψ)) := fun μ => by
    have hPf_lim : Tendsto (fun k => (Pf 3 μ).toPMap ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Pf μ (hSk_dom k)⟩)
        atTop (𝓝 ((Pf 3 μ).toPMap ⟨Ψ.1, sharpFiberDomain_le_Pf μ Ψ.2⟩)) :=
      (ballSectorCutoff_tendsto ((Pf 3 μ).toPMap ⟨Ψ.1, sharpFiberDomain_le_Pf μ Ψ.2⟩)).congr fun k =>
        (hS_comm_Pf k μ ⟨Ψ.1, sharpFiberDomain_le_Pf μ Ψ.2⟩).2.symm
    have hA_lim : Tendsto (fun k => fieldOp (sharpCouplingVec hΛ μ)
          ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (hSk_dom k)⟩)
        atTop (𝓝 (fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ Ψ.2⟩)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k => ‖fieldOp (sharpCouplingVec hΛ μ)
            ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (hSk_dom k)⟩ -
          fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ Ψ.2⟩‖ ^ 2)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => ‖ballSectorCutoff k Ψ.1 - Ψ.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ballSectorCutoff_tendsto Ψ.1)).pow 2
        have hlim_rhs : Tendsto (fun k =>
            4 * (sharpCouplingRelConst hΛ μ) ^ 2 *
                ((Hf 3).form (Hf_bddBelow 3)).eval
                  ⟨ballSectorCutoff k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hSk_Hf k) (sharpFiberDomain_le_Hf_form Ψ.2)⟩ +
              2 * ‖sharpCouplingVec hΛ μ‖ ^ 2 * ‖ballSectorCutoff k Ψ.1 - Ψ.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using (hSk_Hf_lim.const_mul (4 * (sharpCouplingRelConst hΛ μ) ^ 2)).add
            (h0.const_mul (2 * ‖sharpCouplingVec hΛ μ‖ ^ 2))
        refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) hlim_rhs
        have hsub : fieldOp (sharpCouplingVec hΛ μ)
              ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ (hSk_dom k)⟩ -
            fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ Ψ.2⟩ =
            fieldOp (sharpCouplingVec hΛ μ)
              ⟨ballSectorCutoff k Ψ.1 - Ψ.1, Submodule.sub_mem _
                (sharpFiberDomain_le_createDomain hΛ μ (hSk_dom k))
                (sharpFiberDomain_le_createDomain hΛ μ Ψ.2)⟩ :=
          ((fieldOp (sharpCouplingVec hΛ μ)).map_sub _ _).symm
        rw [hsub]
        exact norm_fieldOp_sharpCoupling_sq_le hΛ μ
          ⟨ballSectorCutoff k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hSk_Hf k) (sharpFiberDomain_le_Hf_form Ψ.2)⟩
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have h0 : ((0 : Vec3) μ : ℂ) = 0 := by simp
    have hcomb := (hPf_lim.neg).sub (hA_lim.const_smul (e : ℂ))
    have hlim_eq : -(Pf 3 μ).toPMap ⟨Ψ.1, sharpFiberDomain_le_Pf μ Ψ.2⟩ -
        (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ Ψ.2⟩ =
        contVel hΛ e 0 μ Ψ := by
      change _ = ((0 : Vec3) μ : ℂ) • Ψ.1 - _ - _; rw [h0, zero_smul, zero_sub]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun k => ?_
    change -((Pf 3 μ).toPMap _) - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) _ =
      ((0 : Vec3) μ : ℂ) • ballSectorCutoff k Ψ.1 - _ - _
    rw [h0, zero_smul, zero_sub]
  have hSk_Hf_val : Tendsto (fun k => ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ballSectorCutoff k Ψ.1, hSk_Hf k⟩)
      atTop (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ.1, sharpFiberDomain_le_Hf_form Ψ.2⟩)) := by
    have hγ_Hf : ((Hf 3).form (Hf_bddBelow 3)).IsCoerciveShift 1 := fun x => by have := Hf_form_eval_nonneg x; linarith
    have hfs_lim : Tendsto (fun k =>
        (⟨⟨ballSectorCutoff k Ψ.1, hSk_Hf k⟩⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1 hγ_Hf))
        atTop (𝓝 ⟨⟨Ψ.1, sharpFiberDomain_le_Hf_form Ψ.2⟩⟩) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k =>
          ‖(⟨⟨ballSectorCutoff k Ψ.1, hSk_Hf k⟩⟩ : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1 hγ_Hf) -
            ⟨⟨Ψ.1, sharpFiberDomain_le_Hf_form Ψ.2⟩⟩‖ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => ‖ballSectorCutoff k Ψ.1 - Ψ.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ballSectorCutoff_tendsto Ψ.1)).pow 2
        have hcomb : Tendsto (fun k =>
            ((Hf 3).form (Hf_bddBelow 3)).eval
                ⟨ballSectorCutoff k Ψ.1 - Ψ.1, Submodule.sub_mem _ (hSk_Hf k) (sharpFiberDomain_le_Hf_form Ψ.2)⟩ +
              1 * ‖ballSectorCutoff k Ψ.1 - Ψ.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using hSk_Hf_lim.add (h0.const_mul (1 : ℝ))
        exact hcomb.congr fun k => (SemiboundedForm.FormSpace.norm_sq_eq _).symm
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hnorm_sq := hfs_lim.norm.pow 2
    have hH_sq := (ballSectorCutoff_tendsto Ψ.1).norm.pow 2
    simpa [SemiboundedForm.FormSpace.norm_sq_eq] using hnorm_sq.sub (hH_sq.const_mul (1 : ℝ))
  refine ⟨hSk_dom, ?_⟩
  have hsum_lim := hSk_Hf_val.add ((tendsto_finsetSum Finset.univ fun μ _ => (hSk_vel_lim μ).norm.pow 2).const_mul (2 * m)⁻¹)
  rw [← sharpFiberForm_eval hΛ hm e 0 Ψ] at hsum_lim
  exact hsum_lim.congr fun k => (sharpFiberForm_eval hΛ hm e 0 ⟨ballSectorCutoff k Ψ.1, hSk_dom k⟩).symm

private lemma approx_ballSectorCutoff_by_smoothAnnulusCore {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) (Ψ : sharpFiberDomain) (k : ℕ) (hSk_dom : ballSectorCutoff k Ψ.1 ∈ sharpFiberDomain) :
    ∃ (Φ : ℕ → FockSpace (TransversePhotonSpace 3)) (hΦ_core : ∀ j, Φ j ∈ finiteParticleCore (smoothAnnulusSpace Λ)),
      Tendsto Φ atTop (𝓝 (ballSectorCutoff k Ψ.1)) ∧
      Tendsto (fun j => (sharpFiberForm hΛ hm e 0).eval
          ⟨Φ j, smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j)⟩)
        atTop (𝓝 ((sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩)) := by
  let R₁ : ℝ := (k : ℝ) + Λ + 3
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  let D_ball : Submodule ℂ (TransversePhotonSpace 3) :=
    smoothAnnulusSpace Λ ⊓ LinearMap.ker ((ContinuousLinearMap.id ℂ _ - transverseBallProj R₁).toLinearMap)
  have hD_ball_dense : ∀ n : ℕ,
      SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n) ∈
        closure (symCore n D_ball : Set (SymHilbert n (TransversePhotonSpace 3))) := fun n => by
    have hgen : ∀ x : Fin n → TransversePhotonSpace 3,
        SymHilbert.map n (transverseBallProj (k : ℝ)) (SymHilbert.symTprod x) ∈
          closure (symCore n D_ball : Set (SymHilbert n (TransversePhotonSpace 3))) := fun x => by
      rw [SymHilbert.map_symTprod]
      have hx_cl : (fun i : Fin n => transverseBallProj (k : ℝ) (x i)) ∈
          closure {y : Fin n → TransversePhotonSpace 3 | ∀ i, y i ∈ D_ball} := by
        have hpi : {y : Fin n → TransversePhotonSpace 3 | ∀ i, y i ∈ D_ball} =
            Set.univ.pi (fun _ : Fin n => (D_ball : Set (TransversePhotonSpace 3))) := by
          ext y; simp
        rw [hpi, closure_pi_set]
        intro i _
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨h, hh_sm, hh_R, hh_dist⟩ := smoothAnnulusSpace_approx_ball hΛ k (x i) hδ
        refine ⟨h, ⟨hh_sm, ?_⟩, ?_⟩
        · change h - transverseBallProj R₁ h = 0; rw [hh_R, sub_self]
        · rw [dist_comm, dist_eq_norm]; exact hh_dist
      have hsub : {y : Fin n → TransversePhotonSpace 3 | ∀ i, y i ∈ D_ball} ⊆
          (SymHilbert.symTprod (ℌ := TransversePhotonSpace 3) (n := n)) ⁻¹'
            closure (symCore n D_ball : Set (SymHilbert n (TransversePhotonSpace 3))) :=
        fun y hy => subset_closure (Submodule.subset_span ⟨y, hy, rfl⟩)
      exact (isClosed_closure.preimage (continuous_symTprod n)).closure_subset_iff.mpr hsub hx_cl
    let K : Submodule ℂ (SymHilbert n (TransversePhotonSpace 3)) :=
      (symCore n D_ball).topologicalClosure.comap (SymHilbert.map n (transverseBallProj (k : ℝ))).toLinearMap
    have hK_cl : IsClosed (K : Set (SymHilbert n (TransversePhotonSpace 3))) :=
      (symCore n D_ball).isClosed_topologicalClosure.preimage (SymHilbert.map n (transverseBallProj (k : ℝ))).continuous
    have hK_top : symCore n (⊤ : Submodule ℂ (TransversePhotonSpace 3)) ≤ K := by
      rw [symCore, Submodule.span_le]
      rintro _ ⟨x, _, rfl⟩
      exact hgen x
    exact hK_cl.closure_subset_iff.mpr (SetLike.coe_subset_coe.mpr hK_top) (dense_symCore n dense_univ (Ψ.1 n))
  choose u hu_mem hu_lim using fun n => mem_closure_iff_seq_limit.mp (hD_ball_dense n)
  have hP1_u : ∀ n j, SymHilbert.map n (transverseBallProj R₁) (u n j) = u n j := fun n j => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hu_mem n j)
    · rintro _ ⟨x, hx, rfl⟩
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      have hker : x i - transverseBallProj R₁ (x i) = 0 := (hx i).2
      exact (sub_eq_zero.mp hker).symm
    · exact map_zero _
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro c a _ ha; rw [map_smul, ha]
  have hP1_comp : (transverseBallProj R₁).comp (transverseBallProj (k : ℝ)) = transverseBallProj (k : ℝ) := by
    ext1 f; apply TransversePhotonSpace.ext_ae
    filter_upwards [transverseIndicatorCLM_coeFn_ae {p : Vec3 | ‖p‖ ≤ R₁}
        (isClosed_le continuous_norm continuous_const).measurableSet (transverseBallProj (k : ℝ) f),
      transverseIndicatorCLM_coeFn_ae {p : Vec3 | ‖p‖ ≤ (k : ℝ)}
        (isClosed_le continuous_norm continuous_const).measurableSet f] with p h1 h2
    change (transverseBallProj R₁ (transverseBallProj (k : ℝ) f)).toLp p = _
    dsimp only [transverseBallProj] at h1 ⊢
    rw [h1]
    by_cases hp : p ∈ {p : Vec3 | ‖p‖ ≤ (k : ℝ)}
    · have hp1 : p ∈ {p : Vec3 | ‖p‖ ≤ R₁} := by
        change ‖p‖ ≤ R₁; change ‖p‖ ≤ (k : ℝ) at hp; dsimp only [R₁]; linarith
      rw [Set.indicator_of_mem hp1, h2, Set.indicator_of_mem hp]
    · by_cases hp1 : p ∈ {p : Vec3 | ‖p‖ ≤ R₁}
      · rw [Set.indicator_of_mem hp1, h2, Set.indicator_of_notMem hp]
      · rw [Set.indicator_of_notMem hp1, h2, Set.indicator_of_notMem hp]
  have hP1_Ψ : ∀ n, SymHilbert.map n (transverseBallProj R₁) (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)) =
      SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n) := fun n => by
    rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp, hP1_comp]
  let Φ : ℕ → FockSpace (TransversePhotonSpace 3) := fun j =>
    ∑ n ∈ Finset.range (k + 1), sectorIncl n (u n j)
  have hΦ_core : ∀ j, Φ j ∈ finiteParticleCore (smoothAnnulusSpace Λ) := fun j =>
    Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n ⟨u n j,
        Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, fun i => (hx i).1, rfl⟩) (hu_mem n j), rfl⟩
  have hSk_eq_sum : ballSectorCutoff k Ψ.1 = ∑ n ∈ Finset.range (k + 1),
      sectorIncl n (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)) := by
    have h1 : ballSectorCutoff k Ψ.1 = ∑ n ∈ Finset.range (k + 1),
        sectorIncl n ((ballSectorCutoff k Ψ.1) n) := by
      refine (hasSum_sectorIncl (ballSectorCutoff k Ψ.1)).unique ?_
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      have hgt : ¬(n ≤ k) := by omega
      change sectorIncl n (sectorCutoffCLM k (secondQuantContraction (transverseBallProj (k : ℝ))
        (norm_transverseBallProj_le (k : ℝ)) Ψ.1) n) = 0
      rw [sectorCutoffCLM_apply_sector, ite_eq_right_iff.mpr (fun h => (hgt h).elim), map_zero]
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    congr 1
    change sectorCutoffCLM k (secondQuantContraction (transverseBallProj (k : ℝ))
      (norm_transverseBallProj_le (k : ℝ)) Ψ.1) n = _
    rw [sectorCutoffCLM_apply_sector, ite_eq_left_iff.mpr (fun h => (h hle).elim),
      secondQuantContraction_apply]
  have hΦ_lim : Tendsto Φ atTop (𝓝 (ballSectorCutoff k Ψ.1)) := by
    rw [hSk_eq_sum]
    exact tendsto_finsetSum (Finset.range (k + 1)) fun n _ => ((sectorIncl n).continuous.tendsto _).comp (hu_lim n)
  have hHf_sec : ∀ (n : ℕ) (w : SymHilbert n (TransversePhotonSpace 3)),
      SymHilbert.map n (transverseBallProj R₁) w = w →
      ∃ hmem : sectorIncl n w ∈ (Hf 3).toPMap.domain,
        (Hf 3).toPMap ⟨sectorIncl n w, hmem⟩ =
          sectorIncl n (dGammaSectorBounded n (transverseTruncEnergyCLM R₁ hR₁) w) := fun n w hw => by
    obtain ⟨hm, heq⟩ := dGammaSector_of_ballProj_eq (photonEnergyOp 3) (transverseBallProj R₁)
      (transverseTruncEnergyCLM R₁ hR₁) (transverseBallProj_mem_photonEnergyOp R₁ hR₁) n w
    have hm' : w ∈ (dGammaSector n (photonEnergyOp 3)).toPMap.domain := hw ▸ hm
    have heq' : (dGammaSector n (photonEnergyOp 3)).toPMap ⟨w, hm'⟩ =
        dGammaSectorBounded n (transverseTruncEnergyCLM R₁ hR₁) w := by
      have hsub : (⟨w, hm'⟩ : (dGammaSector n (photonEnergyOp 3)).toPMap.domain) =
          ⟨SymHilbert.map n (transverseBallProj R₁) w, hm⟩ := Subtype.ext hw.symm
      rw [hsub, heq, hw]
    refine ⟨sectorIncl_mem_dGamma (photonEnergyOp 3) n hm', ?_⟩
    change (dGamma (photonEnergyOp 3)).toPMap ⟨sectorIncl n w, sectorIncl_mem_dGamma (photonEnergyOp 3) n hm'⟩ = _
    rw [dGamma_sectorIncl (photonEnergyOp 3) n ⟨w, hm'⟩, heq']
  have hPf_sec : ∀ (μ : Fin 3) (n : ℕ) (w : SymHilbert n (TransversePhotonSpace 3)),
      SymHilbert.map n (transverseBallProj R₁) w = w →
      ∃ hmem : sectorIncl n w ∈ (Pf 3 μ).toPMap.domain,
        (Pf 3 μ).toPMap ⟨sectorIncl n w, hmem⟩ =
          sectorIncl n (dGammaSectorBounded n (transverseTruncMomCLM R₁ hR₁ μ) w) := fun μ n w hw => by
    obtain ⟨hm, heq⟩ := dGammaSector_of_ballProj_eq (photonMomentumOp 3 μ) (transverseBallProj R₁)
      (transverseTruncMomCLM R₁ hR₁ μ) (transverseBallProj_mem_photonMomentumOp R₁ hR₁ μ) n w
    have hm' : w ∈ (dGammaSector n (photonMomentumOp 3 μ)).toPMap.domain := hw ▸ hm
    have heq' : (dGammaSector n (photonMomentumOp 3 μ)).toPMap ⟨w, hm'⟩ =
        dGammaSectorBounded n (transverseTruncMomCLM R₁ hR₁ μ) w := by
      have hsub : (⟨w, hm'⟩ : (dGammaSector n (photonMomentumOp 3 μ)).toPMap.domain) =
          ⟨SymHilbert.map n (transverseBallProj R₁) w, hm⟩ := Subtype.ext hw.symm
      rw [hsub, heq, hw]
    refine ⟨sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n hm', ?_⟩
    change (dGamma (photonMomentumOp 3 μ)).toPMap
      ⟨sectorIncl n w, sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n hm'⟩ = _
    rw [dGamma_sectorIncl (photonMomentumOp 3 μ) n ⟨w, hm'⟩, heq']
  have hΦ_Hf_dom : ∀ j, Φ j ∈ (Hf 3).toPMap.domain := fun j =>
    Submodule.sum_mem _ fun n _ => (hHf_sec n (u n j) (hP1_u n j)).1
  have hSk_Hf_op : ballSectorCutoff k Ψ.1 ∈ (Hf 3).toPMap.domain := by
    rw [hSk_eq_sum]
    exact Submodule.sum_mem _ fun n _ => (hHf_sec n _ (hP1_Ψ n)).1
  have hΦ_Hf_lim : Tendsto (fun j => (Hf 3).toPMap ⟨Φ j, hΦ_Hf_dom j⟩) atTop
      (𝓝 ((Hf 3).toPMap ⟨ballSectorCutoff k Ψ.1, hSk_Hf_op⟩)) := by
    have heq_j : ∀ j, (Hf 3).toPMap ⟨Φ j, hΦ_Hf_dom j⟩ =
        ∑ n ∈ Finset.range (k + 1), sectorIncl n (dGammaSectorBounded n (transverseTruncEnergyCLM R₁ hR₁) (u n j)) :=
      fun j => by
        have hsub : (⟨Φ j, hΦ_Hf_dom j⟩ : (Hf 3).toPMap.domain) =
            ∑ n ∈ Finset.range (k + 1), ⟨sectorIncl n (u n j), (hHf_sec n (u n j) (hP1_u n j)).1⟩ := by
          apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; rfl
        change (Hf 3).toPMap.toFun _ = _
        rw [hsub, map_sum]
        exact Finset.sum_congr rfl fun n _ => (hHf_sec n (u n j) (hP1_u n j)).2
    have heq_0 : (Hf 3).toPMap ⟨ballSectorCutoff k Ψ.1, hSk_Hf_op⟩ =
        ∑ n ∈ Finset.range (k + 1),
          sectorIncl n (dGammaSectorBounded n (transverseTruncEnergyCLM R₁ hR₁)
            (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n))) := by
      have hsub : (⟨ballSectorCutoff k Ψ.1, hSk_Hf_op⟩ : (Hf 3).toPMap.domain) =
          ∑ n ∈ Finset.range (k + 1), ⟨sectorIncl n (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)),
            (hHf_sec n _ (hP1_Ψ n)).1⟩ := by
        apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hSk_eq_sum
      change (Hf 3).toPMap.toFun _ = _
      rw [hsub, map_sum]
      exact Finset.sum_congr rfl fun n _ => (hHf_sec n _ (hP1_Ψ n)).2
    simp_rw [heq_j, heq_0]
    exact tendsto_finsetSum (Finset.range (k + 1)) fun n _ =>
      ((sectorIncl n).continuous.tendsto _).comp
        (((dGammaSectorBounded n (transverseTruncEnergyCLM R₁ hR₁)).continuous.tendsto _).comp (hu_lim n))
  have hΦ_Pf_lim : ∀ μ : Fin 3,
      Tendsto (fun j => (Pf 3 μ).toPMap ⟨Φ j, sharpFiberDomain_le_Pf μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩)
        atTop (𝓝 ((Pf 3 μ).toPMap ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Pf μ hSk_dom⟩)) := fun μ => by
    have heq_j : ∀ j, (Pf 3 μ).toPMap ⟨Φ j, sharpFiberDomain_le_Pf μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩ =
        ∑ n ∈ Finset.range (k + 1), sectorIncl n (dGammaSectorBounded n (transverseTruncMomCLM R₁ hR₁ μ) (u n j)) :=
      fun j => by
        have hsub : (⟨Φ j, sharpFiberDomain_le_Pf μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩ : (Pf 3 μ).toPMap.domain) =
            ∑ n ∈ Finset.range (k + 1), ⟨sectorIncl n (u n j), (hPf_sec μ n (u n j) (hP1_u n j)).1⟩ := by
          apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; rfl
        change (Pf 3 μ).toPMap.toFun _ = _
        rw [hsub, map_sum]
        exact Finset.sum_congr rfl fun n _ => (hPf_sec μ n (u n j) (hP1_u n j)).2
    have heq_0 : (Pf 3 μ).toPMap ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Pf μ hSk_dom⟩ =
        ∑ n ∈ Finset.range (k + 1),
          sectorIncl n (dGammaSectorBounded n (transverseTruncMomCLM R₁ hR₁ μ)
            (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n))) := by
      have hsub : (⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Pf μ hSk_dom⟩ : (Pf 3 μ).toPMap.domain) =
          ∑ n ∈ Finset.range (k + 1), ⟨sectorIncl n (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)),
            (hPf_sec μ n _ (hP1_Ψ n)).1⟩ := by
        apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hSk_eq_sum
      change (Pf 3 μ).toPMap.toFun _ = _
      rw [hsub, map_sum]
      exact Finset.sum_congr rfl fun n _ => (hPf_sec μ n _ (hP1_Ψ n)).2
    simp_rw [heq_j, heq_0]
    exact tendsto_finsetSum (Finset.range (k + 1)) fun n _ =>
      ((sectorIncl n).continuous.tendsto _).comp
        (((dGammaSectorBounded n (transverseTruncMomCLM R₁ hR₁ μ)).continuous.tendsto _).comp (hu_lim n))
  have hΦ_A_lim : ∀ μ : Fin 3,
      Tendsto (fun j => fieldOp (sharpCouplingVec hΛ μ)
            ⟨Φ j, sharpFiberDomain_le_fieldOpDomain hΛ μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩)
        atTop (𝓝 (fieldOp (sharpCouplingVec hΛ μ) ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ hSk_dom⟩)) :=
    fun μ => by
      have heq_j : ∀ j, fieldOp (sharpCouplingVec hΛ μ)
            ⟨Φ j, sharpFiberDomain_le_fieldOpDomain hΛ μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩ =
          ∑ n ∈ Finset.range (k + 1), fieldOp (sharpCouplingVec hΛ μ)
            ⟨sectorIncl n (u n j), finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := fun j => by
        have hsub : (⟨Φ j, sharpFiberDomain_le_fieldOpDomain hΛ μ (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩ :
            (fieldOp (sharpCouplingVec hΛ μ)).domain) =
            ∑ n ∈ Finset.range (k + 1),
              ⟨sectorIncl n (u n j), finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := by
          apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; rfl
        change (fieldOp (sharpCouplingVec hΛ μ)).toFun _ = _
        rw [hsub, map_sum]; rfl
      have heq_0 : fieldOp (sharpCouplingVec hΛ μ) ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ hSk_dom⟩ =
          ∑ n ∈ Finset.range (k + 1), fieldOp (sharpCouplingVec hΛ μ)
            ⟨sectorIncl n (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)),
              finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := by
        have hsub : (⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ hSk_dom⟩ :
            (fieldOp (sharpCouplingVec hΛ μ)).domain) =
            ∑ n ∈ Finset.range (k + 1),
              ⟨sectorIncl n (SymHilbert.map n (transverseBallProj (k : ℝ)) (Ψ.1 n)),
                finiteParticle_le_createDomain _ (sectorIncl_mem_finiteParticle n _)⟩ := by
          apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hSk_eq_sum
        change (fieldOp (sharpCouplingVec hΛ μ)).toFun _ = _
        rw [hsub, map_sum]; rfl
      simp_rw [heq_j, heq_0]
      exact tendsto_finsetSum (Finset.range (k + 1)) fun n _ =>
        tendsto_fieldOp_sectorIncl n tendsto_const_nhds (hu_lim n)
  refine ⟨Φ, hΦ_core, hΦ_lim, ?_⟩
  have hHf_eval : Tendsto (fun j => ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨Φ j, sharpFiberDomain_le_Hf_form (smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j))⟩)
      atTop (𝓝 (((Hf 3).form (Hf_bddBelow 3)).eval ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Hf_form hSk_dom⟩)) := by
    have h1 : Tendsto (fun j => (⟪Φ j, (Hf 3).toPMap ⟨Φ j, hΦ_Hf_dom j⟩⟫_ℂ).re) atTop
        (𝓝 ((⟪ballSectorCutoff k Ψ.1, (Hf 3).toPMap ⟨ballSectorCutoff k Ψ.1, hSk_Hf_op⟩⟫_ℂ).re)) :=
      (Complex.continuous_re.tendsto _).comp (Filter.Tendsto.inner (𝕜 := ℂ) hΦ_lim hΦ_Hf_lim)
    rw [← (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨ballSectorCutoff k Ψ.1, hSk_Hf_op⟩] at h1
    exact h1.congr fun j => ((Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨Φ j, hΦ_Hf_dom j⟩).symm
  have hvel_eval : ∀ μ : Fin 3,
      Tendsto (fun j => contVel hΛ e 0 μ ⟨Φ j, smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j)⟩)
        atTop (𝓝 (contVel hΛ e 0 μ ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩)) := fun μ => by
    have h0 : ((0 : Vec3) μ : ℂ) = 0 := by simp
    have hcomb := ((hΦ_Pf_lim μ).neg).sub ((hΦ_A_lim μ).const_smul (e : ℂ))
    have hlim_eq : -(Pf 3 μ).toPMap ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Pf μ hSk_dom⟩ -
        (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_fieldOpDomain hΛ μ hSk_dom⟩ =
        contVel hΛ e 0 μ ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩ := by
      change _ = ((0 : Vec3) μ : ℂ) • ballSectorCutoff k Ψ.1 - _ - _; rw [h0, zero_smul, zero_sub]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun j => ?_
    change -((Pf 3 μ).toPMap _) - (e : ℂ) • fieldOp (sharpCouplingVec hΛ μ) _ =
      ((0 : Vec3) μ : ℂ) • Φ j - _ - _
    rw [h0, zero_smul, zero_sub]
  have hsum_lim := hHf_eval.add ((tendsto_finsetSum Finset.univ fun μ _ => (hvel_eval μ).norm.pow 2).const_mul (2 * m)⁻¹)
  have hlim_val : (sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩ =
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨ballSectorCutoff k Ψ.1, sharpFiberDomain_le_Hf_form hSk_dom⟩ +
        (2 * m)⁻¹ * ∑ μ : Fin 3, ‖contVel hΛ e 0 μ ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩‖ ^ 2 :=
    sharpFiberForm_eval hΛ hm e 0 ⟨ballSectorCutoff k Ψ.1, hSk_dom⟩
  rw [hlim_val]
  exact hsum_lim.congr fun j => (sharpFiberForm_eval hΛ hm e 0 ⟨Φ j, smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j)⟩).symm

/-- **Part 4A (Form-Norm Density of `finiteParticleCore (smoothAnnulusSpace Λ)`)**:
every `Ψ ∈ sharpFiberDomain` can be approximated arbitrarily closely in both norm and
`sharpFiberForm hΛ hm e 0` energy by vectors `Φ ∈ finiteParticleCore (smoothAnnulusSpace Λ)`. -/
theorem sharpFiberForm_approx_smoothAnnulusCore {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (Ψ : sharpFiberDomain) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : FockSpace (TransversePhotonSpace 3)) (hΦ : Φ ∈ finiteParticleCore (smoothAnnulusSpace Λ)),
      |‖Φ‖ ^ 2 - ‖Ψ.1‖ ^ 2| < ε ∧
      |(sharpFiberForm hΛ hm e 0).eval ⟨Φ, smoothAnnulusCore_le_sharpFiberDomain Λ hΦ⟩ -
        (sharpFiberForm hΛ hm e 0).eval Ψ| < ε := by
  obtain ⟨hSk_dom, hSk_eval_lim⟩ := tendsto_sharpFiberForm_ballSectorCutoff hΛ hm e Ψ
  have hev_norm := ((ballSectorCutoff_tendsto Ψ.1).norm.pow 2).eventually
    (Metric.ball_mem_nhds (‖Ψ.1‖ ^ 2) (half_pos hε))
  have hev_eval := hSk_eval_lim.eventually
    (Metric.ball_mem_nhds ((sharpFiberForm hΛ hm e 0).eval Ψ) (half_pos hε))
  obtain ⟨k, hk_norm, hk_eval⟩ := (hev_norm.and hev_eval).exists
  rw [Real.dist_eq] at hk_norm hk_eval
  obtain ⟨Φ, hΦ_core, hΦ_lim, hΦ_eval_lim⟩ :=
    approx_ballSectorCutoff_by_smoothAnnulusCore hΛ hm e Ψ k (hSk_dom k)
  have hev1 := (hΦ_lim.norm.pow 2).eventually (Metric.ball_mem_nhds (‖ballSectorCutoff k Ψ.1‖ ^ 2) (half_pos hε))
  have hev2 := hΦ_eval_lim.eventually
    (Metric.ball_mem_nhds ((sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hSk_dom k⟩) (half_pos hε))
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  rw [Real.dist_eq] at hj1 hj2
  refine ⟨Φ j, hΦ_core j, ?_, ?_⟩
  · have htri := abs_add_le (‖Φ j‖ ^ 2 - ‖ballSectorCutoff k Ψ.1‖ ^ 2) (‖ballSectorCutoff k Ψ.1‖ ^ 2 - ‖Ψ.1‖ ^ 2)
    rw [sub_add_sub_cancel] at htri; linarith
  · have htri := abs_add_le
      ((sharpFiberForm hΛ hm e 0).eval ⟨Φ j, smoothAnnulusCore_le_sharpFiberDomain Λ (hΦ_core j)⟩ -
        (sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hSk_dom k⟩)
      ((sharpFiberForm hΛ hm e 0).eval ⟨ballSectorCutoff k Ψ.1, hSk_dom k⟩ - (sharpFiberForm hΛ hm e 0).eval Ψ)
    rw [sub_add_sub_cancel] at htri; linarith

/-! #### Part 4B: Fock Factorization `fockLowHighEquiv` and Exact Operator Intertwining -/

private lemma tmulHilbert_add_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x₁ x₂ : E) (y : F) :
    tmulHilbert (x₁ + x₂) y = tmulHilbert x₁ y + tmulHilbert x₂ y := by
  change ((TensorProduct.tmul ℂ (x₁ + x₂) y : TensorProduct ℂ E F) : HilbertTensor E F) = _
  rw [TensorProduct.add_tmul, UniformSpace.Completion.coe_add]; rfl

private lemma tmulHilbert_add_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y₁ y₂ : F) :
    tmulHilbert x (y₁ + y₂) = tmulHilbert x y₁ + tmulHilbert x y₂ := by
  change ((TensorProduct.tmul ℂ x (y₁ + y₂) : TensorProduct ℂ E F) : HilbertTensor E F) = _
  rw [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]; rfl

private lemma tmulHilbert_smul_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (x : E) (y : F) :
    tmulHilbert (c • x) y = c • tmulHilbert x y := by
  change ((TensorProduct.tmul ℂ (c • x) y : TensorProduct ℂ E F) : HilbertTensor E F) = _
  rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]; rfl

private lemma tmulHilbert_smul_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (c : ℂ) (y : F) :
    tmulHilbert x (c • y) = c • tmulHilbert x y := by
  change ((TensorProduct.tmul ℂ x (c • y) : TensorProduct ℂ E F) : HilbertTensor E F) = _
  rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]; rfl

private lemma tmulHilbert_zero_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (y : F) :
    tmulHilbert (0 : E) y = 0 := by
  change ((TensorProduct.tmul ℂ (0 : E) y : TensorProduct ℂ E F) : HilbertTensor E F) = 0
  rw [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero]

private lemma tmulHilbert_zero_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) :
    tmulHilbert x (0 : F) = 0 := by
  change ((TensorProduct.tmul ℂ x (0 : F) : TensorProduct ℂ E F) : HilbertTensor E F) = 0
  rw [TensorProduct.tmul_zero, UniformSpace.Completion.coe_zero]

private lemma tmulHilbert_sum_left {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : Finset ι) (f : ι → E) (y : F) :
    tmulHilbert (∑ i ∈ s, f i) y = ∑ i ∈ s, tmulHilbert (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tmulHilbert_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tmulHilbert_add_left, ih]

private lemma tmulHilbert_sum_right {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (s : Finset ι) (g : ι → F) :
    tmulHilbert x (∑ i ∈ s, g i) = ∑ i ∈ s, tmulHilbert x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tmulHilbert_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tmulHilbert_add_right, ih]

private lemma inner_expVec_sectorIncl_symTprod {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (f : ℌ) (n : ℕ) (x : Fin n → ℌ) :
    ⟪expVec f, sectorIncl n (SymHilbert.symTprod x)⟫_ℂ =
      ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) * ∏ i : Fin n, ⟪f, x i⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single n]
  · rw [sectorIncl_apply_same, expVec_apply, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      SymHilbert.symTprod, SymHilbert.inner_ofTensor_right, SymHilbert.toTensor_symPow,
      TensorPowerHilbert.inner_tprodH]
  · intro k hk
    rw [sectorIncl_apply_ne hk, inner_zero_right]

private lemma eq_of_inner_tmulHilbert_expVec {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    {z w : HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂)}
    (h : ∀ (u : ℌ₁) (v : ℌ₂),
      ⟪tmulHilbert (expVec u) (expVec v), z⟫_ℂ = ⟪tmulHilbert (expVec u) (expVec v), w⟫_ℂ) :
    z = w := by
  let g : HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) →L[ℂ] ℂ := innerSL ℂ (z - w)
  have hcl : IsClosed (LinearMap.ker g.toLinearMap : Set (HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))) :=
    isClosed_eq g.continuous continuous_const
  have hsub : (Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
        tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2)) :
        Set (HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))) ⊆
      (LinearMap.ker g.toLinearMap : Set (HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨p, rfl⟩
      change ⟪z - w, tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2)⟫_ℂ = 0
      rw [← inner_conj_symm, inner_sub_right, h (WithLp.ofLp p).1 (WithLp.ofLp p).2, sub_self, map_zero]
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  have hmem : z - w ∈ closure (Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
      tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2)) :
      Set (HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))) := by
    have htop : ((Submodule.span ℂ (Set.range fun p : WithLp 2 (ℌ₁ × ℌ₂) =>
        tmulHilbert (expVec (WithLp.ofLp p).1) (expVec (WithLp.ofLp p).2))).topologicalClosure :
        Set (HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂))) = Set.univ := by
      rw [dense_span_tmulHilbert_expVec]; rfl
    rw [Submodule.topologicalClosure_coe] at htop
    rw [htop]; trivial
  have h0 : ⟪z - w, z - w⟫_ℂ = 0 := hcl.closure_subset_iff.mpr hsub hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma fockProdEquiv_sectorIncl_append {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (p q : ℕ) (a : Fin p → ℌ₁) (b : Fin q → ℌ₂) :
    fockProdEquiv (sectorIncl (p + q) (SymHilbert.symTprod
      (Fin.append (fun i => WithLp.toLp 2 (a i, (0 : ℌ₂)))
        (fun j => WithLp.toLp 2 ((0 : ℌ₁), b j))))) =
      (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) •
        tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) (sectorIncl q (SymHilbert.symTprod b)) := by
  refine eq_of_inner_tmulHilbert_expVec fun u v => ?_
  rw [← fockProdEquiv_expVec u v, fockProdEquiv.inner_map_map, inner_expVec_sectorIncl_symTprod,
    Fin.prod_univ_add]
  have hp_prod : ∏ i : Fin p,
      ⟪WithLp.toLp 2 (u, v), Fin.append (fun i => WithLp.toLp 2 (a i, (0 : ℌ₂)))
        (fun j => WithLp.toLp 2 ((0 : ℌ₁), b j)) (Fin.castAdd q i)⟫_ℂ =
      ∏ i : Fin p, ⟪u, a i⟫_ℂ := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.append_left, WithLp.prod_inner_apply]
    simp
  have hq_prod : ∏ j : Fin q,
      ⟪WithLp.toLp 2 (u, v), Fin.append (fun i => WithLp.toLp 2 (a i, (0 : ℌ₂)))
        (fun j => WithLp.toLp 2 ((0 : ℌ₁), b j)) (Fin.natAdd p j)⟫_ℂ =
      ∏ j : Fin q, ⟪v, b j⟫_ℂ := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.append_right, WithLp.prod_inner_apply]
    simp
  rw [hp_prod, hq_prod, fockProdEquiv_expVec, inner_smul_right, inner_tmulHilbert,
    inner_expVec_sectorIncl_symTprod, inner_expVec_sectorIncl_symTprod]
  have hsqrt : (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) *
      ((Real.sqrt (Nat.factorial p) : ℂ)⁻¹) * ((Real.sqrt (Nat.factorial q) : ℂ)⁻¹) =
      ((Real.sqrt (Nat.factorial (p + q)) : ℂ)⁻¹) := by
    have hp0 : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hq0 : (0 : ℝ) < Nat.factorial q := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hpq0 : (0 : ℝ) < Nat.factorial (p + q) := Nat.cast_pos.mpr (Nat.factorial_pos (p + q))
    rw [Real.sqrt_div (mul_nonneg hp0.le hq0.le), Real.sqrt_mul hp0.le]
    push_cast
    have hsp : (Real.sqrt (Nat.factorial p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp0).ne'
    have hsq : (Real.sqrt (Nat.factorial q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
    have hspq : (Real.sqrt (Nat.factorial (p + q)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpq0).ne'
    field_simp [hsp, hsq, hspq]
  calc ((Real.sqrt (Nat.factorial (p + q)) : ℂ)⁻¹) * ((∏ i : Fin p, ⟪u, a i⟫_ℂ) * ∏ j : Fin q, ⟪v, b j⟫_ℂ)
      = ((Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) *
          ((Real.sqrt (Nat.factorial p) : ℂ)⁻¹) * ((Real.sqrt (Nat.factorial q) : ℂ)⁻¹)) *
          ((∏ i : Fin p, ⟪u, a i⟫_ℂ) * ∏ j : Fin q, ⟪v, b j⟫_ℂ) := by rw [hsqrt]
    _ = _ := by ring

private lemma fockProdEquiv_create_inl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (u : ℌ₁) (φ : createDomain u) (χ : FockSpace ℌ₂)
    (hΨ : fockProdEquiv.symm (tmulHilbert φ.1 χ) ∈ createDomain (WithLp.toLp 2 (u, (0 : ℌ₂)))) :
    fockProdEquiv (create (WithLp.toLp 2 (u, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩) =
      tmulHilbert (create u φ) χ := by
  let u' : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (u, (0 : ℌ₂))
  refine eq_of_inner_tmulHilbert_expVec fun v₁ v₂ => ?_
  have hlhs : ⟪tmulHilbert (expVec v₁) (expVec v₂),
      fockProdEquiv (create u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩)⟫_ℂ =
      ⟪expVec (WithLp.toLp 2 (v₁, v₂)), create u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩⟫_ℂ := by
    rw [← fockProdEquiv_expVec v₁ v₂, fockProdEquiv.inner_map_map]
  have h1 : ⟪expVec (WithLp.toLp 2 (v₁, v₂)), create u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩⟫_ℂ =
      ⟪annihilate u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩,
        fockProdEquiv.symm (tmulHilbert φ.1 χ)⟫_ℂ := by
    have hcr := inner_create_eq_inner_annihilate u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩
      ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩
    calc ⟪expVec (WithLp.toLp 2 (v₁, v₂)), create u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩⟫_ℂ
        = starRingEnd ℂ ⟪create u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩, expVec (WithLp.toLp 2 (v₁, v₂))⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪fockProdEquiv.symm (tmulHilbert φ.1 χ),
            annihilate u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩⟫_ℂ :=
          congrArg (starRingEnd ℂ) hcr
      _ = ⟪annihilate u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩,
            fockProdEquiv.symm (tmulHilbert φ.1 χ)⟫_ℂ := inner_conj_symm _ _
  have h2 : ⟪u', WithLp.toLp 2 (v₁, v₂)⟫_ℂ = ⟪u, v₁⟫_ℂ := by
    dsimp only [u']; rw [WithLp.prod_inner_apply]; simp
  have h3 : starRingEnd ℂ ⟪u, v₁⟫_ℂ * ⟪expVec v₁, φ.1⟫_ℂ = ⟪expVec v₁, create u φ⟫_ℂ := by
    have hcr := inner_create_eq_inner_annihilate u φ ⟨expVec v₁, expVec_mem_createDomain _ _⟩
    calc starRingEnd ℂ ⟪u, v₁⟫_ℂ * ⟪expVec v₁, φ.1⟫_ℂ
        = ⟪⟪u, v₁⟫_ℂ • expVec v₁, φ.1⟫_ℂ := (inner_smul_left _ _ _).symm
      _ = ⟪annihilate u ⟨expVec v₁, expVec_mem_createDomain _ _⟩, φ.1⟫_ℂ := by rw [← annihilate_expVec u v₁]
      _ = starRingEnd ℂ ⟪φ.1, annihilate u ⟨expVec v₁, expVec_mem_createDomain _ _⟩⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪create u φ, expVec v₁⟫_ℂ := (congrArg (starRingEnd ℂ) hcr).symm
      _ = ⟪expVec v₁, create u φ⟫_ℂ := inner_conj_symm _ _
  rw [hlhs, h1, annihilate_expVec, h2, inner_smul_left, ← fockProdEquiv.inner_map_map,
    fockProdEquiv_expVec, LinearIsometryEquiv.apply_symm_apply, inner_tmulHilbert,
    inner_tmulHilbert, ← mul_assoc, h3]

private lemma fockProdEquiv_annihilate_inl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (u : ℌ₁) (φ : createDomain u) (χ : FockSpace ℌ₂)
    (hΨ : fockProdEquiv.symm (tmulHilbert φ.1 χ) ∈ createDomain (WithLp.toLp 2 (u, (0 : ℌ₂)))) :
    fockProdEquiv (annihilate (WithLp.toLp 2 (u, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩) =
      tmulHilbert (annihilate u φ) χ := by
  let u' : WithLp 2 (ℌ₁ × ℌ₂) := WithLp.toLp 2 (u, (0 : ℌ₂))
  refine eq_of_inner_tmulHilbert_expVec fun v₁ v₂ => ?_
  have hlhs : ⟪tmulHilbert (expVec v₁) (expVec v₂),
      fockProdEquiv (annihilate u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩)⟫_ℂ =
      ⟪expVec (WithLp.toLp 2 (v₁, v₂)), annihilate u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩⟫_ℂ := by
    rw [← fockProdEquiv_expVec v₁ v₂, fockProdEquiv.inner_map_map]
  have h1 : ⟪expVec (WithLp.toLp 2 (v₁, v₂)), annihilate u' ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩⟫_ℂ =
      ⟪create u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩,
        fockProdEquiv.symm (tmulHilbert φ.1 χ)⟫_ℂ :=
    (inner_create_eq_inner_annihilate u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩
      ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩).symm
  have hexp_eq : fockProdEquiv.symm (tmulHilbert (expVec v₁) (expVec v₂)) = expVec (WithLp.toLp 2 (v₁, v₂)) := by
    rw [← fockProdEquiv_expVec v₁ v₂, LinearIsometryEquiv.symm_apply_apply]
  have hcr : fockProdEquiv (create u' ⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩) =
      tmulHilbert (create u ⟨expVec v₁, expVec_mem_createDomain _ _⟩) (expVec v₂) := by
    have hmem : fockProdEquiv.symm (tmulHilbert (expVec v₁) (expVec v₂)) ∈ createDomain u' := by
      rw [hexp_eq]; exact expVec_mem_createDomain _ _
    have hsub : (⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩ : createDomain u') =
        ⟨fockProdEquiv.symm (tmulHilbert (expVec v₁) (expVec v₂)), hmem⟩ := Subtype.ext hexp_eq.symm
    change fockProdEquiv (create u' (⟨expVec (WithLp.toLp 2 (v₁, v₂)), expVec_mem_createDomain _ _⟩ : createDomain u')) = _
    rw [hsub]
    exact fockProdEquiv_create_inl u ⟨expVec v₁, expVec_mem_createDomain _ _⟩ (expVec v₂) hmem
  have h2 : ⟪create u ⟨expVec v₁, expVec_mem_createDomain _ _⟩, φ.1⟫_ℂ = ⟪expVec v₁, annihilate u φ⟫_ℂ :=
    inner_create_eq_inner_annihilate u ⟨expVec v₁, expVec_mem_createDomain _ _⟩ φ
  rw [hlhs, h1, ← fockProdEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hcr,
    inner_tmulHilbert, h2, inner_tmulHilbert]

private lemma fockProdEquiv_fieldOp_inl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (u : ℌ₁) (φ : createDomain u) (χ : FockSpace ℌ₂)
    (hΨ : fockProdEquiv.symm (tmulHilbert φ.1 χ) ∈ createDomain (WithLp.toLp 2 (u, (0 : ℌ₂)))) :
    fockProdEquiv (fieldOp (WithLp.toLp 2 (u, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩) =
      tmulHilbert (fieldOp u φ) χ := by
  have hc := fockProdEquiv_create_inl u φ χ hΨ
  have ha := fockProdEquiv_annihilate_inl u φ χ hΨ
  change fockProdEquiv (create (WithLp.toLp 2 (u, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩ +
      annihilate (WithLp.toLp 2 (u, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert φ.1 χ), hΨ⟩) =
    tmulHilbert (create u φ + annihilate u φ) χ
  rw [map_add, hc, ha, tmulHilbert_add_left]

private lemma secondQuantUnitary_sectorIncl {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (n : ℕ) (u : SymHilbert n ℌ₁) :
    secondQuantUnitary U (sectorIncl n u) = sectorIncl n (SymHilbert.mapUnitary n U u) := by
  apply lp.ext; funext k
  rw [secondQuantUnitary_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · rw [sectorIncl_apply_ne hkn, sectorIncl_apply_ne hkn, map_zero]

private abbrev LowPhotonSpace (Λ : ℝ) : Submodule ℂ (TransversePhotonSpace 3) :=
  LinearMap.ker ((ContinuousLinearMap.id ℂ (TransversePhotonSpace 3) - transverseUVProj Λ).toLinearMap)

private abbrev HighPhotonSpace (Λ : ℝ) : Submodule ℂ (TransversePhotonSpace 3) :=
  LinearMap.ker (transverseUVProj Λ).toLinearMap

private lemma isClosed_lowPhotonSpace (Λ : ℝ) : IsClosed (LowPhotonSpace Λ : Set (TransversePhotonSpace 3)) :=
  isClosed_eq (ContinuousLinearMap.id ℂ _ - transverseUVProj Λ).continuous continuous_const

private lemma isClosed_highPhotonSpace (Λ : ℝ) : IsClosed (HighPhotonSpace Λ : Set (TransversePhotonSpace 3)) :=
  isClosed_eq (transverseUVProj Λ).continuous continuous_const

private lemma mem_lowPhotonSpace_iff (Λ : ℝ) (f : TransversePhotonSpace 3) :
    f ∈ LowPhotonSpace Λ ↔ transverseUVProj Λ f = f := by
  change f - transverseUVProj Λ f = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

private lemma mem_highPhotonSpace_iff (Λ : ℝ) (f : TransversePhotonSpace 3) :
    f ∈ HighPhotonSpace Λ ↔ transverseUVProj Λ f = 0 := Iff.rfl

private lemma inner_lowPhotonSpace_highPhotonSpace (Λ : ℝ) (u : LowPhotonSpace Λ) (v : HighPhotonSpace Λ) :
    ⟪u.1, v.1⟫_ℂ = 0 := by
  have hu : transverseUVProj Λ u.1 = u.1 := (mem_lowPhotonSpace_iff Λ u.1).mp u.2
  have hv : transverseUVProj Λ v.1 = 0 := (mem_highPhotonSpace_iff Λ v.1).mp v.2
  have hadj : ContinuousLinearMap.adjoint (transverseUVProj Λ) = transverseUVProj Λ :=
    transverseUVProj_isSelfAdjoint Λ
  rw [← hu, ← ContinuousLinearMap.adjoint_inner_right (transverseUVProj Λ), hadj, hv, inner_zero_right]

private def lowProj (Λ : ℝ) : TransversePhotonSpace 3 →L[ℂ] LowPhotonSpace Λ :=
  (transverseUVProj Λ).codRestrict (LowPhotonSpace Λ) fun f => by
    rw [mem_lowPhotonSpace_iff]
    exact congrArg (fun L => L f) (transverseIndicatorCLM_idem _ _)

private def highProj (Λ : ℝ) : TransversePhotonSpace 3 →L[ℂ] HighPhotonSpace Λ :=
  (ContinuousLinearMap.id ℂ _ - transverseUVProj Λ).codRestrict (HighPhotonSpace Λ) fun f => by
    rw [mem_highPhotonSpace_iff]
    change transverseUVProj Λ (f - transverseUVProj Λ f) = 0
    rw [map_sub, show transverseUVProj Λ (transverseUVProj Λ f) = transverseUVProj Λ f from
      congrArg (fun L => L f) (transverseIndicatorCLM_idem _ _), sub_self]

private lemma norm_lowProj_le (Λ : ℝ) : ‖lowProj Λ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  change ‖transverseUVProj Λ f‖ ≤ ‖f‖
  exact ((transverseUVProj Λ).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_transverseUVProj_le Λ))

private lemma norm_highProj_le (Λ : ℝ) : ‖highProj Λ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  have horth : ⟪(lowProj Λ f).1, (highProj Λ f).1⟫_ℂ = 0 :=
    inner_lowPhotonSpace_highPhotonSpace Λ (lowProj Λ f) (highProj Λ f)
  have hsum : f = (lowProj Λ f).1 + (highProj Λ f).1 := by
    change f = transverseUVProj Λ f + (f - transverseUVProj Λ f); abel
  have hsq : ‖f‖ ^ 2 = ‖(lowProj Λ f).1‖ ^ 2 + ‖(highProj Λ f).1‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.re_to_complex, Complex.zero_re]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖(highProj Λ f).1‖ ^ 2 ≤ ‖f‖ ^ 2
    linarith [sq_nonneg ‖(lowProj Λ f).1‖])

private def lowHighEquiv (Λ : ℝ) :
    TransversePhotonSpace 3 ≃ₗᵢ[ℂ] WithLp 2 (LowPhotonSpace Λ × HighPhotonSpace Λ) where
  toFun f := WithLp.toLp 2 (lowProj Λ f, highProj Λ f)
  invFun p := (WithLp.ofLp p).1.1 + (WithLp.ofLp p).2.1
  left_inv f := by
    change transverseUVProj Λ f + (f - transverseUVProj Λ f) = f; abel
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · apply Subtype.ext
      change transverseUVProj Λ ((WithLp.ofLp p).1.1 + (WithLp.ofLp p).2.1) = (WithLp.ofLp p).1.1
      rw [map_add, (mem_lowPhotonSpace_iff Λ _).mp (WithLp.ofLp p).1.2,
        (mem_highPhotonSpace_iff Λ _).mp (WithLp.ofLp p).2.2, add_zero]
    · apply Subtype.ext
      change ((WithLp.ofLp p).1.1 + (WithLp.ofLp p).2.1) -
          transverseUVProj Λ ((WithLp.ofLp p).1.1 + (WithLp.ofLp p).2.1) = (WithLp.ofLp p).2.1
      rw [map_add, (mem_lowPhotonSpace_iff Λ _).mp (WithLp.ofLp p).1.2,
        (mem_highPhotonSpace_iff Λ _).mp (WithLp.ofLp p).2.2, add_zero, add_sub_cancel_left]
  map_add' f g := by
    apply WithLp.ofLp_injective 2; simp [map_add]
  map_smul' c f := by
    apply WithLp.ofLp_injective 2; simp [map_smul]
  norm_map' f := by
    have horth : ⟪(lowProj Λ f).1, (highProj Λ f).1⟫_ℂ = 0 :=
      inner_lowPhotonSpace_highPhotonSpace Λ (lowProj Λ f) (highProj Λ f)
    have hsum : f = (lowProj Λ f).1 + (highProj Λ f).1 := by
      change f = transverseUVProj Λ f + (f - transverseUVProj Λ f); abel
    have hsq : ‖WithLp.toLp 2 (lowProj Λ f, highProj Λ f)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      conv_rhs => rw [hsum]
      rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.re_to_complex, Complex.zero_re]
      change ‖(lowProj Λ f).1‖ ^ 2 + ‖(highProj Λ f).1‖ ^ 2 = _
      ring
    change ‖WithLp.toLp 2 (lowProj Λ f, highProj Λ f)‖ = ‖f‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (lowProj Λ f, highProj Λ f)), norm_nonneg f]

private def fockLowHighEquiv (Λ : ℝ) :
    FockSpace (TransversePhotonSpace 3) ≃ₗᵢ[ℂ]
      HilbertTensor (FockSpace (LowPhotonSpace Λ)) (FockSpace (HighPhotonSpace Λ)) :=
  (secondQuantUnitary (lowHighEquiv Λ)).trans fockProdEquiv

private def fockLowIncl (Λ : ℝ) : FockSpace (LowPhotonSpace Λ) →ₗᵢ[ℂ] FockSpace (TransversePhotonSpace 3) :=
  secondQuantIsometry (LowPhotonSpace Λ).subtypeₗᵢ

private def fockHighIncl (Λ : ℝ) : FockSpace (HighPhotonSpace Λ) →ₗᵢ[ℂ] FockSpace (TransversePhotonSpace 3) :=
  secondQuantIsometry (HighPhotonSpace Λ).subtypeₗᵢ

private def fockLowProj (Λ : ℝ) : FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (LowPhotonSpace Λ) :=
  secondQuantContraction (lowProj Λ) (norm_lowProj_le Λ)

private def fockHighProj (Λ : ℝ) : FockSpace (TransversePhotonSpace 3) →L[ℂ] FockSpace (HighPhotonSpace Λ) :=
  secondQuantContraction (highProj Λ) (norm_highProj_le Λ)

private lemma fockLowProj_fockLowIncl (Λ : ℝ) (φ : FockSpace (LowPhotonSpace Λ)) :
    fockLowProj Λ (fockLowIncl Λ φ) = φ := by
  apply lp.ext; funext n
  dsimp only [fockLowProj, fockLowIncl]
  rw [secondQuantContraction_apply, secondQuantIsometry_apply]
  change SymHilbert.map n (lowProj Λ) (SymHilbert.map n (LowPhotonSpace Λ).subtypeₗᵢ.toContinuousLinearMap (φ n)) = φ n
  rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
  have hid : (lowProj Λ).comp (LowPhotonSpace Λ).subtypeₗᵢ.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (LowPhotonSpace Λ) := by
    ext1 u; apply Subtype.ext; exact (mem_lowPhotonSpace_iff Λ u.1).mp u.2
  rw [hid, SymHilbert.map_id, ContinuousLinearMap.id_apply]

private lemma fockHighProj_fockHighIncl (Λ : ℝ) (χ : FockSpace (HighPhotonSpace Λ)) :
    fockHighProj Λ (fockHighIncl Λ χ) = χ := by
  apply lp.ext; funext n
  dsimp only [fockHighProj, fockHighIncl]
  rw [secondQuantContraction_apply, secondQuantIsometry_apply]
  change SymHilbert.map n (highProj Λ) (SymHilbert.map n (HighPhotonSpace Λ).subtypeₗᵢ.toContinuousLinearMap (χ n)) = χ n
  rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp]
  have hid : (highProj Λ).comp (HighPhotonSpace Λ).subtypeₗᵢ.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (HighPhotonSpace Λ) := by
    ext1 v; apply Subtype.ext
    change v.1 - transverseUVProj Λ v.1 = v.1
    rw [(mem_highPhotonSpace_iff Λ v.1).mp v.2, sub_zero]
  rw [hid, SymHilbert.map_id, ContinuousLinearMap.id_apply]

private lemma fockLowHighEquiv_sectorIncl_append (Λ : ℝ) (p q : ℕ)
    (a : Fin p → LowPhotonSpace Λ) (b : Fin q → HighPhotonSpace Λ) :
    fockLowHighEquiv Λ (sectorIncl (p + q) (SymHilbert.symTprod
      (Fin.append (fun i => (a i).1) (fun j => (b j).1)))) =
      (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) •
        tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) (sectorIncl q (SymHilbert.symTprod b)) := by
  dsimp only [fockLowHighEquiv, LinearIsometryEquiv.trans_apply]
  rw [secondQuantUnitary_sectorIncl]
  have hmap : SymHilbert.mapUnitary (p + q) (lowHighEquiv Λ)
        (SymHilbert.symTprod (Fin.append (fun i => (a i).1) (fun j => (b j).1))) =
      SymHilbert.symTprod (Fin.append (fun i => WithLp.toLp 2 (a i, (0 : HighPhotonSpace Λ)))
        (fun j => WithLp.toLp 2 ((0 : LowPhotonSpace Λ), b j))) := by
    change SymHilbert.map (p + q) (lowHighEquiv Λ).toLinearIsometry.toContinuousLinearMap _ = _
    rw [SymHilbert.map_symTprod]
    congr 1; funext r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · rw [Fin.append_left, Fin.append_left]
      apply WithLp.ofLp_injective 2; ext1
      · apply Subtype.ext; exact (mem_lowPhotonSpace_iff Λ (a i).1).mp (a i).2
      · apply Subtype.ext; change (a i).1 - transverseUVProj Λ (a i).1 = 0
        rw [(mem_lowPhotonSpace_iff Λ (a i).1).mp (a i).2, sub_self]
    · rw [Fin.append_right, Fin.append_right]
      apply WithLp.ofLp_injective 2; ext1
      · apply Subtype.ext; exact (mem_highPhotonSpace_iff Λ (b j).1).mp (b j).2
      · apply Subtype.ext; change (b j).1 - transverseUVProj Λ (b j).1 = (b j).1
        rw [(mem_highPhotonSpace_iff Λ (b j).1).mp (b j).2, sub_zero]
  rw [hmap]
  exact fockProdEquiv_sectorIncl_append p q a b

private lemma fockLowHighEquiv_symm_tmul_gen (Λ : ℝ) (p q : ℕ)
    (a : Fin p → LowPhotonSpace Λ) (b : Fin q → HighPhotonSpace Λ) :
    (fockLowHighEquiv Λ).symm
        (tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) (sectorIncl q (SymHilbert.symTprod b))) =
      ((Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ)⁻¹) •
        sectorIncl (p + q) (SymHilbert.symTprod
          (Fin.append (fun i => (a i).1) (fun j => (b j).1))) := by
  have hne : (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne'
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (Nat.cast_pos.mpr (Nat.factorial_pos q)))
      (Nat.cast_pos.mpr (Nat.factorial_pos (p + q)))
  apply (fockLowHighEquiv Λ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, fockLowHighEquiv_sectorIncl_append,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma update_fin_append_castAdd {α : Type*} {p q : ℕ} (a : Fin p → α) (b : Fin q → α)
    (i : Fin p) (v : α) :
    Function.update (Fin.append a b) (Fin.castAdd q i) v = Fin.append (Function.update a i v) b := by
  funext r
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) r
  · rw [Fin.append_left]
    by_cases h : i' = i
    · subst h; simp
    · have hne : Fin.castAdd q i' ≠ Fin.castAdd q i := fun heq => h (Fin.castAdd_injective p q heq)
      simp [h, hne]
  · rw [Fin.append_right]
    have hne : Fin.natAdd p j' ≠ Fin.castAdd q i := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp [hne]

private lemma update_fin_append_natAdd {α : Type*} {p q : ℕ} (a : Fin p → α) (b : Fin q → α)
    (j : Fin q) (w : α) :
    Function.update (Fin.append a b) (Fin.natAdd p j) w = Fin.append a (Function.update b j w) := by
  funext r
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) r
  · rw [Fin.append_left]
    have hne : Fin.castAdd q i' ≠ Fin.natAdd p j := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [hne]
  · rw [Fin.append_right]
    by_cases h : j' = j
    · subst h; simp
    · have hne : Fin.natAdd p j' ≠ Fin.natAdd p j := fun heq =>
        h (Fin.ext (by have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega))
      simp [h, hne]

private lemma fockLowHighEquiv_symm_tmul_mem_finiteParticle (Λ : ℝ)
    {D_low : Submodule ℂ (LowPhotonSpace Λ)} {D_high : Submodule ℂ (HighPhotonSpace Λ)}
    {φ : FockSpace (LowPhotonSpace Λ)} (hφ : φ ∈ finiteParticleCore D_low)
    {χ : FockSpace (HighPhotonSpace Λ)} (hχ : χ ∈ finiteParticleCore D_high) :
    (fockLowHighEquiv Λ).symm (tmulHilbert φ χ) ∈ finiteParticle (TransversePhotonSpace 3) := by
  refine finiteParticleCore_induction (D := D_low)
    (fun u => (fockLowHighEquiv Λ).symm (tmulHilbert u χ) ∈ finiteParticle (TransversePhotonSpace 3))
    ?_ ?_ ?_ ?_ hφ
  · intro p a _
    refine finiteParticleCore_induction (D := D_high)
      (fun v => (fockLowHighEquiv Λ).symm (tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) v) ∈
        finiteParticle (TransversePhotonSpace 3)) ?_ ?_ ?_ ?_ hχ
    · intro q b _
      rw [fockLowHighEquiv_symm_tmul_gen]
      exact Submodule.smul_mem _ _ (sectorIncl_mem_finiteParticle (p + q) _)
    · rw [tmulHilbert_zero_right, map_zero]; exact Submodule.zero_mem _
    · intro v₁ v₂ _ _ h1 h2; rw [tmulHilbert_add_right, map_add]; exact Submodule.add_mem _ h1 h2
    · intro c v₁ _ h1; rw [tmulHilbert_smul_right, map_smul]; exact Submodule.smul_mem _ c h1
  · rw [tmulHilbert_zero_left, map_zero]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ h1 h2; rw [tmulHilbert_add_left, map_add]; exact Submodule.add_mem _ h1 h2
  · intro c u₁ _ h1; rw [tmulHilbert_smul_left, map_smul]; exact Submodule.smul_mem _ c h1

/-- Generic Fock-splitting intertwining of `dGamma T` on pure symmetric tensor generators,
abstracted over arbitrary Hilbert spaces `ℌ ≃ₗᵢ ℌ₁ ×₂ ℌ₂` to keep type-checking fast. -/
private lemma fockSplit_dGamma_tmul_gen {ℌ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (e : ℌ ≃ₗᵢ[ℂ] WithLp 2 (ℌ₁ × ℌ₂))
    (ι₁ : ℌ₁ →ₗᵢ[ℂ] ℌ) (ι₂ : ℌ₂ →ₗᵢ[ℂ] ℌ)
    (π₁ : ℌ →L[ℂ] ℌ₁) (hπ₁ : ‖π₁‖ ≤ 1)
    (π₂ : ℌ →L[ℂ] ℌ₂) (hπ₂ : ‖π₂‖ ≤ 1)
    (he₁ : ∀ u, e (ι₁ u) = WithLp.toLp 2 (u, (0 : ℌ₂)))
    (he₂ : ∀ v, e (ι₂ v) = WithLp.toLp 2 ((0 : ℌ₁), v))
    (hπ₁_ι₁ : ∀ u, π₁ (ι₁ u) = u) (hπ₂_ι₂ : ∀ v, π₂ (ι₂ v) = v)
    (T : SelfAdjointOperator ℌ)
    {D₁ : Submodule ℂ ℌ₁} {D₂ : Submodule ℂ ℌ₂}
    (hT₁ : ∀ u ∈ D₁, ∃ (h : ι₁ u ∈ T.toPMap.domain) (u' : ℌ₁), T.toPMap ⟨ι₁ u, h⟩ = ι₁ u')
    (hT₂ : ∀ v ∈ D₂, ∃ (h : ι₂ v ∈ T.toPMap.domain) (v' : ℌ₂), T.toPMap ⟨ι₂ v, h⟩ = ι₂ v')
    {p q : ℕ} {a : Fin p → ℌ₁} (ha : ∀ i, a i ∈ D₁)
    {b : Fin q → ℌ₂} (hb : ∀ j, b j ∈ D₂) :
    let U := (secondQuantUnitary e).trans fockProdEquiv
    let φ := sectorIncl p (SymHilbert.symTprod a)
    let χ := sectorIncl q (SymHilbert.symTprod b)
    ∃ (hΨ : U.symm (tmulHilbert φ χ) ∈ (dGamma T).toPMap.domain)
      (hφ_dom : secondQuantIsometry ι₁ φ ∈ (dGamma T).toPMap.domain)
      (hχ_dom : secondQuantIsometry ι₂ χ ∈ (dGamma T).toPMap.domain),
      secondQuantIsometry ι₁ (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩ ∧
      secondQuantIsometry ι₂ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩ ∧
      U ((dGamma T).toPMap ⟨U.symm (tmulHilbert φ χ), hΨ⟩) =
        tmulHilbert (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) χ +
          tmulHilbert φ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) := by
  intro U φ χ
  let c : ℂ := (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (Nat.cast_pos.mpr (Nat.factorial_pos q)))
        (Nat.cast_pos.mpr (Nat.factorial_pos (p + q))))).ne'
  have hU_append : ∀ (a' : Fin p → ℌ₁) (b' : Fin q → ℌ₂),
      U (sectorIncl (p + q) (SymHilbert.symTprod (Fin.append (fun i => ι₁ (a' i)) (fun j => ι₂ (b' j))))) =
        c • tmulHilbert (sectorIncl p (SymHilbert.symTprod a')) (sectorIncl q (SymHilbert.symTprod b')) := fun a' b' => by
    dsimp only [U, LinearIsometryEquiv.trans_apply]
    rw [secondQuantUnitary_sectorIncl]
    have hmap : SymHilbert.mapUnitary (p + q) e
          (SymHilbert.symTprod (Fin.append (fun i => ι₁ (a' i)) (fun j => ι₂ (b' j)))) =
        SymHilbert.symTprod (Fin.append (fun i => WithLp.toLp 2 (a' i, (0 : ℌ₂)))
          (fun j => WithLp.toLp 2 ((0 : ℌ₁), b' j))) := by
      change SymHilbert.map (p + q) e.toLinearIsometry.toContinuousLinearMap _ = _
      rw [SymHilbert.map_symTprod]; congr 1; funext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · rw [Fin.append_left, Fin.append_left]; exact he₁ (a' i)
      · rw [Fin.append_right, Fin.append_right]; exact he₂ (b' j)
    rw [hmap]
    exact fockProdEquiv_sectorIncl_append p q a' b'
  have hU_symm_gen : U.symm (tmulHilbert φ χ) =
      c⁻¹ • sectorIncl (p + q) (SymHilbert.symTprod (Fin.append (fun i => ι₁ (a i)) (fun j => ι₂ (b j)))) := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hU_append, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  choose ha_dom a' ha_eq using fun i => hT₁ (a i) (ha i)
  choose hb_dom b' hb_eq using fun j => hT₂ (b j) (hb j)
  let aT : Fin p → T.toPMap.domain := fun i => ⟨ι₁ (a i), ha_dom i⟩
  let bT : Fin q → T.toPMap.domain := fun j => ⟨ι₂ (b j), hb_dom j⟩
  let abT : Fin (p + q) → T.toPMap.domain := Fin.append aT bT
  have hab_eq : (fun r => (abT r : ℌ)) = Fin.append (fun i => ι₁ (a i)) (fun j => ι₂ (b j)) := by
    funext r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r <;> simp [abT, aT, bT]
  have hΨ_gen : sectorIncl (p + q) (SymHilbert.symTprod (fun r => (abT r : ℌ))) ∈ (dGamma T).toPMap.domain :=
    sectorIncl_mem_dGamma T (p + q) ((dGammaSectorPre_le_dGammaSector (p + q) T).1 (symTprod_mem_symCore abT))
  have hΨ : U.symm (tmulHilbert φ χ) ∈ (dGamma T).toPMap.domain := by
    rw [hU_symm_gen, ← hab_eq]; exact Submodule.smul_mem _ c⁻¹ hΨ_gen
  have hφ_eq : secondQuantIsometry ι₁ φ = sectorIncl p (SymHilbert.symTprod (fun i => (aT i : ℌ))) := by
    dsimp only [φ, aT]; rw [secondQuantIsometry_sectorIncl]; congr 1
    exact SymHilbert.map_symTprod p ι₁.toContinuousLinearMap a
  have hχ_eq : secondQuantIsometry ι₂ χ = sectorIncl q (SymHilbert.symTprod (fun j => (bT j : ℌ))) := by
    dsimp only [χ, bT]; rw [secondQuantIsometry_sectorIncl]; congr 1
    exact SymHilbert.map_symTprod q ι₂.toContinuousLinearMap b
  have hφ_dom : secondQuantIsometry ι₁ φ ∈ (dGamma T).toPMap.domain := by
    rw [hφ_eq]; exact sectorIncl_mem_dGamma T p ((dGammaSectorPre_le_dGammaSector p T).1 (symTprod_mem_symCore aT))
  have hχ_dom : secondQuantIsometry ι₂ χ ∈ (dGamma T).toPMap.domain := by
    rw [hχ_eq]; exact sectorIncl_mem_dGamma T q ((dGammaSectorPre_le_dGammaSector q T).1 (symTprod_mem_symCore bT))
  have hdφ : (dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩ =
      sectorIncl p (∑ i : Fin p, SymHilbert.symTprod (Function.update (fun r => ι₁ (a r)) i (ι₁ (a' i)))) := by
    have hsub : (⟨secondQuantIsometry ι₁ φ, hφ_dom⟩ : (dGamma T).toPMap.domain) =
        ⟨sectorIncl p (SymHilbert.symTprod (fun i => (aT i : ℌ))),
          sectorIncl_mem_dGamma T p ((dGammaSectorPre_le_dGammaSector p T).1 (symTprod_mem_symCore aT))⟩ :=
      Subtype.ext hφ_eq
    rw [hsub, dGamma_sectorIncl_symTprod T p aT]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext r; by_cases hri : r = i
    · subst hri; simp only [Function.update_self]; exact ha_eq r
    · simp [hri, aT]
  have hdχ : (dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩ =
      sectorIncl q (∑ j : Fin q, SymHilbert.symTprod (Function.update (fun r => ι₂ (b r)) j (ι₂ (b' j)))) := by
    have hsub : (⟨secondQuantIsometry ι₂ χ, hχ_dom⟩ : (dGamma T).toPMap.domain) =
        ⟨sectorIncl q (SymHilbert.symTprod (fun j => (bT j : ℌ))),
          sectorIncl_mem_dGamma T q ((dGammaSectorPre_le_dGammaSector q T).1 (symTprod_mem_symCore bT))⟩ :=
      Subtype.ext hχ_eq
    rw [hsub, dGamma_sectorIncl_symTprod T q bT]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext r; by_cases hrj : r = j
    · subst hrj; simp only [Function.update_self]; exact hb_eq r
    · simp [hrj, bT]
  have hlow_proj : secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩) =
      ∑ i : Fin p, sectorIncl p (SymHilbert.symTprod (Function.update a i (a' i))) := by
    rw [hdφ, secondQuantContraction_sectorIncl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; rw [SymHilbert.map_symTprod]; congr 1; funext r
    by_cases hri : r = i
    · subst hri; simp only [Function.update_self]; exact hπ₁_ι₁ (a' r)
    · simp only [Function.update_of_ne hri]; exact hπ₁_ι₁ (a r)
  have hhigh_proj : secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩) =
      ∑ j : Fin q, sectorIncl q (SymHilbert.symTprod (Function.update b j (b' j))) := by
    rw [hdχ, secondQuantContraction_sectorIncl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [SymHilbert.map_symTprod]; congr 1; funext r
    by_cases hrj : r = j
    · subst hrj; simp only [Function.update_self]; exact hπ₂_ι₂ (b' r)
    · simp only [Function.update_of_ne hrj]; exact hπ₂_ι₂ (b r)
  refine ⟨hΨ, hφ_dom, hχ_dom, ?_, ?_, ?_⟩
  · rw [hlow_proj, hdφ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [secondQuantIsometry_sectorIncl]; congr 1
    change SymHilbert.map p ι₁.toContinuousLinearMap _ = _
    rw [SymHilbert.map_symTprod]; congr 1; funext r
    by_cases hri : r = i <;> simp [hri]
  · rw [hhigh_proj, hdχ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [secondQuantIsometry_sectorIncl]; congr 1
    change SymHilbert.map q ι₂.toContinuousLinearMap _ = _
    rw [SymHilbert.map_symTprod]; congr 1; funext r
    by_cases hrj : r = j <;> simp [hrj]
  · have hsub : (⟨U.symm (tmulHilbert φ χ), hΨ⟩ : (dGamma T).toPMap.domain) =
        c⁻¹ • ⟨sectorIncl (p + q) (SymHilbert.symTprod (fun r => (abT r : ℌ))), hΨ_gen⟩ := by
      apply Subtype.ext
      change U.symm (tmulHilbert φ χ) = c⁻¹ • sectorIncl (p + q) (SymHilbert.symTprod (fun r => (abT r : ℌ)))
      rw [hU_symm_gen, hab_eq]
    have hd_ab : (dGamma T).toPMap ⟨sectorIncl (p + q) (SymHilbert.symTprod (fun r => (abT r : ℌ))), hΨ_gen⟩ =
        sectorIncl (p + q) (∑ r : Fin (p + q),
          SymHilbert.symTprod (Function.update (Fin.append (fun i => ι₁ (a i)) (fun j => ι₂ (b j))) r (T.toPMap (abT r)))) := by
      rw [dGamma_sectorIncl_symTprod T (p + q) abT, hab_eq]
    rw [hsub, (dGamma T).toPMap.map_smul, hd_ab, Fin.sum_univ_add,
      map_add, map_smul, map_add, map_sum, map_sum, map_sum, map_sum]
    have hsum1 : ∑ i : Fin p, U (sectorIncl (p + q) (SymHilbert.symTprod
          (Function.update (Fin.append (fun r => ι₁ (a r)) (fun r => ι₂ (b r)))
            (Fin.castAdd q i) (T.toPMap (abT (Fin.castAdd q i)))))) =
        c • ∑ i : Fin p, tmulHilbert (sectorIncl p (SymHilbert.symTprod (Function.update a i (a' i)))) χ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq_f : Function.update (Fin.append (fun r => ι₁ (a r)) (fun r => ι₂ (b r)))
            (Fin.castAdd q i) (T.toPMap (abT (Fin.castAdd q i))) =
          Fin.append (fun r => ι₁ (Function.update a i (a' i) r)) (fun r => ι₂ (b r)) := by
        rw [update_fin_append_castAdd]; congr 1; funext r
        by_cases hri : r = i
        · subst hri; simp only [Function.update_self, abT, Fin.append_left]; exact ha_eq r
        · simp [hri]
      rw [heq_f, hU_append]
    have hsum2 : ∑ j : Fin q, U (sectorIncl (p + q) (SymHilbert.symTprod
          (Function.update (Fin.append (fun r => ι₁ (a r)) (fun r => ι₂ (b r)))
            (Fin.natAdd p j) (T.toPMap (abT (Fin.natAdd p j)))))) =
        c • ∑ j : Fin q, tmulHilbert φ (sectorIncl q (SymHilbert.symTprod (Function.update b j (b' j)))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq_f : Function.update (Fin.append (fun r => ι₁ (a r)) (fun r => ι₂ (b r)))
            (Fin.natAdd p j) (T.toPMap (abT (Fin.natAdd p j))) =
          Fin.append (fun r => ι₁ (a r)) (fun r => ι₂ (Function.update b j (b' j) r)) := by
        rw [update_fin_append_natAdd]; congr 1; funext r
        by_cases hrj : r = j
        · subst hrj; simp only [Function.update_self, abT, Fin.append_right]; exact hb_eq r
        · simp [hrj]
      rw [heq_f, hU_append]
    rw [hsum1, hsum2, ← smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul,
      hlow_proj, hhigh_proj, tmulHilbert_sum_left, tmulHilbert_sum_right]

private lemma fockSplit_dGamma_tmul_left_gen {ℌ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (e : ℌ ≃ₗᵢ[ℂ] WithLp 2 (ℌ₁ × ℌ₂))
    (ι₁ : ℌ₁ →ₗᵢ[ℂ] ℌ) (ι₂ : ℌ₂ →ₗᵢ[ℂ] ℌ)
    (π₁ : ℌ →L[ℂ] ℌ₁) (hπ₁ : ‖π₁‖ ≤ 1)
    (π₂ : ℌ →L[ℂ] ℌ₂) (hπ₂ : ‖π₂‖ ≤ 1)
    (he₁ : ∀ u, e (ι₁ u) = WithLp.toLp 2 (u, (0 : ℌ₂)))
    (he₂ : ∀ v, e (ι₂ v) = WithLp.toLp 2 ((0 : ℌ₁), v))
    (hπ₁_ι₁ : ∀ u, π₁ (ι₁ u) = u) (hπ₂_ι₂ : ∀ v, π₂ (ι₂ v) = v)
    (T : SelfAdjointOperator ℌ)
    {D₁ : Submodule ℂ ℌ₁} {D₂ : Submodule ℂ ℌ₂}
    (hT₁ : ∀ u ∈ D₁, ∃ (h : ι₁ u ∈ T.toPMap.domain) (u' : ℌ₁), T.toPMap ⟨ι₁ u, h⟩ = ι₁ u')
    (hT₂ : ∀ v ∈ D₂, ∃ (h : ι₂ v ∈ T.toPMap.domain) (v' : ℌ₂), T.toPMap ⟨ι₂ v, h⟩ = ι₂ v')
    {p : ℕ} {a : Fin p → ℌ₁} (ha : ∀ i, a i ∈ D₁)
    {χ : FockSpace ℌ₂} (hχ : χ ∈ finiteParticleCore D₂) :
    let U := (secondQuantUnitary e).trans fockProdEquiv
    let φ := sectorIncl p (SymHilbert.symTprod a)
    ∃ (hΨ : U.symm (tmulHilbert φ χ) ∈ (dGamma T).toPMap.domain)
      (hφ_dom : secondQuantIsometry ι₁ φ ∈ (dGamma T).toPMap.domain)
      (hχ_dom : secondQuantIsometry ι₂ χ ∈ (dGamma T).toPMap.domain),
      secondQuantIsometry ι₁ (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩ ∧
      secondQuantIsometry ι₂ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩ ∧
      U ((dGamma T).toPMap ⟨U.symm (tmulHilbert φ χ), hΨ⟩) =
        tmulHilbert (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) χ +
          tmulHilbert φ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) := by
  intro U φ
  obtain ⟨_, hφ_d, _, hφ_pr, _, _⟩ :=
    fockSplit_dGamma_tmul_gen e ι₁ ι₂ π₁ hπ₁ π₂ hπ₂ he₁ he₂ hπ₁_ι₁ hπ₂_ι₂ T hT₁ hT₂ ha
      (q := 0) (b := Fin.elim0) (fun j => Fin.elim0 j)
  refine finiteParticleCore_induction (D := D₂)
    (fun v => ∃ (hΨ : U.symm (tmulHilbert φ v) ∈ (dGamma T).toPMap.domain)
        (hv : secondQuantIsometry ι₂ v ∈ (dGamma T).toPMap.domain),
      secondQuantIsometry ι₂ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ v, hv⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₂ v, hv⟩ ∧
      U ((dGamma T).toPMap ⟨U.symm (tmulHilbert φ v), hΨ⟩) =
        tmulHilbert (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_d⟩)) v +
          tmulHilbert φ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ v, hv⟩)))
    ?_ ?_ ?_ ?_ hχ |> fun ⟨hΨ, hv, hv_pr, heq⟩ => ⟨hΨ, hφ_d, hv, hφ_pr, hv_pr, heq⟩
  · intro q b hb
    obtain ⟨hΨ, _, hv, _, hv_pr, heq⟩ :=
      fockSplit_dGamma_tmul_gen e ι₁ ι₂ π₁ hπ₁ π₂ hπ₂ he₁ he₂ hπ₁_ι₁ hπ₂_ι₂ T hT₁ hT₂ ha hb
    exact ⟨hΨ, hv, hv_pr, heq⟩
  · have h0Ψ : U.symm (tmulHilbert φ 0) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_zero_right, map_zero]; exact Submodule.zero_mem _
    have h0v : secondQuantIsometry ι₂ 0 ∈ (dGamma T).toPMap.domain := by rw [map_zero]; exact Submodule.zero_mem _
    have hz1 : (⟨_, h0Ψ⟩ : (dGamma T).toPMap.domain) = 0 :=
      Subtype.ext (by change U.symm (tmulHilbert φ 0) = 0; rw [tmulHilbert_zero_right, map_zero])
    have hz2 : (⟨_, h0v⟩ : (dGamma T).toPMap.domain) = 0 := Subtype.ext (map_zero _)
    refine ⟨h0Ψ, h0v, ?_, ?_⟩
    · rw [hz2, LinearPMap.map_zero, map_zero, map_zero]
    · rw [hz1, hz2, LinearPMap.map_zero, map_zero, map_zero, tmulHilbert_zero_right, tmulHilbert_zero_right, add_zero]
  · rintro v₁ v₂ _ _ ⟨hΨ1, hv1, hp1, heq1⟩ ⟨hΨ2, hv2, hp2, heq2⟩
    have hΨ12 : U.symm (tmulHilbert φ (v₁ + v₂)) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_add_right, map_add]; exact Submodule.add_mem _ hΨ1 hΨ2
    have hv12 : secondQuantIsometry ι₂ (v₁ + v₂) ∈ (dGamma T).toPMap.domain := by
      rw [map_add]; exact Submodule.add_mem _ hv1 hv2
    have hs1 : (⟨_, hΨ12⟩ : (dGamma T).toPMap.domain) = ⟨_, hΨ1⟩ + ⟨_, hΨ2⟩ :=
      Subtype.ext (by change U.symm (tmulHilbert φ (v₁ + v₂)) = U.symm (tmulHilbert φ v₁) + U.symm (tmulHilbert φ v₂)
                      rw [tmulHilbert_add_right, map_add])
    have hs2 : (⟨_, hv12⟩ : (dGamma T).toPMap.domain) = ⟨_, hv1⟩ + ⟨_, hv2⟩ := Subtype.ext (map_add _ _ _)
    refine ⟨hΨ12, hv12, ?_, ?_⟩
    · rw [hs2, (dGamma T).toPMap.map_add, map_add, map_add, hp1, hp2]
    · rw [hs1, hs2, (dGamma T).toPMap.map_add, (dGamma T).toPMap.map_add, map_add, map_add,
        heq1, heq2, tmulHilbert_add_right, tmulHilbert_add_right]; abel
  · rintro c v₁ _ ⟨hΨ1, hv1, hp1, heq1⟩
    have hΨc : U.symm (tmulHilbert φ (c • v₁)) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_smul_right, map_smul]; exact Submodule.smul_mem _ c hΨ1
    have hvc : secondQuantIsometry ι₂ (c • v₁) ∈ (dGamma T).toPMap.domain := by
      rw [map_smul]; exact Submodule.smul_mem _ c hv1
    have hs1 : (⟨_, hΨc⟩ : (dGamma T).toPMap.domain) = c • ⟨_, hΨ1⟩ :=
      Subtype.ext (by change U.symm (tmulHilbert φ (c • v₁)) = c • U.symm (tmulHilbert φ v₁)
                      rw [tmulHilbert_smul_right, map_smul])
    have hs2 : (⟨_, hvc⟩ : (dGamma T).toPMap.domain) = c • ⟨_, hv1⟩ := Subtype.ext (map_smul _ _ _)
    refine ⟨hΨc, hvc, ?_, ?_⟩
    · rw [hs2, (dGamma T).toPMap.map_smul, map_smul, map_smul, hp1]
    · rw [hs1, hs2, (dGamma T).toPMap.map_smul, (dGamma T).toPMap.map_smul, map_smul, map_smul,
        heq1, smul_add, tmulHilbert_smul_right, tmulHilbert_smul_right]

private lemma fockSplit_dGamma_tmul {ℌ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (e : ℌ ≃ₗᵢ[ℂ] WithLp 2 (ℌ₁ × ℌ₂))
    (ι₁ : ℌ₁ →ₗᵢ[ℂ] ℌ) (ι₂ : ℌ₂ →ₗᵢ[ℂ] ℌ)
    (π₁ : ℌ →L[ℂ] ℌ₁) (hπ₁ : ‖π₁‖ ≤ 1)
    (π₂ : ℌ →L[ℂ] ℌ₂) (hπ₂ : ‖π₂‖ ≤ 1)
    (he₁ : ∀ u, e (ι₁ u) = WithLp.toLp 2 (u, (0 : ℌ₂)))
    (he₂ : ∀ v, e (ι₂ v) = WithLp.toLp 2 ((0 : ℌ₁), v))
    (hπ₁_ι₁ : ∀ u, π₁ (ι₁ u) = u) (hπ₂_ι₂ : ∀ v, π₂ (ι₂ v) = v)
    (T : SelfAdjointOperator ℌ)
    {D₁ : Submodule ℂ ℌ₁} {D₂ : Submodule ℂ ℌ₂}
    (hT₁ : ∀ u ∈ D₁, ∃ (h : ι₁ u ∈ T.toPMap.domain) (u' : ℌ₁), T.toPMap ⟨ι₁ u, h⟩ = ι₁ u')
    (hT₂ : ∀ v ∈ D₂, ∃ (h : ι₂ v ∈ T.toPMap.domain) (v' : ℌ₂), T.toPMap ⟨ι₂ v, h⟩ = ι₂ v')
    {φ : FockSpace ℌ₁} (hφ : φ ∈ finiteParticleCore D₁)
    {χ : FockSpace ℌ₂} (hχ : χ ∈ finiteParticleCore D₂) :
    let U := (secondQuantUnitary e).trans fockProdEquiv
    ∃ (hΨ : U.symm (tmulHilbert φ χ) ∈ (dGamma T).toPMap.domain)
      (hφ_dom : secondQuantIsometry ι₁ φ ∈ (dGamma T).toPMap.domain)
      (hχ_dom : secondQuantIsometry ι₂ χ ∈ (dGamma T).toPMap.domain),
      secondQuantIsometry ι₁ (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩ ∧
      secondQuantIsometry ι₂ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) =
        (dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩ ∧
      U ((dGamma T).toPMap ⟨U.symm (tmulHilbert φ χ), hΨ⟩) =
        tmulHilbert (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ φ, hφ_dom⟩)) χ +
          tmulHilbert φ (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)) := by
  intro U
  obtain ⟨_, _, hχ_dom, _, hχ_pr, _⟩ :=
    fockSplit_dGamma_tmul_left_gen e ι₁ ι₂ π₁ hπ₁ π₂ hπ₂ he₁ he₂ hπ₁_ι₁ hπ₂_ι₂ T hT₁ hT₂
      (p := 0) (a := Fin.elim0) (fun i => Fin.elim0 i) hχ
  refine finiteParticleCore_induction (D := D₁)
    (fun u => ∃ (hΨ : U.symm (tmulHilbert u χ) ∈ (dGamma T).toPMap.domain)
        (hu_dom : secondQuantIsometry ι₁ u ∈ (dGamma T).toPMap.domain),
        secondQuantIsometry ι₁ (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ u, hu_dom⟩)) =
          (dGamma T).toPMap ⟨secondQuantIsometry ι₁ u, hu_dom⟩ ∧
        U ((dGamma T).toPMap ⟨U.symm (tmulHilbert u χ), hΨ⟩) =
          tmulHilbert (secondQuantContraction π₁ hπ₁ ((dGamma T).toPMap ⟨secondQuantIsometry ι₁ u, hu_dom⟩)) χ +
            tmulHilbert u (secondQuantContraction π₂ hπ₂ ((dGamma T).toPMap ⟨secondQuantIsometry ι₂ χ, hχ_dom⟩)))
    ?_ ?_ ?_ ?_ hφ |> fun ⟨hΨ, hφ_dom, hφ_pr, heq⟩ => ⟨hΨ, hφ_dom, hχ_dom, hφ_pr, hχ_pr, heq⟩
  · intro p a ha
    obtain ⟨hΨ, hφ_d, _, hφ_pr, _, heq⟩ :=
      fockSplit_dGamma_tmul_left_gen e ι₁ ι₂ π₁ hπ₁ π₂ hπ₂ he₁ he₂ hπ₁_ι₁ hπ₂_ι₂ T hT₁ hT₂ ha hχ
    exact ⟨hΨ, hφ_d, hφ_pr, heq⟩
  · have h0Ψ : U.symm (tmulHilbert 0 χ) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_zero_left, map_zero]; exact Submodule.zero_mem _
    have h0u : secondQuantIsometry ι₁ 0 ∈ (dGamma T).toPMap.domain := by rw [map_zero]; exact Submodule.zero_mem _
    have hz1 : (⟨_, h0Ψ⟩ : (dGamma T).toPMap.domain) = 0 :=
      Subtype.ext (by change U.symm (tmulHilbert 0 χ) = 0; rw [tmulHilbert_zero_left, map_zero])
    have hz2 : (⟨_, h0u⟩ : (dGamma T).toPMap.domain) = 0 := Subtype.ext (map_zero _)
    refine ⟨h0Ψ, h0u, ?_, ?_⟩
    · rw [hz2, LinearPMap.map_zero, map_zero, map_zero]
    · rw [hz1, hz2, LinearPMap.map_zero, map_zero, map_zero, tmulHilbert_zero_left, tmulHilbert_zero_left, add_zero]
  · rintro u₁ u₂ _ _ ⟨hΨ1, hu1, hp1, heq1⟩ ⟨hΨ2, hu2, hp2, heq2⟩
    have hΨ12 : U.symm (tmulHilbert (u₁ + u₂) χ) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_add_left, map_add]; exact Submodule.add_mem _ hΨ1 hΨ2
    have hu12 : secondQuantIsometry ι₁ (u₁ + u₂) ∈ (dGamma T).toPMap.domain := by
      rw [map_add]; exact Submodule.add_mem _ hu1 hu2
    have hs1 : (⟨_, hΨ12⟩ : (dGamma T).toPMap.domain) = ⟨_, hΨ1⟩ + ⟨_, hΨ2⟩ :=
      Subtype.ext (by change U.symm (tmulHilbert (u₁ + u₂) χ) = U.symm (tmulHilbert u₁ χ) + U.symm (tmulHilbert u₂ χ)
                      rw [tmulHilbert_add_left, map_add])
    have hs2 : (⟨_, hu12⟩ : (dGamma T).toPMap.domain) = ⟨_, hu1⟩ + ⟨_, hu2⟩ := Subtype.ext (map_add _ _ _)
    refine ⟨hΨ12, hu12, ?_, ?_⟩
    · rw [hs2, (dGamma T).toPMap.map_add, map_add, map_add, hp1, hp2]
    · rw [hs1, hs2, (dGamma T).toPMap.map_add, (dGamma T).toPMap.map_add, map_add, map_add,
        heq1, heq2, tmulHilbert_add_left, tmulHilbert_add_left]; abel
  · rintro c u₁ _ ⟨hΨ1, hu1, hp1, heq1⟩
    have hΨc : U.symm (tmulHilbert (c • u₁) χ) ∈ (dGamma T).toPMap.domain := by
      rw [tmulHilbert_smul_left, map_smul]; exact Submodule.smul_mem _ c hΨ1
    have huc : secondQuantIsometry ι₁ (c • u₁) ∈ (dGamma T).toPMap.domain := by
      rw [map_smul]; exact Submodule.smul_mem _ c hu1
    have hs1 : (⟨_, hΨc⟩ : (dGamma T).toPMap.domain) = c • ⟨_, hΨ1⟩ :=
      Subtype.ext (by change U.symm (tmulHilbert (c • u₁) χ) = c • U.symm (tmulHilbert u₁ χ)
                      rw [tmulHilbert_smul_left, map_smul])
    have hs2 : (⟨_, huc⟩ : (dGamma T).toPMap.domain) = c • ⟨_, hu1⟩ := Subtype.ext (map_smul _ _ _)
    refine ⟨hΨc, huc, ?_, ?_⟩
    · rw [hs2, (dGamma T).toPMap.map_smul, map_smul, map_smul, hp1]
    · rw [hs1, hs2, (dGamma T).toPMap.map_smul, (dGamma T).toPMap.map_smul, map_smul, map_smul,
        heq1, smul_add, tmulHilbert_smul_left, tmulHilbert_smul_left]

private lemma fockLowHighEquiv_dGamma_tmul (Λ : ℝ) (T : SelfAdjointOperator (TransversePhotonSpace 3))
    {D_low : Submodule ℂ (LowPhotonSpace Λ)} {D_high : Submodule ℂ (HighPhotonSpace Λ)}
    (hT_low : ∀ u : LowPhotonSpace Λ, u ∈ D_low →
      ∃ h : u.1 ∈ T.toPMap.domain, T.toPMap ⟨u.1, h⟩ ∈ LowPhotonSpace Λ)
    (hT_high : ∀ v : HighPhotonSpace Λ, v ∈ D_high →
      ∃ h : v.1 ∈ T.toPMap.domain, T.toPMap ⟨v.1, h⟩ ∈ HighPhotonSpace Λ)
    {φ : FockSpace (LowPhotonSpace Λ)} (hφ : φ ∈ finiteParticleCore D_low)
    {χ : FockSpace (HighPhotonSpace Λ)} (hχ : χ ∈ finiteParticleCore D_high) :
    ∃ (hΨ : (fockLowHighEquiv Λ).symm (tmulHilbert φ χ) ∈ (dGamma T).toPMap.domain)
      (hφ_dom : fockLowIncl Λ φ ∈ (dGamma T).toPMap.domain)
      (hχ_dom : fockHighIncl Λ χ ∈ (dGamma T).toPMap.domain),
      fockLowIncl Λ (fockLowProj Λ ((dGamma T).toPMap ⟨fockLowIncl Λ φ, hφ_dom⟩)) =
        (dGamma T).toPMap ⟨fockLowIncl Λ φ, hφ_dom⟩ ∧
      fockHighIncl Λ (fockHighProj Λ ((dGamma T).toPMap ⟨fockHighIncl Λ χ, hχ_dom⟩)) =
        (dGamma T).toPMap ⟨fockHighIncl Λ χ, hχ_dom⟩ ∧
      fockLowHighEquiv Λ ((dGamma T).toPMap ⟨(fockLowHighEquiv Λ).symm (tmulHilbert φ χ), hΨ⟩) =
        tmulHilbert (fockLowProj Λ ((dGamma T).toPMap ⟨fockLowIncl Λ φ, hφ_dom⟩)) χ +
          tmulHilbert φ (fockHighProj Λ ((dGamma T).toPMap ⟨fockHighIncl Λ χ, hχ_dom⟩)) :=
  fockSplit_dGamma_tmul (lowHighEquiv Λ) (LowPhotonSpace Λ).subtypeₗᵢ (HighPhotonSpace Λ).subtypeₗᵢ
    (lowProj Λ) (norm_lowProj_le Λ) (highProj Λ) (norm_highProj_le Λ)
    (fun u => by
      apply WithLp.ofLp_injective 2; ext1
      · apply Subtype.ext; exact (mem_lowPhotonSpace_iff Λ u.1).mp u.2
      · apply Subtype.ext; change u.1 - transverseUVProj Λ u.1 = 0
        rw [(mem_lowPhotonSpace_iff Λ u.1).mp u.2, sub_self])
    (fun v => by
      apply WithLp.ofLp_injective 2; ext1
      · apply Subtype.ext; exact (mem_highPhotonSpace_iff Λ v.1).mp v.2
      · apply Subtype.ext; change v.1 - transverseUVProj Λ v.1 = v.1
        rw [(mem_highPhotonSpace_iff Λ v.1).mp v.2, sub_zero])
    (fun u => Subtype.ext ((mem_lowPhotonSpace_iff Λ u.1).mp u.2))
    (fun v => Subtype.ext (by change v.1 - transverseUVProj Λ v.1 = v.1; rw [(mem_highPhotonSpace_iff Λ v.1).mp v.2, sub_zero]))
    T
    (fun u hu => let ⟨h, hm⟩ := hT_low u hu; ⟨h, ⟨T.toPMap ⟨u.1, h⟩, hm⟩, rfl⟩)
    (fun v hv => let ⟨h, hm⟩ := hT_high v hv; ⟨h, ⟨T.toPMap ⟨v.1, h⟩, hm⟩, rfl⟩)
    hφ hχ

private lemma fockLowHighEquiv_fieldOp_tmul {Λ : ℝ} (hΛ : 0 < Λ) (μ : Fin 3)
    {D_low : Submodule ℂ (LowPhotonSpace Λ)} {D_high : Submodule ℂ (HighPhotonSpace Λ)}
    {φ : FockSpace (LowPhotonSpace Λ)} (hφ : φ ∈ finiteParticleCore D_low)
    {χ : FockSpace (HighPhotonSpace Λ)} (hχ : χ ∈ finiteParticleCore D_high) :
    let hΨ : (fockLowHighEquiv Λ).symm (tmulHilbert φ χ) ∈ createDomain (sharpCouplingVec hΛ μ) :=
      finiteParticle_le_createDomain _ (fockLowHighEquiv_symm_tmul_mem_finiteParticle Λ hφ hχ)
    let hφ_fin : fockLowIncl Λ φ ∈ createDomain (sharpCouplingVec hΛ μ) :=
      finiteParticle_le_createDomain _
        (secondQuantIsometry_mem_finiteParticle _ (finiteParticleCore_le_finiteParticle _ hφ))
    fockLowIncl Λ (fockLowProj Λ (fieldOp (sharpCouplingVec hΛ μ) ⟨fockLowIncl Λ φ, hφ_fin⟩)) =
      fieldOp (sharpCouplingVec hΛ μ) ⟨fockLowIncl Λ φ, hφ_fin⟩ ∧
    fockLowHighEquiv Λ (fieldOp (sharpCouplingVec hΛ μ) ⟨(fockLowHighEquiv Λ).symm (tmulHilbert φ χ), hΨ⟩) =
      tmulHilbert (fockLowProj Λ (fieldOp (sharpCouplingVec hΛ μ) ⟨fockLowIncl Λ φ, hφ_fin⟩)) χ := by
  intro hΨ hφ_fin
  let u : LowPhotonSpace Λ := ⟨sharpCouplingVec hΛ μ,
    (mem_lowPhotonSpace_iff Λ _).mpr (transverseUVProj_sharpCouplingVec hΛ μ)⟩
  have hφ_u : φ ∈ finiteParticle (LowPhotonSpace Λ) := finiteParticleCore_le_finiteParticle _ hφ
  have hiso : fockLowIncl Λ (fieldOp u ⟨φ, finiteParticle_le_createDomain u hφ_u⟩) =
      fieldOp (sharpCouplingVec hΛ μ) ⟨fockLowIncl Λ φ, hφ_fin⟩ :=
    secondQuantIsometry_fieldOp_finiteParticle (LowPhotonSpace Λ).subtypeₗᵢ u hφ_u
  have hproj : fockLowProj Λ (fieldOp (sharpCouplingVec hΛ μ) ⟨fockLowIncl Λ φ, hφ_fin⟩) =
      fieldOp u ⟨φ, finiteParticle_le_createDomain u hφ_u⟩ := by
    rw [← hiso, fockLowProj_fockLowIncl]
  refine ⟨by rw [hproj, hiso], ?_⟩
  rw [hproj]
  have hlow_u : lowHighEquiv Λ (sharpCouplingVec hΛ μ) = WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ)) := by
    apply WithLp.ofLp_injective 2; ext1
    · apply Subtype.ext; exact transverseUVProj_sharpCouplingVec hΛ μ
    · apply Subtype.ext; change sharpCouplingVec hΛ μ - transverseUVProj Λ (sharpCouplingVec hΛ μ) = 0
      rw [transverseUVProj_sharpCouplingVec hΛ μ, sub_self]
  have hU := secondQuantUnitary_fieldOp (lowHighEquiv Λ) (sharpCouplingVec hΛ μ)
    ⟨(fockLowHighEquiv Λ).symm (tmulHilbert φ χ), hΨ⟩
  have heq_v : secondQuantUnitary (lowHighEquiv Λ) ((fockLowHighEquiv Λ).symm (tmulHilbert φ χ)) =
      fockProdEquiv.symm (tmulHilbert φ χ) := by
    change (secondQuantUnitary (lowHighEquiv Λ))
      ((secondQuantUnitary (lowHighEquiv Λ)).symm (fockProdEquiv.symm (tmulHilbert φ χ))) = _
    exact (secondQuantUnitary (lowHighEquiv Λ)).apply_symm_apply _
  have hdom_u' : fockProdEquiv.symm (tmulHilbert φ χ) ∈ createDomain (WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ))) := by
    have h1 := secondQuantUnitary_mem_createDomain (lowHighEquiv Λ) (sharpCouplingVec hΛ μ) hΨ
    rw [hlow_u, heq_v] at h1
    exact h1
  have hstep : ∀ (g : WithLp 2 (LowPhotonSpace Λ × HighPhotonSpace Λ))
      (hg : g = WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ)))
      (v w : FockSpace (WithLp 2 (LowPhotonSpace Λ × HighPhotonSpace Λ)))
      (hvw : v = w) (hv : v ∈ createDomain g) (hw : w ∈ createDomain (WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ)))),
      fieldOp g ⟨v, hv⟩ = fieldOp (WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ))) ⟨w, hw⟩ := by
    rintro _ rfl _ _ rfl _ _; rfl
  calc fockLowHighEquiv Λ (fieldOp (sharpCouplingVec hΛ μ) ⟨(fockLowHighEquiv Λ).symm (tmulHilbert φ χ), hΨ⟩)
      = fockProdEquiv (secondQuantUnitary (lowHighEquiv Λ)
          (fieldOp (sharpCouplingVec hΛ μ) ⟨(fockLowHighEquiv Λ).symm (tmulHilbert φ χ), hΨ⟩)) := rfl
    _ = fockProdEquiv (fieldOp (lowHighEquiv Λ (sharpCouplingVec hΛ μ))
          ⟨secondQuantUnitary (lowHighEquiv Λ) ((fockLowHighEquiv Λ).symm (tmulHilbert φ χ)),
            secondQuantUnitary_mem_createDomain (lowHighEquiv Λ) (sharpCouplingVec hΛ μ) hΨ⟩) :=
        congrArg fockProdEquiv hU
    _ = fockProdEquiv (fieldOp (WithLp.toLp 2 (u, (0 : HighPhotonSpace Λ)))
          ⟨fockProdEquiv.symm (tmulHilbert φ χ), hdom_u'⟩) :=
        congrArg fockProdEquiv (hstep _ hlow_u _ _ heq_v _ hdom_u')
    _ = tmulHilbert (fieldOp u ⟨φ, finiteParticle_le_createDomain u hφ_u⟩) χ :=
        fockProdEquiv_fieldOp_inl u ⟨φ, finiteParticle_le_createDomain u hφ_u⟩ χ hdom_u'

/-! #### Part 4C: Piecewise-Constant High-Momentum Decomposition & Full Lower Bound -/

private lemma symTprod_sum_finset {ℌ ι : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [DecidableEq ι] {n : ℕ} (S : Finset ι) (f : Fin n → ι → ℌ) :
    SymHilbert.symTprod (fun i => ∑ α ∈ S, f i α) =
      ∑ αs ∈ Fintype.piFinset (fun _ : Fin n => S), SymHilbert.symTprod (fun i => f i (αs i)) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n
      (TensorPowerPre.tprod (fun i : Fin n => ∑ α ∈ S, f i α))) = _
  rw [MultilinearMap.map_sum_finset, map_sum, map_sum]
  rfl

private lemma symTprod_add_bool {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (u v : Fin n → ℌ) :
    SymHilbert.symTprod (fun i => u i + v i) =
      ∑ c : Fin n → Bool, SymHilbert.symTprod (fun i => if c i then u i else v i) := by
  have h1 : (fun i : Fin n => u i + v i) =
      fun i : Fin n => ∑ b ∈ (Finset.univ : Finset Bool), if b then u i else v i := by
    funext i; simp
  rw [h1, symTprod_sum_finset]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c; simp

private lemma sectorIncl_symTprod_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {m n : ℕ} (h : m = n) (x : Fin m → ℌ) :
    sectorIncl m (SymHilbert.symTprod x) = sectorIncl n (SymHilbert.symTprod (x ∘ finCongr h.symm)) := by
  subst h; rfl

private lemma sectorIncl_symTprod_ite_eq_append {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (c : Fin n → Bool) (u v : Fin n → ℌ) :
    ∃ (p q : ℕ) (a : Fin p → ℌ) (b : Fin q → ℌ),
      p + q = n ∧ (∀ i, ∃ r, a i = u r) ∧ (∀ j, ∃ r, b j = v r) ∧
      sectorIncl n (SymHilbert.symTprod (fun r => if c r then u r else v r)) =
        sectorIncl (p + q) (SymHilbert.symTprod (Fin.append a b)) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => c r = true)
  let p : ℕ := s.card
  let q : ℕ := sᶜ.card
  have hpq : p + q = n := by simp [p, q]
  let e₁ : Fin p ≃ {r : Fin n // r ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let e₂ : Fin q ≃ {r : Fin n // r ∉ s} :=
    ((Fintype.equivFinOfCardEq (Fintype.card_coe sᶜ)).symm).trans
      (Equiv.subtypeEquivRight fun r => Finset.mem_compl)
  let e : Fin (p + q) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (s : Set (Fin n))))
  let σ : Equiv.Perm (Fin n) := (finCongr hpq.symm).trans e
  let a : Fin p → ℌ := fun i => u (e₁ i).1
  let b : Fin q → ℌ := fun j => v (e₂ j).1
  refine ⟨p, q, a, b, hpq, fun i => ⟨(e₁ i).1, rfl⟩, fun j => ⟨(e₂ j).1, rfl⟩, ?_⟩
  rw [← SymHilbert.symTprod_perm σ, sectorIncl_symTprod_eq_of_eq hpq.symm]
  congr 2; funext r
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · rw [Fin.append_left]
    have hσ : σ ((finCongr hpq.symm).symm (Fin.castAdd q i)) = (e₁ i).1 := by
      dsimp only [σ, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      dsimp only [e, Equiv.trans_apply]
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    have hc : c (e₁ i).1 = true := (Finset.mem_filter.mp (e₁ i).2).2
    change (if c (σ ((finCongr hpq.symm).symm (Fin.castAdd q i))) then
      u (σ ((finCongr hpq.symm).symm (Fin.castAdd q i))) else
      v (σ ((finCongr hpq.symm).symm (Fin.castAdd q i)))) = a i
    rw [hσ, hc]; simp [a]
  · rw [Fin.append_right]
    have hσ : σ ((finCongr hpq.symm).symm (Fin.natAdd p j)) = (e₂ j).1 := by
      dsimp only [σ, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      dsimp only [e, Equiv.trans_apply]
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    have hc : c (e₂ j).1 = false := by
      have hnot := (e₂ j).2
      have hne : c (e₂ j).1 ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      cases hval : c (e₂ j).1
      · rfl
      · exact (hne hval).elim
    change (if c (σ ((finCongr hpq.symm).symm (Fin.natAdd p j))) then
      u (σ ((finCongr hpq.symm).symm (Fin.natAdd p j))) else
      v (σ ((finCongr hpq.symm).symm (Fin.natAdd p j)))) = b j
    rw [hσ, hc]; simp [b]

private lemma lowAnnulusSpace_le_lowPhotonSpace (Λ : ℝ) :
    lowAnnulusSpace Λ ≤ LowPhotonSpace Λ := by
  intro f hf
  rw [mem_lowPhotonSpace_iff]
  rcases hf with ⟨g, δ, hδ, hcont, hsupp, _, hae⟩
  apply TransversePhotonSpace.ext_ae
  unfold transverseUVProj
  filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet f, hae] with k h1 h2
  rw [h1]
  by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ Λ}
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, h2, hsupp k (Or.inr (by change ¬‖k‖ ≤ Λ at hk; linarith))]

private lemma highAnnulusSpace_le_highPhotonSpace (Λ : ℝ) :
    highAnnulusSpace Λ ≤ HighPhotonSpace Λ :=
  fun _ hf => highAnnulusSpace_transverseUVProj_eq_zero hf

private def lowAnnulusInLow (Λ : ℝ) : Submodule ℂ (LowPhotonSpace Λ) :=
  (lowAnnulusSpace Λ).comap (LowPhotonSpace Λ).subtype

private def highBandInHigh (Λ δ R : ℝ) : Submodule ℂ (HighPhotonSpace Λ) where
  carrier := { v : HighPhotonSpace Λ | v.1 ∈ highAnnulusSpace Λ ∧
    ∀ᵐ k ∂(volume : Measure Vec3), ‖k‖ < Λ + δ ∨ R < ‖k‖ → v.1.toLp k = 0 }
  add_mem' {u v} hu hv := ⟨Submodule.add_mem _ hu.1 hv.1, by
    filter_upwards [Lp.coeFn_add u.1.toLp v.1.toLp, hu.2, hv.2] with k hadd h1 h2 hk
    change (u.1.toLp + v.1.toLp) k = 0
    rw [hadd, Pi.add_apply, h1 hk, h2 hk, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by
    filter_upwards [Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h0 _
    exact h0⟩
  smul_mem' c {v} hv := ⟨Submodule.smul_mem _ c hv.1, by
    filter_upwards [Lp.coeFn_smul c v.1.toLp, hv.2] with k hsm h1 hk
    change (c • v.1.toLp) k = 0
    rw [hsm, Pi.smul_apply, h1 hk, smul_zero]⟩

private def BandCore (Λ δ R : ℝ) (N : ℕ) : Submodule ℂ (FockSpace (TransversePhotonSpace 3)) :=
  Submodule.span ℂ { w : FockSpace (TransversePhotonSpace 3) |
    ∃ (p q : ℕ) (a : Fin p → LowPhotonSpace Λ) (b : Fin q → HighPhotonSpace Λ),
      q ≤ N ∧ (∀ i, a i ∈ lowAnnulusInLow Λ) ∧ (∀ j, b j ∈ highBandInHigh Λ δ R) ∧
      w = (fockLowHighEquiv Λ).symm
        (tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) (sectorIncl q (SymHilbert.symTprod b))) }

private lemma bandCore_mono {Λ δ₁ δ₂ R₁ R₂ : ℝ} {N₁ N₂ : ℕ}
    (hδ : δ₂ ≤ δ₁) (hR : R₁ ≤ R₂) (hN : N₁ ≤ N₂) :
    BandCore Λ δ₁ R₁ N₁ ≤ BandCore Λ δ₂ R₂ N₂ := by
  refine Submodule.span_mono ?_
  rintro w ⟨p, q, a, b, hq, ha, hb, rfl⟩
  refine ⟨p, q, a, b, hq.trans hN, ha, fun j => ⟨(hb j).1, (hb j).2.mono fun k hk hcond => ?_⟩, rfl⟩
  exact hk (hcond.imp (fun h => by linarith) (fun h => by linarith))

private lemma smoothAnnulusCore_mem_bandCore {Λ : ℝ} {Ψ : FockSpace (TransversePhotonSpace 3)}
    (hΨ : Ψ ∈ finiteParticleCore (smoothAnnulusSpace Λ)) :
    ∃ (δ R : ℝ) (N : ℕ), 0 < δ ∧ Λ + δ < R ∧ Ψ ∈ BandCore Λ δ R N := by
  refine finiteParticleCore_induction (D := smoothAnnulusSpace Λ)
    (fun w => ∃ (δ R : ℝ) (N : ℕ), 0 < δ ∧ Λ + δ < R ∧ w ∈ BandCore Λ δ R N)
    ?_ ?_ ?_ ?_ hΨ
  · intro n x hx
    have hsplit : ∀ i : Fin n, ∃ (u : LowPhotonSpace Λ) (v : HighPhotonSpace Λ) (δ R : ℝ),
        0 < δ ∧ Λ + δ < R ∧ u ∈ lowAnnulusInLow Λ ∧ v ∈ highBandInHigh Λ δ R ∧ x i = u.1 + v.1 := fun i => by
      obtain ⟨u₀, hu₀, v₀, hv₀, hEq⟩ := Submodule.mem_sup.mp (hx i)
      rcases hv₀ with ⟨g, δ, R, hδ, hR, hcont, hsupp, htr, hae⟩
      have hv_mem : v₀ ∈ highAnnulusSpace Λ := ⟨g, δ, R, hδ, hR, hcont, hsupp, htr, hae⟩
      refine ⟨⟨u₀, lowAnnulusSpace_le_lowPhotonSpace Λ hu₀⟩,
        ⟨v₀, highAnnulusSpace_le_highPhotonSpace Λ hv_mem⟩, δ, R, hδ, hR, hu₀, ⟨hv_mem, ?_⟩, hEq.symm⟩
      exact hae.mono fun k hk hcond => by rw [hk, hsupp k hcond]
    choose u v δi Ri hδi hRi hu_mem hv_mem hx_eq using hsplit
    let δ : ℝ := (Finset.univ.image δi).fold min 1 id
    let R : ℝ := max (Λ + δ + 1) ((Finset.univ.image Ri).fold max (Λ + 2) id)
    have hδ_pos : 0 < δ := by
      have hfold : ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          exact lt_min (hs a (Finset.mem_insert_self a s)) (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
      exact hfold _ (by rintro r hr; rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact hδi i)
    have hδ_le : ∀ i : Fin n, δ ≤ δi i := fun i => by
      have hfold : ∀ (s : Finset ℝ) (r : ℝ), r ∈ s → s.fold min 1 id ≤ r := fun s r hr => by
        induction s using Finset.induction_on with
        | empty => exact (Finset.notMem_empty r hr).elim
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hr with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hmem)
      exact hfold _ (δi i) (Finset.mem_image_of_mem δi (Finset.mem_univ i))
    have hR_ge : ∀ i : Fin n, Ri i ≤ R := fun i => by
      have hfold : ∀ (s : Finset ℝ) (r : ℝ), r ∈ s → r ≤ s.fold max (Λ + 2) id := fun s r hr => by
        induction s using Finset.induction_on with
        | empty => exact (Finset.notMem_empty r hr).elim
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hr with rfl | hmem
          · exact le_max_left _ _
          · exact (ih hmem).trans (le_max_right _ _)
      exact (hfold _ (Ri i) (Finset.mem_image_of_mem Ri (Finset.mem_univ i))).trans (le_max_right _ _)
    have hR_gt : Λ + δ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨δ, R, n, hδ_pos, hR_gt, ?_⟩
    have hx_fn : x = fun i => (u i).1 + (v i).1 := funext hx_eq
    rw [hx_fn, symTprod_add_bool, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    obtain ⟨p, q, a₀, b₀, hpq, ha₀, hb₀, hsec_eq⟩ := sectorIncl_symTprod_ite_eq_append c (fun i => (u i).1) (fun i => (v i).1)
    choose ra hra using ha₀
    choose rb hrb using hb₀
    let a : Fin p → LowPhotonSpace Λ := fun i => u (ra i)
    let b : Fin q → HighPhotonSpace Λ := fun j => v (rb j)
    have hfa : a₀ = fun i => (a i).1 := funext hra
    have hfb : b₀ = fun j => (b j).1 := funext hrb
    rw [hsec_eq, hfa, hfb]
    have hgen : sectorIncl (p + q) (SymHilbert.symTprod (Fin.append (fun i => (a i).1) (fun j => (b j).1))) =
        (Real.sqrt ((Nat.factorial p * Nat.factorial q : ℝ) / Nat.factorial (p + q)) : ℂ) •
          (fockLowHighEquiv Λ).symm (tmulHilbert (sectorIncl p (SymHilbert.symTprod a)) (sectorIncl q (SymHilbert.symTprod b))) := by
      apply (fockLowHighEquiv Λ).injective
      rw [fockLowHighEquiv_sectorIncl_append, map_smul, LinearIsometryEquiv.apply_symm_apply]
    rw [hgen]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, q, a, b, by omega, fun i => hu_mem (ra i), fun j => ?_, rfl⟩)
    exact ⟨(hv_mem (rb j)).1, (hv_mem (rb j)).2.mono fun k hk hcond =>
      hk (hcond.imp (fun h => by linarith [hδ_le (rb j)]) (fun h => by linarith [hR_ge (rb j)]))⟩
  · exact ⟨1, Λ + 2, 0, zero_lt_one, by linarith, Submodule.zero_mem _⟩
  · rintro w₁ w₂ _ _ ⟨δ₁, R₁, N₁, hδ₁, hR₁, hw₁⟩ ⟨δ₂, R₂, N₂, hδ₂, hR₂, hw₂⟩
    refine ⟨min δ₁ δ₂, max R₁ R₂, max N₁ N₂, lt_min hδ₁ hδ₂, ?_,
      Submodule.add_mem _ (bandCore_mono (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) hw₁)
        (bandCore_mono (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) hw₂)⟩
    have : Λ + min δ₁ δ₂ ≤ Λ + δ₁ := by linarith [min_le_left δ₁ δ₂]
    exact lt_of_le_of_lt this (lt_of_lt_of_le hR₁ (le_max_left _ _))
  · rintro c w₁ _ ⟨δ, R, N, hδ, hR, hw₁⟩
    exact ⟨δ, R, N, hδ, hR, Submodule.smul_mem _ c hw₁⟩

private def highCubes (Λ δ R : ℝ) (M : ℕ) : Finset (Fin 3 → ℤ) :=
  let B : ℤ := (Nat.ceil ((R + 2 * latSpacing M) / latSpacing M) : ℤ)
  (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-B) B)).filter (fun α => Λ + δ / 2 ≤ ‖latMom M α‖)

private lemma lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → AmbientPhotonSpace) :
    ((∑ i ∈ s, f i : AmbientPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume] fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)).mono fun k hk => by rw [hk]; rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with k hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma highCubes_subset_high {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {α : Fin 3 → ℤ} (hα : α ∈ highCubes Λ δ R M) {k : Vec3} (hk : k ∈ latCube M α) :
    Λ < ‖k‖ := by
  have hge : Λ + δ / 2 ≤ ‖latMom M α‖ := (Finset.mem_filter.mp hα).2
  have hd : ‖k - latMom M α‖ ≤ latSpacing M := norm_sub_latMom_le_latSpacing hM hk
  have htri : ‖latMom M α‖ ≤ ‖k‖ + ‖k - latMom M α‖ := by
    have := norm_add_le k (latMom M α - k)
    rw [add_sub_cancel, norm_sub_rev] at this; exact this
  have hpos := latSpacing_pos hM
  linarith

private lemma annulus_subset_highCubes {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {k : Vec3} (hk1 : Λ + δ ≤ ‖k‖) (hk2 : ‖k‖ ≤ R) :
    ∃ α ∈ highCubes Λ δ R M, k ∈ latCube M α := by
  obtain ⟨α, hkα, _⟩ := latCube_exists_unique hM k
  have hd : ‖k - latMom M α‖ ≤ latSpacing M := norm_sub_latMom_le_latSpacing hM hkα
  have hpos := latSpacing_pos hM
  have hnorm_ge : Λ + δ / 2 ≤ ‖latMom M α‖ := by
    have htri : ‖k‖ ≤ ‖latMom M α‖ + ‖k - latMom M α‖ := by
      have := norm_add_le (latMom M α) (k - latMom M α); rwa [add_sub_cancel] at this
    linarith
  have hnorm_le : ‖latMom M α‖ ≤ R + latSpacing M := by
    have htri : ‖latMom M α‖ ≤ ‖k‖ + ‖k - latMom M α‖ := by
      have := norm_add_le k (latMom M α - k); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  refine ⟨α, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun μ => Finset.mem_Icc.mpr ?_, hnorm_ge⟩, hkα⟩
  have hδM := latSpacing_pos hM
  have hcoord : |latMom M α μ| ≤ R + latSpacing M := (PiLp.norm_apply_le (latMom M α) μ).trans hnorm_le
  have habs_α : |(α μ : ℝ)| ≤ (R + 2 * latSpacing M) / latSpacing M := by
    rw [le_div_iff₀ hδM]
    have heq : |latMom M α μ| = |(α μ : ℝ)| * latSpacing M := by
      rw [latMom_apply, abs_mul, abs_of_pos hδM, mul_comm]
    linarith
  have hle_B : |(α μ : ℝ)| ≤ (Nat.ceil ((R + 2 * latSpacing M) / latSpacing M) : ℝ) :=
    habs_α.trans (Nat.le_ceil _)
  have habs_int : |α μ| ≤ (Nat.ceil ((R + 2 * latSpacing M) / latSpacing M) : ℤ) := by exact_mod_cast hle_B
  exact abs_le.mp habs_int

private def cubeIndicatorCLM (M : ℕ) (α : Fin 3 → ℤ) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 :=
  transverseIndicatorCLM (latCube M α) (measurableSet_latCube M α)

private lemma cubeIndicatorCLM_mem_high {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {α : Fin 3 → ℤ} (hα : α ∈ highCubes Λ δ R M) (f : TransversePhotonSpace 3) :
    cubeIndicatorCLM M α f ∈ HighPhotonSpace Λ := by
  rw [mem_highPhotonSpace_iff]
  apply TransversePhotonSpace.ext_ae
  unfold transverseUVProj cubeIndicatorCLM
  filter_upwards [transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet
      (transverseIndicatorCLM (latCube M α) (measurableSet_latCube M α) f),
    transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) f,
    Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h1 h2 h0
  change (transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ} _
    (transverseIndicatorCLM (latCube M α) _ f)).toLp k = (0 : AmbientPhotonSpace) k
  rw [h1, h0, Pi.zero_apply]
  by_cases hk : k ∈ {k : Vec3 | ‖k‖ ≤ Λ}
  · rw [Set.indicator_of_mem hk, h2]
    have hnot : k ∉ latCube M α := fun hmem => by
      have := highCubes_subset_high hM hsp hα hmem; change ‖k‖ ≤ Λ at hk; linarith
    rw [Set.indicator_of_notMem hnot]
  · rw [Set.indicator_of_notMem hk]

private lemma cubeIndicatorCLM_comp_ne {M : ℕ} (hM : 1 ≤ M) {α β : Fin 3 → ℤ} (hne : α ≠ β) :
    (cubeIndicatorCLM M α).comp (cubeIndicatorCLM M β) = 0 := by
  ext1 f; apply TransversePhotonSpace.ext_ae
  dsimp only [cubeIndicatorCLM]
  filter_upwards [transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α)
      (transverseIndicatorCLM (latCube M β) (measurableSet_latCube M β) f),
    transverseIndicatorCLM_coeFn_ae (latCube M β) (measurableSet_latCube M β) f,
    Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h1 h2 h0
  change (transverseIndicatorCLM (latCube M α) _ (transverseIndicatorCLM (latCube M β) _ f)).toLp k = (0 : AmbientPhotonSpace) k
  rw [h1, h0, Pi.zero_apply]
  by_cases hkα : k ∈ latCube M α
  · have hnotβ : k ∉ latCube M β := Set.disjoint_left.mp (disjoint_latCube hM hne) hkα
    rw [Set.indicator_of_mem hkα, h2, Set.indicator_of_notMem hnotβ]
  · rw [Set.indicator_of_notMem hkα]

private lemma highBandInHigh_eq_sum_cubes {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {v : HighPhotonSpace Λ} (hv : v ∈ highBandInHigh Λ δ R) :
    v.1 = ∑ α ∈ highCubes Λ δ R M, cubeIndicatorCLM M α v.1 := by
  apply TransversePhotonSpace.ext_ae
  have hae_sum : (∑ α ∈ highCubes Λ δ R M, cubeIndicatorCLM M α v.1).toLp =ᵐ[volume]
      fun k => ∑ α ∈ highCubes Λ δ R M, (latCube M α).indicator (v.1.toLp : Vec3 → Vec3C) k := by
    have hcoe : (∑ α ∈ highCubes Λ δ R M, cubeIndicatorCLM M α v.1).toLp =
        ∑ α ∈ highCubes Λ δ R M, (cubeIndicatorCLM M α v.1).toLp := by
      have : ∀ s : Finset (Fin 3 → ℤ),
          (∑ α ∈ s, cubeIndicatorCLM M α v.1).toLp = ∑ α ∈ s, (cubeIndicatorCLM M α v.1).toLp := fun s => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      exact this _
    rw [hcoe]
    have h1 := lp_coeFn_finsetSum (highCubes Λ δ R M) (fun α => (cubeIndicatorCLM M α v.1).toLp)
    have h2 : ∀ᵐ k ∂(volume : Measure Vec3), ∀ α ∈ highCubes Λ δ R M,
        (cubeIndicatorCLM M α v.1).toLp k = (latCube M α).indicator (v.1.toLp : Vec3 → Vec3C) k :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun α _ =>
        transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) v.1
    filter_upwards [h1, h2] with k hk1 hk2
    rw [hk1]
    exact Finset.sum_congr rfl fun α hα => hk2 α hα
  filter_upwards [hae_sum, hv.2] with k hsum hv0
  rw [hsum]
  by_cases hband : Λ + δ ≤ ‖k‖ ∧ ‖k‖ ≤ R
  · obtain ⟨α₀, hα₀, hkα₀⟩ := annulus_subset_highCubes hM hsp hband.1 hband.2
    rw [Finset.sum_eq_single α₀]
    · rw [Set.indicator_of_mem hkα₀]
    · intro β _ hne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_latCube hM hne.symm) hkα₀) _
    · intro hnot; exact (hnot hα₀).elim
  · have hcond : ‖k‖ < Λ + δ ∨ R < ‖k‖ := by
      by_cases h1 : ‖k‖ < Λ + δ
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 => hband ⟨le_of_not_gt h1, h2⟩)
    rw [hv0 hcond]
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hkα : k ∈ latCube M α
    · rw [Set.indicator_of_mem hkα, hv0 hcond]
    · rw [Set.indicator_of_notMem hkα]

private def highStepMomCLM (Λ δ R : ℝ) (M : ℕ) (μ : Fin 3) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 :=
  ∑ α ∈ highCubes Λ δ R M, ((latMom M α μ : ℝ) : ℂ) • cubeIndicatorCLM M α

private lemma highStepMomCLM_isSelfAdjoint (Λ δ R : ℝ) (M : ℕ) (μ : Fin 3) :
    IsSelfAdjoint (highStepMomCLM Λ δ R M μ) := by
  change ContinuousLinearMap.adjoint (highStepMomCLM Λ δ R M μ) = highStepMomCLM Λ δ R M μ
  dsimp only [highStepMomCLM]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smulₛₗ, Complex.conj_ofReal]
  congr 1
  exact transverseIndicatorCLM_isSelfAdjoint _ _

private lemma highStepMomCLM_low_eq_zero {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    (μ : Fin 3) (u : LowPhotonSpace Λ) :
    highStepMomCLM Λ δ R M μ u.1 = 0 := by
  dsimp only [highStepMomCLM]
  rw [sum_apply]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [smul_apply]
  have hc0 : cubeIndicatorCLM M α u.1 = 0 := by
    apply TransversePhotonSpace.ext_ae
    have hu : u.1 = transverseUVProj Λ u.1 := ((mem_lowPhotonSpace_iff Λ u.1).mp u.2).symm
    dsimp only [cubeIndicatorCLM]
    filter_upwards [transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) u.1,
      transverseIndicatorCLM_coeFn_ae {k : Vec3 | ‖k‖ ≤ Λ}
        (isClosed_le continuous_norm continuous_const).measurableSet u.1,
      Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h1 h2 h0
    change (transverseIndicatorCLM (latCube M α) _ u.1).toLp k = (0 : AmbientPhotonSpace) k
    rw [h1, h0, Pi.zero_apply]
    by_cases hkα : k ∈ latCube M α
    · rw [Set.indicator_of_mem hkα]
      have hgt := highCubes_subset_high hM hsp hα hkα
      have hnot : k ∉ {k : Vec3 | ‖k‖ ≤ Λ} := by change ¬‖k‖ ≤ Λ; linarith
      calc u.1.toLp k = (transverseUVProj Λ u.1).toLp k := by rw [← hu]
        _ = {k : Vec3 | ‖k‖ ≤ Λ}.indicator (u.1.toLp : Vec3 → Vec3C) k := h2
        _ = 0 := Set.indicator_of_notMem hnot _
    · rw [Set.indicator_of_notMem hkα]
  rw [hc0, smul_zero]

private lemma highStepMomCLM_apply_cube {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (μ : Fin 3)
    {α : Fin 3 → ℤ} (hα : α ∈ highCubes Λ δ R M) (f : TransversePhotonSpace 3) :
    highStepMomCLM Λ δ R M μ (cubeIndicatorCLM M α f) =
      ((latMom M α μ : ℝ) : ℂ) • cubeIndicatorCLM M α f := by
  dsimp only [highStepMomCLM]
  rw [sum_apply, Finset.sum_eq_single α]
  · rw [smul_apply]
    congr 1
    exact congrArg (fun L => L f) (transverseIndicatorCLM_idem _ _)
  · intro β _ hne
    rw [smul_apply, ← ContinuousLinearMap.comp_apply,
      cubeIndicatorCLM_comp_ne hM hne, zero_apply, smul_zero]
  · intro hnot; exact (hnot hα).elim

private lemma memLp_cubeDiff {M : ℕ} (hM : 1 ≤ M) (α : Fin 3 → ℤ) (μ : Fin 3) (f : AmbientPhotonSpace) :
    MemLp ((latCube M α).indicator (fun k : Vec3 => ((k μ - latMom M α μ : ℝ) : ℂ) • f k))
      2 (volume : Measure Vec3) := by
  have hmeas : AEStronglyMeasurable
      ((latCube M α).indicator (fun k : Vec3 => ((k μ - latMom M α μ : ℝ) : ℂ) • f k)) (volume : Measure Vec3) :=
    ((Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).sub continuous_const).measurable).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)).indicator (measurableSet_latCube M α)
  refine ((Lp.memLp f).const_smul (latSpacing M : ℂ)).mono hmeas (Eventually.of_forall fun k => ?_)
  simp only [Pi.smul_apply]
  by_cases hk : k ∈ latCube M α
  · rw [Set.indicator_of_mem hk, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (latSpacing_pos hM).le]
    have hdiff : |k μ - latMom M α μ| ≤ latSpacing M := by
      have h1 : |k μ - latMom M α μ| = ‖(k - latMom M α) μ‖ := rfl
      exact h1 ▸ (PiLp.norm_apply_le (k - latMom M α) μ).trans (norm_sub_latMom_le_latSpacing hM hk)
    exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg (f k))
  · rw [Set.indicator_of_notMem hk, norm_zero]; exact norm_nonneg _

private def cubeDiffCLM {M : ℕ} (hM : 1 ≤ M) (α : Fin 3 → ℤ) (μ : Fin 3) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 := by
  let toFun : TransversePhotonSpace 3 → TransversePhotonSpace 3 := fun f =>
    TransversePhotonSpace.mk ((memLp_cubeDiff hM α μ f.toLp).toLp _) (by
      filter_upwards [(memLp_cubeDiff hM α μ f.toLp).coeFn_toLp, f.ae_transverse] with k hk htr
      rw [hk]
      by_cases hka : k ∈ latCube M α
      · rw [Set.indicator_of_mem hka]
        have hpull : ∑ ν : Fin 3, (k ν : ℂ) * (((k μ - latMom M α μ : ℝ) : ℂ) • f.toLp k) ν =
            ((k μ - latMom M α μ : ℝ) : ℂ) * ∑ ν : Fin 3, (k ν : ℂ) * f.toLp k ν := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by simp [PiLp.smul_apply]; ring
        rw [hpull, htr, mul_zero]
      · rw [Set.indicator_of_notMem hka]; simp)
  let lin : TransversePhotonSpace 3 →ₗ[ℂ] TransversePhotonSpace 3 :=
    { toFun := toFun
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_cubeDiff hM α μ (f + g).toLp).coeFn_toLp,
          Lp.coeFn_add ((memLp_cubeDiff hM α μ f.toLp).toLp _) ((memLp_cubeDiff hM α μ g.toLp).toLp _),
          (memLp_cubeDiff hM α μ f.toLp).coeFn_toLp, (memLp_cubeDiff hM α μ g.toLp).coeFn_toLp,
          Lp.coeFn_add f.toLp g.toLp] with k h1 h2 h3 h4 h5
        change ((memLp_cubeDiff hM α μ (f + g).toLp).toLp _) k =
          (((memLp_cubeDiff hM α μ f.toLp).toLp _) + ((memLp_cubeDiff hM α μ g.toLp).toLp _)) k
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hka : k ∈ latCube M α
        · rw [Set.indicator_of_mem hka, Set.indicator_of_mem hka, Set.indicator_of_mem hka]
          change ((k μ - latMom M α μ : ℝ) : ℂ) • (f.toLp + g.toLp) k = _
          rw [h5, Pi.add_apply, smul_add]
        · rw [Set.indicator_of_notMem hka, Set.indicator_of_notMem hka, Set.indicator_of_notMem hka, add_zero]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(memLp_cubeDiff hM α μ (c • f).toLp).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cubeDiff hM α μ f.toLp).toLp _),
          (memLp_cubeDiff hM α μ f.toLp).coeFn_toLp, Lp.coeFn_smul c f.toLp] with k h1 h2 h3 h4
        change ((memLp_cubeDiff hM α μ (c • f).toLp).toLp _) k = (c • ((memLp_cubeDiff hM α μ f.toLp).toLp _)) k
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hka : k ∈ latCube M α
        · rw [Set.indicator_of_mem hka, Set.indicator_of_mem hka]
          change ((k μ - latMom M α μ : ℝ) : ℂ) • (c • f.toLp) k = _
          rw [h4, Pi.smul_apply]; exact smul_comm _ _ _
        · rw [Set.indicator_of_notMem hka, Set.indicator_of_notMem hka, smul_zero] }
  refine lin.mkContinuous (latSpacing M) fun f => ?_
  rw [← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp]
  change ‖(memLp_cubeDiff hM α μ f.toLp).toLp _‖ ≤ latSpacing M * ‖f.toLp‖
  have hle : ‖(memLp_cubeDiff hM α μ f.toLp).toLp _‖ ≤ ‖(latSpacing M : ℂ) • f.toLp‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (memLp_cubeDiff hM α μ f.toLp).aestronglyMeasurable ?_)
    filter_upwards [Lp.coeFn_smul (latSpacing M : ℂ) f.toLp] with k hsm
    rw [hsm, Pi.smul_apply]
    by_cases hka : k ∈ latCube M α
    · rw [Set.indicator_of_mem hka, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (latSpacing_pos hM).le]
      have hdiff : |k μ - latMom M α μ| ≤ latSpacing M := by
        have h1 : |k μ - latMom M α μ| = ‖(k - latMom M α) μ‖ := rfl
        exact h1 ▸ (PiLp.norm_apply_le (k - latMom M α) μ).trans (norm_sub_latMom_le_latSpacing hM hka)
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg (f.toLp k))
    · rw [Set.indicator_of_notMem hka, norm_zero]; exact norm_nonneg _
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (latSpacing_pos hM).le] at hle

private lemma cubeDiffCLM_coeFn_ae {M : ℕ} (hM : 1 ≤ M) (α : Fin 3 → ℤ) (μ : Fin 3)
    (f : TransversePhotonSpace 3) :
    ((cubeDiffCLM hM α μ f).toLp : Vec3 → Vec3C) =ᵐ[volume]
      (latCube M α).indicator (fun k : Vec3 => ((k μ - latMom M α μ : ℝ) : ℂ) • f.toLp k) :=
  (memLp_cubeDiff hM α μ f.toLp).coeFn_toLp

private lemma cubeIndicatorCLM_mem_multOp_domain {M : ℕ} (α : Fin 3 → ℤ)
    {m : Vec3 → ℝ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ k ∈ latCube M α, |m k| ≤ C) (f : TransversePhotonSpace 3) :
    cubeIndicatorCLM M α f ∈ (transverseMultOp 3 hm).toPMap.domain := by
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => ((m k : ℝ) : ℂ) • (cubeIndicatorCLM M α f).toLp k) (volume : Measure Vec3) :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine ((Lp.memLp f.toLp).const_smul (C : ℂ)).mono hmeas ?_
  filter_upwards [transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) f] with k hk
  simp only [Pi.smul_apply]
  change ‖((m k : ℝ) : ℂ) • (transverseIndicatorCLM (latCube M α) _ f).toLp k‖ ≤ _
  rw [hk]
  by_cases hka : k ∈ latCube M α
  · rw [Set.indicator_of_mem hka, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbd k hka) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hka, smul_zero, norm_zero]; exact norm_nonneg _

private def diffMomCLM (Λ δ R : ℝ) {M : ℕ} (hM : 1 ≤ M) (μ : Fin 3) :
    TransversePhotonSpace 3 →L[ℂ] TransversePhotonSpace 3 :=
  ∑ α ∈ highCubes Λ δ R M, cubeDiffCLM hM α μ

private lemma diffMomCLM_isSelfAdjoint (Λ δ R : ℝ) {M : ℕ} (hM : 1 ≤ M) (μ : Fin 3) :
    IsSelfAdjoint (diffMomCLM Λ δ R hM μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hcube_sym : ∀ α : Fin 3 → ℤ, ∀ f g : TransversePhotonSpace 3,
      ⟪cubeDiffCLM hM α μ f, g⟫_ℂ = ⟪f, cubeDiffCLM hM α μ g⟫_ℂ := fun α f g => by
    rw [← TransversePhotonSpace.inner_toLp, ← TransversePhotonSpace.inner_toLp, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cubeDiffCLM_coeFn_ae hM α μ f, cubeDiffCLM_coeFn_ae hM α μ g] with k h1 h2
    rw [h1, h2]
    by_cases hka : k ∈ latCube M α
    · rw [Set.indicator_of_mem hka, Set.indicator_of_mem hka, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · rw [Set.indicator_of_notMem hka, Set.indicator_of_notMem hka, inner_zero_left, inner_zero_right]
  intro f g
  change ⟪(∑ α ∈ highCubes Λ δ R M, cubeDiffCLM hM α μ) f, g⟫_ℂ =
    ⟪f, (∑ α ∈ highCubes Λ δ R M, cubeDiffCLM hM α μ) g⟫_ℂ
  rw [sum_apply, sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun α _ => hcube_sym α f g

private lemma norm_diffMomCLM_le (Λ δ R : ℝ) {M : ℕ} (hM : 1 ≤ M) (μ : Fin 3) :
    ‖diffMomCLM Λ δ R hM μ‖ ≤ latSpacing M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (latSpacing_pos hM).le fun f => ?_
  have hsq : ‖diffMomCLM Λ δ R hM μ f‖ ^ 2 ≤ (latSpacing M * ‖f‖) ^ 2 := by
    rw [← TransversePhotonSpace.norm_toLp, ← TransversePhotonSpace.norm_toLp,
      L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral, ← integral_const_mul]
    have hcoe : (diffMomCLM Λ δ R hM μ f).toLp = ∑ α ∈ highCubes Λ δ R M, (cubeDiffCLM hM α μ f).toLp := by
      have h1 : diffMomCLM Λ δ R hM μ f = ∑ α ∈ highCubes Λ δ R M, cubeDiffCLM hM α μ f := by
        dsimp only [diffMomCLM]; rw [sum_apply]
      rw [h1]
      have : ∀ s : Finset (Fin 3 → ℤ),
          (∑ α ∈ s, cubeDiffCLM hM α μ f).toLp = ∑ α ∈ s, (cubeDiffCLM hM α μ f).toLp := fun s => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      exact this _
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      (((Lp.memLp f.toLp).norm.integrable_sq).const_mul _) ?_
    have hsum_ae := lp_coeFn_finsetSum (highCubes Λ δ R M) (fun α => (cubeDiffCLM hM α μ f).toLp)
    have hα_ae : ∀ᵐ k ∂(volume : Measure Vec3), ∀ α ∈ highCubes Λ δ R M,
        (cubeDiffCLM hM α μ f).toLp k =
          (latCube M α).indicator (fun q => ((q μ - latMom M α μ : ℝ) : ℂ) • f.toLp q) k :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun α _ => cubeDiffCLM_coeFn_ae hM α μ f
    filter_upwards [hsum_ae, hα_ae] with k hksum hkα
    rw [hcoe, hksum]
    by_cases hex : ∃ α ∈ highCubes Λ δ R M, k ∈ latCube M α
    · obtain ⟨α₀, hα₀, hkα₀⟩ := hex
      have hsingle : ∑ α ∈ highCubes Λ δ R M, (cubeDiffCLM hM α μ f).toLp k =
          ((k μ - latMom M α₀ μ : ℝ) : ℂ) • f.toLp k := by
        rw [Finset.sum_eq_single α₀]
        · rw [hkα α₀ hα₀, Set.indicator_of_mem hkα₀]
        · intro β hβ hne
          rw [hkα β hβ, Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_latCube hM hne.symm) hkα₀)]
        · intro hnot; exact (hnot hα₀).elim
      rw [hsingle, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hdiff : |k μ - latMom M α₀ μ| ≤ latSpacing M := by
        have h1 : |k μ - latMom M α₀ μ| = ‖(k - latMom M α₀) μ‖ := rfl
        exact h1 ▸ (PiLp.norm_apply_le (k - latMom M α₀) μ).trans (norm_sub_latMom_le_latSpacing hM hkα₀)
      have hsq_d : |k μ - latMom M α₀ μ| ^ 2 ≤ (latSpacing M) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (latSpacing_pos hM).le).mpr hdiff
      exact mul_le_mul_of_nonneg_right hsq_d (sq_nonneg _)
    · push Not at hex
      have hzero : ∑ α ∈ highCubes Λ δ R M, (cubeDiffCLM hM α μ f).toLp k = 0 :=
        Finset.sum_eq_zero fun α hα => by rw [hkα α hα, Set.indicator_of_notMem (hex α hα)]
      rw [hzero, norm_zero, zero_pow two_ne_zero]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (latSpacing_pos hM).le (norm_nonneg _))).mp hsq

private lemma diffMomCLM_apply_cube {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (μ : Fin 3)
    {α : Fin 3 → ℤ} (hα : α ∈ highCubes Λ δ R M) (f : TransversePhotonSpace 3) :
    diffMomCLM Λ δ R hM μ (cubeIndicatorCLM M α f) = cubeDiffCLM hM α μ f := by
  dsimp only [diffMomCLM]
  rw [sum_apply, Finset.sum_eq_single α]
  · apply TransversePhotonSpace.ext_ae
    filter_upwards [cubeDiffCLM_coeFn_ae hM α μ (cubeIndicatorCLM M α f),
      cubeDiffCLM_coeFn_ae hM α μ f,
      transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) f] with k h1 h2 h3
    rw [h1, h2]
    by_cases hka : k ∈ latCube M α
    · rw [Set.indicator_of_mem hka, Set.indicator_of_mem hka]
      change ((k μ - latMom M α μ : ℝ) : ℂ) • (transverseIndicatorCLM (latCube M α) _ f).toLp k = _
      rw [h3, Set.indicator_of_mem hka]
    · rw [Set.indicator_of_notMem hka, Set.indicator_of_notMem hka]
  · intro β _ hne
    apply TransversePhotonSpace.ext_ae
    filter_upwards [cubeDiffCLM_coeFn_ae hM β μ (cubeIndicatorCLM M α f),
      transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) f,
      Lp.coeFn_zero (Vec3C) 2 (volume : Measure Vec3)] with k h1 h2 h0
    change (cubeDiffCLM hM β μ (cubeIndicatorCLM M α f)).toLp k = (0 : AmbientPhotonSpace) k
    rw [h1, h0, Pi.zero_apply]
    by_cases hkβ : k ∈ latCube M β
    · have hnot : k ∉ latCube M α := Set.disjoint_left.mp (disjoint_latCube hM hne) hkβ
      rw [Set.indicator_of_mem hkβ]
      change ((k μ - latMom M β μ : ℝ) : ℂ) • (transverseIndicatorCLM (latCube M α) _ f).toLp k = 0
      rw [h2, Set.indicator_of_notMem hnot, smul_zero]
    · rw [Set.indicator_of_notMem hkβ]
  · intro hnot; exact (hnot hα).elim

private lemma photonMomentumOp_sub_highStep_eq_diffMom {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (μ : Fin 3) {α : Fin 3 → ℤ} (hα : α ∈ highCubes Λ δ R M) (f : TransversePhotonSpace 3) :
    ∃ hmem : cubeIndicatorCLM M α f ∈ (photonMomentumOp 3 μ).toPMap.domain,
      (photonMomentumOp 3 μ).toPMap ⟨cubeIndicatorCLM M α f, hmem⟩ -
        highStepMomCLM Λ δ R M μ (cubeIndicatorCLM M α f) =
      diffMomCLM Λ δ R hM μ (cubeIndicatorCLM M α f) := by
  have hmem : cubeIndicatorCLM M α f ∈ (photonMomentumOp 3 μ).toPMap.domain :=
    cubeIndicatorCLM_mem_multOp_domain α (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable
      (add_nonneg (norm_nonneg _) (latSpacing_pos hM).le)
      (fun k hk => by
        have h1 : |k μ| ≤ ‖k‖ := PiLp.norm_apply_le k μ
        have h2 : ‖k‖ ≤ ‖latMom M α‖ + ‖k - latMom M α‖ := by
          have := norm_add_le (latMom M α) (k - latMom M α); rwa [add_sub_cancel] at this
        linarith [norm_sub_latMom_le_latSpacing hM hk])
      f
  refine ⟨hmem, ?_⟩
  rw [highStepMomCLM_apply_cube hM μ hα, diffMomCLM_apply_cube hM μ hα]
  apply TransversePhotonSpace.ext_ae
  filter_upwards [Lp.coeFn_sub ((photonMomentumOp 3 μ).toPMap ⟨cubeIndicatorCLM M α f, hmem⟩).toLp
      (((latMom M α μ : ℝ) : ℂ) • cubeIndicatorCLM M α f).toLp,
    transverseMultOp_coeFn_ae 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable ⟨cubeIndicatorCLM M α f, hmem⟩,
    Lp.coeFn_smul ((latMom M α μ : ℝ) : ℂ) (cubeIndicatorCLM M α f).toLp,
    transverseIndicatorCLM_coeFn_ae (latCube M α) (measurableSet_latCube M α) f,
    cubeDiffCLM_coeFn_ae hM α μ f] with k hsub hm hsm hind hdiff
  change (((photonMomentumOp 3 μ).toPMap ⟨cubeIndicatorCLM M α f, hmem⟩).toLp -
    (((latMom M α μ : ℝ) : ℂ) • cubeIndicatorCLM M α f).toLp) k = (cubeDiffCLM hM α μ f).toLp k
  rw [hsub, Pi.sub_apply]
  change ((transverseMultOp 3 (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable).toPMap
      ⟨cubeIndicatorCLM M α f, hmem⟩).toLp k -
    (((latMom M α μ : ℝ) : ℂ) • (cubeIndicatorCLM M α f).toLp) k = (cubeDiffCLM hM α μ f).toLp k
  rw [hm, hsm, Pi.smul_apply, hdiff]
  change ((k μ : ℝ) : ℂ) • (transverseIndicatorCLM (latCube M α) _ f).toLp k -
    ((latMom M α μ : ℝ) : ℂ) • (transverseIndicatorCLM (latCube M α) _ f).toLp k = _
  rw [hind]
  by_cases hka : k ∈ latCube M α
  · rw [Set.indicator_of_mem hka, Set.indicator_of_mem hka, ← sub_smul]
    congr 1; push_cast; ring
  · rw [Set.indicator_of_notMem hka, Set.indicator_of_notMem hka, smul_zero, smul_zero, sub_zero]

/-! #### Generic Orthonormal `HilbertTensor` Helpers -/

private lemma hilbertTensor_re_inner_sum_orthonormal_right {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (x y : ι → E) (e : ι → F) (he : Orthonormal ℂ e) :
    (⟪∑ i : ι, tmulHilbert (x i) (e i), ∑ i : ι, tmulHilbert (y i) (e i)⟫_ℂ).re =
      ∑ i : ι, (⟪x i, y i⟫_ℂ).re := by
  classical
  have hinner : ⟪∑ i : ι, tmulHilbert (x i) (e i), ∑ i : ι, tmulHilbert (y i) (e i)⟫_ℂ =
      ∑ i : ι, ⟪x i, y i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_tmulHilbert, orthonormal_iff_ite.mp he i i]; simp
    · intro j _ hji
      rw [inner_tmulHilbert, orthonormal_iff_ite.mp he i j,
        ite_eq_right_iff.mpr (fun h => (hji h.symm).elim), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hinner, Complex.re_sum]

private lemma hilbertTensor_norm_sq_sum_orthonormal_right {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (x : ι → E) (e : ι → F) (he : Orthonormal ℂ e) :
    ‖∑ i : ι, tmulHilbert (x i) (e i)‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
    hilbertTensor_re_inner_sum_orthonormal_right x x e he]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (x i)

private lemma hilbertTensor_re_inner_sum_orthonormal_left {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (u : ι → E) (hu : Orthonormal ℂ u) (y z : ι → F) :
    (⟪∑ r : ι, tmulHilbert (u r) (y r), ∑ r : ι, tmulHilbert (u r) (z r)⟫_ℂ).re =
      ∑ r : ι, (⟪y r, z r⟫_ℂ).re := by
  classical
  have hinner : ⟪∑ r : ι, tmulHilbert (u r) (y r), ∑ r : ι, tmulHilbert (u r) (z r)⟫_ℂ =
      ∑ r : ι, ⟪y r, z r⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_tmulHilbert, orthonormal_iff_ite.mp hu r r]; simp
    · intro s _ hsr
      rw [inner_tmulHilbert, orthonormal_iff_ite.mp hu r s,
        ite_eq_right_iff.mpr (fun h => (hsr h.symm).elim), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  rw [hinner, Complex.re_sum]

private lemma hilbertTensor_norm_sq_sum_orthonormal_left {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (u : ι → E) (hu : Orthonormal ℂ u) (y : ι → F) :
    ‖∑ r : ι, tmulHilbert (u r) (y r)‖ ^ 2 = ∑ r : ι, ‖y r‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
    hilbertTensor_re_inner_sum_orthonormal_left u hu y y]
  exact Finset.sum_congr rfl fun r _ => inner_self_eq_norm_sq (𝕜 := ℂ) (y r)

private lemma exists_left_orthonormal_decomp {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (x : ι → E) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ι → ℂ),
      Orthonormal ℂ u ∧
      ∀ y : ι → F, ∑ i : ι, tmulHilbert (x i) (y i) =
        ∑ r : Fin m, tmulHilbert (u r) (∑ i : ι, c r i • y i) := by
  let W : Submodule ℂ E := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  let m : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let u : Fin m → E := fun r => (b r : E)
  let c : Fin m → ι → ℂ := fun r i => ⟪u r, x i⟫_ℂ
  have hu : Orthonormal ℂ u := b.orthonormal
  refine ⟨m, u, c, hu, fun y => ?_⟩
  have hx_exp : ∀ i : ι, x i = ∑ r : Fin m, c r i • u r := fun i => by
    have hmem : x i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hrepr := congrArg Subtype.val (b.sum_repr' ⟨x i, hmem⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
    exact hrepr.symm
  calc ∑ i : ι, tmulHilbert (x i) (y i)
      = ∑ i : ι, ∑ r : Fin m, c r i • tmulHilbert (u r) (y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hx_exp i]
        rw [tmulHilbert_sum_left]
        exact Finset.sum_congr rfl fun r _ => tmulHilbert_smul_left _ _ _
    _ = ∑ r : Fin m, ∑ i : ι, tmulHilbert (u r) (c r i • y i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => (tmulHilbert_smul_right _ _ _).symm
    _ = ∑ r : Fin m, tmulHilbert (u r) (∑ i : ι, c r i • y i) :=
        Finset.sum_congr rfl fun r _ => (tmulHilbert_sum_right _ _ _).symm

private lemma symTprod_update_sub {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (x : Fin n → ℌ) (i : Fin n) (u v : ℌ) :
    SymHilbert.symTprod (Function.update x i (u - v)) =
      SymHilbert.symTprod (Function.update x i u) - SymHilbert.symTprod (Function.update x i v) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i (u - v)))) = _
  rw [MultilinearMap.map_update_sub, map_sub, map_sub]; rfl

private lemma symTprod_update_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (x : Fin n → ℌ) (i : Fin n) (c : ℂ) (u : ℌ) :
    SymHilbert.symTprod (Function.update x i (c • u)) =
      c • SymHilbert.symTprod (Function.update x i u) := by
  change SymHilbert.ofTensor n (TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update x i (c • u)))) = _
  rw [MultilinearMap.map_update_smul, map_smul, map_smul]; rfl

private lemma lowPhotonSpace_multOp_mem (Λ : ℝ) {m : Vec3 → ℝ} (hm : Measurable m)
    (u : LowPhotonSpace Λ) (hu : u.1 ∈ (transverseMultOp 3 hm).toPMap.domain) :
    (transverseMultOp 3 hm).toPMap ⟨u.1, hu⟩ ∈ LowPhotonSpace Λ := by
  rw [mem_lowPhotonSpace_iff]
  obtain ⟨h', heq⟩ := transverseIndicatorCLM_comm_multOp {k : Vec3 | ‖k‖ ≤ Λ}
    (isClosed_le continuous_norm continuous_const).measurableSet hm ⟨u.1, hu⟩
  have hu_eq : transverseUVProj Λ u.1 = u.1 := (mem_lowPhotonSpace_iff Λ u.1).mp u.2
  have hsub : (⟨transverseUVProj Λ u.1, h'⟩ : (transverseMultOp 3 hm).toPMap.domain) = ⟨u.1, hu⟩ :=
    Subtype.ext hu_eq
  exact heq.symm.trans (congrArg (transverseMultOp 3 hm).toPMap hsub)

private lemma highPhotonSpace_multOp_mem (Λ : ℝ) {m : Vec3 → ℝ} (hm : Measurable m)
    (v : HighPhotonSpace Λ) (hv : v.1 ∈ (transverseMultOp 3 hm).toPMap.domain) :
    (transverseMultOp 3 hm).toPMap ⟨v.1, hv⟩ ∈ HighPhotonSpace Λ := by
  rw [mem_highPhotonSpace_iff]
  obtain ⟨h', heq⟩ := transverseIndicatorCLM_comm_multOp {k : Vec3 | ‖k‖ ≤ Λ}
    (isClosed_le continuous_norm continuous_const).measurableSet hm ⟨v.1, hv⟩
  have hv_eq : transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet v.1 = 0 :=
    (mem_highPhotonSpace_iff Λ v.1).mp v.2
  have hsub : (⟨transverseIndicatorCLM {k : Vec3 | ‖k‖ ≤ Λ}
      (isClosed_le continuous_norm continuous_const).measurableSet v.1, h'⟩ :
      (transverseMultOp 3 hm).toPMap.domain) = 0 :=
    Subtype.ext hv_eq
  exact heq.symm.trans (by rw [hsub, LinearPMap.map_zero])

private def highCubeSub (Λ δ R : ℝ) {M : ℕ} (_hM : 1 ≤ M) (_hsp : latSpacing M < δ / 4) :
    Submodule ℂ (HighPhotonSpace Λ) :=
  Submodule.span ℂ { v : HighPhotonSpace Λ |
    ∃ α ∈ highCubes Λ δ R M, ∃ f : TransversePhotonSpace 3, v.1 = cubeIndicatorCLM M α f }

private lemma highCubeSub_mem_photonEnergyOp {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hsp : latSpacing M < δ / 4) (v : HighPhotonSpace Λ) (hv : v ∈ highCubeSub Λ δ R hM hsp) :
    ∃ h : v.1 ∈ (photonEnergyOp 3).toPMap.domain,
      (photonEnergyOp 3).toPMap ⟨v.1, h⟩ ∈ HighPhotonSpace Λ := by
  have hdom : v.1 ∈ (photonEnergyOp 3).toPMap.domain := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro w ⟨α, _, f, hw⟩
      rw [hw]
      exact cubeIndicatorCLM_mem_multOp_domain α continuous_norm.measurable
        (add_nonneg (norm_nonneg _) (latSpacing_pos hM).le)
        (fun k hk => by
          rw [abs_of_nonneg (norm_nonneg k)]
          have htri : ‖k‖ ≤ ‖latMom M α‖ + ‖k - latMom M α‖ := by
            have := norm_add_le (latMom M α) (k - latMom M α); rwa [add_sub_cancel] at this
          linarith [norm_sub_latMom_le_latSpacing hM hk])
        f
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  exact ⟨hdom, highPhotonSpace_multOp_mem Λ continuous_norm.measurable v hdom⟩

private lemma highCubeSub_mem_photonMomentumOp {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hsp : latSpacing M < δ / 4) (μ : Fin 3) (v : HighPhotonSpace Λ)
    (hv : v ∈ highCubeSub Λ δ R hM hsp) :
    ∃ h : v.1 ∈ (photonMomentumOp 3 μ).toPMap.domain,
      (photonMomentumOp 3 μ).toPMap ⟨v.1, h⟩ ∈ HighPhotonSpace Λ ∧
      (photonMomentumOp 3 μ).toPMap ⟨v.1, h⟩ - highStepMomCLM Λ δ R M μ v.1 =
        diffMomCLM Λ δ R hM μ v.1 := by
  have hmain : ∃ h : v.1 ∈ (photonMomentumOp 3 μ).toPMap.domain,
      (photonMomentumOp 3 μ).toPMap ⟨v.1, h⟩ - highStepMomCLM Λ δ R M μ v.1 =
        diffMomCLM Λ δ R hM μ v.1 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro w ⟨α, hα, f, hw⟩
      obtain ⟨hmem, heq⟩ := photonMomentumOp_sub_highStep_eq_diffMom (Λ := Λ) (δ := δ) (R := R) hM μ hα f
      refine ⟨hw.symm ▸ hmem, ?_⟩
      have hsub : (⟨w.1, hw.symm ▸ hmem⟩ : (photonMomentumOp 3 μ).toPMap.domain) =
          ⟨cubeIndicatorCLM M α f, hmem⟩ := Subtype.ext hw
      rw [hsub, hw]; exact heq
    · refine ⟨Submodule.zero_mem _, ?_⟩
      have hz : (⟨(0 : HighPhotonSpace Λ).1, Submodule.zero_mem _⟩ : (photonMomentumOp 3 μ).toPMap.domain) = 0 := rfl
      rw [hz, LinearPMap.map_zero, Submodule.coe_zero, map_zero, map_zero, sub_zero]
    · rintro a b _ _ ⟨ha, heqa⟩ ⟨hb, heqb⟩
      refine ⟨Submodule.add_mem _ ha hb, ?_⟩
      have hsub : (⟨(a + b).1, Submodule.add_mem _ ha hb⟩ : (photonMomentumOp 3 μ).toPMap.domain) =
          ⟨a.1, ha⟩ + ⟨b.1, hb⟩ := rfl
      rw [hsub, (photonMomentumOp 3 μ).toPMap.map_add, Submodule.coe_add, map_add, map_add]
      calc (photonMomentumOp 3 μ).toPMap ⟨a.1, ha⟩ + (photonMomentumOp 3 μ).toPMap ⟨b.1, hb⟩ -
              (highStepMomCLM Λ δ R M μ a.1 + highStepMomCLM Λ δ R M μ b.1)
          = ((photonMomentumOp 3 μ).toPMap ⟨a.1, ha⟩ - highStepMomCLM Λ δ R M μ a.1) +
              ((photonMomentumOp 3 μ).toPMap ⟨b.1, hb⟩ - highStepMomCLM Λ δ R M μ b.1) := by abel
        _ = diffMomCLM Λ δ R hM μ a.1 + diffMomCLM Λ δ R hM μ b.1 := by rw [heqa, heqb]
    · rintro c a _ ⟨ha, heqa⟩
      refine ⟨Submodule.smul_mem _ c ha, ?_⟩
      have hsub : (⟨(c • a).1, Submodule.smul_mem _ c ha⟩ : (photonMomentumOp 3 μ).toPMap.domain) =
          c • ⟨a.1, ha⟩ := rfl
      rw [hsub, (photonMomentumOp 3 μ).toPMap.map_smul, SetLike.val_smul, map_smul, map_smul, ← smul_sub, heqa]
  obtain ⟨h, heq⟩ := hmain
  exact ⟨h, highPhotonSpace_multOp_mem Λ (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable v h, heq⟩

private lemma norm_dGamma_ofCLM_le_of_sector_zero {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) (N : ℕ)
    {ψ : FockSpace ℌ} (hψ_zero : ∀ q > N, ψ q = 0) :
    ∃ hmem : ψ ∈ (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap.domain,
      ‖(dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap ⟨ψ, hmem⟩‖ ≤ (N : ℝ) * ‖B‖ * ‖ψ‖ := by
  have hfin : ψ ∈ finiteParticle ℌ :=
    (Set.finite_Iic N).subset fun n hn => not_lt.mp fun hgt => hn (hψ_zero n hgt)
  have hmem : ψ ∈ (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap.domain :=
    finiteParticle_le_dGamma_ofCLM B hB hfin
  refine ⟨hmem, ?_⟩
  let T := SelfAdjointOperator.ofCLM B hB
  have hsec_eq : ∀ q : ℕ, ((dGamma T).toPMap ⟨ψ, hmem⟩) q = dGammaSectorBounded q B (ψ q) := fun q => by
    rw [dGamma_apply]
    have hstep : ∀ (S₁ S₂ : SelfAdjointOperator (SymHilbert q ℌ)) (_hS : S₁ = S₂)
        (x : SymHilbert q ℌ) (h1 : x ∈ S₁.toPMap.domain) (h2 : x ∈ S₂.toPMap.domain),
        S₁.toPMap ⟨x, h1⟩ = S₂.toPMap ⟨x, h2⟩ := by
      rintro _ _ rfl _ _ _; rfl
    exact hstep _ _ (dGammaSector_ofCLM q B hB) (ψ q) (hmem.1 q) trivial
  have hsq : ‖(dGamma T).toPMap ⟨ψ, hmem⟩‖ ^ 2 ≤ ((N : ℝ) * ‖B‖ * ‖ψ‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
    have hs1 : Summable fun q : ℕ => ‖((dGamma T).toPMap ⟨ψ, hmem⟩) q‖ ^ 2 :=
      ((lp.memℓp ((dGamma T).toPMap ⟨ψ, hmem⟩)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun q => by simp
    have hs2 : Summable fun q : ℕ => ((N : ℝ) * ‖B‖) ^ 2 * ‖ψ q‖ ^ 2 :=
      (((lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun q => by simp).mul_left _
    refine Summable.tsum_le_tsum (fun q => ?_) hs1 hs2
    rw [hsec_eq q]
    by_cases hq : q ≤ N
    · have h1 : ‖dGammaSectorBounded q B (ψ q)‖ ≤ ((N : ℝ) * ‖B‖) * ‖ψ q‖ := by
        calc ‖dGammaSectorBounded q B (ψ q)‖
            ≤ ‖dGammaSectorBounded q B‖ * ‖ψ q‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((q : ℝ) * ‖B‖) * ‖ψ q‖ := mul_le_mul_of_nonneg_right (norm_dGammaSectorBounded_le q B) (norm_nonneg _)
          _ ≤ ((N : ℝ) * ‖B‖) * ‖ψ q‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (norm_nonneg B)) (norm_nonneg _)
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      rwa [mul_pow] at this
    · have h0 : ψ q = 0 := hψ_zero q (Nat.lt_of_not_ge hq)
      rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma fockLowIncl_mem_lowAnnulusCore {Λ : ℝ} {φ : FockSpace (LowPhotonSpace Λ)}
    (hφ : φ ∈ finiteParticleCore (lowAnnulusInLow Λ)) :
    fockLowIncl Λ φ ∈ finiteParticleCore (lowAnnulusSpace Λ) := by
  refine finiteParticleCore_induction (D := lowAnnulusInLow Λ)
    (fun u => fockLowIncl Λ u ∈ finiteParticleCore (lowAnnulusSpace Λ)) ?_ ?_ ?_ ?_ hφ
  · intro n x hx
    dsimp only [fockLowIncl]
    rw [secondQuantIsometry_sectorIncl, SymHilbert.map_symTprod]
    exact Submodule.mem_iSup_of_mem n ⟨SymHilbert.symTprod (fun i => (x i).1),
      Submodule.subset_span ⟨fun i => (x i).1, hx, rfl⟩, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma fockHighIncl_Pf_sub_K_eq_D {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    (μ : Fin 3) {χ : FockSpace (HighPhotonSpace Λ)}
    (hχ : χ ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp)) :
    let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
    let D_op := SelfAdjointOperator.ofCLM (diffMomCLM Λ δ R hM μ) (diffMomCLM_isSelfAdjoint Λ δ R hM μ)
    ∃ (hPf : fockHighIncl Λ χ ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain)
      (hK : fockHighIncl Λ χ ∈ (dGamma K_op).toPMap.domain)
      (hD : fockHighIncl Λ χ ∈ (dGamma D_op).toPMap.domain),
      (dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ χ, hPf⟩ - (dGamma K_op).toPMap ⟨fockHighIncl Λ χ, hK⟩ =
        (dGamma D_op).toPMap ⟨fockHighIncl Λ χ, hD⟩ := by
  intro K_op D_op
  refine finiteParticleCore_induction (D := highCubeSub Λ δ R hM hsp)
    (fun u => ∃ (hPf : fockHighIncl Λ u ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain)
      (hK : fockHighIncl Λ u ∈ (dGamma K_op).toPMap.domain)
      (hD : fockHighIncl Λ u ∈ (dGamma D_op).toPMap.domain),
      (dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ u, hPf⟩ - (dGamma K_op).toPMap ⟨fockHighIncl Λ u, hK⟩ =
        (dGamma D_op).toPMap ⟨fockHighIncl Λ u, hD⟩)
    ?_ ?_ ?_ ?_ hχ
  · intro n x hx
    have hhi : fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)) =
        sectorIncl n (SymHilbert.symTprod (fun i => (x i).1)) := by
      dsimp only [fockHighIncl]; rw [secondQuantIsometry_sectorIncl, SymHilbert.map_symTprod]; rfl
    have hx_P : ∀ i, (x i).1 ∈ (photonMomentumOp 3 μ).toPMap.domain := fun i =>
      (highCubeSub_mem_photonMomentumOp hM hsp μ (x i) (hx i)).1
    have hPf : fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)) ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain := by
      rw [hhi]
      exact sectorIncl_mem_dGamma (photonMomentumOp 3 μ) n
        ((dGammaSectorPre_le_dGammaSector n (photonMomentumOp 3 μ)).1
          (symTprod_mem_symCore (fun i => ⟨(x i).1, hx_P i⟩)))
    have hK : fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)) ∈ (dGamma K_op).toPMap.domain := by
      rw [hhi]
      exact sectorIncl_mem_dGamma K_op n
        ((dGammaSectorPre_le_dGammaSector n K_op).1
          (symTprod_mem_symCore (fun i => (⟨(x i).1, trivial⟩ : K_op.toPMap.domain))))
    have hD : fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)) ∈ (dGamma D_op).toPMap.domain := by
      rw [hhi]
      exact sectorIncl_mem_dGamma D_op n
        ((dGammaSectorPre_le_dGammaSector n D_op).1
          (symTprod_mem_symCore (fun i => (⟨(x i).1, trivial⟩ : D_op.toPMap.domain))))
    refine ⟨hPf, hK, hD, ?_⟩
    have hsP : (⟨fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)), hPf⟩ :
        (dGamma (photonMomentumOp 3 μ)).toPMap.domain) =
        ⟨sectorIncl n (SymHilbert.symTprod (fun i => (x i).1)), hhi ▸ hPf⟩ := Subtype.ext hhi
    have hsK : (⟨fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)), hK⟩ : (dGamma K_op).toPMap.domain) =
        ⟨sectorIncl n (SymHilbert.symTprod (fun i => (x i).1)), hhi ▸ hK⟩ := Subtype.ext hhi
    have hsD : (⟨fockHighIncl Λ (sectorIncl n (SymHilbert.symTprod x)), hD⟩ : (dGamma D_op).toPMap.domain) =
        ⟨sectorIncl n (SymHilbert.symTprod (fun i => (x i).1)), hhi ▸ hD⟩ := Subtype.ext hhi
    rw [hsP, hsK, hsD,
      dGamma_sectorIncl_symTprod (photonMomentumOp 3 μ) n (fun i => ⟨(x i).1, hx_P i⟩),
      dGamma_sectorIncl_symTprod K_op n (fun i => (⟨(x i).1, trivial⟩ : K_op.toPMap.domain)),
      dGamma_sectorIncl_symTprod D_op n (fun i => (⟨(x i).1, trivial⟩ : D_op.toPMap.domain)),
      ← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← symTprod_update_sub]
    congr 1; congr 1
    exact (highCubeSub_mem_photonMomentumOp hM hsp μ (x r) (hx r)).2.2
  · have h0 : fockHighIncl Λ 0 = 0 := map_zero _
    refine ⟨h0.symm ▸ Submodule.zero_mem _, h0.symm ▸ Submodule.zero_mem _, h0.symm ▸ Submodule.zero_mem _, ?_⟩
    have hzP : (⟨fockHighIncl Λ 0, h0.symm ▸ Submodule.zero_mem _⟩ : (dGamma (photonMomentumOp 3 μ)).toPMap.domain) = 0 := Subtype.ext h0
    have hzK : (⟨fockHighIncl Λ 0, h0.symm ▸ Submodule.zero_mem _⟩ : (dGamma K_op).toPMap.domain) = 0 := Subtype.ext h0
    have hzD : (⟨fockHighIncl Λ 0, h0.symm ▸ Submodule.zero_mem _⟩ : (dGamma D_op).toPMap.domain) = 0 := Subtype.ext h0
    rw [hzP, hzK, hzD, LinearPMap.map_zero, LinearPMap.map_zero, LinearPMap.map_zero, sub_zero]
  · rintro u₁ u₂ _ _ ⟨hP1, hK1, hD1, heq1⟩ ⟨hP2, hK2, hD2, heq2⟩
    have hP12 : fockHighIncl Λ (u₁ + u₂) ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain := by
      rw [map_add]; exact Submodule.add_mem _ hP1 hP2
    have hK12 : fockHighIncl Λ (u₁ + u₂) ∈ (dGamma K_op).toPMap.domain := by
      rw [map_add]; exact Submodule.add_mem _ hK1 hK2
    have hD12 : fockHighIncl Λ (u₁ + u₂) ∈ (dGamma D_op).toPMap.domain := by
      rw [map_add]; exact Submodule.add_mem _ hD1 hD2
    refine ⟨hP12, hK12, hD12, ?_⟩
    have hsP : (⟨_, hP12⟩ : (dGamma (photonMomentumOp 3 μ)).toPMap.domain) = ⟨_, hP1⟩ + ⟨_, hP2⟩ := Subtype.ext (map_add _ _ _)
    have hsK : (⟨_, hK12⟩ : (dGamma K_op).toPMap.domain) = ⟨_, hK1⟩ + ⟨_, hK2⟩ := Subtype.ext (map_add _ _ _)
    have hsD : (⟨_, hD12⟩ : (dGamma D_op).toPMap.domain) = ⟨_, hD1⟩ + ⟨_, hD2⟩ := Subtype.ext (map_add _ _ _)
    rw [hsP, hsK, hsD, (dGamma (photonMomentumOp 3 μ)).toPMap.map_add, (dGamma K_op).toPMap.map_add,
      (dGamma D_op).toPMap.map_add, ← heq1, ← heq2]
    abel
  · rintro c u₁ _ ⟨hP1, hK1, hD1, heq1⟩
    have hPc : fockHighIncl Λ (c • u₁) ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain := by
      rw [map_smul]; exact Submodule.smul_mem _ c hP1
    have hKc : fockHighIncl Λ (c • u₁) ∈ (dGamma K_op).toPMap.domain := by
      rw [map_smul]; exact Submodule.smul_mem _ c hK1
    have hDc : fockHighIncl Λ (c • u₁) ∈ (dGamma D_op).toPMap.domain := by
      rw [map_smul]; exact Submodule.smul_mem _ c hD1
    refine ⟨hPc, hKc, hDc, ?_⟩
    have hsP : (⟨_, hPc⟩ : (dGamma (photonMomentumOp 3 μ)).toPMap.domain) = c • ⟨_, hP1⟩ := Subtype.ext (map_smul _ _ _)
    have hsK : (⟨_, hKc⟩ : (dGamma K_op).toPMap.domain) = c • ⟨_, hK1⟩ := Subtype.ext (map_smul _ _ _)
    have hsD : (⟨_, hDc⟩ : (dGamma D_op).toPMap.domain) = c • ⟨_, hD1⟩ := Subtype.ext (map_smul _ _ _)
    rw [hsP, hsK, hsD, (dGamma (photonMomentumOp 3 μ)).toPMap.map_smul, (dGamma K_op).toPMap.map_smul,
      (dGamma D_op).toPMap.map_smul, ← smul_sub, heq1]

private lemma bandCore_exists_raw_eigen_sum {Λ δ R : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {Ψ : FockSpace (TransversePhotonSpace 3)} (hΨ : Ψ ∈ BandCore Λ δ R N) :
    ∃ (k : ℕ) (φ : Fin k → FockSpace (LowPhotonSpace Λ))
      (χ : Fin k → FockSpace (HighPhotonSpace Λ)) (P : Fin k → Vec3),
      (∀ t, φ t ∈ finiteParticleCore (lowAnnulusInLow Λ)) ∧
      (∀ t, χ t ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp)) ∧
      (∀ t, ∀ q > N, χ t q = 0) ∧
      (∀ t μ, ∃ hK : fockHighIncl Λ (χ t) ∈
          (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
            (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap.domain,
        (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
          (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap ⟨fockHighIncl Λ (χ t), hK⟩ =
          ((P t μ : ℝ) : ℂ) • fockHighIncl Λ (χ t)) ∧
      fockLowHighEquiv Λ Ψ = ∑ t : Fin k, tmulHilbert (φ t) (χ t) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
  · rintro w ⟨p, q, a, b, hqN, ha, hb, rfl⟩
    let S := Fintype.piFinset (fun _ : Fin q => highCubes Λ δ R M)
    let fCube : Fin q → (Fin 3 → ℤ) → HighPhotonSpace Λ := fun j α =>
      if h : α ∈ highCubes Λ δ R M then
        ⟨cubeIndicatorCLM M α (b j).1, cubeIndicatorCLM_mem_high hM hsp h (b j).1⟩
      else 0
    have hb_sum : b = fun j => ∑ α ∈ highCubes Λ δ R M, fCube j α := by
      funext j
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, highBandInHigh_eq_sum_cubes hM hsp (hb j)]
      refine Finset.sum_congr rfl fun α hα => ?_
      simp [fCube, hα]
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let φ : Fin S.card → FockSpace (LowPhotonSpace Λ) := fun _ =>
      sectorIncl p (SymHilbert.symTprod a)
    let χ : Fin S.card → FockSpace (HighPhotonSpace Λ) := fun t =>
      sectorIncl q (SymHilbert.symTprod (fun j => fCube j ((eS t).1 j)))
    let P : Fin S.card → Vec3 := fun t => ∑ j : Fin q, latMom M ((eS t).1 j)
    refine ⟨S.card, φ, χ, P, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact Submodule.mem_iSup_of_mem p ⟨SymHilbert.symTprod a, Submodule.subset_span ⟨a, ha, rfl⟩, rfl⟩
    · intro t
      refine Submodule.mem_iSup_of_mem q ⟨SymHilbert.symTprod (fun j => fCube j ((eS t).1 j)),
        Submodule.subset_span ⟨fun j => fCube j ((eS t).1 j), fun j => ?_, rfl⟩, rfl⟩
      have hα : (eS t).1 j ∈ highCubes Λ δ R M := Fintype.mem_piFinset.mp (eS t).2 j
      refine Submodule.subset_span ⟨(eS t).1 j, hα, (b j).1, ?_⟩
      simp [fCube, hα]
    · intro t q' hq'
      exact sectorIncl_apply_ne (by omega : q' ≠ q) _
    · intro t μ
      let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
      let y : Fin q → TransversePhotonSpace 3 := fun j => cubeIndicatorCLM M ((eS t).1 j) (b j).1
      have hαs : ∀ j, (eS t).1 j ∈ highCubes Λ δ R M := fun j => Fintype.mem_piFinset.mp (eS t).2 j
      have hhi : fockHighIncl Λ (χ t) = sectorIncl q (SymHilbert.symTprod y) := by
        dsimp only [fockHighIncl, χ]
        rw [secondQuantIsometry_sectorIncl, SymHilbert.map_symTprod]
        congr 2; funext j; simp [fCube, hαs j, y]
      have hK : fockHighIncl Λ (χ t) ∈ (dGamma K_op).toPMap.domain := by
        rw [hhi]
        exact sectorIncl_mem_dGamma K_op q
          ((dGammaSectorPre_le_dGammaSector q K_op).1
            (symTprod_mem_symCore (fun j => (⟨y j, trivial⟩ : K_op.toPMap.domain))))
      refine ⟨hK, ?_⟩
      have hsub : (⟨fockHighIncl Λ (χ t), hK⟩ : (dGamma K_op).toPMap.domain) =
          ⟨sectorIncl q (SymHilbert.symTprod y), hhi ▸ hK⟩ := Subtype.ext hhi
      rw [hsub, dGamma_sectorIncl_symTprod K_op q (fun j => (⟨y j, trivial⟩ : K_op.toPMap.domain)), hhi]
      have hstep : ∀ r : Fin q,
          SymHilbert.symTprod (Function.update y r (K_op.toPMap ⟨y r, trivial⟩)) =
            ((latMom M ((eS t).1 r) μ : ℝ) : ℂ) • SymHilbert.symTprod y := fun r => by
        change SymHilbert.symTprod (Function.update y r (highStepMomCLM Λ δ R M μ (cubeIndicatorCLM M ((eS t).1 r) (b r).1))) = _
        rw [highStepMomCLM_apply_cube hM μ (hαs r)]
        change SymHilbert.symTprod (Function.update y r (((latMom M ((eS t).1 r) μ : ℝ) : ℂ) • y r)) = _
        rw [symTprod_update_smul, Function.update_eq_self]
      simp_rw [hstep, ← Finset.sum_smul, map_smul]
      congr 1
      change ∑ r : Fin q, ((latMom M ((eS t).1 r) μ : ℝ) : ℂ) = (((∑ j : Fin q, latMom M ((eS t).1 j)) μ : ℝ) : ℂ)
      have hcoord : (∑ j : Fin q, latMom M ((eS t).1 j)) μ = ∑ j : Fin q, latMom M ((eS t).1 j) μ := by
        simp
      rw [hcoord, Complex.ofReal_sum]
    · rw [LinearIsometryEquiv.apply_symm_apply]
      conv_lhs => rw [hb_sum, symTprod_sum_finset, map_sum, tmulHilbert_sum_right]
      calc ∑ αs ∈ S, tmulHilbert (sectorIncl p (SymHilbert.symTprod a))
              (sectorIncl q (SymHilbert.symTprod (fun j => fCube j (αs j))))
          = ∑ αs : S, tmulHilbert (sectorIncl p (SymHilbert.symTprod a))
              (sectorIncl q (SymHilbert.symTprod (fun j => fCube j (αs.1 j)))) :=
              (Finset.sum_coe_sort S _).symm
        _ = ∑ t : Fin S.card, tmulHilbert (φ t) (χ t) :=
              (Equiv.sum_comp eS _).symm
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t, by simp⟩
  · rintro w₁ w₂ _ _ ⟨k₁, φ₁, χ₁, P₁, hφ₁, hχ₁, hq₁, hK₁, heq₁⟩ ⟨k₂, φ₂, χ₂, P₂, hφ₂, hχ₂, hq₂, hK₂, heq₂⟩
    refine ⟨k₁ + k₂, Fin.append φ₁ φ₂, Fin.append χ₁ χ₂, Fin.append P₁ P₂,
      Fin.addCases (fun i => by rw [Fin.append_left]; exact hφ₁ i) (fun i => by rw [Fin.append_right]; exact hφ₂ i),
      Fin.addCases (fun i => by rw [Fin.append_left]; exact hχ₁ i) (fun i => by rw [Fin.append_right]; exact hχ₂ i),
      Fin.addCases (fun i => by rw [Fin.append_left]; exact hq₁ i) (fun i => by rw [Fin.append_right]; exact hq₂ i),
      Fin.addCases (fun i => by rw [Fin.append_left, Fin.append_left]; exact hK₁ i)
        (fun i => by rw [Fin.append_right, Fin.append_right]; exact hK₂ i), ?_⟩
    rw [(fockLowHighEquiv Λ).map_add, heq₁, heq₂, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  · rintro c w₁ _ ⟨k₁, φ₁, χ₁, P₁, hφ₁, hχ₁, hq₁, hK₁, heq₁⟩
    refine ⟨k₁, fun t => c • φ₁ t, χ₁, P₁, fun t => Submodule.smul_mem _ c (hφ₁ t), hχ₁, hq₁, hK₁, ?_⟩
    rw [(fockLowHighEquiv Λ).map_smul, heq₁, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => (tmulHilbert_smul_left c (φ₁ t) (χ₁ t)).symm

private lemma bandCore_exists_eigen_decomp {Λ δ R : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {Ψ : FockSpace (TransversePhotonSpace 3)} (hΨ : Ψ ∈ BandCore Λ δ R N) :
    ∃ (ι : Type) (_ : Fintype ι)
      (Φ : ι → FockSpace (LowPhotonSpace Λ))
      (e : ι → FockSpace (HighPhotonSpace Λ))
      (P_eig : ι → Vec3),
      Orthonormal ℂ e ∧
      (∀ i, Φ i ∈ finiteParticleCore (lowAnnulusInLow Λ)) ∧
      (∀ i, e i ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp)) ∧
      (∀ i, ∀ q > N, e i q = 0) ∧
      (∀ i μ, ∃ hK : fockHighIncl Λ (e i) ∈
          (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
            (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap.domain,
        (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
          (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap ⟨fockHighIncl Λ (e i), hK⟩ =
          ((P_eig i μ : ℝ) : ℂ) • fockHighIncl Λ (e i)) ∧
      fockLowHighEquiv Λ Ψ = ∑ i : ι, tmulHilbert (Φ i) (e i) := by
  classical
  obtain ⟨k, φ, χ, P, hφ, hχ, hq, hK, hsum⟩ := bandCore_exists_raw_eigen_sum hM hsp hΨ
  let P_fin : Finset Vec3 := Finset.univ.image P
  let V : P_fin → Submodule ℂ (FockSpace (HighPhotonSpace Λ)) := fun Q =>
    Submodule.span ℂ { v : FockSpace (HighPhotonSpace Λ) | ∃ t : Fin k, P t = Q.1 ∧ v = χ t }
  have hV_fd : ∀ Q : P_fin, FiniteDimensional ℂ (V Q) := fun Q =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range χ).subset (by rintro v ⟨t, _, rfl⟩; exact ⟨t, rfl⟩))
  have hV_prop : ∀ Q : P_fin, ∀ v ∈ V Q,
      v ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp) ∧
      (∀ q > N, v q = 0) ∧
      ∀ μ : Fin 3, ∃ hKm : fockHighIncl Λ v ∈
          (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
            (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap.domain,
        (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
          (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap ⟨fockHighIncl Λ v, hKm⟩ =
          ((Q.1 μ : ℝ) : ℂ) • fockHighIncl Λ v := fun Q v hv => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨t, htP, rfl⟩
      exact ⟨hχ t, hq t, fun μ => htP ▸ hK t μ⟩
    · refine ⟨Submodule.zero_mem _, fun _ _ => rfl, fun μ => ?_⟩
      let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
      have h0 : fockHighIncl Λ 0 = 0 := map_zero _
      refine ⟨h0.symm ▸ Submodule.zero_mem _, ?_⟩
      have hz : (⟨fockHighIncl Λ 0, h0.symm ▸ Submodule.zero_mem _⟩ : (dGamma K_op).toPMap.domain) = 0 := Subtype.ext h0
      rw [hz, LinearPMap.map_zero, h0, smul_zero]
    · rintro u₁ u₂ _ _ ⟨hc1, hq1, hK1⟩ ⟨hc2, hq2, hK2⟩
      refine ⟨Submodule.add_mem _ hc1 hc2, fun q' hq' => by simp [hq1 q' hq', hq2 q' hq'], fun μ => ?_⟩
      let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
      obtain ⟨h1, heq1⟩ := hK1 μ
      obtain ⟨h2, heq2⟩ := hK2 μ
      have h12 : fockHighIncl Λ (u₁ + u₂) ∈ (dGamma K_op).toPMap.domain := by
        rw [map_add]; exact Submodule.add_mem _ h1 h2
      refine ⟨h12, ?_⟩
      have hsub : (⟨_, h12⟩ : (dGamma K_op).toPMap.domain) = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext (map_add _ _ _)
      rw [hsub, (dGamma K_op).toPMap.map_add, heq1, heq2, map_add, smul_add]
    · rintro c u₁ _ ⟨hc1, hq1, hK1⟩
      refine ⟨Submodule.smul_mem _ c hc1, fun q' hq' => by simp [hq1 q' hq'], fun μ => ?_⟩
      let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
      obtain ⟨h1, heq1⟩ := hK1 μ
      have hc : fockHighIncl Λ (c • u₁) ∈ (dGamma K_op).toPMap.domain := by
        rw [map_smul]; exact Submodule.smul_mem _ c h1
      refine ⟨hc, ?_⟩
      have hsub : (⟨_, hc⟩ : (dGamma K_op).toPMap.domain) = c • ⟨_, h1⟩ := Subtype.ext (map_smul _ _ _)
      rw [hsub, (dGamma K_op).toPMap.map_smul, heq1, map_smul, smul_comm]
  have hV_orth : ∀ Q₁ Q₂ : P_fin, Q₁ ≠ Q₂ → ∀ v₁ ∈ V Q₁, ∀ v₂ ∈ V Q₂, ⟪v₁, v₂⟫_ℂ = 0 := by
    intro Q₁ Q₂ hne v₁ hv₁ v₂ hv₂
    have hval_ne : Q₁.1 ≠ Q₂.1 := fun h => hne (Subtype.ext h)
    have hcoord : ∃ μ : Fin 3, Q₁.1 μ ≠ Q₂.1 μ := by
      by_contra hall; push Not at hall; exact hval_ne (PiLp.ext hall)
    obtain ⟨μ, hμ⟩ := hcoord
    let K_op := SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ) (highStepMomCLM_isSelfAdjoint Λ δ R M μ)
    obtain ⟨h1, heq1⟩ := (hV_prop Q₁ v₁ hv₁).2.2 μ
    obtain ⟨h2, heq2⟩ := (hV_prop Q₂ v₂ hv₂).2.2 μ
    have hsym := (dGamma K_op).isSymmetric.inner_eq ⟨fockHighIncl Λ v₁, h1⟩ ⟨fockHighIncl Λ v₂, h2⟩
    rw [heq1, heq2, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      (fockHighIncl Λ).inner_map_map] at hsym
    have hdiff : ((Q₁.1 μ : ℂ) - (Q₂.1 μ : ℂ)) * ⟪v₁, v₂⟫_ℂ = 0 := by linear_combination hsym
    have hne_c : (Q₁.1 μ : ℂ) - (Q₂.1 μ : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hμ)
    exact (mul_eq_zero.mp hdiff).resolve_left hne_c
  let b : ∀ Q : P_fin, OrthonormalBasis (Fin (Module.finrank ℂ (V Q))) ℂ (V Q) := fun Q => by
    haveI : FiniteDimensional ℂ (V Q) := hV_fd Q
    exact stdOrthonormalBasis ℂ (V Q)
  let ι : Type := Σ Q : P_fin, Fin (Module.finrank ℂ (V Q))
  let e : ι → FockSpace (HighPhotonSpace Λ) := fun i => (b i.1 i.2 : FockSpace (HighPhotonSpace Λ))
  let P_eig : ι → Vec3 := fun i => i.1.1
  let Φ : ι → FockSpace (LowPhotonSpace Λ) := fun i =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = i.1.1), ⟪e i, χ t⟫_ℂ • φ t
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨Q₁, r₁⟩ ⟨Q₂, r₂⟩
    by_cases hQ : Q₁ = Q₂
    · subst hQ
      change ⟪(b Q₁ r₁ : FockSpace (HighPhotonSpace Λ)), (b Q₁ r₂ : FockSpace (HighPhotonSpace Λ))⟫_ℂ = _
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceIte]
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖b Q₁ r₁‖ : ℂ) ^ 2) = 1
        rw [(b Q₁).orthonormal.1 r₁]; simp
      · have hne : (⟨Q₁, r₁⟩ : ι) ≠ ⟨Q₁, r₂⟩ := fun h => hr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
        exact (b Q₁).orthonormal.2 hr
    · have hne : (⟨Q₁, r₁⟩ : ι) ≠ ⟨Q₂, r₂⟩ := fun h => hQ (congrArg Sigma.fst h)
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
      exact hV_orth Q₁ Q₂ hQ _ (b Q₁ r₁).2 _ (b Q₂ r₂).2
  refine ⟨ι, inferInstance, Φ, e, P_eig, he_orth, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hφ t)
  · intro i; exact (hV_prop i.1 (e i) (b i.1 i.2).2).1
  · intro i; exact (hV_prop i.1 (e i) (b i.1 i.2).2).2.1
  · intro i; exact (hV_prop i.1 (e i) (b i.1 i.2).2).2.2
  · rw [hsum]
    symm
    rw [Fintype.sum_sigma]
    have hinner_Q : ∀ Q : P_fin,
        ∑ r : Fin (Module.finrank ℂ (V Q)), tmulHilbert (Φ ⟨Q, r⟩) (e ⟨Q, r⟩) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q.1), tmulHilbert (φ t) (χ t) := fun Q => by
      calc ∑ r : Fin (Module.finrank ℂ (V Q)), tmulHilbert (Φ ⟨Q, r⟩) (e ⟨Q, r⟩)
          = ∑ r : Fin (Module.finrank ℂ (V Q)),
              ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q.1),
                tmulHilbert (φ t) (⟪e ⟨Q, r⟩, χ t⟫_ℂ • e ⟨Q, r⟩) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [Φ]
            rw [tmulHilbert_sum_left]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [tmulHilbert_smul_left, tmulHilbert_smul_right]
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q.1),
              ∑ r : Fin (Module.finrank ℂ (V Q)), tmulHilbert (φ t) (⟪e ⟨Q, r⟩, χ t⟫_ℂ • e ⟨Q, r⟩) :=
            Finset.sum_comm
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q.1), tmulHilbert (φ t) (χ t) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [← tmulHilbert_sum_right]
            congr 1
            have htQ : P t = Q.1 := (Finset.mem_filter.mp ht).2
            have hmem : χ t ∈ V Q := Submodule.subset_span ⟨t, htQ, rfl⟩
            have hrepr := congrArg Subtype.val ((b Q).sum_repr' ⟨χ t, hmem⟩)
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
            exact hrepr
    simp_rw [hinner_Q]
    calc ∑ Q : P_fin, ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q.1), tmulHilbert (φ t) (χ t)
        = ∑ Q ∈ P_fin, ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q), tmulHilbert (φ t) (χ t) :=
          Finset.sum_coe_sort P_fin (fun Q => ∑ t ∈ Finset.univ.filter (fun t : Fin k => P t = Q), tmulHilbert (φ t) (χ t))
      _ = ∑ t : Fin k, tmulHilbert (φ t) (χ t) :=
          Finset.sum_fiberwise_of_maps_to (fun t _ => Finset.mem_image_of_mem P (Finset.mem_univ t)) _

private lemma bandCore_Hf_split {Λ δ R : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {ι : Type} [Fintype ι]
    (Ψ : FockSpace (TransversePhotonSpace 3)) (hΨ_dom : Ψ ∈ sharpFiberDomain)
    (Φ : ι → FockSpace (LowPhotonSpace Λ)) (e : ι → FockSpace (HighPhotonSpace Λ))
    (he_orth : Orthonormal ℂ e)
    (hΦ : ∀ i, Φ i ∈ finiteParticleCore (lowAnnulusInLow Λ))
    (he : ∀ i, e i ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp))
    (hΨ_eq : fockLowHighEquiv Λ Ψ = ∑ i : ι, tmulHilbert (Φ i) (e i)) :
    ∑ i : ι, ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨fockLowIncl Λ (Φ i),
          sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i)))⟩ ≤
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, sharpFiberDomain_le_Hf_form hΨ_dom⟩ := by
  have hT_low : ∀ u : LowPhotonSpace Λ, u ∈ lowAnnulusInLow Λ →
      ∃ h : u.1 ∈ (photonEnergyOp 3).toPMap.domain, (photonEnergyOp 3).toPMap ⟨u.1, h⟩ ∈ LowPhotonSpace Λ :=
    fun u hu => let h := lowAnnulusSpace_le_photonEnergyOp_domain Λ hu
      ⟨h, lowPhotonSpace_multOp_mem Λ continuous_norm.measurable u h⟩
  have hT_high : ∀ v : HighPhotonSpace Λ, v ∈ highCubeSub Λ δ R hM hsp →
      ∃ h : v.1 ∈ (photonEnergyOp 3).toPMap.domain, (photonEnergyOp 3).toPMap ⟨v.1, h⟩ ∈ HighPhotonSpace Λ :=
    highCubeSub_mem_photonEnergyOp hM hsp
  have hsplit := fun i => fockLowHighEquiv_dGamma_tmul Λ (photonEnergyOp 3) hT_low hT_high (hΦ i) (he i)
  choose hΨi hΦi hei hΦ_pr he_pr hU_i using hsplit
  have hΨ_sum : Ψ = ∑ i : ι, (fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)) := by
    have := congrArg (fockLowHighEquiv Λ).symm hΨ_eq
    rwa [LinearIsometryEquiv.symm_apply_apply, map_sum] at this
  have hΨ_Hf : Ψ ∈ (dGamma (photonEnergyOp 3)).toPMap.domain := by
    rw [hΨ_sum]; exact Submodule.sum_mem _ fun i _ => hΨi i
  let Hf_low : ι → FockSpace (LowPhotonSpace Λ) := fun i =>
    fockLowProj Λ ((dGamma (photonEnergyOp 3)).toPMap ⟨fockLowIncl Λ (Φ i), hΦi i⟩)
  let Hf_high : ι → FockSpace (HighPhotonSpace Λ) := fun i =>
    fockHighProj Λ ((dGamma (photonEnergyOp 3)).toPMap ⟨fockHighIncl Λ (e i), hei i⟩)
  have hU_Hf : fockLowHighEquiv Λ ((Hf 3).toPMap ⟨Ψ, hΨ_Hf⟩) =
      (∑ i : ι, tmulHilbert (Hf_low i) (e i)) + ∑ i : ι, tmulHilbert (Φ i) (Hf_high i) := by
    have hsub : (⟨Ψ, hΨ_Hf⟩ : (dGamma (photonEnergyOp 3)).toPMap.domain) =
        ∑ i : ι, ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)), hΨi i⟩ := by
      apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hΨ_sum
    have hsum_op : (Hf 3).toPMap ⟨Ψ, hΨ_Hf⟩ =
        ∑ i : ι, (dGamma (photonEnergyOp 3)).toPMap ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)), hΨi i⟩ := by
      change (dGamma (photonEnergyOp 3)).toPMap.toFun ⟨Ψ, hΨ_Hf⟩ = _; rw [hsub, map_sum]; rfl
    rw [hsum_op, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hU_i i
  have hev_Ψ : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, sharpFiberDomain_le_Hf_form hΨ_dom⟩ =
      (⟪fockLowHighEquiv Λ Ψ, fockLowHighEquiv Λ ((Hf 3).toPMap ⟨Ψ, hΨ_Hf⟩)⟫_ℂ).re := by
    have h1 := (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨Ψ, hΨ_Hf⟩
    rw [(fockLowHighEquiv Λ).inner_map_map]
    exact h1
  rw [hev_Ψ, hU_Hf, inner_add_right, Complex.add_re]
  have hterm1 : (⟪fockLowHighEquiv Λ Ψ, ∑ i : ι, tmulHilbert (Hf_low i) (e i)⟫_ℂ).re =
      ∑ i : ι, ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨fockLowIncl Λ (Φ i),
          sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i)))⟩ := by
    rw [hΨ_eq, hilbertTensor_re_inner_sum_orthonormal_right Φ Hf_low e he_orth]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (fockLowIncl Λ).inner_map_map]
    dsimp only [Hf_low]
    rw [hΦ_pr i]
    exact ((Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨fockLowIncl Λ (Φ i), hΦi i⟩).symm
  have hterm2 : 0 ≤ (⟪fockLowHighEquiv Λ Ψ, ∑ i : ι, tmulHilbert (Φ i) (Hf_high i)⟫_ℂ).re := by
    obtain ⟨m, u, c, hu_orth, hdecomp⟩ := exists_left_orthonormal_decomp (F := FockSpace (HighPhotonSpace Λ)) Φ
    rw [hΨ_eq, hdecomp e, hdecomp Hf_high, hilbertTensor_re_inner_sum_orthonormal_left u hu_orth]
    refine Finset.sum_nonneg fun r _ => ?_
    let η : FockSpace (HighPhotonSpace Λ) := ∑ i : ι, c r i • e i
    have hη_dom : fockHighIncl Λ η ∈ (dGamma (photonEnergyOp 3)).toPMap.domain := by
      dsimp only [η]; rw [map_sum]
      exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hei i)
    have hη_rhs : fockHighIncl Λ (∑ i : ι, c r i • Hf_high i) =
        (dGamma (photonEnergyOp 3)).toPMap ⟨fockHighIncl Λ η, hη_dom⟩ := by
      have hsub : (⟨fockHighIncl Λ η, hη_dom⟩ : (dGamma (photonEnergyOp 3)).toPMap.domain) =
          ∑ i : ι, c r i • ⟨fockHighIncl Λ (e i), hei i⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, η, map_sum, map_smul]
      change _ = (dGamma (photonEnergyOp 3)).toPMap.toFun _
      rw [hsub, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(fockHighIncl Λ).map_smul, (dGamma (photonEnergyOp 3)).toPMap.toFun.map_smul]
      dsimp only [Hf_high]
      rw [he_pr i]; rfl
    rw [← (fockHighIncl Λ).inner_map_map, hη_rhs]
    have hev_η := (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨fockHighIncl Λ η, hη_dom⟩
    change (⟪fockHighIncl Λ η, (Hf 3).toPMap ⟨fockHighIncl Λ η, hη_dom⟩⟫_ℂ).re ≥ 0
    rw [← hev_η]
    exact Hf_form_eval_nonneg _
  linarith

private lemma bandCore_vel_err_bound {Λ δ R : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4) (μ : Fin 3)
    {ι : Type} [Fintype ι]
    (Ψ : FockSpace (TransversePhotonSpace 3))
    (Φ : ι → FockSpace (LowPhotonSpace Λ)) (e : ι → FockSpace (HighPhotonSpace Λ))
    (P_eig : ι → Vec3)
    (he : ∀ i, e i ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp))
    (hq : ∀ i, ∀ q > N, e i q = 0)
    (hK : ∀ i, ∃ hKi : fockHighIncl Λ (e i) ∈
        (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
          (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap.domain,
      (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
        (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap ⟨fockHighIncl Λ (e i), hKi⟩ =
        ((P_eig i μ : ℝ) : ℂ) • fockHighIncl Λ (e i))
    (heiP : ∀ i, fockHighIncl Λ (e i) ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain)
    (he_prP : ∀ i, fockHighIncl Λ (fockHighProj Λ ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ (e i), heiP i⟩)) =
      (dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ (e i), heiP i⟩)
    (hΨ_eq : fockLowHighEquiv Λ Ψ = ∑ i : ι, tmulHilbert (Φ i) (e i)) :
    let diff_hi : ι → FockSpace (HighPhotonSpace Λ) := fun i =>
      fockHighProj Λ ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ (e i), heiP i⟩) -
        ((P_eig i μ : ℝ) : ℂ) • e i
    ‖∑ i : ι, tmulHilbert (Φ i) (diff_hi i)‖ ≤ (N : ℝ) * latSpacing M * ‖Ψ‖ := by
  intro diff_hi
  classical
  have hsp_nn : 0 ≤ latSpacing M := (latSpacing_pos hM).le
  obtain ⟨m, u, c, hu_orth, hdecomp⟩ := exists_left_orthonormal_decomp (F := FockSpace (HighPhotonSpace Λ)) Φ
  have hΨ_norm_sq : ‖Ψ‖ ^ 2 = ∑ r : Fin m, ‖∑ i : ι, c r i • e i‖ ^ 2 := by
    rw [← (fockLowHighEquiv Λ).norm_map, hΨ_eq, hdecomp e, hilbertTensor_norm_sq_sum_orthonormal_left u hu_orth]
  have hErr_sq : ‖∑ i : ι, tmulHilbert (Φ i) (diff_hi i)‖ ^ 2 ≤ ((N : ℝ) * latSpacing M * ‖Ψ‖) ^ 2 := by
    rw [hdecomp diff_hi, hilbertTensor_norm_sq_sum_orthonormal_left u hu_orth,
      mul_pow, hΨ_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let η : FockSpace (HighPhotonSpace Λ) := ∑ i : ι, c r i • e i
    let D_op := SelfAdjointOperator.ofCLM (diffMomCLM Λ δ R hM μ) (diffMomCLM_isSelfAdjoint Λ δ R hM μ)
    have hη_zero : ∀ q > N, (fockHighIncl Λ η) q = 0 := fun q hqN => by
      dsimp only [fockHighIncl]
      rw [secondQuantIsometry_apply]
      have hηq : η q = 0 := by
        change (∑ i : ι, c r i • e i) q = 0
        have : ∀ s : Finset ι, (∑ i ∈ s, c r i • e i) q = ∑ i ∈ s, c r i • (e i q) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
              lp.coeFn_smul, Pi.smul_apply, ih]
        rw [this Finset.univ]
        exact Finset.sum_eq_zero fun i _ => by rw [hq i q hqN, smul_zero]
      rw [hηq, map_zero]
    obtain ⟨hη_D, hη_bd⟩ := norm_dGamma_ofCLM_le_of_sector_zero (diffMomCLM Λ δ R hM μ)
      (diffMomCLM_isSelfAdjoint Λ δ R hM μ) N hη_zero
    have hdiff_i : ∀ i : ι, ∃ hDi : fockHighIncl Λ (e i) ∈ (dGamma D_op).toPMap.domain,
        fockHighIncl Λ (diff_hi i) = (dGamma D_op).toPMap ⟨fockHighIncl Λ (e i), hDi⟩ := fun i => by
      obtain ⟨hPi', hKi', hDi', heq'⟩ := fockHighIncl_Pf_sub_K_eq_D hM hsp μ (he i)
      obtain ⟨hKi, heqKi⟩ := hK i
      refine ⟨hDi', ?_⟩
      dsimp only [diff_hi]
      rw [(fockHighIncl Λ).map_sub, (fockHighIncl Λ).map_smul, he_prP i, ← heqKi]
      exact heq'
    choose hDi hdiff_eq using hdiff_i
    have hsum_incl : fockHighIncl Λ (∑ i : ι, c r i • diff_hi i) =
        (dGamma D_op).toPMap ⟨fockHighIncl Λ η, hη_D⟩ := by
      have hsub : (⟨fockHighIncl Λ η, hη_D⟩ : (dGamma D_op).toPMap.domain) =
          ∑ i : ι, c r i • ⟨fockHighIncl Λ (e i), hDi i⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, η, map_sum, map_smul]
      change _ = (dGamma D_op).toPMap.toFun _
      rw [hsub, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(fockHighIncl Λ).map_smul, (dGamma D_op).toPMap.toFun.map_smul, hdiff_eq i]; rfl
    have hnorm_r : ‖∑ i : ι, c r i • diff_hi i‖ ≤ (N : ℝ) * latSpacing M * ‖η‖ := by
      rw [← (fockHighIncl Λ).norm_map, hsum_incl]
      refine hη_bd.trans ?_
      rw [(fockHighIncl Λ).norm_map]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_diffMomCLM_le Λ δ R hM μ) (Nat.cast_nonneg N)) (norm_nonneg η)
    have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_r
    rwa [mul_pow] at this
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hErr_sq

private lemma lie_map_neg_sub_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F) (c : ℂ) (x y : E) :
    U (-x - c • y) = -U x - c • U y := by
  rw [map_sub, map_neg, map_smul]

private lemma tmulHilbert_vel_ident {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (p c : ℂ) (φ p_low a_low : E) (χ p_hi : F) :
    -(tmulHilbert p_low χ + tmulHilbert φ p_hi) - c • tmulHilbert a_low χ =
      tmulHilbert ((-p) • φ - p_low - c • a_low) χ - tmulHilbert φ (p_hi - p • χ) := by
  have h1 : tmulHilbert ((-p) • φ - p_low - c • a_low) χ =
      (-p) • tmulHilbert φ χ - tmulHilbert p_low χ - c • tmulHilbert a_low χ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, tmulHilbert_add_left, tmulHilbert_add_left,
      tmulHilbert_smul_left, ← neg_one_smul ℂ p_low, tmulHilbert_smul_left, neg_one_smul,
      ← neg_one_smul ℂ (c • a_low), tmulHilbert_smul_left, neg_one_smul, tmulHilbert_smul_left]
    abel
  have h2 : tmulHilbert φ (p_hi - p • χ) = tmulHilbert φ p_hi - p • tmulHilbert φ χ := by
    rw [sub_eq_add_neg, tmulHilbert_add_right, ← neg_one_smul ℂ (p • χ),
      tmulHilbert_smul_right, neg_one_smul, tmulHilbert_smul_right]
    abel
  rw [h1, h2, neg_smul]; abel

private lemma bandCore_vel_split {Λ δ R : ℝ} (hΛ : 0 < Λ) (e_chg : ℝ) {M N : ℕ}
    (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4) (μ : Fin 3)
    {ι : Type} [Fintype ι]
    (Ψ : FockSpace (TransversePhotonSpace 3)) (hΨ_dom : Ψ ∈ sharpFiberDomain)
    (Φ : ι → FockSpace (LowPhotonSpace Λ)) (e : ι → FockSpace (HighPhotonSpace Λ))
    (P_eig : ι → Vec3)
    (he_orth : Orthonormal ℂ e)
    (hΦ : ∀ i, Φ i ∈ finiteParticleCore (lowAnnulusInLow Λ))
    (he : ∀ i, e i ∈ finiteParticleCore (highCubeSub Λ δ R hM hsp))
    (hq : ∀ i, ∀ q > N, e i q = 0)
    (hK : ∀ i, ∃ hKi : fockHighIncl Λ (e i) ∈
        (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
          (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap.domain,
      (dGamma (SelfAdjointOperator.ofCLM (highStepMomCLM Λ δ R M μ)
        (highStepMomCLM_isSelfAdjoint Λ δ R M μ))).toPMap ⟨fockHighIncl Λ (e i), hKi⟩ =
        ((P_eig i μ : ℝ) : ℂ) • fockHighIncl Λ (e i))
    (hΨ_eq : fockLowHighEquiv Λ Ψ = ∑ i : ι, tmulHilbert (Φ i) (e i)) :
    ∑ i : ι, ‖contVel hΛ e_chg (-P_eig i) μ
        ⟨fockLowIncl Λ (Φ i),
          lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩‖ ^ 2 ≤
      (‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + (N : ℝ) * latSpacing M * ‖Ψ‖) ^ 2 := by
  have hT_low : ∀ u : LowPhotonSpace Λ, u ∈ lowAnnulusInLow Λ →
      ∃ h : u.1 ∈ (photonMomentumOp 3 μ).toPMap.domain,
        (photonMomentumOp 3 μ).toPMap ⟨u.1, h⟩ ∈ LowPhotonSpace Λ :=
    fun u hu => let h := lowAnnulusSpace_le_photonMomentumOp_domain Λ μ hu
      ⟨h, lowPhotonSpace_multOp_mem Λ (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) μ).measurable u h⟩
  have hT_high : ∀ v : HighPhotonSpace Λ, v ∈ highCubeSub Λ δ R hM hsp →
      ∃ h : v.1 ∈ (photonMomentumOp 3 μ).toPMap.domain,
        (photonMomentumOp 3 μ).toPMap ⟨v.1, h⟩ ∈ HighPhotonSpace Λ :=
    fun v hv => let ⟨h, hm, _⟩ := highCubeSub_mem_photonMomentumOp hM hsp μ v hv; ⟨h, hm⟩
  have hsplitP := fun i => fockLowHighEquiv_dGamma_tmul Λ (photonMomentumOp 3 μ) hT_low hT_high (hΦ i) (he i)
  choose hΨiP hΦiP heiP hΦ_prP he_prP hU_iP using hsplitP
  have hsplitA := fun i => fockLowHighEquiv_fieldOp_tmul hΛ μ (hΦ i) (he i)
  have hΨ_sum : Ψ = ∑ i : ι, (fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)) := by
    have := congrArg (fockLowHighEquiv Λ).symm hΨ_eq
    rwa [LinearIsometryEquiv.symm_apply_apply, map_sum] at this
  let Pf_low : ι → FockSpace (LowPhotonSpace Λ) := fun i =>
    fockLowProj Λ ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockLowIncl Λ (Φ i), hΦiP i⟩)
  let Pf_high : ι → FockSpace (HighPhotonSpace Λ) := fun i =>
    fockHighProj Λ ((dGamma (photonMomentumOp 3 μ)).toPMap ⟨fockHighIncl Λ (e i), heiP i⟩)
  let A_low : ι → FockSpace (LowPhotonSpace Λ) := fun i =>
    fockLowProj Λ (fieldOp (sharpCouplingVec hΛ μ)
      ⟨fockLowIncl Λ (Φ i), finiteParticle_le_createDomain _
        (secondQuantIsometry_mem_finiteParticle _ (finiteParticleCore_le_finiteParticle _ (hΦ i)))⟩)
  let V_low : ι → FockSpace (LowPhotonSpace Λ) := fun i =>
    ((-P_eig i μ : ℝ) : ℂ) • Φ i - Pf_low i - (e_chg : ℂ) • A_low i
  let diff_hi : ι → FockSpace (HighPhotonSpace Λ) := fun i =>
    Pf_high i - ((P_eig i μ : ℝ) : ℂ) • e i
  let V_main := ∑ i : ι, tmulHilbert (V_low i) (e i)
  let Err := ∑ i : ι, tmulHilbert (Φ i) (diff_hi i)
  have hV_incl : ∀ i, fockLowIncl Λ (V_low i) =
      contVel hΛ e_chg (-P_eig i) μ
        ⟨fockLowIncl Λ (Φ i),
          lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩ := fun i => by
    dsimp only [V_low, Pf_low, A_low]
    rw [(fockLowIncl Λ).map_sub, (fockLowIncl Λ).map_sub, (fockLowIncl Λ).map_smul, (fockLowIncl Λ).map_smul,
      hΦ_prP i, (hsplitA i).1]
    rfl
  have hU_P : fockLowHighEquiv Λ ((Pf 3 μ).toPMap ⟨Ψ, sharpFiberDomain_le_Pf μ hΨ_dom⟩) =
      ∑ i : ι, (tmulHilbert (Pf_low i) (e i) + tmulHilbert (Φ i) (Pf_high i)) := by
    have hΨ_Pf : Ψ ∈ (dGamma (photonMomentumOp 3 μ)).toPMap.domain := sharpFiberDomain_le_Pf μ hΨ_dom
    have hsub : (⟨Ψ, hΨ_Pf⟩ : (dGamma (photonMomentumOp 3 μ)).toPMap.domain) =
        ∑ i : ι, ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)), hΨiP i⟩ := by
      apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hΨ_sum
    have hsum_op : (Pf 3 μ).toPMap ⟨Ψ, sharpFiberDomain_le_Pf μ hΨ_dom⟩ =
        ∑ i : ι, (dGamma (photonMomentumOp 3 μ)).toPMap ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)), hΨiP i⟩ := by
      change (dGamma (photonMomentumOp 3 μ)).toPMap.toFun ⟨Ψ, hΨ_Pf⟩ = _; rw [hsub, map_sum]; rfl
    rw [hsum_op, map_sum]
    exact Finset.sum_congr rfl fun i _ => hU_iP i
  have hU_A : fockLowHighEquiv Λ (fieldOp (sharpCouplingVec hΛ μ)
        ⟨Ψ, sharpFiberDomain_le_fieldOpDomain hΛ μ hΨ_dom⟩) =
      ∑ i : ι, tmulHilbert (A_low i) (e i) := by
    have hsub : (⟨Ψ, sharpFiberDomain_le_fieldOpDomain hΛ μ hΨ_dom⟩ : (fieldOp (sharpCouplingVec hΛ μ)).domain) =
        ∑ i : ι, ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)),
          finiteParticle_le_createDomain _ (fockLowHighEquiv_symm_tmul_mem_finiteParticle Λ (hΦ i) (he i))⟩ := by
      apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum]; exact hΨ_sum
    have hsum_op : fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ, sharpFiberDomain_le_fieldOpDomain hΛ μ hΨ_dom⟩ =
        ∑ i : ι, fieldOp (sharpCouplingVec hΛ μ)
          ⟨(fockLowHighEquiv Λ).symm (tmulHilbert (Φ i) (e i)),
            finiteParticle_le_createDomain _ (fockLowHighEquiv_symm_tmul_mem_finiteParticle Λ (hΦ i) (he i))⟩ := by
      change (fieldOp (sharpCouplingVec hΛ μ)).toFun _ = _; rw [hsub, map_sum]; rfl
    rw [hsum_op, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hsplitA i).2
  have hU_vel : fockLowHighEquiv Λ (contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩) = V_main - Err := by
    have hvel0 : contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩ =
        -((Pf 3 μ).toPMap ⟨Ψ, sharpFiberDomain_le_Pf μ hΨ_dom⟩) -
          (e_chg : ℂ) • fieldOp (sharpCouplingVec hΛ μ) ⟨Ψ, sharpFiberDomain_le_fieldOpDomain hΛ μ hΨ_dom⟩ := by
      have h0 : ((0 : Vec3) μ : ℂ) = 0 := by simp
      change ((0 : Vec3) μ : ℂ) • Ψ - _ - _ = _
      rw [h0, zero_smul, zero_sub]
    rw [hvel0, lie_map_neg_sub_smul (fockLowHighEquiv Λ), hU_P, hU_A]
    dsimp only [V_main, Err]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [V_low, diff_hi]
    rw [Complex.ofReal_neg]
    exact tmulHilbert_vel_ident ((P_eig i μ : ℝ) : ℂ) (e_chg : ℂ) (Φ i) (Pf_low i) (A_low i) (e i) (Pf_high i)
  have hErr_bd : ‖Err‖ ≤ (N : ℝ) * latSpacing M * ‖Ψ‖ :=
    bandCore_vel_err_bound hM hsp μ Ψ Φ e P_eig he hq hK heiP he_prP hΨ_eq
  have hV_norm_le : ‖V_main‖ ≤ ‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + (N : ℝ) * latSpacing M * ‖Ψ‖ := by
    have hV_eq : V_main = fockLowHighEquiv Λ (contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩) + Err := by
      rw [hU_vel]; abel
    rw [hV_eq]
    calc ‖fockLowHighEquiv Λ (contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩) + Err‖
        ≤ ‖fockLowHighEquiv Λ (contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩)‖ + ‖Err‖ := norm_add_le _ _
      _ = ‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + ‖Err‖ := by rw [(fockLowHighEquiv Λ).norm_map]
      _ ≤ ‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + (N : ℝ) * latSpacing M * ‖Ψ‖ := add_le_add le_rfl hErr_bd
  have hsum_eq : ∑ i : ι, ‖contVel hΛ e_chg (-P_eig i) μ
        ⟨fockLowIncl Λ (Φ i),
          lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩‖ ^ 2 =
      ‖V_main‖ ^ 2 := by
    rw [hilbertTensor_norm_sq_sum_orthonormal_right V_low e he_orth]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hV_incl i, (fockLowIncl Λ).norm_map]
  have hsp_nn : 0 ≤ latSpacing M := (latSpacing_pos hM).le
  rw [hsum_eq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hV_norm_le

private lemma energy_lower_bound_on_bandCore_M {Λ δ R : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e_chg : ℝ) (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {E_lim : ℝ}
    (hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e_chg (hL j) 0).toPMap) atTop (𝓝 E_lim))
    {M N : ℕ} (hM : 1 ≤ M) (hsp : latSpacing M < δ / 4)
    {Ψ : FockSpace (TransversePhotonSpace 3)} (hΨ_dom : Ψ ∈ sharpFiberDomain)
    (hΨ : Ψ ∈ BandCore Λ δ R N) :
    E_lim * ‖Ψ‖ ^ 2 ≤
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, sharpFiberDomain_le_Hf_form hΨ_dom⟩ +
        (2 * m)⁻¹ * ∑ μ : Fin 3, (‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + (N : ℝ) * latSpacing M * ‖Ψ‖) ^ 2 := by
  obtain ⟨ι, _, Φ, e, P_eig, he_orth, hΦ, he, hq, hK, hΨ_eq⟩ := bandCore_exists_eigen_decomp hM hsp hΨ
  have hnorm_sq : ‖Ψ‖ ^ 2 = ∑ i : ι, ‖fockLowIncl Λ (Φ i)‖ ^ 2 := by
    rw [← (fockLowHighEquiv Λ).norm_map, hΨ_eq, hilbertTensor_norm_sq_sum_orthonormal_right Φ e he_orth]
    exact Finset.sum_congr rfl fun i _ => by rw [(fockLowIncl Λ).norm_map]
  have hlow_sum : E_lim * ‖Ψ‖ ^ 2 ≤
      (∑ i : ι, ((Hf 3).form (Hf_bddBelow 3)).eval
        ⟨fockLowIncl Λ (Φ i),
          sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i)))⟩) +
      (2 * m)⁻¹ * ∑ μ : Fin 3, ∑ i : ι, ‖contVel hΛ e_chg (-P_eig i) μ
        ⟨fockLowIncl Λ (Φ i),
          lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩‖ ^ 2 := by
    rw [hnorm_sq, Finset.mul_sum]
    calc ∑ i : ι, E_lim * ‖fockLowIncl Λ (Φ i)‖ ^ 2
        ≤ ∑ i : ι, (sharpFiberForm hΛ hm e_chg (-P_eig i)).eval
            ⟨fockLowIncl Λ (Φ i), lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩ :=
          Finset.sum_le_sum fun i _ =>
            energy_lower_bound_on_lowCore hΛ hm e_chg L hL hL_top hE_lim (-P_eig i) (fockLowIncl_mem_lowAnnulusCore (hΦ i))
      _ = ∑ i : ι, (((Hf 3).form (Hf_bddBelow 3)).eval
            ⟨fockLowIncl Λ (Φ i),
              sharpFiberDomain_le_Hf_form (lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i)))⟩ +
            (2 * m)⁻¹ * ∑ μ : Fin 3, ‖contVel hΛ e_chg (-P_eig i) μ
              ⟨fockLowIncl Λ (Φ i),
                lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => sharpFiberForm_eval hΛ hm e_chg (-P_eig i) _
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hHf_le := bandCore_Hf_split hM hsp Ψ hΨ_dom Φ e he_orth hΦ he hΨ_eq
  have hvel_le : ∑ μ : Fin 3, ∑ i : ι, ‖contVel hΛ e_chg (-P_eig i) μ
        ⟨fockLowIncl Λ (Φ i),
          lowAnnulusSpace_core_le_sharpFiberDomain Λ (fockLowIncl_mem_lowAnnulusCore (hΦ i))⟩‖ ^ 2 ≤
      ∑ μ : Fin 3, (‖contVel hΛ e_chg 0 μ ⟨Ψ, hΨ_dom⟩‖ + (N : ℝ) * latSpacing M * ‖Ψ‖) ^ 2 :=
    Finset.sum_le_sum fun μ _ =>
      bandCore_vel_split hΛ e_chg hM hsp μ Ψ hΨ_dom Φ e P_eig he_orth hΦ he hq (fun i => hK i μ) hΨ_eq
  exact hlow_sum.trans (add_le_add hHf_le (mul_le_mul_of_nonneg_left hvel_le (by positivity)))

private lemma energy_lower_bound_on_smoothAnnulusCore {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e_chg : ℝ) (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {E_lim : ℝ}
    (hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e_chg (hL j) 0).toPMap) atTop (𝓝 E_lim))
    {Ψ : FockSpace (TransversePhotonSpace 3)} (hΨ : Ψ ∈ finiteParticleCore (smoothAnnulusSpace Λ)) :
    E_lim * ‖Ψ‖ ^ 2 ≤
      (sharpFiberForm hΛ hm e_chg 0).eval ⟨Ψ, smoothAnnulusCore_le_sharpFiberDomain Λ hΨ⟩ := by
  obtain ⟨δ, R, N, hδ, _, hband⟩ := smoothAnnulusCore_mem_bandCore hΨ
  let M₀ : ℕ := max 1 (Nat.ceil (8 * Real.pi / δ) + 1)
  let M : ℕ → ℕ := fun k => k + M₀
  have hM_ge1 : ∀ k, 1 ≤ M k := fun k => (le_max_left 1 _).trans (Nat.le_add_left M₀ k)
  have hsp : ∀ k, latSpacing (M k) < δ / 4 := fun k => by
    have hM_pos : (0 : ℝ) < (M k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (hM_ge1 k))
    have hM_gt : 8 * Real.pi / δ < (M k : ℝ) := by
      have h1 : 8 * Real.pi / δ ≤ (Nat.ceil (8 * Real.pi / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 * Real.pi / δ) + 1 : ℕ) ≤ M k :=
        (le_max_right 1 _).trans (Nat.le_add_left M₀ k)
      have h3 : ((Nat.ceil (8 * Real.pi / δ) : ℝ) + 1) ≤ (M k : ℝ) := by exact_mod_cast h2
      linarith
    rw [latSpacing, div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hδ).mp hM_gt
    linarith
  have hsp0 : Tendsto (fun k => latSpacing (M k)) atTop (𝓝 0) := by
    have hM_top : Tendsto (fun k => (M k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M₀)
    simpa [latSpacing, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM_top).const_mul (2 * Real.pi)
  have hdom := smoothAnnulusCore_le_sharpFiberDomain Λ hΨ
  have hrhs_lim : Tendsto (fun k =>
      ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, sharpFiberDomain_le_Hf_form hdom⟩ +
        (2 * m)⁻¹ * ∑ μ : Fin 3, (‖contVel hΛ e_chg 0 μ ⟨Ψ, hdom⟩‖ + (N : ℝ) * latSpacing (M k) * ‖Ψ‖) ^ 2)
      atTop (𝓝 ((sharpFiberForm hΛ hm e_chg 0).eval ⟨Ψ, hdom⟩)) := by
    rw [sharpFiberForm_eval]
    refine tendsto_const_nhds.add ((tendsto_finsetSum Finset.univ fun μ _ => ?_).const_mul (2 * m)⁻¹)
    have hterm : Tendsto (fun k => ‖contVel hΛ e_chg 0 μ ⟨Ψ, hdom⟩‖ + (N : ℝ) * latSpacing (M k) * ‖Ψ‖)
        atTop (𝓝 (‖contVel hΛ e_chg 0 μ ⟨Ψ, hdom⟩‖ + 0)) :=
      tendsto_const_nhds.add (by simpa using (hsp0.const_mul (N : ℝ)).mul_const ‖Ψ‖)
    rw [add_zero] at hterm
    exact hterm.pow 2
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun k =>
    energy_lower_bound_on_bandCore_M hΛ hm e_chg L hL hL_top hE_lim (hM_ge1 k) (hsp k) hdom hband)

/-- **Full Continuum Spectral Lower Bound**: if `E_{L_j}(0) → E_lim` along `L_j → ∞`,
then `E_lim * ‖Ψ‖² ≤ q_0[Ψ]` for EVERY `Ψ ∈ sharpFiberDomain`, hence
`E_lim ≤ infSpectrum (sharpFiberHamiltonian hΛ hm e 0).toPMap`. -/
theorem energy_lower_bound_all {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e_chg : ℝ)
    (L : ℕ → ℕ) (hL : ∀ j, 1 ≤ L j) (hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop)
    {E_lim : ℝ}
    (hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e_chg (hL j) 0).toPMap) atTop (𝓝 E_lim))
    (Ψ : sharpFiberDomain) :
    E_lim * ‖Ψ.1‖ ^ 2 ≤ (sharpFiberForm hΛ hm e_chg 0).eval Ψ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := ε / (|E_lim| + 2)
  have hη : 0 < η := by positivity
  obtain ⟨Φ, hΦ, hnorm, heval⟩ := sharpFiberForm_approx_smoothAnnulusCore hΛ hm e_chg Ψ hη
  have hcore := energy_lower_bound_on_smoothAnnulusCore hΛ hm e_chg L hL hL_top hE_lim hΦ
  have hE_diff : E_lim * ‖Ψ.1‖ ^ 2 - E_lim * ‖Φ‖ ^ 2 ≤ |E_lim| * η := by
    calc E_lim * ‖Ψ.1‖ ^ 2 - E_lim * ‖Φ‖ ^ 2
        = E_lim * (‖Ψ.1‖ ^ 2 - ‖Φ‖ ^ 2) := by ring
      _ ≤ |E_lim * (‖Ψ.1‖ ^ 2 - ‖Φ‖ ^ 2)| := le_abs_self _
      _ = |E_lim| * |‖Ψ.1‖ ^ 2 - ‖Φ‖ ^ 2| := abs_mul _ _
      _ = |E_lim| * |‖Φ‖ ^ 2 - ‖Ψ.1‖ ^ 2| := by rw [abs_sub_comm]
      _ ≤ |E_lim| * η := mul_le_mul_of_nonneg_left hnorm.le (abs_nonneg _)
  have hq_diff : (sharpFiberForm hΛ hm e_chg 0).eval ⟨Φ, smoothAnnulusCore_le_sharpFiberDomain Λ hΦ⟩ -
      (sharpFiberForm hΛ hm e_chg 0).eval Ψ ≤ η := (le_abs_self _).trans heval.le
  have hη_le : (|E_lim| + 1) * η ≤ ε := by
    dsimp only [η]
    have hpos : 0 < |E_lim| + 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [abs_nonneg E_lim]
  linarith

end SpectralLowerBound

/-! ### Section 5: Unconditional Ground-State Existence for the 3D Sharp-Cutoff Fiber Hamiltonian -/

section MainGroundStateExistence

private lemma norm_le_of_weak_lsc_tendsto {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {u : ℕ → K} {x : K} {r : ℝ}
    (hlsc : ∀ C : ℝ, (∀ᶠ j in atTop, ‖u j‖ ≤ C) → ‖x‖ ≤ C)
    (hlim : Tendsto (fun j => ‖u j‖) atTop (𝓝 r)) :
    ‖x‖ ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact hlsc (r + ε) (hlim.eventually (ge_mem_nhds (by linarith)))

/-- **Unconditional Ground-State Existence for the 3D Sharp-Cutoff Zero-Momentum Pauli–Fierz
Fiber Hamiltonian**: for every UV cutoff `Λ > 0`, particle mass `m > 0`, and coupling `e : ℝ`,
the self-adjoint fiber Hamiltonian `H_Λ(0)` attains its spectral bottom `infSpectrum H_Λ(0)` at a
unit eigenvector `ψ₀ ∈ D(H_Λ(0))`. -/
theorem sharpFiberHamiltonian_exists_ground_state {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) :
    ∃ ψ₀ : (sharpFiberHamiltonian hΛ hm e 0).toPMap.domain,
      ‖(ψ₀ : FockSpace (TransversePhotonSpace 3))‖ = 1 ∧
      (sharpFiberHamiltonian hΛ hm e 0).toPMap ψ₀ =
        (infSpectrum (sharpFiberHamiltonian hΛ hm e 0).toPMap : ℂ) •
          (ψ₀ : FockSpace (TransversePhotonSpace 3)) := by
  let L₀ : ℕ → ℕ := fun j => j + 1
  have hL₀ : ∀ j, 1 ≤ L₀ j := fun j => Nat.succ_le_succ (Nat.zero_le j)
  have hL₀_top : Tendsto (fun j => (L₀ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  choose ψ₀ hnorm₀ heig₀ using fun j => exists_latGroundState hΛ hm e (hL₀ j)
  obtain ⟨φ₁, ψ_lim, hφ₁_mono, _, hconv₁⟩ :=
    exists_latGroundState_strong_subseq hΛ hm e L₀ hL₀ hL₀_top ψ₀ hnorm₀ heig₀
  let L₁ : ℕ → ℕ := fun j => L₀ (φ₁ j)
  have hL₁ : ∀ j, 1 ≤ L₁ j := fun j => hL₀ (φ₁ j)
  let ψ₁ : ∀ j, (latFiberHam Λ hm e (hL₁ j) 0).toPMap.domain := fun j => ψ₀ (φ₁ j)
  let E₁ : ℕ → ℝ := fun j => infSpectrum (latFiberHam Λ hm e (hL₁ j) 0).toPMap
  let a₁ : ℕ → ℝ := fun j =>
    (⟪(ψ₁ j).1, (latHf Λ (L₁ j)).toPMap
      ⟨(ψ₁ j).1, latFiberHam_domain_le_latHf Λ hm e (hL₁ j) 0 (ψ₁ j).2⟩⟫_ℂ).re
  let v₁ : ∀ j, Fin 3 → FockSpace (LatSpace Λ (L₁ j)) := fun j μ =>
    latVel hΛ hm e (hL₁ j) 0 μ (ψ₁ j)
  let CE : ℝ := latEnergyBound Λ m e
  have hCE : 0 ≤ CE := latEnergyBound_nonneg hm e
  let Bv : ℝ := Real.sqrt (2 * m * CE)
  have hBv : 0 ≤ Bv := Real.sqrt_nonneg _
  have hE₁_nn : ∀ j, 0 ≤ E₁ j := fun j => by
    have : Nontrivial (FockSpace (LatSpace Λ (L₁ j))) := nontrivial_fockSpace
    exact (le_infSpectrum_iff (latFiberHam Λ hm e (hL₁ j) 0).isSelfAdjoint
      ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e (hL₁ j) 0⟩ 0).mpr
      (latFiberHam_isSemiboundedBelow_zero hΛ hm e (hL₁ j) 0)
  have hE₁_le : ∀ j, E₁ j ≤ CE := fun j => latFiberHam_infSpectrum_le_latEnergyBound hΛ hm e (hL₁ j)
  have hE₁_eq : ∀ j, E₁ j = a₁ j + (2 * m)⁻¹ * ∑ μ : Fin 3, ‖v₁ j μ‖ ^ 2 := fun j => by
    have hre := latFiberHam_re_inner_eq hΛ hm e (hL₁ j) 0 (ψ₁ j)
    rw [heig₀ (φ₁ j), inner_smul_right, Complex.re_ofReal_mul,
      show (⟪(ψ₁ j).1, (ψ₁ j).1⟫_ℂ).re = ‖(ψ₁ j).1‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      hnorm₀ (φ₁ j), one_pow, mul_one] at hre
    dsimp only [E₁, a₁, v₁]
    rw [hre, one_div, add_comm]; rfl
  have ha₁_nn : ∀ j, 0 ≤ a₁ j := fun j => by
    have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ (L₁ j))
      (latOmegaOp_isSemiboundedBelow_zero Λ (hL₁ j))).2
      ⟨(ψ₁ j).1, latFiberHam_domain_le_latHf Λ hm e (hL₁ j) 0 (ψ₁ j).2⟩
    rw [zero_mul] at h
    exact h
  have ha₁_le : ∀ j, a₁ j ≤ CE := fun j => by
    have hkin : 0 ≤ (2 * m)⁻¹ * ∑ μ : Fin 3, ‖v₁ j μ‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [hE₁_eq j, hE₁_le j]
  have hv₁_le : ∀ j (μ : Fin 3), ‖v₁ j μ‖ ≤ Bv := fun j μ => by
    have hterm : ‖v₁ j μ‖ ^ 2 ≤ ∑ ν : Fin 3, ‖v₁ j ν‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 => ‖v₁ j ν‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have h1 : (2 * m)⁻¹ * ‖v₁ j μ‖ ^ 2 ≤ CE := by
      have := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ (2 * m)⁻¹)
      linarith [hE₁_eq j, hE₁_le j, ha₁_nn j]
    have hsq : ‖v₁ j μ‖ ^ 2 ≤ Bv ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * m)
      have hsimp : 2 * m * ((2 * m)⁻¹ * ‖v₁ j μ‖ ^ 2) = ‖v₁ j μ‖ ^ 2 := by field_simp [hm.ne']
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) hBv).mp hsq
  let fseq : ℕ → ℕ → ℝ
    | 0, j => E₁ j
    | 1, j => a₁ j
    | 2, j => ‖v₁ j 0‖
    | 3, j => ‖v₁ j 1‖
    | 4, j => ‖v₁ j 2‖
    | _ + 5, _ => 0
  let Rbd : ℝ := max CE Bv
  have hfseq_bd : ∀ k j, dist (fseq k j) 0 ≤ Rbd := fun k j => by
    rw [Real.dist_eq, sub_zero]
    match k with
    | 0 => rw [abs_of_nonneg (hE₁_nn j)]; exact (hE₁_le j).trans (le_max_left _ _)
    | 1 => rw [abs_of_nonneg (ha₁_nn j)]; exact (ha₁_le j).trans (le_max_left _ _)
    | 2 => rw [abs_of_nonneg (norm_nonneg _)]; exact (hv₁_le j 0).trans (le_max_right _ _)
    | 3 => rw [abs_of_nonneg (norm_nonneg _)]; exact (hv₁_le j 1).trans (le_max_right _ _)
    | 4 => rw [abs_of_nonneg (norm_nonneg _)]; exact (hv₁_le j 2).trans (le_max_right _ _)
    | _ + 5 => dsimp only [fseq]; rw [abs_zero]; exact le_max_of_le_left hCE
  obtain ⟨φ₂, hφ₂_mono, hconv_f⟩ :=
    exists_subseq_tendsto_of_proper fseq (fun _ => (0 : ℝ)) (fun _ => Rbd) hfseq_bd
  obtain ⟨E_lim, hE_lim₂⟩ := hconv_f 0
  obtain ⟨a_lim, ha_lim₂⟩ := hconv_f 1
  obtain ⟨b0, hb0₂⟩ := hconv_f 2
  obtain ⟨b1, hb1₂⟩ := hconv_f 3
  obtain ⟨b2, hb2₂⟩ := hconv_f 4
  let b : Fin 3 → ℝ := ![b0, b1, b2]
  let embVel : ℕ → Fin 3 → FockSpace AmbientPhotonSpace := fun j μ =>
    secondQuantIsometry (latEmbed Λ (hL₁ j)) (v₁ j μ)
  have hembVel_norm : ∀ j μ, ‖embVel j μ‖ = ‖v₁ j μ‖ := fun j μ =>
    (secondQuantIsometry (latEmbed Λ (hL₁ j))).norm_map (v₁ j μ)
  obtain ⟨φ₃, w0, hφ₃_mono, hw0_weak, hw0_lsc⟩ :=
    exists_weak_tendsto_subseq_of_bounded (fun j => embVel (φ₂ j) 0) hBv
      (fun j => by rw [hembVel_norm]; exact hv₁_le (φ₂ j) 0)
  obtain ⟨φ₄, w1, hφ₄_mono, hw1_weak, hw1_lsc⟩ :=
    exists_weak_tendsto_subseq_of_bounded (fun j => embVel (φ₂ (φ₃ j)) 1) hBv
      (fun j => by rw [hembVel_norm]; exact hv₁_le (φ₂ (φ₃ j)) 1)
  obtain ⟨φ₅, w2, hφ₅_mono, hw2_weak, hw2_lsc⟩ :=
    exists_weak_tendsto_subseq_of_bounded (fun j => embVel (φ₂ (φ₃ (φ₄ j))) 2) hBv
      (fun j => by rw [hembVel_norm]; exact hv₁_le (φ₂ (φ₃ (φ₄ j))) 2)
  let w : Fin 3 → FockSpace AmbientPhotonSpace := ![w0, w1, w2]
  let τ : ℕ → ℕ := fun j => φ₂ (φ₃ (φ₄ (φ₅ j)))
  have hτ_mono : StrictMono τ := hφ₂_mono.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono))
  let φ : ℕ → ℕ := fun j => φ₁ (τ j)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hτ_mono
  let L : ℕ → ℕ := fun j => L₀ (φ j)
  have hL : ∀ j, 1 ≤ L j := fun j => hL₀ (φ j)
  have hL_top : Tendsto (fun j => (L j : ℝ)) atTop atTop := hL₀_top.comp hφ_mono.tendsto_atTop
  let ψ : ∀ j, (latFiberHam Λ hm e (hL j) 0).toPMap.domain := fun j => ψ₀ (φ j)
  have hconv : Tendsto (fun j => secondQuantIsometry (latEmbed Λ (hL j)) (ψ j).1) atTop (𝓝 ψ_lim) :=
    hconv₁.comp hτ_mono.tendsto_atTop
  have hE_lim : Tendsto (fun j => infSpectrum (latFiberHam Λ hm e (hL j) 0).toPMap) atTop (𝓝 E_lim) :=
    hE_lim₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
  have ha_lim : Tendsto (fun j =>
      (⟪(ψ j).1, (latHf Λ (L j)).toPMap
        ⟨(ψ j).1, latFiberHam_domain_le_latHf Λ hm e (hL j) 0 (ψ j).2⟩⟫_ℂ).re)
      atTop (𝓝 a_lim) :=
    ha_lim₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
  have hb_lim : ∀ μ : Fin 3, Tendsto (fun j => ‖latVel hΛ hm e (hL j) 0 μ (ψ j)‖) atTop (𝓝 (b μ)) := fun μ => by
    fin_cases μ
    · exact hb0₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
    · exact hb1₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
    · exact hb2₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop
  have hw_weak : ∀ μ : Fin 3, ∀ y : FockSpace AmbientPhotonSpace,
      Tendsto (fun j => ⟪y, secondQuantIsometry (latEmbed Λ (hL j))
          (latVel hΛ hm e (hL j) 0 μ (ψ j))⟫_ℂ) atTop (𝓝 ⟪y, w μ⟫_ℂ) := fun μ y => by
    fin_cases μ
    · exact (hw0_weak y).comp (hφ₄_mono.comp hφ₅_mono).tendsto_atTop
    · exact (hw1_weak y).comp hφ₅_mono.tendsto_atTop
    · exact hw2_weak y
  have hw_norm : ∀ μ : Fin 3, ‖w μ‖ ≤ b μ := fun μ => by
    fin_cases μ
    · exact norm_le_of_weak_lsc_tendsto hw0_lsc
        ((hb0₂.comp hφ₃_mono.tendsto_atTop).congr fun j => (hembVel_norm (φ₂ (φ₃ j)) 0).symm)
    · exact norm_le_of_weak_lsc_tendsto hw1_lsc
        ((hb1₂.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop).congr fun j =>
          (hembVel_norm (φ₂ (φ₃ (φ₄ j))) 1).symm)
    · exact norm_le_of_weak_lsc_tendsto hw2_lsc
        ((hb2₂.comp (hφ₃_mono.comp (hφ₄_mono.comp hφ₅_mono)).tendsto_atTop).congr fun j =>
          (hembVel_norm (φ₂ (φ₃ (φ₄ (φ₅ j)))) 2).symm)
  obtain ⟨hnorm_tr, hmem_tr, _, hform_le⟩ :=
    limit_mem_sharpFiberForm_and_le hΛ hm e L hL hL_top ψ (fun j => hnorm₀ (φ j))
      (fun j => heig₀ (φ j)) hconv hE_lim ha_lim w b hw_weak hb_lim hw_norm
  let ψ₀_tr := secondQuantContraction (transverseProjLp 3) (norm_transverseProjLp_le 3) ψ_lim
  have hE_le_inf : E_lim ≤ (sharpFiberForm hΛ hm e 0).formInf := by
    refine le_csInf ⟨(sharpFiberForm hΛ hm e 0).eval ⟨ψ₀_tr, hmem_tr⟩, ⟨ψ₀_tr, hmem_tr⟩, hnorm_tr, rfl⟩ ?_
    rintro r ⟨x, hx_norm, rfl⟩
    have hlb := energy_lower_bound_all hΛ hm e L hL hL_top hE_lim x
    rwa [hx_norm, one_pow, mul_one] at hlb
  have htrans : ∀ (q₁ q₂ : SemiboundedForm (FockSpace (TransversePhotonSpace 3)))
      (_hq : q₁ = q₂) (x : q₂.domain), ∃ y : q₁.domain, y.1 = x.1 ∧ q₁.eval y = q₂.eval x := by
    rintro _ _ rfl x; exact ⟨x, rfl, rfl⟩
  obtain ⟨ψ_q, hψ_val, hψ_eval⟩ :=
    htrans _ _ (sharpFiberHamiltonian_form_eq hΛ hm e 0) ⟨ψ₀_tr, hmem_tr⟩
  have hmin : ((sharpFiberHamiltonian hΛ hm e 0).form (sharpFiberHamiltonian_bddBelow hΛ hm e 0)).eval ψ_q ≤
      infSpectrum (sharpFiberHamiltonian hΛ hm e 0).toPMap := by
    rw [hψ_eval, sharpFiberHamiltonian_infSpectrum_eq]
    exact hform_le.trans hE_le_inf
  have : Nontrivial (FockSpace (TransversePhotonSpace 3)) := nontrivial_fockSpace
  obtain ⟨hdom_H, heig_H⟩ := form_minimizer_is_ground_state (sharpFiberHamiltonian hΛ hm e 0)
    (sharpFiberHamiltonian_bddBelow hΛ hm e 0) ψ_q (by rw [hψ_val]; exact hnorm_tr) hmin
  exact ⟨⟨ψ_q.1, hdom_H⟩, by rw [hψ_val]; exact hnorm_tr, heig_H⟩

/-- **Unitary Form-Equivalence Bridge for Ground-State Existence**: any semibounded self-adjoint
operator `H` on a complex Hilbert space `K` whose quadratic form is unitarily equivalent (via
`U : FockSpace (TransversePhotonSpace 3) ≃ₗᵢ[ℂ] K`) to `sharpFiberForm hΛ hm e 0` attains its
spectral bottom at a unit eigenvector `ψ₀ ∈ D(H)`. -/
theorem exists_ground_state_of_fiberForm_unitary {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : FockSpace (TransversePhotonSpace 3) ≃ₗᵢ[ℂ] K)
    (H : SelfAdjointOperator K) (hB : H.toPMap.BddBelow)
    (hdom : ∀ ψ : FockSpace (TransversePhotonSpace 3), U ψ ∈ (H.form hB).domain ↔ ψ ∈ sharpFiberDomain)
    (heval : ∀ ψ : sharpFiberDomain,
      (H.form hB).eval ⟨U ψ.1, (hdom ψ.1).mpr ψ.2⟩ = (sharpFiberForm hΛ hm e 0).eval ψ) :
    ∃ ψ₀ : H.toPMap.domain,
      ‖(ψ₀ : K)‖ = 1 ∧ H.toPMap ψ₀ = (infSpectrum H.toPMap : ℂ) • (ψ₀ : K) := by
  have : Nontrivial (FockSpace (TransversePhotonSpace 3)) := nontrivial_fockSpace
  have : Nontrivial K := ⟨⟨U 0, U (vacuum _), fun h => vacuum_ne_zero (U.injective h.symm)⟩⟩
  obtain ⟨φ₀, hφ_norm, hφ_eig⟩ := sharpFiberHamiltonian_exists_ground_state hΛ hm e
  let H₀ := sharpFiberHamiltonian hΛ hm e 0
  have hB₀ := sharpFiberHamiltonian_bddBelow hΛ hm e 0
  have htrans : ∀ (q₁ q₂ : SemiboundedForm (FockSpace (TransversePhotonSpace 3)))
      (_hq : q₁ = q₂) (x : q₁.domain), ∃ y : q₂.domain, y.1 = x.1 ∧ q₂.eval y = q₁.eval x := by
    rintro _ _ rfl x; exact ⟨x, rfl, rfl⟩
  obtain ⟨φ_s, hφ_s_val, hφ_s_eval⟩ := htrans (H₀.form hB₀) (sharpFiberForm hΛ hm e 0)
    (sharpFiberHamiltonian_form_eq hΛ hm e 0) ⟨φ₀.1, (H₀.form_hasFormCore_domain hB₀).le_domain φ₀.2⟩
  have hφ_eval_eq : (sharpFiberForm hΛ hm e 0).eval φ_s = (sharpFiberForm hΛ hm e 0).formInf := by
    rw [hφ_s_eval, H₀.form_eval_domain hB₀ φ₀, hφ_eig, inner_smul_right, Complex.re_ofReal_mul,
      show (⟪φ₀.1, φ₀.1⟫_ℂ).re = ‖φ₀.1‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      hφ_norm, one_pow, mul_one, sharpFiberHamiltonian_infSpectrum_eq]
  have hformInf_eq : (H.form hB).formInf = (sharpFiberForm hΛ hm e 0).formInf := by
    change sInf {r : ℝ | ∃ x : (H.form hB).domain, ‖x.1‖ = 1 ∧ r = (H.form hB).eval x} =
      sInf {r : ℝ | ∃ y : sharpFiberDomain, ‖y.1‖ = 1 ∧ r = (sharpFiberForm hΛ hm e 0).eval y}
    congr 1; ext r; constructor
    · rintro ⟨x, hx_norm, rfl⟩
      have hy_mem : U.symm x.1 ∈ sharpFiberDomain :=
        (hdom (U.symm x.1)).mp (by rw [U.apply_symm_apply]; exact x.2)
      refine ⟨⟨U.symm x.1, hy_mem⟩, by rw [U.symm.norm_map]; exact hx_norm, ?_⟩
      have hx_eq : x = ⟨U (U.symm x.1), (hdom (U.symm x.1)).mpr hy_mem⟩ := Subtype.ext (U.apply_symm_apply x.1).symm
      rw [← heval ⟨U.symm x.1, hy_mem⟩, ← hx_eq]
    · rintro ⟨y, hy_norm, rfl⟩
      exact ⟨⟨U y.1, (hdom y.1).mpr y.2⟩, by rw [U.norm_map]; exact hy_norm, (heval y).symm⟩
  let ψ_q : (H.form hB).domain := ⟨U φ_s.1, (hdom φ_s.1).mpr φ_s.2⟩
  have hψ_norm : ‖(ψ_q : K)‖ = 1 := by
    change ‖U φ_s.1‖ = 1; rw [U.norm_map, hφ_s_val]; exact hφ_norm
  have hψ_min : (H.form hB).eval ψ_q ≤ infSpectrum H.toPMap := by
    rw [H.infSpectrum_eq_formInf hB, hformInf_eq]
    exact (heval φ_s).trans hφ_eval_eq |>.le
  obtain ⟨hdom_H, heig_H⟩ := form_minimizer_is_ground_state H hB ψ_q hψ_norm hψ_min
  exact ⟨⟨ψ_q.1, hdom_H⟩, hψ_norm, heig_H⟩

/-- **Form-Evaluation Bridge for Ground-State Existence**: any semibounded self-adjoint operator `H`
on `FockSpace (TransversePhotonSpace 3)` whose quadratic form has domain `sharpFiberDomain` and
matches `sharpFiberForm hΛ hm e 0` pointwise attains its spectral bottom at a unit eigenvector. -/
theorem exists_ground_state_of_fiberForm_eval_eq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (H : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3))) (hB : H.toPMap.BddBelow)
    (hdom : (H.form hB).domain = sharpFiberDomain)
    (heval : ∀ ψ : sharpFiberDomain,
      (H.form hB).eval ⟨ψ.1, hdom.symm ▸ ψ.2⟩ = (sharpFiberForm hΛ hm e 0).eval ψ) :
    ∃ ψ₀ : H.toPMap.domain,
      ‖(ψ₀ : FockSpace (TransversePhotonSpace 3))‖ = 1 ∧
      H.toPMap ψ₀ = (infSpectrum H.toPMap : ℂ) • (ψ₀ : FockSpace (TransversePhotonSpace 3)) :=
  exists_ground_state_of_fiberForm_unitary hΛ hm e (LinearIsometryEquiv.refl ℂ _) H hB
    (fun ψ => by simp [hdom]) heval

/-- **Direct Form-Equality Bridge for Ground-State Existence**: corollary of
`exists_ground_state_of_fiberForm_eval_eq` when `H.form hB = sharpFiberForm hΛ hm e 0`. -/
theorem exists_ground_state_of_fiberForm_eq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    (H : SelfAdjointOperator (FockSpace (TransversePhotonSpace 3))) (hB : H.toPMap.BddBelow)
    (hform : H.form hB = sharpFiberForm hΛ hm e 0) :
    ∃ ψ₀ : H.toPMap.domain,
      ‖(ψ₀ : FockSpace (TransversePhotonSpace 3))‖ = 1 ∧
      H.toPMap ψ₀ = (infSpectrum H.toPMap : ℂ) • (ψ₀ : FockSpace (TransversePhotonSpace 3)) :=
  exists_ground_state_of_fiberForm_eval_eq hΛ hm e H hB (congrArg SemiboundedForm.domain hform)
    (fun ψ => by
      have hstep : ∀ (q₁ q₂ : SemiboundedForm (FockSpace (TransversePhotonSpace 3)))
          (hq : q₁ = q₂) (x : q₂.domain),
          q₁.eval ⟨x.1, (congrArg SemiboundedForm.domain hq).symm ▸ x.2⟩ = q₂.eval x := by
        rintro _ _ rfl x; rfl
      exact hstep (H.form hB) (sharpFiberForm hΛ hm e 0) hform ψ)

end MainGroundStateExistence

end PauliFierzUV.Foundations.Gaussian
