import PauliFierzUV.Foundations.MinimalCoupling.FieldOperators
import PauliFierzUV.Foundations.Operators.DirectIntegral

/-!
# Fiber Hamiltonians for Minimal Coupling

This module constructs and analyzes the fixed-total-momentum fiber Hamiltonians
`H(P) = (c/2) (P - P_f - e A(0))² + κ² H_f` on `FockSpace (TransversePhotonSpace d)`:
1. **Momentum-ball and particle-number truncations (`ballCutOp`, `fockTruncBallProj`, `ballCore`)**:
   - strongly convergent self-adjoint projections `Π_{N, R}` commuting with `H_f`, `P_{f,μ}`,
     `P_f²`, and `O(d)` rotations,
   - `O(d)` rotation covariance of `P_{f,μ}` and invariance of `P_f²`,
   - simultaneous `(1, H_f, P_{f,μ}, P_f²)`-graph-norm density of `ballCore d` in
     `D(H_f) ∩ D(P_f²)`.
2. **Free fiber operator (`fiberFreeForm`, `fiberFreeOp`)**:
   - exact operator domain `D(H_0(P)) = D(H_f) ∩ D(P_f²)` and `P`-uniform operator splitting
     `κ² ‖H_f ψ‖ ≤ ‖H_0(P) ψ‖` and `(c/2) ‖(P - P_f)² ψ‖ ≤ ‖H_0(P) ψ‖`,
   - `P`-uniform cross-term bound `q_{H_f}[(P_μ - P_{f,μ}) ψ] ≤ ‖(P - P_f)² ψ‖ · ‖H_f ψ‖`
     and `ε`-relative bound for `A_μ(0) (P_μ - P_{f,μ})`.
3. **Interacting fiber Hamiltonian (`fiberForm`, `fiberHamiltonian`)**:
   - closed nonnegative quadratic form on `Q(P_f²) ⊓ Q(H_f)` and Friedrichs self-adjoint operator,
   - `P`-uniform commutator a priori bound and quadratic Kato–Rellich continuation yielding
     exact operator domain `D(H(P)) = D(H_f) ∩ D(P_f²)`, operator core `ballCore d`, and
     `P`-uniform graph-norm equivalence with `H_0(P)`,
   - norm continuity of `P ↦ (H(P) + 1)⁻¹` and measurability of the fiber family
     `IsMeasurableOperatorFamily volume (fiberHamiltonian ...)`.
4. **Symmetries and polarization-frame equivalence**:
   - charge-sign reflection `Γ(-1)`, `O(d)` rotation covariance, momentum dilation scaling,
     and exact unitary equivalence with the polarized fiber Hamiltonian `fiberHamiltonianPol`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal Matrix
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.MinimalCoupling

private lemma mem_iInf_submodule {ι : Sort*} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (p : ι → Submodule ℂ H) (x : H) :
    x ∈ (⨅ i, p i) ↔ ∀ i, x ∈ p i :=
  Submodule.mem_iInf p

private lemma symHilbert_toTensor_symTprod {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] {n : ℕ} (x : Fin n → ℌ) :
    SymHilbert.toTensor n (SymHilbert.symTprod x) =
      symProj n ℌ (TensorPowerHilbert.tprodH x) :=
  rfl

private lemma tprodH_update_add {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) (a b : ℌ) :
    TensorPowerHilbert.tprodH (Function.update y j (a + b)) =
      TensorPowerHilbert.tprodH (Function.update y j a) +
      TensorPowerHilbert.tprodH (Function.update y j b) := by
  have h : TensorPowerPre.tprod (Function.update y j (a + b)) =
      TensorPowerPre.tprod (Function.update y j a) + TensorPowerPre.tprod (Function.update y j b) :=
    MultilinearMap.map_update_add (PiTensorProduct.tprod ℂ) y j a b
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j (a + b))) = _
  rw [h, map_add]; rfl

private lemma tprodH_update_smul {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) (c : ℂ) (a : ℌ) :
    TensorPowerHilbert.tprodH (Function.update y j (c • a)) =
      c • TensorPowerHilbert.tprodH (Function.update y j a) := by
  have h : TensorPowerPre.tprod (Function.update y j (c • a)) =
      c • TensorPowerPre.tprod (Function.update y j a) :=
    MultilinearMap.map_update_smul (PiTensorProduct.tprod ℂ) y j c a
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j (c • a))) = _
  rw [h, map_smul]; rfl

private lemma tprodH_update_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {n : ℕ} (y : Fin n → ℌ) (j : Fin n) :
    TensorPowerHilbert.tprodH (Function.update y j 0) = 0 := by
  have h : TensorPowerPre.tprod (Function.update y j 0) = (0 : TensorPowerPre n ℌ) :=
    MultilinearMap.map_update_zero (PiTensorProduct.tprod ℂ) y j
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (Function.update y j 0)) = 0
  rw [h, map_zero]

/-! ### 1. Momentum-Ball and Particle-Number Truncations, `ballCore`, and Rotation of `P_f` -/

section BallTruncation

/-- Closed momentum ball `{k ∈ ℝ^d | ‖k‖ ≤ R}`. -/
def ballSet (d : ℕ) (R : ℕ) : Set (Vec d) :=
  {k : Vec d | ‖k‖ ≤ (R : ℝ)}

private lemma ballSet_mono {d R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {k : Vec d} (hk : k ∈ ballSet d R₁) :
    k ∈ ballSet d R₂ :=
  le_trans (show ‖k‖ ≤ (R₁ : ℝ) from hk) (Nat.cast_le.mpr hR)

private lemma ballSet_measurable (d R : ℕ) : MeasurableSet (ballSet d R) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

private lemma ballCut_memLp {d : ℕ} (R : ℕ) (f : TransversePhotonSpace d) :
    MemLp (Set.indicator (ballSet d R) f.toLp) 2 (volume : Measure (Vec d)) :=
  (Lp.memLp f.toLp).indicator (ballSet_measurable d R).nullMeasurableSet

private lemma ballCut_ae_transverse {d : ℕ} (R : ℕ) (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * ((ballCut_memLp R f).toLp _) k μ = 0 := by
  filter_upwards [(ballCut_memLp R f).coeFn_toLp, f.ae_transverse] with k hk htr
  rw [hk]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks]; exact htr
  · rw [Set.indicator_of_notMem hks]; simp

private lemma norm_ballCut_le {d : ℕ} (R : ℕ) (f : TransversePhotonSpace d) :
    ‖TransversePhotonSpace.mk ((ballCut_memLp R f).toLp _) (ballCut_ae_transverse R f)‖ ≤ ‖f‖ := by
  change ‖(ballCut_memLp R f).toLp _‖ ≤ ‖f.toLp‖
  have h1 : eLpNorm ((ballCut_memLp R f).toLp _) 2 (volume : Measure (Vec d)) ≤
      eLpNorm f.toLp 2 (volume : Measure (Vec d)) := by
    refine (eLpNorm_congr_ae (ballCut_memLp R f).coeFn_toLp).le.trans ?_
    exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable f.toLp).indicator (ballSet_measurable d R))
      (Eventually.of_forall fun k => by
        by_cases h : k ∈ ballSet d R
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f.toLp) h1

/-- Orthogonal momentum-ball cutoff projection `f ↦ 1_{‖k‖ ≤ R} f` on `TransversePhotonSpace d`. -/
def ballCutOp (d R : ℕ) : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        TransversePhotonSpace.mk ((ballCut_memLp R f).toLp _) (ballCut_ae_transverse R f)
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(ballCut_memLp R (f + g)).coeFn_toLp,
          Lp.coeFn_add ((ballCut_memLp R f).toLp _) ((ballCut_memLp R g).toLp _),
          (ballCut_memLp R f).coeFn_toLp, (ballCut_memLp R g).coeFn_toLp,
          Lp.coeFn_add f.toLp g.toLp] with k hfg hadd hf hg hfg0
        simp only [TransversePhotonSpace.toLp_mk, TransversePhotonSpace.toLp_add,
          Pi.add_apply] at hfg hadd hfg0 ⊢
        rw [hfg, hadd, hf, hg]
        by_cases h : k ∈ ballSet d R
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact hfg0
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
            add_zero]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(ballCut_memLp R (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((ballCut_memLp R f).toLp _),
          (ballCut_memLp R f).coeFn_toLp, Lp.coeFn_smul c f.toLp] with k hcf hsm hf hcf0
        simp only [RingHom.id_apply, TransversePhotonSpace.toLp_mk,
          TransversePhotonSpace.toLp_smul, Pi.smul_apply] at hcf hsm hcf0 ⊢
        rw [hcf, hsm, hf]
        by_cases h : k ∈ ballSet d R
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact hcf0
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero] }
    1 (fun f => by rw [one_mul]; exact norm_ballCut_le R f)

lemma ballCutOp_coeFn_ae (d R : ℕ) (f : TransversePhotonSpace d) :
    ((ballCutOp d R f).toLp : Vec d → VecC d) =ᵐ[volume]
      Set.indicator (ballSet d R) f.toLp :=
  (ballCut_memLp R f).coeFn_toLp

lemma norm_ballCutOp_le (d R : ℕ) : ‖ballCutOp d R‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma ballCutOp_isSelfAdjoint (d R : ℕ) : IsSelfAdjoint (ballCutOp d R) := by
  change ContinuousLinearMap.adjoint (ballCutOp d R) = ballCutOp d R
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  change ⟪(ballCutOp d R f).toLp, g.toLp⟫_ℂ = ⟪f.toLp, (ballCutOp d R g).toLp⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballCutOp_coeFn_ae d R f, ballCutOp_coeFn_ae d R g] with k hf hg
  rw [hf, hg]
  by_cases h : k ∈ ballSet d R <;> simp [h]

lemma ballCutOp_comp_min (d R₁ R₂ : ℕ) :
    (ballCutOp d R₁).comp (ballCutOp d R₂) = ballCutOp d (min R₁ R₂) := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [ballCutOp_coeFn_ae d R₁ (ballCutOp d R₂ f),
    ballCutOp_coeFn_ae d R₂ f, ballCutOp_coeFn_ae d (min R₁ R₂) f] with k h1 h2 hm
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  rw [h1, hm]
  by_cases h1k : k ∈ ballSet d R₁
  · rw [Set.indicator_of_mem h1k, h2]
    by_cases h2k : k ∈ ballSet d R₂
    · have hmk : k ∈ ballSet d (min R₁ R₂) := by
        simp only [ballSet, Set.mem_ofPred, Nat.cast_min, le_min_iff]
        exact ⟨h1k, h2k⟩
      rw [Set.indicator_of_mem h2k, Set.indicator_of_mem hmk]
    · have hmk : k ∉ ballSet d (min R₁ R₂) := fun h => h2k (by
        simp only [ballSet, Set.mem_ofPred, Nat.cast_min, le_min_iff] at h
        exact h.2)
      rw [Set.indicator_of_notMem h2k, Set.indicator_of_notMem hmk]
  · have hmk : k ∉ ballSet d (min R₁ R₂) := fun h => h1k (by
      simp only [ballSet, Set.mem_ofPred, Nat.cast_min, le_min_iff] at h
      exact h.1)
    rw [Set.indicator_of_notMem h1k, Set.indicator_of_notMem hmk]

lemma ballCutOp_comp_self (d R : ℕ) :
    (ballCutOp d R).comp (ballCutOp d R) = ballCutOp d R := by
  simpa [min_self] using ballCutOp_comp_min d R R

lemma ballCutOp_tendsto {d : ℕ} (f : TransversePhotonSpace d) :
    Tendsto (fun R : ℕ => ballCutOp d R f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun R : ℕ => ‖ballCutOp d R f - f‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ R : ℕ, ‖ballCutOp d R f - f‖ ^ 2 =
        ∫ k, (ballSet d R)ᶜ.indicator (fun k => ‖f.toLp k‖ ^ 2) k ∂(volume : Measure (Vec d)) := fun R => by
      change ‖(ballCutOp d R f).toLp - f.toLp‖ ^ 2 = _
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ k, ⟪((ballCutOp d R f).toLp - f.toLp) k,
        ((ballCutOp d R f).toLp - f.toLp) k⟫_ℂ ∂(volume : Measure (Vec d))) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ballCutOp d R f).toLp f.toLp, ballCutOp_coeFn_ae d R f] with k hsub hcut
      simp only [Pi.sub_apply] at hsub
      have hre : (Complex.reCLM (⟪((ballCutOp d R f).toLp - f.toLp) k,
          ((ballCutOp d R f).toLp - f.toLp) k⟫_ℂ)) = ‖((ballCutOp d R f).toLp - f.toLp) k‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hre, hsub, hcut]
      by_cases hks : k ∈ ballSet d R
      · have hnot : k ∉ (ballSet d R)ᶜ := fun h => h hks
        rw [Set.indicator_of_mem hks, Set.indicator_of_notMem hnot, sub_self, norm_zero,
          zero_pow two_ne_zero]
      · have hmem : k ∈ (ballSet d R)ᶜ := hks
        rw [Set.indicator_of_notMem hks, Set.indicator_of_mem hmem, zero_sub, norm_neg]
    simp_rw [heq]
    have hdom_int : Integrable (fun k : Vec d => ‖f.toLp k‖ ^ 2) (volume : Measure (Vec d)) :=
      (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp).re.congr
        (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (f.toLp k))
    have ht := tendsto_integral_of_dominated_convergence
      (F := fun R k => (ballSet d R)ᶜ.indicator (fun k => ‖f.toLp k‖ ^ 2) k)
      (bound := fun k => ‖f.toLp k‖ ^ 2)
      (fun R => (((Lp.aestronglyMeasurable f.toLp).norm.pow 2).indicator
        (ballSet_measurable d R).compl).congr
        (Eventually.of_forall fun k => by by_cases h : k ∈ (ballSet d R)ᶜ <;> simp [h]))
      hdom_int
      (fun R => Eventually.of_forall fun k => by
        by_cases h : k ∈ (ballSet d R)ᶜ
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun k => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖k‖
        exact tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR => by
          have hnot : k ∉ (ballSet d R)ᶜ := fun h => h (hR₀.trans (Nat.cast_le.mpr hR))
          exact Set.indicator_of_notMem hnot _)
    simpa using ht
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma ballMult_memLp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) (f : TransversePhotonSpace d) :
    MemLp (fun k => ((Set.indicator (ballSet d R) m k : ℝ) : ℂ) • f.toLp k) 2
      (volume : Measure (Vec d)) := by
  refine ((Lp.memLp f.toLp).const_smul (M : ℂ)).mono
    ((Complex.continuous_ofReal.measurable.comp
      (hm.indicator (ballSet_measurable d R))).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f.toLp)) ?_
  refine Eventually.of_forall fun k => ?_
  simp only [Pi.smul_apply]
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hM]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks]
    exact mul_le_mul_of_nonneg_right (hbd k hks) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hks, abs_zero, zero_mul]
    exact mul_nonneg hM (norm_nonneg _)

/-- General bounded truncated real multiplier `f ↦ 1_{‖k‖ ≤ R} m(k) f(k)` on
`TransversePhotonSpace d` when `|m(k)| ≤ M` on `‖k‖ ≤ R`. -/
private def ballMultOp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) :
    TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
  have htr : ∀ f : TransversePhotonSpace d, ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * ((ballMult_memLp R hm hM hbd f).toLp _) k μ = 0 := fun f => by
    filter_upwards [(ballMult_memLp R hm hM hbd f).coeFn_toLp, f.ae_transverse] with k hk htf
    rw [hk]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hpull : ∑ μ : Fin d, (k μ : ℂ) * (((Set.indicator (ballSet d R) m k : ℝ) : ℂ) * f.toLp k μ) =
        ((Set.indicator (ballSet d R) m k : ℝ) : ℂ) * ∑ μ : Fin d, (k μ : ℂ) * f.toLp k μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, htf, mul_zero]
  LinearMap.mkContinuous
    { toFun := fun f => TransversePhotonSpace.mk ((ballMult_memLp R hm hM hbd f).toLp _) (htr f)
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(ballMult_memLp R hm hM hbd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((ballMult_memLp R hm hM hbd f).toLp _) ((ballMult_memLp R hm hM hbd g).toLp _),
          (ballMult_memLp R hm hM hbd f).coeFn_toLp, (ballMult_memLp R hm hM hbd g).coeFn_toLp,
          Lp.coeFn_add f.toLp g.toLp] with k hfg hadd hf hg hfg0
        simp only [TransversePhotonSpace.toLp_mk, TransversePhotonSpace.toLp_add,
          Pi.add_apply] at hfg hadd hfg0 ⊢
        rw [hfg, hadd, hf, hg, hfg0, smul_add]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(ballMult_memLp R hm hM hbd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((ballMult_memLp R hm hM hbd f).toLp _),
          (ballMult_memLp R hm hM hbd f).coeFn_toLp, Lp.coeFn_smul c f.toLp] with k hcf hsm hf hcf0
        simp only [RingHom.id_apply, TransversePhotonSpace.toLp_mk,
          TransversePhotonSpace.toLp_smul, Pi.smul_apply] at hcf hsm hcf0 ⊢
        rw [hcf, hsm, hf, hcf0, smul_comm] }
    M fun f => by
      change ‖(ballMult_memLp R hm hM hbd f).toLp _‖ ≤ M * ‖f.toLp‖
      have h1 : eLpNorm ((ballMult_memLp R hm hM hbd f).toLp _) 2 (volume : Measure (Vec d)) ≤
          eLpNorm (fun k => (M : ℂ) • f.toLp k) 2 (volume : Measure (Vec d)) := by
        refine (eLpNorm_congr_ae (ballMult_memLp R hm hM hbd f).coeFn_toLp).le.trans ?_
        exact eLpNorm_mono_ae
          ((Complex.continuous_ofReal.measurable.comp
            (hm.indicator (ballSet_measurable d R))).aestronglyMeasurable.smul
            (Lp.aestronglyMeasurable f.toLp))
          (Eventually.of_forall fun k => by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg hM]
            by_cases hks : k ∈ ballSet d R
            · rw [Set.indicator_of_mem hks]
              exact mul_le_mul_of_nonneg_right (hbd k hks) (norm_nonneg _)
            · rw [Set.indicator_of_notMem hks, abs_zero, zero_mul]
              exact mul_nonneg hM (norm_nonneg _))
      have h2 : ‖(ballMult_memLp R hm hM hbd f).toLp _‖ ≤ ‖(M : ℂ) • f.toLp‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (h1.trans ?_)
        exact (eLpNorm_congr_ae (Lp.coeFn_smul (M : ℂ) f.toLp).symm).le
      calc ‖(ballMult_memLp R hm hM hbd f).toLp _‖ ≤ ‖(M : ℂ) • f.toLp‖ := h2
        _ = M * ‖f.toLp‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]

private lemma ballMultOp_coeFn_ae {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) (f : TransversePhotonSpace d) :
    ((ballMultOp R hm hM hbd f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ((Set.indicator (ballSet d R) m k : ℝ) : ℂ) • f.toLp k :=
  (ballMult_memLp R hm hM hbd f).coeFn_toLp

private lemma ballMultOp_isSelfAdjoint {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) :
    IsSelfAdjoint (ballMultOp R hm hM hbd) := by
  change ContinuousLinearMap.adjoint (ballMultOp R hm hM hbd) = ballMultOp R hm hM hbd
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  change ⟪(ballMultOp R hm hM hbd f).toLp, g.toLp⟫_ℂ = ⟪f.toLp, (ballMultOp R hm hM hbd g).toLp⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballMultOp_coeFn_ae R hm hM hbd f, ballMultOp_coeFn_ae R hm hM hbd g] with k hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma ballMultOp_comp_ballCut {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) :
    (ballMultOp R hm hM hbd).comp (ballCutOp d R) = ballMultOp R hm hM hbd := by
  ext1 f; apply TransversePhotonSpace.ext_ae
  filter_upwards [ballMultOp_coeFn_ae R hm hM hbd (ballCutOp d R f),
    ballCutOp_coeFn_ae d R f, ballMultOp_coeFn_ae R hm hM hbd f] with k h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  rw [h1, h2, h3]
  by_cases hks : k ∈ ballSet d R <;> simp [hks]

private lemma ballCut_comp_ballMultOp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) :
    (ballCutOp d R).comp (ballMultOp R hm hM hbd) = ballMultOp R hm hM hbd := by
  ext1 f; apply TransversePhotonSpace.ext_ae
  filter_upwards [ballCutOp_coeFn_ae d R (ballMultOp R hm hM hbd f),
    ballMultOp_coeFn_ae R hm hM hbd f] with k h1 h2
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  rw [h1]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks]
  · rw [Set.indicator_of_notMem hks, h2, Set.indicator_of_notMem hks, Complex.ofReal_zero, zero_smul]

private lemma ballMultOp_comm {d : ℕ} (R : ℕ) {m₁ m₂ : Vec d → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hbd₁ : ∀ k ∈ ballSet d R, |m₁ k| ≤ M₁) (hbd₂ : ∀ k ∈ ballSet d R, |m₂ k| ≤ M₂) :
    (ballMultOp R hm₁ hM₁ hbd₁).comp (ballMultOp R hm₂ hM₂ hbd₂) =
      (ballMultOp R hm₂ hM₂ hbd₂).comp (ballMultOp R hm₁ hM₁ hbd₁) := by
  ext1 f; apply TransversePhotonSpace.ext_ae
  filter_upwards [ballMultOp_coeFn_ae R hm₁ hM₁ hbd₁ (ballMultOp R hm₂ hM₂ hbd₂ f),
    ballMultOp_coeFn_ae R hm₂ hM₂ hbd₂ f,
    ballMultOp_coeFn_ae R hm₂ hM₂ hbd₂ (ballMultOp R hm₁ hM₁ hbd₁ f),
    ballMultOp_coeFn_ae R hm₁ hM₁ hbd₁ f] with k h12 h2 h21 h1
  simp only [ContinuousLinearMap.comp_apply] at h12 h21 ⊢
  rw [h12, h2, h21, h1, smul_comm]

private lemma ballCutOp_mem_transverseMultOp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) (f : TransversePhotonSpace d) :
    ballCutOp d R f ∈ (transverseMultOp d hm).toPMap.domain := by
  rw [transverseMultOp_mem_domain_iff]
  refine ((Lp.memLp f.toLp).const_smul (M : ℂ)).mono
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ballCutOp_coeFn_ae d R f] with k hk
  simp only [Pi.smul_apply]
  rw [hk, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hM]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks]
    exact mul_le_mul_of_nonneg_right (hbd k hks) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hks, norm_zero, mul_zero]
    exact mul_nonneg hM (norm_nonneg _)

private lemma transverseMultOp_ballCutOp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M) (f : TransversePhotonSpace d) :
    (transverseMultOp d hm).toPMap ⟨ballCutOp d R f, ballCutOp_mem_transverseMultOp R hm hM hbd f⟩ =
      ballMultOp R hm hM hbd f := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [transverseMultOp_coeFn_ae d hm
      ⟨ballCutOp d R f, ballCutOp_mem_transverseMultOp R hm hM hbd f⟩,
    ballCutOp_coeFn_ae d R f, ballMultOp_coeFn_ae R hm hM hbd f] with k h1 h2 h3
  rw [h1, h2, h3]
  by_cases hks : k ∈ ballSet d R <;> simp [hks]

private lemma ballCutOp_transverseMultOp {d : ℕ} (R : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k ∈ ballSet d R, |m k| ≤ M)
    (f : (transverseMultOp d hm).toPMap.domain) :
    ballCutOp d R ((transverseMultOp d hm).toPMap f) = ballMultOp R hm hM hbd f.1 := by
  apply TransversePhotonSpace.ext_ae
  filter_upwards [ballCutOp_coeFn_ae d R ((transverseMultOp d hm).toPMap f),
    transverseMultOp_coeFn_ae d hm f, ballMultOp_coeFn_ae R hm hM hbd f.1] with k h1 h2 h3
  rw [h1, h3]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks, Set.indicator_of_mem hks, h2]
  · rw [Set.indicator_of_notMem hks, Set.indicator_of_notMem hks, Complex.ofReal_zero, zero_smul]

/-- Bounded truncated one-particle photon energy `1_{‖k‖ ≤ R} ‖k‖` on `TransversePhotonSpace d`. -/
def ballEnergyOp (d R : ℕ) : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
  ballMultOp R continuous_norm.measurable (Nat.cast_nonneg R)
    fun k hk => by rw [abs_of_nonneg (norm_nonneg k)]; exact hk

/-- Bounded truncated one-particle photon momentum `1_{‖k‖ ≤ R} k_μ` on `TransversePhotonSpace d`. -/
def ballMomentumOp (d R : ℕ) (μ : Fin d) : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
  ballMultOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable (Nat.cast_nonneg R)
    fun k hk => (PiLp.norm_apply_le k μ).trans hk

private lemma ballEnergyOp_coeFn_ae (d R : ℕ) (f : TransversePhotonSpace d) :
    ((ballEnergyOp d R f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ((Set.indicator (ballSet d R) (fun q : Vec d => ‖q‖) k : ℝ) : ℂ) • f.toLp k :=
  ballMultOp_coeFn_ae R continuous_norm.measurable (Nat.cast_nonneg R)
    (fun k hk => by rw [abs_of_nonneg (norm_nonneg k)]; exact hk) f

lemma ballMomentumOp_coeFn_ae (d R : ℕ) (μ : Fin d) (f : TransversePhotonSpace d) :
    ((ballMomentumOp d R μ f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ((Set.indicator (ballSet d R) (fun q : Vec d => q μ) k : ℝ) : ℂ) • f.toLp k :=
  ballMultOp_coeFn_ae R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
    (Nat.cast_nonneg R) (fun k hk => (PiLp.norm_apply_le k μ).trans hk) f

lemma ballMomentumOp_comp_ballCutOp (d R : ℕ) (μ : Fin d) :
    (ballMomentumOp d R μ).comp (ballCutOp d R) = ballMomentumOp d R μ :=
  ballMultOp_comp_ballCut R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
    (Nat.cast_nonneg R) (fun k hk => (PiLp.norm_apply_le k μ).trans hk)

lemma ballEnergyOp_isSelfAdjoint (d R : ℕ) : IsSelfAdjoint (ballEnergyOp d R) :=
  ballMultOp_isSelfAdjoint R _ _ _

lemma ballMomentumOp_isSelfAdjoint (d R : ℕ) (μ : Fin d) :
    IsSelfAdjoint (ballMomentumOp d R μ) :=
  ballMultOp_isSelfAdjoint R _ _ _

lemma ballEnergyOp_nonneg (d R : ℕ) (f : TransversePhotonSpace d) :
    0 ≤ (⟪f, ballEnergyOp d R f⟫_ℂ).re := by
  change 0 ≤ (⟪f.toLp, (ballEnergyOp d R f).toLp⟫_ℂ).re
  rw [L2.inner_def]
  change 0 ≤ Complex.reCLM (∫ k, ⟪f.toLp k, (ballEnergyOp d R f).toLp k⟫_ℂ ∂(volume : Measure (Vec d)))
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ballEnergyOp_coeFn_ae d R f] with k hk
  change 0 ≤ (⟪f.toLp k, (ballEnergyOp d R f).toLp k⟫_ℂ).re
  rw [hk, inner_smul_right, Complex.re_ofReal_mul]
  have hre : (⟪f.toLp k, f.toLp k⟫_ℂ).re = ‖f.toLp k‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hre]
  by_cases hks : k ∈ ballSet d R
  · rw [Set.indicator_of_mem hks]; exact mul_nonneg (norm_nonneg k) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hks, zero_mul]

lemma ballCutOp_mem_photonEnergyOp (d R : ℕ) (f : TransversePhotonSpace d) :
    ballCutOp d R f ∈ (photonEnergyOp d).toPMap.domain :=
  ballCutOp_mem_transverseMultOp R continuous_norm.measurable (Nat.cast_nonneg R)
    (fun k hk => by rw [abs_of_nonneg (norm_nonneg k)]; exact hk) f

lemma ballCutOp_mem_photonMomentumOp (d R : ℕ) (μ : Fin d) (f : TransversePhotonSpace d) :
    ballCutOp d R f ∈ (photonMomentumOp d μ).toPMap.domain :=
  ballCutOp_mem_transverseMultOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
    (Nat.cast_nonneg R) (fun k hk => (PiLp.norm_apply_le k μ).trans hk) f

lemma rotUnitary_ballCutOp {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ) (R : ℕ)
    (f : TransversePhotonSpace d) :
    rotUnitary R_rot (ballCutOp d R f) = ballCutOp d R (rotUnitary R_rot f) := by
  apply TransversePhotonSpace.ext_ae
  have h1 := rotUnitary_coeFn_ae R_rot (ballCutOp d R f)
  have h2 := (orthVecEquiv R_rot⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (ballCutOp_coeFn_ae d R f)
  have h3 := ballCutOp_coeFn_ae d R (rotUnitary R_rot f)
  have h4 := rotUnitary_coeFn_ae R_rot f
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  simp only [Function.comp_apply] at hk2
  rw [hk1, hk2, hk3]
  have hnorm : ‖orthVecEquiv R_rot⁻¹ k‖ = ‖k‖ := (orthVecEquiv R_rot⁻¹).norm_map k
  by_cases hks : k ∈ ballSet d R
  · have hks' : orthVecEquiv R_rot⁻¹ k ∈ ballSet d R := by
      change ‖orthVecEquiv R_rot⁻¹ k‖ ≤ (R : ℝ); rw [hnorm]; exact hks
    rw [Set.indicator_of_mem hks', Set.indicator_of_mem hks, hk4]
  · have hks' : orthVecEquiv R_rot⁻¹ k ∉ ballSet d R := fun h => hks (by
      change ‖k‖ ≤ (R : ℝ); rw [← hnorm]; exact h)
    rw [Set.indicator_of_notMem hks', Set.indicator_of_notMem hks, map_zero]

lemma rotUnitary_ballMomentumOp {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ) (R : ℕ)
    (μ : Fin d) (f : TransversePhotonSpace d) :
    rotUnitary R_rot (ballMomentumOp d R μ ((rotUnitary R_rot).symm f)) =
      ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν f := by
  have hinv_mat : (R_rot⁻¹).1 = R_rot.1ᵀ := by
    have hmul' : (R_rot⁻¹).1 * R_rot.1 = 1 := by
      have h : (R_rot⁻¹ * R_rot).1 = (1 : Matrix.orthogonalGroup (Fin d) ℝ).1 := by rw [inv_mul_cancel]
      exact h
    calc (R_rot⁻¹).1 = (R_rot⁻¹).1 * (R_rot.1 * R_rot.1ᵀ) := by
          have h2 : R_rot.1 * R_rot.1ᵀ = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R_rot.2.2
          rw [h2, Matrix.mul_one]
      _ = ((R_rot⁻¹).1 * R_rot.1) * R_rot.1ᵀ := by rw [Matrix.mul_assoc]
      _ = R_rot.1ᵀ := by rw [hmul', Matrix.one_mul]
  have hcoord : ∀ k : Vec d, (orthVecEquiv R_rot⁻¹ k) μ = ∑ ν : Fin d, R_rot.1 ν μ * k ν := fun k => by
    rw [orthVecEquiv_apply, hinv_mat]
    change (R_rot.1ᵀ.mulVec (WithLp.ofLp k)) μ = _
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hinv_eqv : orthVecEquiv R_rot⁻¹ = (orthVecEquiv R_rot).symm := by
    ext x ν
    change ((R_rot⁻¹).1.mulVec (WithLp.ofLp x)) ν = (R_rot.1ᵀ.mulVec (WithLp.ofLp x)) ν
    rw [hinv_mat]
  have hinv_ceqv : orthVecCEquiv R_rot⁻¹ = (orthVecCEquiv R_rot).symm := by
    ext x ν
    change (((R_rot⁻¹).1.map Complex.ofReal).mulVec (WithLp.ofLp x)) ν =
      ((R_rot.1.map Complex.ofReal)ᵀ.mulVec (WithLp.ofLp x)) ν
    rw [hinv_mat, Matrix.transpose_map]
  apply TransversePhotonSpace.ext_ae
  have h1 := rotUnitary_coeFn_ae R_rot (ballMomentumOp d R μ ((rotUnitary R_rot).symm f))
  have h2 := (orthVecEquiv R_rot⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (ballMomentumOp_coeFn_ae d R μ ((rotUnitary R_rot).symm f))
  have h3 := (orthVecEquiv R_rot⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (rotUnitary_coeFn_ae R_rot⁻¹ f)
  have hsum_ae : ∀ᵐ k ∂(volume : Measure (Vec d)),
      ((∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν f).toLp) k =
        ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) •
          (((Set.indicator (ballSet d R) (fun q : Vec d => q ν) k : ℝ) : ℂ) • f.toLp k) := by
    have hfin : ∀ s : Finset (Fin d), ∀ᵐ k ∂(volume : Measure (Vec d)),
        ((∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν f).toLp) k =
          ∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) •
            (((Set.indicator (ballSet d R) (fun q : Vec d => q ν) k : ℝ) : ℂ) • f.toLp k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k hk
        exact hk
      | cons a t hat ih =>
        simp only [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (((R_rot.1 a μ : ℝ) : ℂ) • ballMomentumOp d R a f).toLp
            (∑ ν ∈ t, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν f).toLp,
          Lp.coeFn_smul ((R_rot.1 a μ : ℝ) : ℂ) (ballMomentumOp d R a f).toLp,
          ballMomentumOp_coeFn_ae d R a f, ih] with k hadd hsm ha ht
        simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_smul,
          Pi.add_apply, Pi.smul_apply] at hadd hsm ⊢
        rw [hadd, hsm, ha, ht]
    exact hfin Finset.univ
  filter_upwards [h1, h2, h3, hsum_ae] with k hk1 hk2 hk3 hsumk
  simp only [Function.comp_apply] at hk2 hk3
  rw [hk1, hk2, hsumk]
  have hsymm_eq : ((rotUnitary R_rot).symm f).toLp (orthVecEquiv R_rot⁻¹ k) =
      orthVecCEquiv R_rot⁻¹ (f.toLp k) := by
    have h4 : (rotUnitary R_rot).symm f = rotUnitary R_rot⁻¹ f := rfl
    rw [h4, hk3]
    have hinv2 : orthVecEquiv (R_rot⁻¹)⁻¹ (orthVecEquiv R_rot⁻¹ k) = k := by
      rw [inv_inv, hinv_eqv, LinearIsometryEquiv.apply_symm_apply]
    rw [hinv2]
  rw [hsymm_eq, map_smul]
  have hcancel : orthVecCEquiv R_rot (orthVecCEquiv R_rot⁻¹ (f.toLp k)) = f.toLp k := by
    rw [hinv_ceqv, LinearIsometryEquiv.apply_symm_apply]
  rw [hcancel]
  have hnorm : ‖orthVecEquiv R_rot⁻¹ k‖ = ‖k‖ := (orthVecEquiv R_rot⁻¹).norm_map k
  by_cases hks : k ∈ ballSet d R
  · have hks' : orthVecEquiv R_rot⁻¹ k ∈ ballSet d R := by
      change ‖orthVecEquiv R_rot⁻¹ k‖ ≤ (R : ℝ); rw [hnorm]; exact hks
    simp only [Set.indicator_of_mem hks', Set.indicator_of_mem hks, hcoord k, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_smul, smul_smul]
  · have hks' : orthVecEquiv R_rot⁻¹ k ∉ ballSet d R := fun h => hks (by
      change ‖k‖ ≤ (R : ℝ); rw [← hnorm]; exact h)
    rw [Set.indicator_of_notMem hks']
    simp_rw [Set.indicator_of_notMem hks]
    simp

/-! #### Fock-space particle-number and momentum-ball truncation projections -/

/-- Orthogonal projection `P_N` onto the `≤ N`-particle subspace of `FockSpace ℌ`. -/
def fockTruncProj {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] (N : ℕ) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  let L : FockSpace ℌ →ₗ[ℂ] FockSpace ℌ :=
    { toFun := fun ψ =>
        ⟨fun n => if n ≤ N then ψ n else 0,
          (lp.memℓp ψ).mono' fun n => by split_ifs <;> simp⟩
      map_add' := fun φ ψ => by
        ext n
        change (if n ≤ N then (φ + ψ) n else 0) =
          (if n ≤ N then φ n else 0) + (if n ≤ N then ψ n else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext n
        change (if n ≤ N then (c • ψ) n else 0) = c • (if n ≤ N then ψ n else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
  L.mkContinuous 1 fun ψ => by
    rw [one_mul]
    have hsq : ‖L ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      have h1 : Summable (fun n : ℕ => ‖(L ψ) n‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => ?_
        have hgt : ¬ n ≤ N := by simp [Finset.mem_range] at hn; omega
        change ‖(if n ≤ N then ψ n else 0 : SymHilbert n ℌ)‖ ^ 2 = 0
        simp [hgt]
      have h2 : Summable (fun n : ℕ => ‖ψ n‖ ^ 2) := by
        simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine Summable.tsum_le_tsum (fun n => ?_) h1 h2
      change ‖(if n ≤ N then ψ n else 0 : SymHilbert n ℌ)‖ ^ 2 ≤ ‖ψ n‖ ^ 2
      split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (L ψ)]

@[simp]
lemma fockTruncProj_apply {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (N : ℕ) (ψ : FockSpace ℌ) (n : ℕ) :
    fockTruncProj N ψ n = if n ≤ N then ψ n else 0 := rfl

lemma norm_fockTruncProj_le {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] (N : ℕ) :
    ‖(fockTruncProj N : FockSpace ℌ →L[ℂ] FockSpace ℌ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  have hsq : ‖fockTruncProj N ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    have h1 : Summable (fun n : ℕ => ‖fockTruncProj N ψ n‖ ^ 2) := by
      simpa using (lp.memℓp (fockTruncProj N ψ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : Summable (fun n : ℕ => ‖ψ n‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.tsum_le_tsum (fun n => ?_) h1 h2
    rw [fockTruncProj_apply]; split_ifs <;> simp
  nlinarith [norm_nonneg ψ, norm_nonneg (fockTruncProj N ψ)]

lemma fockTruncProj_isSelfAdjoint {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (N : ℕ) :
    IsSelfAdjoint (fockTruncProj (ℌ := ℌ) N) := by
  change ContinuousLinearMap.adjoint (fockTruncProj N) = fockTruncProj N
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [fockTruncProj_apply]
  split_ifs <;> simp

lemma fockTruncProj_tendsto {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (ψ : FockSpace ℌ) :
    Tendsto (fun N : ℕ => fockTruncProj N ψ) atTop (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Summable (fun n : ℕ => ‖ψ n‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htail : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖ψ n‖ ^ 2 - ∑ n ∈ Finset.range (N + 1), ‖ψ n‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖ψ n‖ ^ 2)).sub h1
    rwa [sub_self] at hsub
  have hsq : ∀ N : ℕ, ‖fockTruncProj N ψ - ψ‖ ^ 2 =
      ∑' n : ℕ, ‖ψ n‖ ^ 2 - ∑ n ∈ Finset.range (N + 1), ‖ψ n‖ ^ 2 := fun N => by
    rw [norm_sq_eq_tsum]
    have h1 : ∀ n : ℕ, ‖(fockTruncProj N ψ - ψ) n‖ ^ 2 =
        if n ∈ Finset.range (N + 1) then 0 else ‖ψ n‖ ^ 2 := fun n => by
      change ‖(if n ≤ N then ψ n else 0) - ψ n‖ ^ 2 = _
      by_cases hn : n ≤ N
      · have hm : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        simp [hn, hm]
      · have hm : n ∉ Finset.range (N + 1) := by simp [Finset.mem_range]; omega
        simp [hn, hm]
    simp_rw [h1]
    have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
    have htsum_eq : ∑' n : ℕ, (if n ∈ Finset.range (N + 1) then (0 : ℝ) else ‖ψ n‖ ^ 2) =
        ∑' n : ℕ, ‖ψ (n + (N + 1))‖ ^ 2 := by
      have hite : Summable (fun n : ℕ => if n ∈ Finset.range (N + 1) then (0 : ℝ) else ‖ψ n‖ ^ 2) :=
        hsum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> simp)
      rw [← hite.sum_add_tsum_nat_add (N + 1)]
      have hfin0 : ∑ n ∈ Finset.range (N + 1),
          (if n ∈ Finset.range (N + 1) then (0 : ℝ) else ‖ψ n‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp [hn]
      rw [hfin0, zero_add]
      refine tsum_congr fun n => ?_
      have hnot : n + (N + 1) ∉ Finset.range (N + 1) := by simp only [Finset.mem_range]; omega
      simp [hnot]
    rw [htsum_eq]
    linarith
  have hsq_tend : Tendsto (fun N : ℕ => ‖fockTruncProj N ψ - ψ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hsq] using htail
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt

/-- Joint particle-number (`≤ N`) and momentum-ball (`‖k‖ ≤ R`) orthogonal projection `Π_{N, R}`
on `FockSpace (TransversePhotonSpace d)`. -/
def fockTruncBallProj (d N R : ℕ) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  (fockTruncProj N).comp (secondQuantContraction (ballCutOp d R) (norm_ballCutOp_le d R))

@[simp]
lemma fockTruncBallProj_apply (d N R : ℕ) (ψ : FockSpace (TransversePhotonSpace d)) (n : ℕ) :
    fockTruncBallProj d N R ψ n =
      if n ≤ N then SymHilbert.map n (ballCutOp d R) (ψ n) else 0 := rfl

lemma norm_fockTruncBallProj_le (d N R : ℕ) : ‖fockTruncBallProj d N R‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_fockTruncProj_le N) (norm_secondQuantContraction_le _ _)
      (norm_nonneg _) zero_le_one).trans (by norm_num))

lemma fockTruncBallProj_isSelfAdjoint (d N R : ℕ) : IsSelfAdjoint (fockTruncBallProj d N R) := by
  change ContinuousLinearMap.adjoint (fockTruncBallProj d N R) = fockTruncBallProj d N R
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [fockTruncBallProj_apply]
  split_ifs
  · have hadj : ContinuousLinearMap.adjoint (SymHilbert.map n (ballCutOp d R)) =
        SymHilbert.map n (ballCutOp d R) :=
      (SymHilbert.map_adjoint n (ballCutOp d R)).trans
        (congrArg (SymHilbert.map n) (ballCutOp_isSelfAdjoint d R))
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  · simp

lemma fockTruncBallProj_comp_min (d N₁ R₁ N₂ R₂ : ℕ) :
    (fockTruncBallProj d N₁ R₁).comp (fockTruncBallProj d N₂ R₂) =
      fockTruncBallProj d (min N₁ N₂) (min R₁ R₂) := by
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, fockTruncBallProj_apply]
  by_cases h1 : n ≤ N₁
  · by_cases h2 : n ≤ N₂
    · have hm : n ≤ min N₁ N₂ := le_min h1 h2
      simp only [h1, h2, hm, ↓reduceIte]
      rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp, ballCutOp_comp_min]
    · have hm : ¬ n ≤ min N₁ N₂ := fun h => h2 (h.trans (min_le_right _ _))
      simp [h1, h2, hm]
  · have hm : ¬ n ≤ min N₁ N₂ := fun h => h1 (h.trans (min_le_left _ _))
    simp [h1, hm]

lemma fockTruncBallProj_comp_self (d N R : ℕ) :
    (fockTruncBallProj d N R).comp (fockTruncBallProj d N R) = fockTruncBallProj d N R := by
  simpa [min_self] using fockTruncBallProj_comp_min d N R N R

lemma fockTruncBallProj_rotUnitary_comm {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ)
    (N R : ℕ) (ψ : FockSpace (TransversePhotonSpace d)) :
    secondQuantUnitary (rotUnitary R_rot) (fockTruncBallProj d N R ψ) =
      fockTruncBallProj d N R (secondQuantUnitary (rotUnitary R_rot) ψ) := by
  ext n
  rw [secondQuantUnitary_apply, fockTruncBallProj_apply, fockTruncBallProj_apply,
    secondQuantUnitary_apply]
  split_ifs
  · have hcomm : (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap.comp (ballCutOp d R) =
        (ballCutOp d R).comp (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap := by
      ext1 f; exact rotUnitary_ballCutOp R_rot R f
    change SymHilbert.map n (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap
        (SymHilbert.map n (ballCutOp d R) (ψ n)) =
      SymHilbert.map n (ballCutOp d R)
        (SymHilbert.map n (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap (ψ n))
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← SymHilbert.map_comp, ← SymHilbert.map_comp, hcomm]
  · exact map_zero _

private lemma symHilbert_map_ballCutOp_tendsto {d : ℕ} (n : ℕ)
    (u : SymHilbert n (TransversePhotonSpace d)) :
    Tendsto (fun R : ℕ => SymHilbert.map n (ballCutOp d R) u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : Dense ((symCore n (⊤ : Submodule ℂ (TransversePhotonSpace d)) :
      Submodule ℂ (SymHilbert n (TransversePhotonSpace d))) :
      Set (SymHilbert n (TransversePhotonSpace d))) :=
    dense_symCore n dense_univ
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp (hdense u) (ε / 3) (by positivity)
  have hnorm_v : ∀ R : ℕ, ‖SymHilbert.map n (ballCutOp d R) (u - v)‖ ≤ ‖u - v‖ := fun R => by
    calc ‖SymHilbert.map n (ballCutOp d R) (u - v)‖
        ≤ ‖SymHilbert.map n (ballCutOp d R)‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ballCutOp d R‖ ^ n * ‖u - v‖ := by gcongr; exact SymHilbert.norm_map_le n _
      _ ≤ 1 * ‖u - v‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) (norm_ballCutOp_le d R)
      _ = ‖u - v‖ := one_mul _
  have hv_tend : Tendsto (fun R : ℕ => SymHilbert.map n (ballCutOp d R) v) atTop (𝓝 v) := by
    refine Submodule.span_induction (p := fun w _ =>
      Tendsto (fun R : ℕ => SymHilbert.map n (ballCutOp d R) w) atTop (𝓝 w)) ?_ ?_ ?_ ?_ hv_mem
    · rintro _ ⟨x, _, rfl⟩
      have heq : ∀ R : ℕ, SymHilbert.map n (ballCutOp d R) (SymHilbert.symTprod x) =
          SymHilbert.symTprod (fun i => ballCutOp d R (x i)) := fun R =>
        SymHilbert.map_symTprod n (ballCutOp d R) x
      simp_rw [heq]
      -- Use continuity of `symTprod` via multilinear telescoping on `ballCutOp d R (x i)`.
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have htel : ∀ R : ℕ, ‖SymHilbert.symTprod (fun i => ballCutOp d R (x i)) -
          SymHilbert.symTprod x‖ ≤
          ∑ j : Fin n, ‖ballCutOp d R (x j) - x j‖ *
            ∏ i ∈ Finset.univ.erase j, ‖x i‖ := fun R => by
        rw [← (SymHilbert.toTensor n).norm_map, map_sub,
          symHilbert_toTensor_symTprod, symHilbert_toTensor_symTprod]
        have hproj : ∀ w : TensorPowerHilbert n (TransversePhotonSpace d),
            ‖symProj n (TransversePhotonSpace d) w‖ ≤ ‖w‖ := fun w =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_symProj_le n))
        rw [← map_sub]
        refine (hproj _).trans ?_
        let g : ℕ → TensorPowerHilbert n (TransversePhotonSpace d) := fun k =>
          TensorPowerHilbert.tprodH (fun i : Fin n => if i.1 < k then ballCutOp d R (x i) else x i)
        have hg0 : g 0 = TensorPowerHilbert.tprodH x := by simp [g]
        have hgn : g n = TensorPowerHilbert.tprodH (fun i => ballCutOp d R (x i)) := by
          dsimp only [g]; congr 1; funext i; simp [i.2]
        have hsum_g : g n - g 0 = ∑ j : Fin n, (g (j.1 + 1) - g j.1) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n]
          have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range m, (g (k + 1) - g k) = g m - g 0 := fun m => by
            induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, ih]; abel
          exact (hrec n).symm
        rw [← hgn, ← hg0, hsum_g]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        let y : Fin n → TransversePhotonSpace d := fun i =>
          if i.1 < j.1 then ballCutOp d R (x i) else x i
        have hg_succ : g (j.1 + 1) = TensorPowerHilbert.tprodH (Function.update y j (ballCutOp d R (x j))) := by
          dsimp only [g, y]; congr 1; funext i
          by_cases hij : i = j
          · subst hij; simp
          · have hlt : (i.1 < j.1 + 1) ↔ (i.1 < j.1) := by
              have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
              omega
            simp only [Function.update_of_ne hij]
            exact if_congr hlt rfl rfl
        have hg_curr : g j.1 = TensorPowerHilbert.tprodH (Function.update y j (x j)) := by
          dsimp only [g, y]; congr 1; funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        have hsub_tprod : TensorPowerHilbert.tprodH (Function.update y j (ballCutOp d R (x j))) -
            TensorPowerHilbert.tprodH (Function.update y j (x j)) =
            TensorPowerHilbert.tprodH (Function.update y j (ballCutOp d R (x j) - x j)) := by
          have hadd := tprodH_update_add y j (ballCutOp d R (x j) - x j) (x j)
          rw [sub_add_cancel] at hadd
          exact sub_eq_iff_eq_add.mpr hadd
        rw [hg_succ, hg_curr, hsub_tprod, TensorPowerHilbert.norm_tprodH]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        gcongr with i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        rw [Function.update_of_ne hne]
        dsimp only [y]
        split_ifs
        · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_ballCutOp_le d R))
        · exact le_rfl
      refine squeeze_zero (fun _ => norm_nonneg _) htel ?_
      have hsum_t : Tendsto (fun R : ℕ => ∑ j : Fin n,
          ‖ballCutOp d R (x j) - x j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i‖) atTop
          (𝓝 (∑ j : Fin n, 0 * ∏ i ∈ Finset.univ.erase j, ‖x i‖)) :=
        tendsto_finsetSum _ fun j _ =>
          ((tendsto_iff_norm_sub_tendsto_zero.mp (ballCutOp_tendsto (x j))).mul tendsto_const_nhds)
      simpa using hsum_t
    · simp only [map_zero]; exact tendsto_const_nhds
    · intro x y _ _ hx hy; simp only [map_add]; exact hx.add hy
    · intro c x _ hx; simp only [map_smul]; exact hx.const_smul c
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hv_tend (ε / 3) (by positivity)
  refine ⟨R₀, fun R hR => ?_⟩
  rw [dist_eq_norm]
  have h1 : SymHilbert.map n (ballCutOp d R) u - u =
      SymHilbert.map n (ballCutOp d R) (u - v) +
        (SymHilbert.map n (ballCutOp d R) v - v) + (v - u) := by
    rw [map_sub]; abel
  rw [h1]
  have hdv : ‖u - v‖ < ε / 3 := by simpa [dist_eq_norm] using hv_dist
  have hdv' : ‖v - u‖ < ε / 3 := by rwa [norm_sub_rev]
  have hR_bd : ‖SymHilbert.map n (ballCutOp d R) v - v‖ < ε / 3 := by
    simpa [dist_eq_norm] using hR₀ R hR
  calc ‖SymHilbert.map n (ballCutOp d R) (u - v) +
        (SymHilbert.map n (ballCutOp d R) v - v) + (v - u)‖
      ≤ ‖SymHilbert.map n (ballCutOp d R) (u - v) +
        (SymHilbert.map n (ballCutOp d R) v - v)‖ + ‖v - u‖ := norm_add_le _ _
    _ ≤ ‖SymHilbert.map n (ballCutOp d R) (u - v)‖ +
        ‖SymHilbert.map n (ballCutOp d R) v - v‖ + ‖v - u‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖SymHilbert.map n (ballCutOp d R) v - v‖ + ‖v - u‖ := by gcongr; exact hnorm_v R
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma fockTruncBallProj_diag_tendsto {d : ℕ} (ψ : FockSpace (TransversePhotonSpace d)) :
    Tendsto (fun n : ℕ => fockTruncBallProj d n n ψ) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (fockTruncProj_tendsto ψ) (ε / 4) (by positivity)
  have hfin_lim : Tendsto (fun R : ℕ =>
      fockTruncBallProj d N₀ R ψ) atTop (𝓝 (fockTruncProj N₀ ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ R : ℕ, ‖fockTruncBallProj d N₀ R ψ - fockTruncProj N₀ ψ‖ ^ 2 =
        ∑ k ∈ Finset.range (N₀ + 1), ‖SymHilbert.map k (ballCutOp d R) (ψ k) - ψ k‖ ^ 2 := fun R => by
      rw [norm_sq_eq_tsum]
      rw [tsum_eq_sum (s := Finset.range (N₀ + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        change ‖(if k ≤ N₀ then SymHilbert.map k (ballCutOp d R) (ψ k) else 0) -
          (if k ≤ N₀ then ψ k else 0)‖ ^ 2 = _
        simp [hkN]
      · intro k hk
        have hkN : ¬ k ≤ N₀ := by simp [Finset.mem_range] at hk; omega
        change ‖(if k ≤ N₀ then SymHilbert.map k (ballCutOp d R) (ψ k) else 0) -
          (if k ≤ N₀ then ψ k else 0)‖ ^ 2 = 0
        simp [hkN]
    have hsq_t : Tendsto (fun R : ℕ => ‖fockTruncBallProj d N₀ R ψ - fockTruncProj N₀ ψ‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hsq]
      have h := tendsto_finsetSum (Finset.range (N₀ + 1)) fun k _ =>
        ((tendsto_iff_norm_sub_tendsto_zero.mp (symHilbert_map_ballCutOp_tendsto k (ψ k))).pow 2)
      simpa using h
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_t.sqrt
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 4) (by positivity)
  refine ⟨max N₀ R₀, fun n hn => ?_⟩
  have hNn : N₀ ≤ n := (le_max_left _ _).trans hn
  have hRn : R₀ ≤ n := (le_max_right _ _).trans hn
  rw [dist_eq_norm]
  have hdecomp : fockTruncBallProj d n n ψ - ψ =
      fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ) +
        (fockTruncBallProj d N₀ n ψ - fockTruncProj N₀ ψ) +
        (fockTruncProj N₀ ψ - ψ) := by
    have hP : fockTruncBallProj d n n (fockTruncProj N₀ ψ) = fockTruncBallProj d N₀ n ψ := by
      ext k
      simp only [fockTruncBallProj_apply, fockTruncProj_apply]
      by_cases hk : k ≤ N₀
      · have hkn : k ≤ n := hk.trans hNn
        simp [hk, hkn]
      · split_ifs <;> simp
    rw [map_sub, hP]; abel
  have ha : ‖fockTruncBallProj d N₀ n ψ - fockTruncProj N₀ ψ‖ < ε / 4 := by
    simpa [dist_eq_norm] using hR₀ n hRn
  have hb : ‖fockTruncProj N₀ ψ - ψ‖ < ε / 4 := by
    simpa [dist_eq_norm] using hN₀ N₀ le_rfl
  have h1 : ‖fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ)‖ < ε / 4 := by
    calc ‖fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ)‖
        ≤ ‖fockTruncBallProj d n n‖ * ‖ψ - fockTruncProj N₀ ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ψ - fockTruncProj N₀ ψ‖ :=
          mul_le_mul_of_nonneg_right (norm_fockTruncBallProj_le d n n) (norm_nonneg _)
      _ = ‖fockTruncProj N₀ ψ - ψ‖ := by rw [one_mul, norm_sub_rev]
      _ < ε / 4 := hb
  rw [hdecomp]
  calc ‖fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ) +
        (fockTruncBallProj d N₀ n ψ - fockTruncProj N₀ ψ) +
        (fockTruncProj N₀ ψ - ψ)‖
      ≤ ‖fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ) +
        (fockTruncBallProj d N₀ n ψ - fockTruncProj N₀ ψ)‖ +
        ‖fockTruncProj N₀ ψ - ψ‖ := norm_add_le _ _
    _ ≤ ‖fockTruncBallProj d n n (ψ - fockTruncProj N₀ ψ)‖ +
        ‖fockTruncBallProj d N₀ n ψ - fockTruncProj N₀ ψ‖ +
        ‖fockTruncProj N₀ ψ - ψ‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith only [h1, ha, hb]
    _ < ε := by linarith only [hε]

/-! #### Bounded truncated second quantization `dGammaTrunc` and commutation with `dΓ(T)` -/

/-- Bounded truncated second quantization acting on sectors `k ≤ N` as
`dGammaSectorBounded k B ∘ SymHilbert.map k (ballCutOp d R)` and `0` on sectors `k > N`. -/
def dGammaTrunc (d N R : ℕ) (B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  let M : ℝ := (N : ℝ) * ‖B‖
  have hbound : ∀ (ψ : FockSpace (TransversePhotonSpace d)) (k : ℕ),
      ‖(if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0 :
        SymHilbert k (TransversePhotonSpace d))‖ ≤ M * ‖ψ k‖ := fun ψ k => by
    by_cases hk : k ≤ N
    · simp only [hk, ↓reduceIte]
      calc ‖dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k))‖
          ≤ ‖dGammaSectorBounded k B‖ * ‖SymHilbert.map k (ballCutOp d R) (ψ k)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((k : ℝ) * ‖B‖) * (‖SymHilbert.map k (ballCutOp d R)‖ * ‖ψ k‖) := by
            gcongr
            · exact norm_dGammaSectorBounded_le k B
            · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((N : ℝ) * ‖B‖) * (1 * ‖ψ k‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right
                ((SymHilbert.norm_map_le k (ballCutOp d R)).trans
                  (pow_le_one₀ (norm_nonneg _) (norm_ballCutOp_le d R)))
                (norm_nonneg _))
              (by positivity) (by positivity)
        _ = M * ‖ψ k‖ := by rw [one_mul]
    · simp only [hk, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  let L : FockSpace (TransversePhotonSpace d) →ₗ[ℂ] FockSpace (TransversePhotonSpace d) :=
    { toFun := fun ψ =>
        ⟨fun k => if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0,
          ((lp.memℓp ψ).const_smul M).mono' fun k => by
            change ‖(if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0 :
              SymHilbert k (TransversePhotonSpace d))‖ ≤ ‖M • ψ k‖
            rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ M)]
            exact hbound ψ k⟩
      map_add' := fun φ ψ => by
        ext k
        change (if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) ((φ + ψ) k)) else 0) =
          (if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (φ k)) else 0) +
          (if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs
        · simp only [map_add]
        · simp
      map_smul' := fun c ψ => by
        ext k
        change (if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) ((c • ψ) k)) else 0) =
          c • (if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs
        · simp only [map_smul]
        · simp }
  L.mkContinuous M fun ψ => by
    have hsq : ‖L ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
      rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
      have h1 : Summable (fun k : ℕ => ‖(L ψ) k‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk => ?_
        have hgt : ¬ k ≤ N := by simp [Finset.mem_range] at hk; omega
        change ‖(if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0 :
          SymHilbert k (TransversePhotonSpace d))‖ ^ 2 = 0
        simp [hgt]
      have hψ2 : Summable (fun k : ℕ => ‖ψ k‖ ^ 2) := by
        simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have h2 : Summable (fun k : ℕ => M ^ 2 * ‖ψ k‖ ^ 2) := hψ2.mul_left (M ^ 2)
      refine Summable.tsum_le_tsum (fun k => ?_) h1 h2
      have hb := hbound ψ k
      have hMnn : 0 ≤ M := by positivity
      change ‖(if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0 :
        SymHilbert k (TransversePhotonSpace d))‖ ^ 2 ≤ M ^ 2 * ‖ψ k‖ ^ 2
      exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMnn (norm_nonneg _))).mpr hb).trans_eq
        (mul_pow M _ 2)
    have hMnn : 0 ≤ M := by positivity
    exact (sq_le_sq₀ (norm_nonneg (L ψ)) (mul_nonneg hMnn (norm_nonneg ψ))).mp hsq

@[simp]
lemma dGammaTrunc_apply (d N R : ℕ)
    (B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d)
    (ψ : FockSpace (TransversePhotonSpace d)) (k : ℕ) :
    dGammaTrunc d N R B ψ k =
      if k ≤ N then dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) else 0 := rfl

lemma dGammaSectorBounded_comp_map {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) (B C : ℌ →L[ℂ] ℌ) (hcomm : B.comp C = C.comp B) :
    (dGammaSectorBounded n B).comp (SymHilbert.map n C) =
      (SymHilbert.map n C).comp (dGammaSectorBounded n B) := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod, dGammaSectorBounded_symTprod,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; funext i
  by_cases hij : i = j
  · subst hij
    simpa [Function.update_self] using congrArg (fun L : ℌ →L[ℂ] ℌ => L (x i)) hcomm
  · simp [Function.update_of_ne hij]

lemma dGammaSectorBounded_comm {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (n : ℕ) (A B : ℌ →L[ℂ] ℌ) (hcomm : A.comp B = B.comp A) :
    (dGammaSectorBounded n A).comp (dGammaSectorBounded n B) =
      (dGammaSectorBounded n B).comp (dGammaSectorBounded n A) := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, dGammaSectorBounded_symTprod, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1; funext l
  by_cases hji : j = i
  · subst hji
    by_cases hlj : l = j
    · subst hlj
      simpa [Function.update_self] using congrArg (fun L : ℌ →L[ℂ] ℌ => L (x l)) hcomm
    · simp [Function.update_of_ne hlj]
  · by_cases hli : l = i
    · subst hli; simp [Function.update_self, Function.update_of_ne (Ne.symm hji)]
    · by_cases hlj : l = j
      · subst hlj; simp [Function.update_self, Function.update_of_ne hli]
      · simp [Function.update_of_ne hli, Function.update_of_ne hlj]

lemma dGammaTrunc_isSelfAdjoint (d N R : ℕ)
    {B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d}
    (hB_sa : IsSelfAdjoint B)
    (hBC : B.comp (ballCutOp d R) = (ballCutOp d R).comp B) :
    IsSelfAdjoint (dGammaTrunc d N R B) := by
  change ContinuousLinearMap.adjoint (dGammaTrunc d N R B) = dGammaTrunc d N R B
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [dGammaTrunc_apply]
  split_ifs
  · have h1 := dGammaSectorBounded_isSelfAdjoint k hB_sa
    have h2 : ContinuousLinearMap.adjoint (SymHilbert.map k (ballCutOp d R)) =
        SymHilbert.map k (ballCutOp d R) :=
      (SymHilbert.map_adjoint k (ballCutOp d R)).trans
        (congrArg (SymHilbert.map k) (ballCutOp_isSelfAdjoint d R))
    calc ⟪dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (φ k)), ψ k⟫_ℂ
        = ⟪SymHilbert.map k (ballCutOp d R) (φ k), dGammaSectorBounded k B (ψ k)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            show ContinuousLinearMap.adjoint (dGammaSectorBounded k B) = dGammaSectorBounded k B from h1]
      _ = ⟪φ k, SymHilbert.map k (ballCutOp d R) (dGammaSectorBounded k B (ψ k))⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, h2]
      _ = ⟪φ k, dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k))⟫_ℂ := by
          have hc := congrArg (fun L => L (ψ k)) (dGammaSectorBounded_comp_map k B (ballCutOp d R) hBC)
          simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun z => ⟪φ k, z⟫_ℂ) hc.symm
  · simp

lemma dGammaTrunc_comm (d N R : ℕ)
    {A B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d}
    (hAB : A.comp B = B.comp A)
    (hAC : A.comp (ballCutOp d R) = (ballCutOp d R).comp A)
    (hBC : B.comp (ballCutOp d R) = (ballCutOp d R).comp B) :
    (dGammaTrunc d N R A).comp (dGammaTrunc d N R B) =
      (dGammaTrunc d N R B).comp (dGammaTrunc d N R A) := by
  ext ψ k
  simp only [ContinuousLinearMap.comp_apply, dGammaTrunc_apply]
  split_ifs
  · have hA_eq : SymHilbert.map k (ballCutOp d R)
        (dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k))) =
        dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (ψ k)) := by
      have hclm : (SymHilbert.map k (ballCutOp d R)).comp
            ((dGammaSectorBounded k B).comp (SymHilbert.map k (ballCutOp d R))) =
          (dGammaSectorBounded k B).comp (SymHilbert.map k (ballCutOp d R)) := by
        rw [← ContinuousLinearMap.comp_assoc, ← dGammaSectorBounded_comp_map k B (ballCutOp d R) hBC,
          ContinuousLinearMap.comp_assoc, ← SymHilbert.map_comp, ballCutOp_comp_self]
      exact congrArg (fun L => L (ψ k)) hclm
    have hB_eq : SymHilbert.map k (ballCutOp d R)
        (dGammaSectorBounded k A (SymHilbert.map k (ballCutOp d R) (ψ k))) =
        dGammaSectorBounded k A (SymHilbert.map k (ballCutOp d R) (ψ k)) := by
      have hclm : (SymHilbert.map k (ballCutOp d R)).comp
            ((dGammaSectorBounded k A).comp (SymHilbert.map k (ballCutOp d R))) =
          (dGammaSectorBounded k A).comp (SymHilbert.map k (ballCutOp d R)) := by
        rw [← ContinuousLinearMap.comp_assoc, ← dGammaSectorBounded_comp_map k A (ballCutOp d R) hAC,
          ContinuousLinearMap.comp_assoc, ← SymHilbert.map_comp, ballCutOp_comp_self]
      exact congrArg (fun L => L (ψ k)) hclm
    rw [hA_eq, hB_eq]
    exact congrArg (fun L => L (SymHilbert.map k (ballCutOp d R) (ψ k)))
      (dGammaSectorBounded_comm k A B hAB)
  · rfl

lemma dGammaTrunc_comp_proj_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂)
    {B₁ B₂ : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d}
    (hBC : B₂.comp (ballCutOp d R₁) = B₁)
    (_hB₂C : B₂.comp (ballCutOp d R₂) = B₂) :
    (dGammaTrunc d N₂ R₂ B₂).comp (fockTruncBallProj d N₁ R₁) = dGammaTrunc d N₁ R₁ B₁ := by
  ext ψ k
  simp only [ContinuousLinearMap.comp_apply, dGammaTrunc_apply, fockTruncBallProj_apply]
  by_cases hk : k ≤ N₁
  · have hk2 : k ≤ N₂ := hk.trans hN
    simp only [hk, hk2, ↓reduceIte]
    have hmap : SymHilbert.map k (ballCutOp d R₂) (SymHilbert.map k (ballCutOp d R₁) (ψ k)) =
        SymHilbert.map k (ballCutOp d R₁) (ψ k) := by
      have hclm : (SymHilbert.map k (ballCutOp d R₂)).comp (SymHilbert.map k (ballCutOp d R₁)) =
          SymHilbert.map k (ballCutOp d R₁) := by
        rw [← SymHilbert.map_comp, ballCutOp_comp_min, min_eq_right hR]
      exact congrArg (fun L => L (ψ k)) hclm
    rw [hmap]
    have hstep : dGammaSectorBounded k B₂ (SymHilbert.map k (ballCutOp d R₁) (ψ k)) =
        dGammaSectorBounded k B₁ (SymHilbert.map k (ballCutOp d R₁) (ψ k)) := by
      have hB1_eq : B₁.comp (ballCutOp d R₁) = B₁ := by
        rw [← hBC, ContinuousLinearMap.comp_assoc, ballCutOp_comp_self]
      have hcomm1 : (dGammaSectorBounded k B₂).comp (SymHilbert.map k (ballCutOp d R₁)) =
          (dGammaSectorBounded k B₁).comp (SymHilbert.map k (ballCutOp d R₁)) := by
        refine SymHilbert.ext_symTprod fun x => ?_
        simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod, dGammaSectorBounded_symTprod]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have h21 : B₂ (ballCutOp d R₁ (x i)) = B₁ (x i) :=
            congrArg (fun L => L (x i)) hBC
          have h11 : B₁ (ballCutOp d R₁ (x i)) = B₁ (x i) :=
            congrArg (fun L => L (x i)) hB1_eq
          rw [h21, h11]
        · simp [Function.update_of_ne hij]
      exact congrArg (fun L => L (ψ k)) hcomm1
    exact hstep
  · split_ifs <;> simp

lemma proj_comp_dGammaTrunc_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂)
    {B₁ B₂ : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d}
    (hCB : (ballCutOp d R₁).comp B₂ = B₁)
    (hB₁C : B₁.comp (ballCutOp d R₁) = B₁)
    (hB₂C : B₂.comp (ballCutOp d R₁) = (ballCutOp d R₁).comp B₂) :
    (fockTruncBallProj d N₁ R₁).comp (dGammaTrunc d N₂ R₂ B₂) = dGammaTrunc d N₁ R₁ B₁ := by
  ext ψ k
  simp only [ContinuousLinearMap.comp_apply, dGammaTrunc_apply, fockTruncBallProj_apply]
  by_cases hk : k ≤ N₁
  · have hk2 : k ≤ N₂ := hk.trans hN
    simp only [hk, hk2, ↓reduceIte]
    have hclm_step : (SymHilbert.map k (ballCutOp d R₁)).comp
          ((dGammaSectorBounded k B₂).comp (SymHilbert.map k (ballCutOp d R₂))) =
        (dGammaSectorBounded k B₂).comp (SymHilbert.map k (ballCutOp d R₁)) := by
      rw [← ContinuousLinearMap.comp_assoc, ← dGammaSectorBounded_comp_map k B₂ (ballCutOp d R₁) hB₂C,
        ContinuousLinearMap.comp_assoc, ← SymHilbert.map_comp, ballCutOp_comp_min, min_eq_left hR]
    have hcomm1 : (dGammaSectorBounded k B₂).comp (SymHilbert.map k (ballCutOp d R₁)) =
        (dGammaSectorBounded k B₁).comp (SymHilbert.map k (ballCutOp d R₁)) := by
      refine SymHilbert.ext_symTprod fun x => ?_
      simp only [ContinuousLinearMap.comp_apply, SymHilbert.map_symTprod, dGammaSectorBounded_symTprod]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; funext i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        have h21 : B₂ (ballCutOp d R₁ (x i)) = B₁ (x i) := by
          rw [← ContinuousLinearMap.comp_apply, hB₂C, hCB]
        have h11 : B₁ (ballCutOp d R₁ (x i)) = B₁ (x i) :=
          congrArg (fun L => L (x i)) hB₁C
        rw [h21, h11]
      · simp [Function.update_of_ne hij]
    exact congrArg (fun L => L (ψ k)) (hclm_step.trans hcomm1)
  · simp [hk]

/-- Fundamental truncation identity for `dΓ(T)`: if `ballCutOp d R` maps into `D(T)` with
`T (ballCutOp d R f) = B f` and `ballCutOp d R (T f) = B f` on `D(T)`, then:
1. `Π_{N, R} ψ ∈ D(dΓ(T))` and `dΓ(T) (Π_{N, R} ψ) = dGammaTrunc d N R B ψ` for ALL `ψ`,
2. `Π_{N, R} (dΓ(T) ψ) = dGammaTrunc d N R B ψ` for ALL `ψ ∈ D(dΓ(T))`. -/
theorem dGamma_fockTruncBallProj {d : ℕ} (N R : ℕ)
    (T : SelfAdjointOperator (TransversePhotonSpace d))
    (B : TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d)
    (hmem : ∀ f : TransversePhotonSpace d, ballCutOp d R f ∈ T.toPMap.domain)
    (hTB : ∀ f : TransversePhotonSpace d, T.toPMap ⟨ballCutOp d R f, hmem f⟩ = B f)
    (hBT : ∀ f : T.toPMap.domain, ballCutOp d R (T.toPMap f) = B f.1)
    (hBC : B.comp (ballCutOp d R) = B) :
    (∀ ψ : FockSpace (TransversePhotonSpace d),
      ∃ hψ : fockTruncBallProj d N R ψ ∈ (dGamma T).toPMap.domain,
        (dGamma T).toPMap ⟨fockTruncBallProj d N R ψ, hψ⟩ = dGammaTrunc d N R B ψ) ∧
    (∀ ψ : (dGamma T).toPMap.domain,
      fockTruncBallProj d N R ((dGamma T).toPMap ψ) = dGammaTrunc d N R B ψ.1) := by
  -- Sector-level identity (1): for every `k` and `u : SymHilbert k _`,
  -- `SymHilbert.map k (ballCutOp d R) u ∈ D(dGammaSector k T)` and evaluates to `dGammaSectorBounded k B (...)`.
  have hsec1 : ∀ (k : ℕ) (u : SymHilbert k (TransversePhotonSpace d)),
      ∃ hu : SymHilbert.map k (ballCutOp d R) u ∈ (dGammaSector k T).toPMap.domain,
        (dGammaSector k T).toPMap ⟨SymHilbert.map k (ballCutOp d R) u, hu⟩ =
          dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) u) := fun k u => by
    have hcore_eq : ∀ v ∈ symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)),
        ∃ hv : SymHilbert.map k (ballCutOp d R) v ∈ (dGammaSector k T).toPMap.domain,
          (dGammaSector k T).toPMap ⟨SymHilbert.map k (ballCutOp d R) v, hv⟩ =
            dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) v) := by
      intro v hv
      refine Submodule.span_induction (p := fun w _ =>
        ∃ hw : SymHilbert.map k (ballCutOp d R) w ∈ (dGammaSector k T).toPMap.domain,
          (dGammaSector k T).toPMap ⟨SymHilbert.map k (ballCutOp d R) w, hw⟩ =
            dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) w)) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, _, rfl⟩
        let x' : Fin k → T.toPMap.domain := fun i => ⟨ballCutOp d R (x i), hmem (x i)⟩
        have hmap_eq : SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x) =
            SymHilbert.symTprod (fun i => (x' i : TransversePhotonSpace d)) :=
          SymHilbert.map_symTprod k (ballCutOp d R) x
        have hpre_mem : SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x) ∈
            (dGammaSectorPre k T.toPMap).domain := by
          rw [hmap_eq]
          exact Submodule.subset_span ⟨fun i => (x' i : TransversePhotonSpace d),
            fun i => (x' i).2, rfl⟩
        have hdom_mem : SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x) ∈
            (dGammaSector k T).toPMap.domain :=
          (dGammaSectorPre_le_dGammaSector k T).1 hpre_mem
        refine ⟨hdom_mem, ?_⟩
        have h1 : (dGammaSector k T).toPMap
              ⟨SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x), hdom_mem⟩ =
            dGammaSectorPre k T.toPMap
              ⟨SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x), hpre_mem⟩ :=
          ((dGammaSectorPre_le_dGammaSector k T).2 (rfl : _ = _)).symm
        have h2 : dGammaSectorPre k T.toPMap
              ⟨SymHilbert.map k (ballCutOp d R) (SymHilbert.symTprod x), hpre_mem⟩ =
            dGammaSectorPre k T.toPMap
              ⟨SymHilbert.symTprod (fun i => (x' i : TransversePhotonSpace d)),
                Submodule.subset_span ⟨_, fun i => (x' i).2, rfl⟩⟩ :=
          congrArg (dGammaSectorPre k T.toPMap) (Subtype.ext hmap_eq)
        rw [h1, h2, dGammaSectorPre_symTprod, hmap_eq, dGammaSectorBounded_symTprod]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have h3 : T.toPMap (x' i) = B (x i) := hTB (x i)
          have h4 : B (ballCutOp d R (x i)) = B (x i) := congrArg (fun L => L (x i)) hBC
          rw [h3, h4]
        · simp [Function.update_of_ne hij]
      · have h0mem : SymHilbert.map k (ballCutOp d R) 0 ∈ (dGammaSector k T).toPMap.domain := by
          rw [map_zero]; exact Submodule.zero_mem _
        refine ⟨h0mem, ?_⟩
        have h0 : (⟨SymHilbert.map k (ballCutOp d R) 0, h0mem⟩ : (dGammaSector k T).toPMap.domain) = 0 :=
          Subtype.ext (map_zero _)
        rw [h0, LinearPMap.map_zero, map_zero, map_zero]
      · rintro x y _ _ ⟨hx, hxv⟩ ⟨hy, hyv⟩
        have haddmem : SymHilbert.map k (ballCutOp d R) (x + y) ∈ (dGammaSector k T).toPMap.domain := by
          rw [map_add]; exact Submodule.add_mem _ hx hy
        refine ⟨haddmem, ?_⟩
        have hadd : (⟨SymHilbert.map k (ballCutOp d R) (x + y), haddmem⟩ : (dGammaSector k T).toPMap.domain) =
            ⟨SymHilbert.map k (ballCutOp d R) x, hx⟩ + ⟨SymHilbert.map k (ballCutOp d R) y, hy⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [hadd, LinearPMap.map_add, hxv, hyv, map_add, map_add]
      · rintro c x _ ⟨hx, hxv⟩
        have hsmmem : SymHilbert.map k (ballCutOp d R) (c • x) ∈ (dGammaSector k T).toPMap.domain := by
          rw [map_smul]; exact Submodule.smul_mem _ c hx
        refine ⟨hsmmem, ?_⟩
        have hsm : (⟨SymHilbert.map k (ballCutOp d R) (c • x), hsmmem⟩ : (dGammaSector k T).toPMap.domain) =
            c • ⟨SymHilbert.map k (ballCutOp d R) x, hx⟩ := Subtype.ext (map_smul _ _ _)
        rw [hsm, LinearPMap.map_smul, hxv, map_smul, map_smul]
    have hdense : Dense ((symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)) :
        Submodule ℂ (SymHilbert k (TransversePhotonSpace d))) :
        Set (SymHilbert k (TransversePhotonSpace d))) :=
      dense_symCore k dense_univ
    obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
    have hmem_graph : (SymHilbert.map k (ballCutOp d R) u,
        dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) u)) ∈
        ((dGammaSector k T).toPMap.graph : Set _) := by
      rw [← (dGammaSector k T).isClosed.closure_eq]
      refine mem_closure_of_tendsto
        (((SymHilbert.map k (ballCutOp d R)).continuous.tendsto u |>.comp hv_lim).prodMk_nhds
          (((dGammaSectorBounded k B).comp (SymHilbert.map k (ballCutOp d R))).continuous.tendsto u |>.comp hv_lim))
        (Eventually.of_forall fun m => ?_)
      obtain ⟨hvm, hvmeq⟩ := hcore_eq (v m) (hv_mem m)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨⟨SymHilbert.map k (ballCutOp d R) (v m), hvm⟩, rfl, hvmeq⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hmem_graph
    obtain ⟨w, hw1, hw2⟩ := hmem_graph
    dsimp only at hw1 hw2
    have hu_mem : SymHilbert.map k (ballCutOp d R) u ∈ (dGammaSector k T).toPMap.domain := hw1 ▸ w.2
    refine ⟨hu_mem, ?_⟩
    have hsub : (⟨SymHilbert.map k (ballCutOp d R) u, hu_mem⟩ : (dGammaSector k T).toPMap.domain) = w :=
      Subtype.ext hw1.symm
    rw [hsub, hw2]
  -- Sector-level identity (2): for `u ∈ D(dGammaSector k T)`,
  -- `SymHilbert.map k (ballCutOp d R) (dGammaSector k T u) = dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) u)`.
  have hsec2 : ∀ (k : ℕ) (u : (dGammaSector k T).toPMap.domain),
      SymHilbert.map k (ballCutOp d R) ((dGammaSector k T).toPMap u) =
        dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) u.1) := fun k u => by
    have hpre_eq : ∀ w : (dGammaSectorPre k T.toPMap).domain,
        SymHilbert.map k (ballCutOp d R) (dGammaSectorPre k T.toPMap w) =
          dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) w.1) := by
      intro w
      have hw : w.1 ∈ symCore k T.toPMap.domain := w.2
      suffices h : ∀ v : SymHilbert k (TransversePhotonSpace d),
          ∀ hv : v ∈ (dGammaSectorPre k T.toPMap).domain,
            SymHilbert.map k (ballCutOp d R) (dGammaSectorPre k T.toPMap ⟨v, hv⟩) =
              dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) v) from h w.1 w.2
      intro v hv
      refine Submodule.span_induction (p := fun y hy =>
        SymHilbert.map k (ballCutOp d R) (dGammaSectorPre k T.toPMap ⟨y, hy⟩) =
          dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) y)) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, hx, rfl⟩
        let x' : Fin k → T.toPMap.domain := fun i => ⟨x i, hx i⟩
        rw [dGammaSectorPre_symTprod k T.toPMap x', map_sum, SymHilbert.map_symTprod,
          dGammaSectorBounded_symTprod]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SymHilbert.map_symTprod]
        congr 1; funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have h1 : ballCutOp d R (T.toPMap (x' i)) = B (x i) := hBT (x' i)
          have h2 : B (ballCutOp d R (x i)) = B (x i) := congrArg (fun L => L (x i)) hBC
          rw [h1, h2]
        · simp only [Function.update_of_ne hij]; rfl
      · have h0 : (⟨0, Submodule.zero_mem _⟩ : (dGammaSectorPre k T.toPMap).domain) = 0 := rfl
        rw [h0, LinearPMap.map_zero, map_zero, map_zero]
      · intro x y hx hy hxv hyv
        have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : (dGammaSectorPre k T.toPMap).domain) =
            ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hadd, LinearPMap.map_add, map_add, hxv, hyv, map_add, map_add]
      · intro c x hx hxv
        have hsm : (⟨c • x, Submodule.smul_mem _ c hx⟩ : (dGammaSectorPre k T.toPMap).domain) =
            c • ⟨x, hx⟩ := rfl
        rw [hsm, LinearPMap.map_smul, map_smul, hxv, map_smul, map_smul]
    have hcl := (dGammaSectorPre_isEssentiallySelfAdjoint k T).1
    have hgraph : (u.1, (dGammaSector k T).toPMap u) ∈
        ((dGammaSectorPre k T.toPMap).graph.topologicalClosure : Set _) := by
      rw [hcl.graph_closure_eq_closure_graph]
      exact (dGammaSector k T).toPMap.mem_graph u
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hgraph
    have hL : Tendsto (fun m => SymHilbert.map k (ballCutOp d R) (seq m).2) atTop
        (𝓝 (SymHilbert.map k (ballCutOp d R) ((dGammaSector k T).toPMap u))) :=
      (SymHilbert.map k (ballCutOp d R)).continuous.tendsto _ |>.comp
        ((continuous_snd.tendsto _).comp hseq_lim)
    have hR : Tendsto (fun m => dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (seq m).1))
        atTop (𝓝 (dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) u.1))) :=
      ((dGammaSectorBounded k B).comp (SymHilbert.map k (ballCutOp d R))).continuous.tendsto _ |>.comp
        ((continuous_fst.tendsto _).comp hseq_lim)
    have heq_m : ∀ m, SymHilbert.map k (ballCutOp d R) (seq m).2 =
        dGammaSectorBounded k B (SymHilbert.map k (ballCutOp d R) (seq m).1) := fun m => by
      have hm : seq m ∈ (dGammaSectorPre k T.toPMap).graph := hseq_mem m
      rw [LinearPMap.mem_graph_iff] at hm
      obtain ⟨w, hw1, hw2⟩ := hm
      rw [← hw1, ← hw2]
      exact hpre_eq w
    exact tendsto_nhds_unique hL (hR.congr fun m => (heq_m m).symm)
  refine ⟨fun ψ => ?_, fun ψ => ?_⟩
  · have hmem_k : ∀ k : ℕ, fockTruncBallProj d N R ψ k ∈ (dGammaSector k T).toPMap.domain := fun k => by
      rw [fockTruncBallProj_apply]
      split_ifs
      · exact (hsec1 k (ψ k)).1
      · exact Submodule.zero_mem _
    have hval_k : ∀ k : ℕ, (dGammaSector k T).toPMap ⟨fockTruncBallProj d N R ψ k, hmem_k k⟩ =
        dGammaTrunc d N R B ψ k := fun k => by
      rw [dGammaTrunc_apply]
      by_cases hk : k ≤ N
      · simp only [hk, ↓reduceIte]
        have hsub : (⟨fockTruncBallProj d N R ψ k, hmem_k k⟩ : (dGammaSector k T).toPMap.domain) =
            ⟨SymHilbert.map k (ballCutOp d R) (ψ k), (hsec1 k (ψ k)).1⟩ :=
          Subtype.ext (by simp [hk])
        rw [hsub]
        exact (hsec1 k (ψ k)).2
      · simp only [hk, ↓reduceIte]
        have h0 : (⟨fockTruncBallProj d N R ψ k, hmem_k k⟩ : (dGammaSector k T).toPMap.domain) = 0 :=
          Subtype.ext (by simp [hk])
        rw [h0, LinearPMap.map_zero]
    have hsum : Summable (fun k : ℕ => ‖(dGammaSector k T).toPMap ⟨fockTruncBallProj d N R ψ k, hmem_k k⟩‖ ^ 2) := by
      simp_rw [hval_k]
      simpa using (lp.memℓp (dGammaTrunc d N R B ψ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine ⟨⟨hmem_k, hsum⟩, ?_⟩
    ext k
    rw [dGamma_apply]
    exact hval_k k
  · ext k
    rw [fockTruncBallProj_apply, dGamma_apply, dGammaTrunc_apply]
    split_ifs
    · exact hsec2 k ⟨ψ.1 k, ψ.2.1 k⟩
    · rfl

/-- Bounded truncated free photon energy `H_{f, N, R} = H_f Π_{N, R}`. -/
def HfTrunc (d N R : ℕ) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  dGammaTrunc d N R (ballEnergyOp d R)

/-- Bounded truncated photon momentum component `P_{f, μ, N, R} = P_{f, μ} Π_{N, R}`. -/
def PfTrunc (d N R : ℕ) (μ : Fin d) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  dGammaTrunc d N R (ballMomentumOp d R μ)

lemma Hf_fockTruncBallProj (d N R : ℕ) (ψ : FockSpace (TransversePhotonSpace d)) :
    ∃ hψ : fockTruncBallProj d N R ψ ∈ (Hf d).toPMap.domain,
      (Hf d).toPMap ⟨fockTruncBallProj d N R ψ, hψ⟩ = HfTrunc d N R ψ :=
  (dGamma_fockTruncBallProj N R (photonEnergyOp d) (ballEnergyOp d R)
    (ballCutOp_mem_photonEnergyOp d R)
    (transverseMultOp_ballCutOp R continuous_norm.measurable (Nat.cast_nonneg R) _)
    (ballCutOp_transverseMultOp R continuous_norm.measurable (Nat.cast_nonneg R) _)
    (ballMultOp_comp_ballCut R continuous_norm.measurable (Nat.cast_nonneg R) _)).1 ψ

lemma fockTruncBallProj_Hf_comm (d N R : ℕ) (ψ : (Hf d).toPMap.domain) :
    fockTruncBallProj d N R ((Hf d).toPMap ψ) = HfTrunc d N R ψ.1 :=
  (dGamma_fockTruncBallProj N R (photonEnergyOp d) (ballEnergyOp d R)
    (ballCutOp_mem_photonEnergyOp d R)
    (transverseMultOp_ballCutOp R continuous_norm.measurable (Nat.cast_nonneg R) _)
    (ballCutOp_transverseMultOp R continuous_norm.measurable (Nat.cast_nonneg R) _)
    (ballMultOp_comp_ballCut R continuous_norm.measurable (Nat.cast_nonneg R) _)).2 ψ

lemma Pf_fockTruncBallProj (d N R : ℕ) (μ : Fin d) (ψ : FockSpace (TransversePhotonSpace d)) :
    ∃ hψ : fockTruncBallProj d N R ψ ∈ (Pf d μ).toPMap.domain,
      (Pf d μ).toPMap ⟨fockTruncBallProj d N R ψ, hψ⟩ = PfTrunc d N R μ ψ :=
  (dGamma_fockTruncBallProj N R (photonMomentumOp d μ) (ballMomentumOp d R μ)
    (ballCutOp_mem_photonMomentumOp d R μ)
    (transverseMultOp_ballCutOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)
    (ballCutOp_transverseMultOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)
    (ballMultOp_comp_ballCut R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)).1 ψ

lemma fockTruncBallProj_Pf_comm (d N R : ℕ) (μ : Fin d) (ψ : (Pf d μ).toPMap.domain) :
    fockTruncBallProj d N R ((Pf d μ).toPMap ψ) = PfTrunc d N R μ ψ.1 :=
  (dGamma_fockTruncBallProj N R (photonMomentumOp d μ) (ballMomentumOp d R μ)
    (ballCutOp_mem_photonMomentumOp d R μ)
    (transverseMultOp_ballCutOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)
    (ballCutOp_transverseMultOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)
    (ballMultOp_comp_ballCut R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
      (Nat.cast_nonneg R) _)).2 ψ

lemma HfTrunc_isSelfAdjoint (d N R : ℕ) : IsSelfAdjoint (HfTrunc d N R) :=
  dGammaTrunc_isSelfAdjoint d N R (ballEnergyOp_isSelfAdjoint d R)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma PfTrunc_isSelfAdjoint (d N R : ℕ) (μ : Fin d) : IsSelfAdjoint (PfTrunc d N R μ) :=
  dGammaTrunc_isSelfAdjoint d N R (ballMomentumOp_isSelfAdjoint d R μ)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma HfTrunc_nonneg (d N R : ℕ) (ψ : FockSpace (TransversePhotonSpace d)) :
    0 ≤ (⟪ψ, HfTrunc d N R ψ⟫_ℂ).re := by
  obtain ⟨hmem, heq⟩ := Hf_fockTruncBallProj d N R ψ
  have h1 : ⟪ψ, HfTrunc d N R ψ⟫_ℂ =
      ⟪fockTruncBallProj d N R ψ, (Hf d).toPMap ⟨fockTruncBallProj d N R ψ, hmem⟩⟫_ℂ := by
    have hpi : fockTruncBallProj d N R (HfTrunc d N R ψ) = HfTrunc d N R ψ := by
      have h := proj_comp_dGammaTrunc_le d N R N R le_rfl le_rfl (B₁ := ballEnergyOp d R)
        (B₂ := ballEnergyOp d R) (ballCut_comp_ballMultOp R _ _ _)
        (ballMultOp_comp_ballCut R _ _ _)
        ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)
      exact congrArg (fun L => L ψ) h
    rw [heq]
    conv_lhs => rw [← hpi]
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show ContinuousLinearMap.adjoint (fockTruncBallProj d N R) = fockTruncBallProj d N R from
        fockTruncBallProj_isSelfAdjoint d N R]
  rw [h1]
  have hpos := (Hf_isSemiboundedBelow_zero d).2 ⟨fockTruncBallProj d N R ψ, hmem⟩
  simpa using hpos

lemma HfTrunc_PfTrunc_comm (d N R : ℕ) (μ : Fin d) :
    (HfTrunc d N R).comp (PfTrunc d N R μ) = (PfTrunc d N R μ).comp (HfTrunc d N R) :=
  dGammaTrunc_comm d N R (ballMultOp_comm R _ _ _ _ _ _)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma PfTrunc_PfTrunc_comm (d N R : ℕ) (μ ν : Fin d) :
    (PfTrunc d N R μ).comp (PfTrunc d N R ν) = (PfTrunc d N R ν).comp (PfTrunc d N R μ) :=
  dGammaTrunc_comm d N R (ballMultOp_comm R _ _ _ _ _ _)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma HfTrunc_comp_proj_self (d N R : ℕ) :
    (HfTrunc d N R).comp (fockTruncBallProj d N R) = HfTrunc d N R :=
  dGammaTrunc_comp_proj_le d N R N R le_rfl le_rfl (ballMultOp_comp_ballCut R _ _ _)
    (ballMultOp_comp_ballCut R _ _ _)

lemma proj_comp_HfTrunc_self (d N R : ℕ) :
    (fockTruncBallProj d N R).comp (HfTrunc d N R) = HfTrunc d N R :=
  proj_comp_dGammaTrunc_le d N R N R le_rfl le_rfl (ballCut_comp_ballMultOp R _ _ _)
    (ballMultOp_comp_ballCut R _ _ _)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma PfTrunc_comp_proj_self (d N R : ℕ) (μ : Fin d) :
    (PfTrunc d N R μ).comp (fockTruncBallProj d N R) = PfTrunc d N R μ :=
  dGammaTrunc_comp_proj_le d N R N R le_rfl le_rfl (ballMultOp_comp_ballCut R _ _ _)
    (ballMultOp_comp_ballCut R _ _ _)

lemma proj_comp_PfTrunc_self (d N R : ℕ) (μ : Fin d) :
    (fockTruncBallProj d N R).comp (PfTrunc d N R μ) = PfTrunc d N R μ :=
  proj_comp_dGammaTrunc_le d N R N R le_rfl le_rfl (ballCut_comp_ballMultOp R _ _ _)
    (ballMultOp_comp_ballCut R _ _ _)
    ((ballMultOp_comp_ballCut R _ _ _).trans (ballCut_comp_ballMultOp R _ _ _).symm)

lemma HfTrunc_comp_proj_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂) :
    (HfTrunc d N₂ R₂).comp (fockTruncBallProj d N₁ R₁) = HfTrunc d N₁ R₁ := by
  refine dGammaTrunc_comp_proj_le d N₁ R₁ N₂ R₂ hN hR ?_ (ballMultOp_comp_ballCut R₂ _ _ _)
  ext1 f; apply TransversePhotonSpace.ext_ae
  filter_upwards [ballEnergyOp_coeFn_ae d R₂ (ballCutOp d R₁ f),
    ballCutOp_coeFn_ae d R₁ f,
    ballEnergyOp_coeFn_ae d R₁ f] with k h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  rw [h1, h2, h3]
  by_cases h1k : k ∈ ballSet d R₁
  · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
    simp [Set.indicator_of_mem h1k, Set.indicator_of_mem h2k]
  · simp [Set.indicator_of_notMem h1k]

lemma proj_comp_HfTrunc_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂) :
    (fockTruncBallProj d N₁ R₁).comp (HfTrunc d N₂ R₂) = HfTrunc d N₁ R₁ := by
  have h1 : (ballCutOp d R₁).comp (ballEnergyOp d R₂) = ballEnergyOp d R₁ := by
    ext1 f; apply TransversePhotonSpace.ext_ae
    filter_upwards [ballCutOp_coeFn_ae d R₁ (ballEnergyOp d R₂ f),
      ballEnergyOp_coeFn_ae d R₂ f,
      ballEnergyOp_coeFn_ae d R₁ f] with k ha hb hc
    simp only [ContinuousLinearMap.comp_apply] at ha ⊢
    rw [ha, hc]
    by_cases h1k : k ∈ ballSet d R₁
    · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
      rw [Set.indicator_of_mem h1k, Set.indicator_of_mem h1k, hb, Set.indicator_of_mem h2k]
    · simp [Set.indicator_of_notMem h1k]
  have h2 : (ballEnergyOp d R₂).comp (ballCutOp d R₁) = (ballCutOp d R₁).comp (ballEnergyOp d R₂) := by
    rw [h1]
    ext1 f; apply TransversePhotonSpace.ext_ae
    filter_upwards [ballEnergyOp_coeFn_ae d R₂ (ballCutOp d R₁ f),
      ballCutOp_coeFn_ae d R₁ f,
      ballEnergyOp_coeFn_ae d R₁ f] with k ha hb hc
    simp only [ContinuousLinearMap.comp_apply] at ha ⊢
    rw [ha, hb, hc]
    by_cases h1k : k ∈ ballSet d R₁
    · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
      simp [Set.indicator_of_mem h1k, Set.indicator_of_mem h2k]
    · simp [Set.indicator_of_notMem h1k]
  exact proj_comp_dGammaTrunc_le d N₁ R₁ N₂ R₂ hN hR h1 (ballMultOp_comp_ballCut R₁ _ _ _) h2

lemma PfTrunc_comp_proj_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂) (μ : Fin d) :
    (PfTrunc d N₂ R₂ μ).comp (fockTruncBallProj d N₁ R₁) = PfTrunc d N₁ R₁ μ := by
  refine dGammaTrunc_comp_proj_le d N₁ R₁ N₂ R₂ hN hR ?_ (ballMultOp_comp_ballCut R₂ _ _ _)
  ext1 f; apply TransversePhotonSpace.ext_ae
  filter_upwards [ballMomentumOp_coeFn_ae d R₂ μ (ballCutOp d R₁ f),
    ballCutOp_coeFn_ae d R₁ f,
    ballMomentumOp_coeFn_ae d R₁ μ f] with k h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  rw [h1, h2, h3]
  by_cases h1k : k ∈ ballSet d R₁
  · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
    simp [Set.indicator_of_mem h1k, Set.indicator_of_mem h2k]
  · simp [Set.indicator_of_notMem h1k]

lemma proj_comp_PfTrunc_le (d N₁ R₁ N₂ R₂ : ℕ) (hN : N₁ ≤ N₂) (hR : R₁ ≤ R₂) (μ : Fin d) :
    (fockTruncBallProj d N₁ R₁).comp (PfTrunc d N₂ R₂ μ) = PfTrunc d N₁ R₁ μ := by
  have h1 : (ballCutOp d R₁).comp (ballMomentumOp d R₂ μ) = ballMomentumOp d R₁ μ := by
    ext1 f; apply TransversePhotonSpace.ext_ae
    filter_upwards [ballCutOp_coeFn_ae d R₁ (ballMomentumOp d R₂ μ f),
      ballMomentumOp_coeFn_ae d R₂ μ f,
      ballMomentumOp_coeFn_ae d R₁ μ f] with k ha hb hc
    simp only [ContinuousLinearMap.comp_apply] at ha ⊢
    rw [ha, hc]
    by_cases h1k : k ∈ ballSet d R₁
    · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
      rw [Set.indicator_of_mem h1k, Set.indicator_of_mem h1k, hb, Set.indicator_of_mem h2k]
    · simp [Set.indicator_of_notMem h1k]
  have h2 : (ballMomentumOp d R₂ μ).comp (ballCutOp d R₁) =
      (ballCutOp d R₁).comp (ballMomentumOp d R₂ μ) := by
    rw [h1]
    ext1 f; apply TransversePhotonSpace.ext_ae
    filter_upwards [ballMomentumOp_coeFn_ae d R₂ μ (ballCutOp d R₁ f),
      ballCutOp_coeFn_ae d R₁ f,
      ballMomentumOp_coeFn_ae d R₁ μ f] with k ha hb hc
    simp only [ContinuousLinearMap.comp_apply] at ha ⊢
    rw [ha, hb, hc]
    by_cases h1k : k ∈ ballSet d R₁
    · have h2k : k ∈ ballSet d R₂ := ballSet_mono hR h1k
      simp [Set.indicator_of_mem h1k, Set.indicator_of_mem h2k]
    · simp [Set.indicator_of_notMem h1k]
  exact proj_comp_dGammaTrunc_le d N₁ R₁ N₂ R₂ hN hR h1 (ballMultOp_comp_ballCut R₁ _ _ _) h2

/-- Bounded truncated squared photon momentum `P_{f, N, R}² = ∑_μ P_{f, μ, N, R}²`. -/
def PfSqTrunc (d N R : ℕ) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  ∑ μ : Fin d, (PfTrunc d N R μ).comp (PfTrunc d N R μ)

lemma PfSq_fockTruncBallProj (d N R : ℕ) (ψ : FockSpace (TransversePhotonSpace d)) :
    ∃ hψ : fockTruncBallProj d N R ψ ∈ (PfSq d).toPMap.domain,
      (PfSq d).toPMap ⟨fockTruncBallProj d N R ψ, hψ⟩ = PfSqTrunc d N R ψ := by
  have hq : fockTruncBallProj d N R ψ ∈ (pfSqForm d).domain := by
    change fockTruncBallProj d N R ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
    rw [mem_iInf_submodule]
    exact fun μ => (Pf_fockTruncBallProj d N R μ ψ).1
  have hinner : ∀ φ : (pfSqForm d).domain,
      (pfSqForm d).toSesq φ ⟨fockTruncBallProj d N R ψ, hq⟩ =
        ⟪(φ : FockSpace (TransversePhotonSpace d)), PfSqTrunc d N R ψ⟫_ℂ := fun φ => by
    change ∑ μ : Fin d, ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩,
        (Pf d μ).toPMap ⟨fockTruncBallProj d N R ψ, (mem_iInf_submodule _ _).mp hq μ⟩⟫_ℂ = _
    have hsum_rhs : PfSqTrunc d N R ψ = ∑ μ : Fin d, PfTrunc d N R μ (PfTrunc d N R μ ψ) := by
      simp [PfSqTrunc]
    rw [hsum_rhs, inner_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    obtain ⟨hμ, hμeq⟩ := Pf_fockTruncBallProj d N R μ ψ
    have hsub1 : (⟨fockTruncBallProj d N R ψ, (mem_iInf_submodule _ _).mp hq μ⟩ : (Pf d μ).toPMap.domain) =
        ⟨fockTruncBallProj d N R ψ, hμ⟩ := Subtype.ext rfl
    rw [hsub1, hμeq]
    have hpi : PfTrunc d N R μ ψ = fockTruncBallProj d N R (PfTrunc d N R μ ψ) :=
      (congrArg (fun L => L ψ) (proj_comp_PfTrunc_self d N R μ)).symm
    obtain ⟨hμ2, hμ2eq⟩ := Pf_fockTruncBallProj d N R μ (PfTrunc d N R μ ψ)
    have hmem2 : PfTrunc d N R μ ψ ∈ (Pf d μ).toPMap.domain := hpi.symm ▸ hμ2
    have hval2 : (Pf d μ).toPMap ⟨PfTrunc d N R μ ψ, hmem2⟩ =
        PfTrunc d N R μ (PfTrunc d N R μ ψ) := by
      have hsub2 : (⟨PfTrunc d N R μ ψ, hmem2⟩ : (Pf d μ).toPMap.domain) =
          ⟨fockTruncBallProj d N R (PfTrunc d N R μ ψ), hμ2⟩ := Subtype.ext hpi
      rw [hsub2, hμ2eq]
    rw [← hval2]
    exact (Pf d μ).isSymmetric ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩ ⟨PfTrunc d N R μ ψ, hmem2⟩
  have hmem : fockTruncBallProj d N R ψ ∈ (PfSq d).toPMap.domain :=
    ⟨hq, ⟨PfSqTrunc d N R ψ, hinner⟩⟩
  refine ⟨hmem, ?_⟩
  exact SemiboundedForm.associatedPMap_eq_of_inner (pfSqForm_dense_domain d)
    ⟨fockTruncBallProj d N R ψ, hmem⟩ hinner

lemma fockTruncBallProj_PfSq_comm (d N R : ℕ) (ψ : (PfSq d).toPMap.domain) :
    fockTruncBallProj d N R ((PfSq d).toPMap ψ) = PfSqTrunc d N R ψ.1 := by
  apply ext_inner_left ℂ
  intro φ
  obtain ⟨hφ, hφeq⟩ := PfSq_fockTruncBallProj d N R φ
  have h1 : ⟪φ, fockTruncBallProj d N R ((PfSq d).toPMap ψ)⟫_ℂ =
      ⟪fockTruncBallProj d N R φ, (PfSq d).toPMap ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show ContinuousLinearMap.adjoint (fockTruncBallProj d N R) = fockTruncBallProj d N R from
        fockTruncBallProj_isSelfAdjoint d N R]
  have h2 : ⟪fockTruncBallProj d N R φ, (PfSq d).toPMap ψ⟫_ℂ =
      ⟪(PfSq d).toPMap ⟨fockTruncBallProj d N R φ, hφ⟩, ψ.1⟫_ℂ :=
    ((PfSq d).isSymmetric ⟨fockTruncBallProj d N R φ, hφ⟩ ψ).symm
  have h3 : ⟪PfSqTrunc d N R φ, ψ.1⟫_ℂ = ⟪φ, PfSqTrunc d N R ψ.1⟫_ℂ := by
    have hsum : ∀ x, PfSqTrunc d N R x = ∑ μ : Fin d, PfTrunc d N R μ (PfTrunc d N R μ x) := fun x => by
      simp [PfSqTrunc]
    rw [hsum φ, hsum ψ.1, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hsa : ContinuousLinearMap.adjoint (PfTrunc d N R μ) = PfTrunc d N R μ :=
      PfTrunc_isSelfAdjoint d N R μ
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa,
      ← ContinuousLinearMap.adjoint_inner_right, hsa]
  rw [h1, h2, hφeq, h3]

/-! #### `O(d)` rotation covariance of `P_{f, μ}` and invariance of `P_f²` -/

lemma rotUnitary_PfTrunc {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ) (N R : ℕ)
    (μ : Fin d) (ψ : FockSpace (TransversePhotonSpace d)) :
    secondQuantUnitary (rotUnitary R_rot)
        (PfTrunc d N R μ ((secondQuantUnitary (rotUnitary R_rot)).symm ψ)) =
      ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • PfTrunc d N R ν ψ := by
  have hsec : ∀ (k : ℕ) (u : SymHilbert k (TransversePhotonSpace d)),
      SymHilbert.map k (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap
        (dGammaSectorBounded k (ballMomentumOp d R μ)
          (SymHilbert.map k (ballCutOp d R)
            (SymHilbert.map k (rotUnitary R_rot).symm.toLinearIsometry.toContinuousLinearMap u))) =
        ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) •
          dGammaSectorBounded k (ballMomentumOp d R ν) (SymHilbert.map k (ballCutOp d R) u) := fun k u => by
    have hCLM : (SymHilbert.map k (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap).comp
        ((dGammaSectorBounded k (ballMomentumOp d R μ)).comp
          ((SymHilbert.map k (ballCutOp d R)).comp
            (SymHilbert.map k (rotUnitary R_rot).symm.toLinearIsometry.toContinuousLinearMap))) =
        ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) •
          ((dGammaSectorBounded k (ballMomentumOp d R ν)).comp
            (SymHilbert.map k (ballCutOp d R))) := by
      refine SymHilbert.ext_symTprod fun x => ?_
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, SymHilbert.map_symTprod,
        dGammaSectorBounded_symTprod, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hupd : ∀ i : Fin k, (rotUnitary R_rot)
          (Function.update (fun l => ballCutOp d R ((rotUnitary R_rot).symm (x l))) j
            (ballMomentumOp d R μ (ballCutOp d R ((rotUnitary R_rot).symm (x j)))) i) =
          Function.update (fun l => ballCutOp d R (x l)) j
            (∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν (ballCutOp d R (x j))) i := fun i => by
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          have h1 : ballMomentumOp d R μ (ballCutOp d R ((rotUnitary R_rot).symm (x i))) =
              ballMomentumOp d R μ ((rotUnitary R_rot).symm (x i)) :=
            congrArg (fun L => L ((rotUnitary R_rot).symm (x i))) (ballMultOp_comp_ballCut R _ _ _)
          rw [h1, rotUnitary_ballMomentumOp R_rot R μ (x i)]
          refine Finset.sum_congr rfl fun ν _ => ?_
          congr 1
          exact (congrArg (fun L => L (x i)) (ballMultOp_comp_ballCut R _ _ _)).symm
        · simp only [Function.update_of_ne hij]
          rw [rotUnitary_ballCutOp, LinearIsometryEquiv.apply_symm_apply]
      have harg : (fun i => (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap
            (Function.update
              (fun l => ballCutOp d R ((rotUnitary R_rot).symm.toLinearIsometry.toContinuousLinearMap (x l))) j
              (ballMomentumOp d R μ (ballCutOp d R
                ((rotUnitary R_rot).symm.toLinearIsometry.toContinuousLinearMap (x j)))) i)) =
          Function.update (fun l => ballCutOp d R (x l)) j
            (∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν (ballCutOp d R (x j))) :=
        funext hupd
      rw [harg]
      -- Expand multilinear slot `j` in `SymHilbert.symTprod`.
      apply (SymHilbert.toTensor k).injective
      rw [symHilbert_toTensor_symTprod, map_sum]
      have hpull : ∀ ν : Fin d,
          SymHilbert.toTensor k (((R_rot.1 ν μ : ℝ) : ℂ) •
            SymHilbert.symTprod (Function.update (fun l => ballCutOp d R (x l)) j
              (ballMomentumOp d R ν (ballCutOp d R (x j))))) =
          symProj k (TransversePhotonSpace d) (((R_rot.1 ν μ : ℝ) : ℂ) •
            TensorPowerHilbert.tprodH (Function.update (fun l => ballCutOp d R (x l)) j
              (ballMomentumOp d R ν (ballCutOp d R (x j))))) := fun ν => by
        rw [map_smul, symHilbert_toTensor_symTprod, ← map_smul]
      simp_rw [hpull]
      rw [← map_sum]
      congr 1
      -- Expand `tprodH (update y j (∑ ν, c ν • v ν)) = ∑ ν, c ν • tprodH (update y j (v ν))`.
      let y : Fin k → TransversePhotonSpace d := fun l => ballCutOp d R (x l)
      have hlin : ∀ s : Finset (Fin d),
          TensorPowerHilbert.tprodH (Function.update y j
            (∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) • ballMomentumOp d R ν (ballCutOp d R (x j)))) =
          ∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) •
            TensorPowerHilbert.tprodH (Function.update y j (ballMomentumOp d R ν (ballCutOp d R (x j)))) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact tprodH_update_zero y j
        | cons a t hat ih =>
          rw [Finset.sum_cons, Finset.sum_cons, tprodH_update_add,
            tprodH_update_smul, ih]
      exact hlin Finset.univ
    have happ := congrArg (fun L => L u) hCLM
    simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply] using happ
  ext k
  have hsum_k : (∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • PfTrunc d N R ν ψ) k =
      ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • (PfTrunc d N R ν ψ k) := by
    have hfin : ∀ s : Finset (Fin d),
        (∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) • PfTrunc d N R ν ψ) k =
          ∑ ν ∈ s, ((R_rot.1 ν μ : ℝ) : ℂ) • (PfTrunc d N R ν ψ k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
          Pi.smul_apply, ih]
    exact hfin Finset.univ
  rw [hsum_k, secondQuantUnitary_apply]
  change SymHilbert.map k (rotUnitary R_rot).toLinearIsometry.toContinuousLinearMap
      (dGammaTrunc d N R (ballMomentumOp d R μ) ((secondQuantUnitary (rotUnitary R_rot)).symm ψ) k) =
    ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • dGammaTrunc d N R (ballMomentumOp d R ν) ψ k
  rw [dGammaTrunc_apply]
  by_cases hk : k ≤ N
  · simp only [hk, ↓reduceIte, dGammaTrunc_apply]
    have hsym : ((secondQuantUnitary (rotUnitary R_rot)).symm ψ) k =
        SymHilbert.map k (rotUnitary R_rot).symm.toLinearIsometry.toContinuousLinearMap (ψ k) := rfl
    rw [hsym]
    exact hsec k (ψ k)
  · simp [hk]

/-- `O(d)` rotation covariance of the field momentum components `P_{f, μ}` on `⨅ ν, D(P_{f, ν})`:
`Γ(U_R) P_{f, μ} (Γ(U_R)⁻¹ ψ) = ∑_ν R_{ν μ} P_{f, ν} ψ`. -/
theorem Pf_rotUnitary_apply {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ) (μ : Fin d)
    {ψ : FockSpace (TransversePhotonSpace d)} (hψ : ψ ∈ (pfSqForm d).domain) :
    ∃ hUψ : (secondQuantUnitary (rotUnitary R_rot)).symm ψ ∈ (Pf d μ).toPMap.domain,
      secondQuantUnitary (rotUnitary R_rot)
          ((Pf d μ).toPMap ⟨(secondQuantUnitary (rotUnitary R_rot)).symm ψ, hUψ⟩) =
        ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) •
          (Pf d ν).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hψ ν⟩ := by
  let U := secondQuantUnitary (rotUnitary R_rot)
  let target : FockSpace (TransversePhotonSpace d) :=
    ∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) • (Pf d ν).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hψ ν⟩
  have h1 : Tendsto (fun n : ℕ => fockTruncBallProj d n n (U.symm ψ)) atTop (𝓝 (U.symm ψ)) :=
    fockTruncBallProj_diag_tendsto (U.symm ψ)
  have h2 : Tendsto (fun n : ℕ =>
      (Pf d μ).toPMap ⟨fockTruncBallProj d n n (U.symm ψ), (Pf_fockTruncBallProj d n n μ (U.symm ψ)).1⟩)
      atTop (𝓝 (U.symm target)) := by
    have heq_n : ∀ n : ℕ,
        (Pf d μ).toPMap ⟨fockTruncBallProj d n n (U.symm ψ), (Pf_fockTruncBallProj d n n μ (U.symm ψ)).1⟩ =
          U.symm (fockTruncBallProj d n n target) := fun n => by
      rw [(Pf_fockTruncBallProj d n n μ (U.symm ψ)).2]
      apply U.injective
      rw [U.apply_symm_apply, rotUnitary_PfTrunc R_rot n n μ ψ]
      dsimp only [target]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, fockTruncBallProj_Pf_comm d n n ν ⟨ψ, (mem_iInf_submodule _ _).mp hψ ν⟩]
    simp_rw [heq_n]
    exact U.symm.continuous.tendsto target |>.comp (fockTruncBallProj_diag_tendsto target)
  have hgraph : (U.symm ψ, U.symm target) ∈ ((Pf d μ).toPMap.graph : Set _) := by
    rw [← (Pf d μ).isClosed.closure_eq]
    exact mem_closure_of_tendsto (h1.prodMk_nhds h2) (Eventually.of_forall fun n =>
      (Pf d μ).toPMap.mem_graph ⟨fockTruncBallProj d n n (U.symm ψ),
        (Pf_fockTruncBallProj d n n μ (U.symm ψ)).1⟩)
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨w, hw1, hw2⟩ := hgraph
  dsimp only at hw1 hw2
  have hmem : U.symm ψ ∈ (Pf d μ).toPMap.domain := hw1 ▸ w.2
  refine ⟨hmem, ?_⟩
  have hsub : (⟨U.symm ψ, hmem⟩ : (Pf d μ).toPMap.domain) = w := Subtype.ext hw1.symm
  rw [hsub, hw2, U.apply_symm_apply]

/-- Exact `O(d)` rotation invariance of `P_f²`: `Γ(U_R) P_f² Γ(U_R)⁻¹ = P_f²`. -/
theorem PfSq_rotUnitary {d : ℕ} (R_rot : Matrix.orthogonalGroup (Fin d) ℝ) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (rotUnitary R_rot)) (PfSq d) = PfSq d := by
  let U := secondQuantUnitary (rotUnitary R_rot)
  have hdom : ∀ ψ : FockSpace (TransversePhotonSpace d),
      ψ ∈ (pfSqForm d).domain ↔ U.symm ψ ∈ (pfSqForm d).domain := by
    intro ψ
    constructor
    · intro hψ
      change U.symm ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
      rw [mem_iInf_submodule]
      exact fun μ => (Pf_rotUnitary_apply R_rot μ hψ).1
    · intro hUψ
      change ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
      rw [mem_iInf_submodule]
      intro μ
      have h := (Pf_rotUnitary_apply R_rot⁻¹ μ hUψ).1
      have heq : (secondQuantUnitary (rotUnitary R_rot⁻¹)).symm (U.symm ψ) = ψ := by
        have h1 : (secondQuantUnitary (rotUnitary R_rot⁻¹)).symm = U := by
          ext φ n; simp only [U, secondQuantUnitary_apply]; rfl
        rw [h1, U.apply_symm_apply]
      rwa [heq] at h
  have h1 := toSelfAdjointOperator_conjUnitary_smul U zero_lt_one
    (pfSqForm_isClosed d) (pfSqForm_dense_domain d)
    (pfSqForm_isClosed d) (pfSqForm_dense_domain d) hdom fun ψ => by
      rw [one_mul]
      have hev1 : (pfSqForm d).eval ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩ =
          ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2) μ⟩‖ ^ 2 :=
        sumSqForm_eval (fun μ => (Pf d μ).toPMap) ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩
      have hev2 : (pfSqForm d).eval ψ =
          ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩‖ ^ 2 :=
        sumSqForm_eval (fun μ => (Pf d μ).toPMap) ψ
      rw [hev1, hev2]
      have hterm : ∀ μ : Fin d,
          ‖(Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2) μ⟩‖ ^ 2 =
            ‖∑ ν : Fin d, ((R_rot.1 ν μ : ℝ) : ℂ) •
              (Pf d ν).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 ν⟩‖ ^ 2 := fun μ => by
        obtain ⟨hUμ, hUeq⟩ := Pf_rotUnitary_apply R_rot μ ψ.2
        have hsub : (⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2) μ⟩ : (Pf d μ).toPMap.domain) =
            ⟨U.symm ψ.1, hUμ⟩ := Subtype.ext rfl
        rw [hsub, ← U.norm_map, hUeq]
      simp_rw [hterm]
      exact sum_norm_sq_orth_smul R_rot fun ν =>
        (Pf d ν).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 ν⟩
  rwa [smulRealSelfAdjoint_one] at h1

/-! #### Compact-momentum-support core `ballCore d` and simultaneous graph-norm density -/

/-- One-particle subspace of compact-momentum-support transverse photon states
`⋃_R range (ballCutOp d R)`. -/
def ballSupportSubmodule (d : ℕ) : Submodule ℂ (TransversePhotonSpace d) :=
  ⨆ R : ℕ, LinearMap.range (ballCutOp d R).toLinearMap

/-- Finite-particle compact-momentum-support core `ballCore d := finiteParticleCore (ballSupportSubmodule d)`.
This core lies in `D(H_f) ∩ D(P_f²)`, is invariant under `H_f` and `P_{f, μ}`, and is dense in
`D(H_f) ∩ D(P_f²)` in the simultaneous `(1, H_f, P_{f, μ}, P_f²)`-graph norm. -/
def ballCore (d : ℕ) : Submodule ℂ (FockSpace (TransversePhotonSpace d)) :=
  finiteParticleCore (ballSupportSubmodule d)

lemma ballSupportSubmodule_le_photonEnergyOp (d : ℕ) :
    ballSupportSubmodule d ≤ (photonEnergyOp d).toPMap.domain := by
  refine iSup_le fun R => ?_
  rintro _ ⟨f, rfl⟩
  exact ballCutOp_mem_photonEnergyOp d R f

lemma ballSupportSubmodule_le_photonMomentumOp (d : ℕ) (μ : Fin d) :
    ballSupportSubmodule d ≤ (photonMomentumOp d μ).toPMap.domain := by
  refine iSup_le fun R => ?_
  rintro _ ⟨f, rfl⟩
  exact ballCutOp_mem_photonMomentumOp d R μ f

lemma ballCore_le_Hf_core (d : ℕ) :
    ballCore d ≤ finiteParticleCore (photonEnergyOp d).toPMap.domain :=
  finiteParticleCore_mono (ballSupportSubmodule_le_photonEnergyOp d)

lemma ballCore_le_Pf_iInf_core (d : ℕ) :
    ballCore d ≤ finiteParticleCore (⨅ μ : Fin d, (photonMomentumOp d μ).toPMap.domain) :=
  finiteParticleCore_mono (le_iInf fun μ => ballSupportSubmodule_le_photonMomentumOp d μ)

lemma ballCore_le_Hf_domain (d : ℕ) : ballCore d ≤ (Hf d).toPMap.domain :=
  (ballCore_le_Hf_core d).trans (finiteParticleCore_le_dGamma_domain (photonEnergyOp d))

lemma ballCore_le_Pf_domain (d : ℕ) (μ : Fin d) : ballCore d ≤ (Pf d μ).toPMap.domain :=
  (finiteParticleCore_mono (ballSupportSubmodule_le_photonMomentumOp d μ)).trans
    (finiteParticleCore_le_dGamma_domain (photonMomentumOp d μ))

lemma ballSupportSubmodule_invariant_photonEnergyOp (d : ℕ) {f : TransversePhotonSpace d}
    (hf : f ∈ ballSupportSubmodule d) :
    (photonEnergyOp d).toPMap ⟨f, ballSupportSubmodule_le_photonEnergyOp d hf⟩ ∈
      ballSupportSubmodule d := by
  refine Submodule.iSup_induction'
    (fun R : ℕ => LinearMap.range (ballCutOp d R).toLinearMap)
    (motive := fun g hg =>
      (photonEnergyOp d).toPMap ⟨g, ballSupportSubmodule_le_photonEnergyOp d hg⟩ ∈
        ballSupportSubmodule d) ?_ ?_ ?_ hf
  · rintro R _ ⟨g, rfl⟩
    have h1 : (photonEnergyOp d).toPMap ⟨ballCutOp d R g, ballCutOp_mem_photonEnergyOp d R g⟩ =
        ballEnergyOp d R g :=
      transverseMultOp_ballCutOp R continuous_norm.measurable (Nat.cast_nonneg R) _ g
    have h2 : ballCutOp d R (ballEnergyOp d R g) = ballEnergyOp d R g :=
      congrArg (fun L => L g) (ballCut_comp_ballMultOp R _ _ _)
    change (photonEnergyOp d).toPMap ⟨ballCutOp d R g, _⟩ ∈ ballSupportSubmodule d
    have hsub : (⟨ballCutOp d R g, ballSupportSubmodule_le_photonEnergyOp d
          (Submodule.mem_iSup_of_mem R (LinearMap.mem_range.mpr ⟨g, rfl⟩))⟩ :
          (photonEnergyOp d).toPMap.domain) =
        ⟨ballCutOp d R g, ballCutOp_mem_photonEnergyOp d R g⟩ := Subtype.ext rfl
    rw [hsub, h1, ← h2]
    exact Submodule.mem_iSup_of_mem R (LinearMap.mem_range.mpr ⟨ballEnergyOp d R g, rfl⟩)
  · have h0 : (⟨0, ballSupportSubmodule_le_photonEnergyOp d (Submodule.zero_mem _)⟩ :
        (photonEnergyOp d).toPMap.domain) = 0 := Subtype.ext rfl
    rw [h0, LinearPMap.map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy hxv hyv
    have hadd : (⟨x + y, ballSupportSubmodule_le_photonEnergyOp d (Submodule.add_mem _ hx hy)⟩ :
        (photonEnergyOp d).toPMap.domain) =
        ⟨x, ballSupportSubmodule_le_photonEnergyOp d hx⟩ +
        ⟨y, ballSupportSubmodule_le_photonEnergyOp d hy⟩ := Subtype.ext rfl
    rw [hadd, LinearPMap.map_add]; exact Submodule.add_mem _ hxv hyv

lemma ballSupportSubmodule_invariant_photonMomentumOp (d : ℕ) (μ : Fin d)
    {f : TransversePhotonSpace d} (hf : f ∈ ballSupportSubmodule d) :
    (photonMomentumOp d μ).toPMap ⟨f, ballSupportSubmodule_le_photonMomentumOp d μ hf⟩ ∈
      ballSupportSubmodule d := by
  refine Submodule.iSup_induction'
    (fun R : ℕ => LinearMap.range (ballCutOp d R).toLinearMap)
    (motive := fun g hg =>
      (photonMomentumOp d μ).toPMap ⟨g, ballSupportSubmodule_le_photonMomentumOp d μ hg⟩ ∈
        ballSupportSubmodule d) ?_ ?_ ?_ hf
  · rintro R _ ⟨g, rfl⟩
    have h1 : (photonMomentumOp d μ).toPMap ⟨ballCutOp d R g, ballCutOp_mem_photonMomentumOp d R μ g⟩ =
        ballMomentumOp d R μ g :=
      transverseMultOp_ballCutOp R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable
        (Nat.cast_nonneg R) _ g
    have h2 : ballCutOp d R (ballMomentumOp d R μ g) = ballMomentumOp d R μ g :=
      congrArg (fun L => L g) (ballCut_comp_ballMultOp R _ _ _)
    change (photonMomentumOp d μ).toPMap ⟨ballCutOp d R g, _⟩ ∈ ballSupportSubmodule d
    have hsub : (⟨ballCutOp d R g, ballSupportSubmodule_le_photonMomentumOp d μ
          (Submodule.mem_iSup_of_mem R (LinearMap.mem_range.mpr ⟨g, rfl⟩))⟩ :
          (photonMomentumOp d μ).toPMap.domain) =
        ⟨ballCutOp d R g, ballCutOp_mem_photonMomentumOp d R μ g⟩ := Subtype.ext rfl
    rw [hsub, h1, ← h2]
    exact Submodule.mem_iSup_of_mem R (LinearMap.mem_range.mpr ⟨ballMomentumOp d R μ g, rfl⟩)
  · have h0 : (⟨0, ballSupportSubmodule_le_photonMomentumOp d μ (Submodule.zero_mem _)⟩ :
        (photonMomentumOp d μ).toPMap.domain) = 0 := Subtype.ext rfl
    rw [h0, LinearPMap.map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy hxv hyv
    have hadd : (⟨x + y, ballSupportSubmodule_le_photonMomentumOp d μ (Submodule.add_mem _ hx hy)⟩ :
        (photonMomentumOp d μ).toPMap.domain) =
        ⟨x, ballSupportSubmodule_le_photonMomentumOp d μ hx⟩ +
        ⟨y, ballSupportSubmodule_le_photonMomentumOp d μ hy⟩ := Subtype.ext rfl
    rw [hadd, LinearPMap.map_add]; exact Submodule.add_mem _ hxv hyv

/-- Every vector `ψ ∈ ballCore d` is fixed by some truncation projection `fockTruncBallProj d N R`. -/
lemma exists_fockTruncBallProj_eq_self_of_ballCore {d : ℕ}
    {ψ : FockSpace (TransversePhotonSpace d)} (hψ : ψ ∈ ballCore d) :
    ∃ N R : ℕ, fockTruncBallProj d N R ψ = ψ := by
  have h1p : ∀ f ∈ ballSupportSubmodule d, ∃ R : ℕ, ballCutOp d R f = f := by
    intro f hf
    refine Submodule.iSup_induction
      (fun R : ℕ => LinearMap.range (ballCutOp d R).toLinearMap)
      (motive := fun g => ∃ R : ℕ, ballCutOp d R g = g) hf ?_ ?_ ?_
    · rintro R _ ⟨g, rfl⟩
      exact ⟨R, congrArg (fun L => L g) (ballCutOp_comp_self d R)⟩
    · exact ⟨0, map_zero _⟩
    · rintro x y ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩
      refine ⟨max R₁ R₂, ?_⟩
      rw [map_add]
      have hx : ballCutOp d (max R₁ R₂) x = x := by
        conv_lhs => rw [← hR₁]
        rw [← ContinuousLinearMap.comp_apply, ballCutOp_comp_min,
          min_eq_right (le_max_left R₁ R₂), hR₁]
      have hy : ballCutOp d (max R₁ R₂) y = y := by
        conv_lhs => rw [← hR₂]
        rw [← ContinuousLinearMap.comp_apply, ballCutOp_comp_min,
          min_eq_right (le_max_right R₁ R₂), hR₂]
      rw [hx, hy]
  have hsec : ∀ (k : ℕ) (u : SymHilbert k (TransversePhotonSpace d)),
      u ∈ symCore k (ballSupportSubmodule d) →
        ∃ R : ℕ, SymHilbert.map k (ballCutOp d R) u = u := by
    intro k u hu
    refine Submodule.span_induction (p := fun w _ =>
      ∃ R : ℕ, SymHilbert.map k (ballCutOp d R) w = w) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, rfl⟩
      choose r hr using fun i : Fin k => h1p (x i) (hx i)
      let R : ℕ := Finset.univ.sup r
      refine ⟨R, ?_⟩
      rw [SymHilbert.map_symTprod]
      congr 1; funext i
      have hle : r i ≤ R := Finset.le_sup (Finset.mem_univ i)
      conv_lhs => rw [← hr i]
      rw [← ContinuousLinearMap.comp_apply, ballCutOp_comp_min, min_eq_right hle, hr i]
    · exact ⟨0, map_zero _⟩
    · rintro x y _ _ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩
      refine ⟨max R₁ R₂, ?_⟩
      rw [map_add]
      have hx : SymHilbert.map k (ballCutOp d (max R₁ R₂)) x = x := by
        conv_lhs => rw [← hR₁]
        rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp, ballCutOp_comp_min,
          min_eq_right (le_max_left R₁ R₂), hR₁]
      have hy : SymHilbert.map k (ballCutOp d (max R₁ R₂)) y = y := by
        conv_lhs => rw [← hR₂]
        rw [← ContinuousLinearMap.comp_apply, ← SymHilbert.map_comp, ballCutOp_comp_min,
          min_eq_right (le_max_right R₁ R₂), hR₂]
      rw [hx, hy]
    · rintro c x _ ⟨R, hR⟩
      exact ⟨R, by rw [map_smul, hR]⟩
  refine Submodule.iSup_induction
    (fun k : ℕ => (symCore k (ballSupportSubmodule d)).map (sectorIncl k).toLinearMap)
    (motive := fun φ => ∃ N R : ℕ, fockTruncBallProj d N R φ = φ) hψ ?_ ?_ ?_
  · rintro k _ ⟨u, hu, rfl⟩
    obtain ⟨R, hR⟩ := hsec k u hu
    refine ⟨k, R, ?_⟩
    ext m
    rw [fockTruncBallProj_apply]
    by_cases hmk : m = k
    · subst hmk; simp [sectorIncl_apply_same, hR]
    · change (if m ≤ k then SymHilbert.map m (ballCutOp d R) ((sectorIncl k u) m) else 0) =
        (sectorIncl k u) m
      rw [sectorIncl_apply_ne hmk u]
      split_ifs <;> simp
  · exact ⟨0, 0, map_zero _⟩
  · rintro x y ⟨N₁, R₁, h1⟩ ⟨N₂, R₂, h2⟩
    refine ⟨max N₁ N₂, max R₁ R₂, ?_⟩
    rw [map_add]
    have hx : fockTruncBallProj d (max N₁ N₂) (max R₁ R₂) x = x := by
      conv_lhs => rw [← h1]
      rw [← ContinuousLinearMap.comp_apply, fockTruncBallProj_comp_min,
        min_eq_right (le_max_left N₁ N₂), min_eq_right (le_max_left R₁ R₂), h1]
    have hy : fockTruncBallProj d (max N₁ N₂) (max R₁ R₂) y = y := by
      conv_lhs => rw [← h2]
      rw [← ContinuousLinearMap.comp_apply, fockTruncBallProj_comp_min,
        min_eq_right (le_max_right N₁ N₂), min_eq_right (le_max_right R₁ R₂), h2]
    rw [hx, hy]

lemma ballCore_le_PfSq_domain (d : ℕ) : ballCore d ≤ (PfSq d).toPMap.domain := by
  intro ψ hψ
  obtain ⟨N, R, hNR⟩ := exists_fockTruncBallProj_eq_self_of_ballCore hψ
  rw [← hNR]
  exact (PfSq_fockTruncBallProj d N R ψ).1

/-- Invariance of `ballCore d` under `H_f` and `P_{f, μ}`. -/
private lemma dGamma_mem_ballCore {d : ℕ} (T : SelfAdjointOperator (TransversePhotonSpace d))
    (hle : ballSupportSubmodule d ≤ T.toPMap.domain)
    (hinv : ∀ {f}, (hf : f ∈ ballSupportSubmodule d) →
      T.toPMap ⟨f, hle hf⟩ ∈ ballSupportSubmodule d)
    {ψ : FockSpace (TransversePhotonSpace d)} (hψ : ψ ∈ ballCore d) :
    (dGamma T).toPMap ⟨ψ, (finiteParticleCore_mono hle).trans (finiteParticleCore_le_dGamma_domain T) hψ⟩ ∈
      ballCore d := by
  have hdom : ∀ φ ∈ ballCore d, φ ∈ (dGamma T).toPMap.domain :=
    fun _ h => (finiteParticleCore_mono hle).trans (finiteParticleCore_le_dGamma_domain T) h
  refine Submodule.iSup_induction'
    (fun k : ℕ => (symCore k (ballSupportSubmodule d)).map (sectorIncl k).toLinearMap)
    (motive := fun φ hφ =>
      (dGamma T).toPMap ⟨φ, hdom φ hφ⟩ ∈ ballCore d) ?_ ?_ ?_ hψ
  · rintro k _ ⟨u, hu, rfl⟩
    have hsec : ∀ v ∈ symCore k (ballSupportSubmodule d),
        ∃ hv : v ∈ (dGammaSector k T).toPMap.domain,
          (dGammaSector k T).toPMap ⟨v, hv⟩ ∈ symCore k (ballSupportSubmodule d) := by
      intro v hv
      refine Submodule.span_induction (p := fun w _ =>
        ∃ hw : w ∈ (dGammaSector k T).toPMap.domain,
          (dGammaSector k T).toPMap ⟨w, hw⟩ ∈ symCore k (ballSupportSubmodule d)) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, hx, rfl⟩
        let x' : Fin k → T.toPMap.domain := fun i => ⟨x i, hle (hx i)⟩
        have hpre : SymHilbert.symTprod x ∈ (dGammaSectorPre k T.toPMap).domain :=
          Submodule.subset_span ⟨x, fun i => hle (hx i), rfl⟩
        have hmem : SymHilbert.symTprod x ∈ (dGammaSector k T).toPMap.domain :=
          (dGammaSectorPre_le_dGammaSector k T).1 hpre
        refine ⟨hmem, ?_⟩
        have h1 : (dGammaSector k T).toPMap ⟨SymHilbert.symTprod x, hmem⟩ =
            dGammaSectorPre k T.toPMap ⟨SymHilbert.symTprod x, hpre⟩ :=
          ((dGammaSectorPre_le_dGammaSector k T).2 (rfl : _ = _)).symm
        rw [h1, dGammaSectorPre_symTprod k T.toPMap x']
        refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ?_
        refine ⟨Function.update (fun i => (x' i : TransversePhotonSpace d)) j (T.toPMap (x' j)),
          fun i => ?_, rfl⟩
        by_cases hij : i = j
        · subst hij; simpa [Function.update_self] using hinv (hx i)
        · simpa [Function.update_of_ne hij] using hx i
      · refine ⟨Submodule.zero_mem _, ?_⟩
        have h0 : (⟨0, Submodule.zero_mem _⟩ : (dGammaSector k T).toPMap.domain) = 0 := rfl
        rw [h0, LinearPMap.map_zero]; exact Submodule.zero_mem _
      · rintro x y _ _ ⟨hx, hxv⟩ ⟨hy, hyv⟩
        exact ⟨Submodule.add_mem _ hx hy, by
          have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : (dGammaSector k T).toPMap.domain) =
              ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [hadd, LinearPMap.map_add]; exact Submodule.add_mem _ hxv hyv⟩
      · rintro c x _ ⟨hx, hxv⟩
        exact ⟨Submodule.smul_mem _ c hx, by
          have hsm : (⟨c • x, Submodule.smul_mem _ c hx⟩ : (dGammaSector k T).toPMap.domain) =
              c • ⟨x, hx⟩ := rfl
          rw [hsm, LinearPMap.map_smul]; exact Submodule.smul_mem _ c hxv⟩
    obtain ⟨hu_dom, hu_mem⟩ := hsec u hu
    change (dGamma T).toPMap ⟨sectorIncl k u, _⟩ ∈ ballCore d
    have hsub : (⟨sectorIncl k u, hdom (sectorIncl k u)
          (Submodule.mem_iSup_of_mem k (Submodule.mem_map.mpr ⟨u, hu, rfl⟩))⟩ :
        (dGamma T).toPMap.domain) = ⟨sectorIncl k u, sectorIncl_mem_dGamma T k hu_dom⟩ := Subtype.ext rfl
    rw [hsub, dGamma_sectorIncl T k ⟨u, hu_dom⟩]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_map.mpr ⟨(dGammaSector k T).toPMap ⟨u, hu_dom⟩, hu_mem, rfl⟩)
  · have h0 : (⟨0, hdom 0 (Submodule.zero_mem _)⟩ : (dGamma T).toPMap.domain) = 0 := Subtype.ext rfl
    rw [h0, LinearPMap.map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy hxv hyv
    have hadd : (⟨x + y, hdom (x + y) (Submodule.add_mem _ hx hy)⟩ : (dGamma T).toPMap.domain) =
        ⟨x, hdom x hx⟩ + ⟨y, hdom y hy⟩ := Subtype.ext rfl
    rw [hadd, LinearPMap.map_add]; exact Submodule.add_mem _ hxv hyv

lemma Hf_mem_ballCore {d : ℕ} {ψ : FockSpace (TransversePhotonSpace d)} (hψ : ψ ∈ ballCore d) :
    (Hf d).toPMap ⟨ψ, ballCore_le_Hf_domain d hψ⟩ ∈ ballCore d :=
  dGamma_mem_ballCore (photonEnergyOp d) (ballSupportSubmodule_le_photonEnergyOp d)
    (fun hf => ballSupportSubmodule_invariant_photonEnergyOp d hf) hψ

lemma Pf_mem_ballCore {d : ℕ} (μ : Fin d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ ballCore d) :
    (Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩ ∈ ballCore d :=
  dGamma_mem_ballCore (photonMomentumOp d μ) (ballSupportSubmodule_le_photonMomentumOp d μ)
    (fun hf => ballSupportSubmodule_invariant_photonMomentumOp d μ hf) hψ

/-- Algebraic commutation `H_f (P_{f, μ} ψ) = P_{f, μ} (H_f ψ)` on `ballCore d`. -/
lemma Hf_Pf_comm_ballCore {d : ℕ} (μ : Fin d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hψ : ψ ∈ ballCore d) :
    (Hf d).toPMap ⟨(Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩,
        ballCore_le_Hf_domain d (Pf_mem_ballCore μ hψ)⟩ =
      (Pf d μ).toPMap ⟨(Hf d).toPMap ⟨ψ, ballCore_le_Hf_domain d hψ⟩,
        ballCore_le_Pf_domain d μ (Hf_mem_ballCore hψ)⟩ := by
  obtain ⟨N, R, hNR⟩ := exists_fockTruncBallProj_eq_self_of_ballCore hψ
  have hPf_eq : (Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩ = PfTrunc d N R μ ψ := by
    obtain ⟨h1, h2⟩ := Pf_fockTruncBallProj d N R μ ψ
    have hsub : (⟨ψ, ballCore_le_Pf_domain d μ hψ⟩ : (Pf d μ).toPMap.domain) =
        ⟨fockTruncBallProj d N R ψ, h1⟩ := Subtype.ext hNR.symm
    rw [hsub, h2]
  have hHf_eq : (Hf d).toPMap ⟨ψ, ballCore_le_Hf_domain d hψ⟩ = HfTrunc d N R ψ := by
    obtain ⟨h1, h2⟩ := Hf_fockTruncBallProj d N R ψ
    have hsub : (⟨ψ, ballCore_le_Hf_domain d hψ⟩ : (Hf d).toPMap.domain) =
        ⟨fockTruncBallProj d N R ψ, h1⟩ := Subtype.ext hNR.symm
    rw [hsub, h2]
  have hL : (Hf d).toPMap ⟨(Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩,
        ballCore_le_Hf_domain d (Pf_mem_ballCore μ hψ)⟩ =
      HfTrunc d N R (PfTrunc d N R μ ψ) := by
    have hpi : fockTruncBallProj d N R (PfTrunc d N R μ ψ) = PfTrunc d N R μ ψ :=
      congrArg (fun L => L ψ) (proj_comp_PfTrunc_self d N R μ)
    obtain ⟨h1, h2⟩ := Hf_fockTruncBallProj d N R (PfTrunc d N R μ ψ)
    have hsub : (⟨(Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩,
          ballCore_le_Hf_domain d (Pf_mem_ballCore μ hψ)⟩ : (Hf d).toPMap.domain) =
        ⟨fockTruncBallProj d N R (PfTrunc d N R μ ψ), h1⟩ :=
      Subtype.ext (hPf_eq.trans hpi.symm)
    rw [hsub, h2]
  have hR : (Pf d μ).toPMap ⟨(Hf d).toPMap ⟨ψ, ballCore_le_Hf_domain d hψ⟩,
        ballCore_le_Pf_domain d μ (Hf_mem_ballCore hψ)⟩ =
      PfTrunc d N R μ (HfTrunc d N R ψ) := by
    have hpi : fockTruncBallProj d N R (HfTrunc d N R ψ) = HfTrunc d N R ψ :=
      congrArg (fun L => L ψ) (proj_comp_HfTrunc_self d N R)
    obtain ⟨h1, h2⟩ := Pf_fockTruncBallProj d N R μ (HfTrunc d N R ψ)
    have hsub : (⟨(Hf d).toPMap ⟨ψ, ballCore_le_Hf_domain d hψ⟩,
          ballCore_le_Pf_domain d μ (Hf_mem_ballCore hψ)⟩ : (Pf d μ).toPMap.domain) =
        ⟨fockTruncBallProj d N R (HfTrunc d N R ψ), h1⟩ :=
      Subtype.ext (hHf_eq.trans hpi.symm)
    rw [hsub, h2]
  rw [hL, hR]
  exact congrArg (fun L => L ψ) (HfTrunc_PfTrunc_comm d N R μ)

/-- Action of `P_f²` on `ballCore d`: `P_f² ψ = ∑_μ P_{f, μ} (P_{f, μ} ψ)`. -/
lemma PfSq_apply_ballCore {d : ℕ} {ψ : FockSpace (TransversePhotonSpace d)} (hψ : ψ ∈ ballCore d) :
    (PfSq d).toPMap ⟨ψ, ballCore_le_PfSq_domain d hψ⟩ =
      ∑ μ : Fin d, (Pf d μ).toPMap
        ⟨(Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩,
          ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hψ)⟩ := by
  obtain ⟨N, R, hNR⟩ := exists_fockTruncBallProj_eq_self_of_ballCore hψ
  obtain ⟨hsq, hsq_eq⟩ := PfSq_fockTruncBallProj d N R ψ
  have hsub : (⟨ψ, ballCore_le_PfSq_domain d hψ⟩ : (PfSq d).toPMap.domain) =
      ⟨fockTruncBallProj d N R ψ, hsq⟩ := Subtype.ext hNR.symm
  rw [hsub, hsq_eq]
  simp only [PfSqTrunc, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  obtain ⟨h1, h1eq⟩ := Pf_fockTruncBallProj d N R μ ψ
  have hPf1 : (Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩ = PfTrunc d N R μ ψ := by
    have hs : (⟨ψ, ballCore_le_Pf_domain d μ hψ⟩ : (Pf d μ).toPMap.domain) =
        ⟨fockTruncBallProj d N R ψ, h1⟩ := Subtype.ext hNR.symm
    rw [hs, h1eq]
  have hpi : fockTruncBallProj d N R (PfTrunc d N R μ ψ) = PfTrunc d N R μ ψ :=
    congrArg (fun L => L ψ) (proj_comp_PfTrunc_self d N R μ)
  obtain ⟨h2, h2eq⟩ := Pf_fockTruncBallProj d N R μ (PfTrunc d N R μ ψ)
  have hs2 : (⟨(Pf d μ).toPMap ⟨ψ, ballCore_le_Pf_domain d μ hψ⟩,
        ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hψ)⟩ : (Pf d μ).toPMap.domain) =
      ⟨fockTruncBallProj d N R (PfTrunc d N R μ ψ), h2⟩ :=
    Subtype.ext (hPf1.trans hpi.symm)
  rw [hs2, h2eq]

private lemma symHilbert_map_ballCutOp_mem_symCore {d : ℕ} (k R : ℕ)
    {u : SymHilbert k (TransversePhotonSpace d)}
    (hu : u ∈ symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d))) :
    SymHilbert.map k (ballCutOp d R) u ∈ symCore k (ballSupportSubmodule d) := by
  refine Submodule.span_induction (p := fun w _ =>
    SymHilbert.map k (ballCutOp d R) w ∈ symCore k (ballSupportSubmodule d)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, _, rfl⟩
    rw [SymHilbert.map_symTprod]
    exact Submodule.subset_span ⟨fun i => ballCutOp d R (x i),
      fun i => Submodule.mem_iSup_of_mem R ⟨x i, rfl⟩, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Simultaneous `(1, H_f, P_{f, μ}, P_f²)`-graph-norm approximation of any vector
`ψ ∈ D(H_f) ∩ D(P_f²)` by a sequence in `ballCore d`. -/
theorem exists_seq_ballCore_tendsto_Hf_PfSq {d : ℕ}
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hHf : ψ ∈ (Hf d).toPMap.domain) (hPfSq : ψ ∈ (PfSq d).toPMap.domain) :
    ∃ (u : ℕ → FockSpace (TransversePhotonSpace d)) (hu : ∀ n, u n ∈ ballCore d),
      Tendsto u atTop (𝓝 ψ) ∧
      Tendsto (fun n => (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩) atTop
        (𝓝 ((Hf d).toPMap ⟨ψ, hHf⟩)) ∧
      (∀ μ : Fin d, Tendsto (fun n => (Pf d μ).toPMap ⟨u n, ballCore_le_Pf_domain d μ (hu n)⟩)
        atTop (𝓝 ((Pf d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hPfSq.1 μ⟩))) ∧
      Tendsto (fun n => (PfSq d).toPMap ⟨u n, ballCore_le_PfSq_domain d (hu n)⟩) atTop
        (𝓝 ((PfSq d).toPMap ⟨ψ, hPfSq⟩)) := by
  let M : ℕ → ℝ := fun n =>
    1 + ‖HfTrunc d n n‖ + (∑ μ : Fin d, ‖PfTrunc d n n μ‖) + ‖PfSqTrunc d n n‖
  have hM_pos : ∀ n : ℕ, 0 < M n := fun n => by
    dsimp only [M]
    have h1 : 0 ≤ ‖HfTrunc d n n‖ := norm_nonneg _
    have h2 : 0 ≤ ∑ μ : Fin d, ‖PfTrunc d n n μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 : 0 ≤ ‖PfSqTrunc d n n‖ := norm_nonneg _
    linarith
  have hv_ex : ∀ (n k : ℕ), ∃ v : SymHilbert k (TransversePhotonSpace d),
      v ∈ symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)) ∧
      ‖v - ψ k‖ < (((n + 1 : ℝ) ^ 2 * M n))⁻¹ := fun n k => by
    have hdense : Dense ((symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)) :
        Submodule ℂ (SymHilbert k (TransversePhotonSpace d))) :
        Set (SymHilbert k (TransversePhotonSpace d))) :=
      dense_symCore k dense_univ
    have hε : 0 < (((n + 1 : ℝ) ^ 2 * M n))⁻¹ := inv_pos.mpr (mul_pos (by positivity) (hM_pos n))
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp (hdense (ψ k)) _ hε
    exact ⟨v, hv_mem, by simpa [dist_eq_norm, norm_sub_rev] using hv_dist⟩
  choose v hv_mem hv_norm using hv_ex
  let w : ℕ → FockSpace (TransversePhotonSpace d) := fun n =>
    ∑ k ∈ Finset.range (n + 1), sectorIncl k (v n k)
  let u : ℕ → FockSpace (TransversePhotonSpace d) := fun n => fockTruncBallProj d n n (w n)
  have hu : ∀ n, u n ∈ ballCore d := fun n => by
    dsimp only [u, w]
    rw [map_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpi : fockTruncBallProj d n n (sectorIncl k (v n k)) =
        sectorIncl k (SymHilbert.map k (ballCutOp d n) (v n k)) := by
      ext m
      rw [fockTruncBallProj_apply]
      by_cases hmk : m = k
      · subst hmk; simp [hkn, sectorIncl_apply_same]
      · simp only [sectorIncl_apply_ne hmk]; split_ifs <;> simp
    rw [hpi]
    exact Submodule.mem_iSup_of_mem k
      ⟨SymHilbert.map k (ballCutOp d n) (v n k),
        symHilbert_map_ballCutOp_mem_symCore k n (hv_mem n k), rfl⟩
  have hw_dist : ∀ n : ℕ, ‖w n - fockTruncProj n ψ‖ ≤ (((n + 1 : ℝ) * M n))⁻¹ := fun n => by
    have hP_sum : fockTruncProj n ψ = ∑ k ∈ Finset.range (n + 1), sectorIncl k (ψ k) := by
      ext m
      rw [fockTruncProj_apply]
      have hsum_m : (∑ k ∈ Finset.range (n + 1), sectorIncl k (ψ k)) m =
          ∑ k ∈ Finset.range (n + 1), (sectorIncl k (ψ k)) m := by
        have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, sectorIncl k (ψ k)) m = ∑ k ∈ s, (sectorIncl k (ψ k)) m := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        exact hfin (Finset.range (n + 1))
      rw [hsum_m]
      by_cases hm : m ≤ n
      · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single m]
        · exact (sectorIncl_apply_same m (ψ m)).symm
        · intro k _ hkm; exact sectorIncl_apply_ne (Ne.symm hkm) (ψ k)
        · intro hnm; exact absurd hmem hnm
      · simp only [hm, ↓reduceIte]
        refine (Finset.sum_eq_zero fun k hk => ?_).symm
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : m ≠ k := fun h => hm (h ▸ hkn)
        exact sectorIncl_apply_ne hne (ψ k)
    rw [hP_sum]
    dsimp only [w]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range (n + 1), (sectorIncl k (v n k) - sectorIncl k (ψ k))‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖sectorIncl k (v n k) - sectorIncl k (ψ k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n + 1), ‖v n k - ψ k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← map_sub, (sectorIncl k).norm_map]
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (((n + 1 : ℝ) ^ 2 * M n))⁻¹ :=
          Finset.sum_le_sum fun k _ => (hv_norm n k).le
      _ = ((n + 1 : ℝ) * (((n + 1 : ℝ) ^ 2 * M n))⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = (((n + 1 : ℝ) * M n))⁻¹ := by
          have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
          have hMn : M n ≠ 0 := (hM_pos n).ne'
          field_simp [hn1, hMn]
  have hpi_P : ∀ n : ℕ, fockTruncBallProj d n n (fockTruncProj n ψ) = fockTruncBallProj d n n ψ := fun n => by
    ext k; simp only [fockTruncBallProj_apply, fockTruncProj_apply]; split_ifs <;> simp
  have hinv_tend : Tendsto (fun n : ℕ => ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_of_bound : ∀ {L : ℕ → FockSpace (TransversePhotonSpace d)} {lim : FockSpace (TransversePhotonSpace d)},
      (∀ n, ‖L n - fockTruncBallProj d n n lim‖ ≤ ((n + 1 : ℝ))⁻¹) →
      Tendsto L atTop (𝓝 lim) := fun {L lim} hbd => by
    have hdiff : Tendsto (fun n => L n - fockTruncBallProj d n n lim) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by
        simp only [sub_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) hbd hinv_tend)
    have hadd := hdiff.add (fockTruncBallProj_diag_tendsto lim)
    simpa [sub_add_cancel] using hadd
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · refine htend_of_bound fun n => ?_
    have h1 : u n - fockTruncBallProj d n n ψ = fockTruncBallProj d n n (w n - fockTruncProj n ψ) := by
      dsimp only [u]; rw [map_sub, hpi_P]
    rw [h1]
    calc ‖fockTruncBallProj d n n (w n - fockTruncProj n ψ)‖
        ≤ ‖fockTruncBallProj d n n‖ * ‖w n - fockTruncProj n ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (((n + 1 : ℝ) * M n))⁻¹ :=
          mul_le_mul (norm_fockTruncBallProj_le d n n) (hw_dist n) (norm_nonneg _) zero_le_one
      _ ≤ ((n + 1 : ℝ))⁻¹ := by
          rw [one_mul]
          have hMge1 : (1 : ℝ) ≤ M n := by
            dsimp only [M]
            have h1 : 0 ≤ ‖HfTrunc d n n‖ := norm_nonneg _
            have h2 : 0 ≤ ∑ μ : Fin d, ‖PfTrunc d n n μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            have h3 : 0 ≤ ‖PfSqTrunc d n n‖ := norm_nonneg _
            linarith
          exact inv_anti₀ (by positivity) (by nlinarith)
  · refine htend_of_bound fun n => ?_
    have h1 : (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ = HfTrunc d n n (w n) := by
      obtain ⟨hmem, heq⟩ := Hf_fockTruncBallProj d n n (w n)
      exact (congrArg (Hf d).toPMap (Subtype.ext rfl :
        (⟨u n, ballCore_le_Hf_domain d (hu n)⟩ : (Hf d).toPMap.domain) = ⟨fockTruncBallProj d n n (w n), hmem⟩)).trans heq
    have h2 : fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩) = HfTrunc d n n (fockTruncProj n ψ) := by
      rw [fockTruncBallProj_Hf_comm d n n ⟨ψ, hHf⟩]
      have h3 : HfTrunc d n n (fockTruncProj n ψ) = HfTrunc d n n ψ := by
        ext k; simp only [HfTrunc, dGammaTrunc_apply, fockTruncProj_apply]; split_ifs <;> rfl
      exact h3.symm
    rw [h1, h2, ← map_sub]
    calc ‖HfTrunc d n n (w n - fockTruncProj n ψ)‖
        ≤ ‖HfTrunc d n n‖ * ‖w n - fockTruncProj n ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖HfTrunc d n n‖ * (((n + 1 : ℝ) * M n))⁻¹ := by gcongr; exact hw_dist n
      _ ≤ ((n + 1 : ℝ))⁻¹ := by
          have hle : ‖HfTrunc d n n‖ ≤ M n := by
            dsimp only [M]
            have h2 : 0 ≤ ∑ μ : Fin d, ‖PfTrunc d n n μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            have h3 : 0 ≤ ‖PfSqTrunc d n n‖ := norm_nonneg _
            linarith
          rw [mul_inv, ← mul_assoc, mul_comm ‖HfTrunc d n n‖, mul_assoc, ← div_eq_mul_inv]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (hM_pos n)).mpr hle)
  · intro μ
    refine htend_of_bound fun n => ?_
    have h1 : (Pf d μ).toPMap ⟨u n, ballCore_le_Pf_domain d μ (hu n)⟩ = PfTrunc d n n μ (w n) := by
      obtain ⟨hmem, heq⟩ := Pf_fockTruncBallProj d n n μ (w n)
      exact (congrArg (Pf d μ).toPMap (Subtype.ext rfl :
        (⟨u n, ballCore_le_Pf_domain d μ (hu n)⟩ : (Pf d μ).toPMap.domain) =
        ⟨fockTruncBallProj d n n (w n), hmem⟩)).trans heq
    have h2 : fockTruncBallProj d n n ((Pf d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hPfSq.1 μ⟩) =
        PfTrunc d n n μ (fockTruncProj n ψ) := by
      rw [fockTruncBallProj_Pf_comm d n n μ ⟨ψ, (mem_iInf_submodule _ _).mp hPfSq.1 μ⟩]
      have h3 : PfTrunc d n n μ (fockTruncProj n ψ) = PfTrunc d n n μ ψ := by
        ext k; simp only [PfTrunc, dGammaTrunc_apply, fockTruncProj_apply]; split_ifs <;> rfl
      exact h3.symm
    rw [h1, h2, ← map_sub]
    calc ‖PfTrunc d n n μ (w n - fockTruncProj n ψ)‖
        ≤ ‖PfTrunc d n n μ‖ * ‖w n - fockTruncProj n ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖PfTrunc d n n μ‖ * (((n + 1 : ℝ) * M n))⁻¹ := by gcongr; exact hw_dist n
      _ ≤ ((n + 1 : ℝ))⁻¹ := by
          have hle : ‖PfTrunc d n n μ‖ ≤ M n := by
            dsimp only [M]
            have h1 : 0 ≤ ‖HfTrunc d n n‖ := norm_nonneg _
            have h2 : ‖PfTrunc d n n μ‖ ≤ ∑ ν : Fin d, ‖PfTrunc d n n ν‖ :=
              Finset.single_le_sum (fun ν _ => norm_nonneg (PfTrunc d n n ν)) (Finset.mem_univ μ)
            have h3 : 0 ≤ ‖PfSqTrunc d n n‖ := norm_nonneg _
            linarith
          rw [mul_inv, ← mul_assoc, mul_comm ‖PfTrunc d n n μ‖, mul_assoc, ← div_eq_mul_inv]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (hM_pos n)).mpr hle)
  · refine htend_of_bound fun n => ?_
    have h1 : (PfSq d).toPMap ⟨u n, ballCore_le_PfSq_domain d (hu n)⟩ = PfSqTrunc d n n (w n) := by
      obtain ⟨hmem, heq⟩ := PfSq_fockTruncBallProj d n n (w n)
      exact (congrArg (PfSq d).toPMap (Subtype.ext rfl :
        (⟨u n, ballCore_le_PfSq_domain d (hu n)⟩ : (PfSq d).toPMap.domain) =
        ⟨fockTruncBallProj d n n (w n), hmem⟩)).trans heq
    have h2 : fockTruncBallProj d n n ((PfSq d).toPMap ⟨ψ, hPfSq⟩) = PfSqTrunc d n n (fockTruncProj n ψ) := by
      rw [fockTruncBallProj_PfSq_comm d n n ⟨ψ, hPfSq⟩]
      have h3 : PfSqTrunc d n n (fockTruncProj n ψ) = PfSqTrunc d n n ψ := by
        simp only [PfSqTrunc, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply]
        refine Finset.sum_congr rfl fun μ _ => ?_
        congr 1
        ext k; simp only [PfTrunc, dGammaTrunc_apply, fockTruncProj_apply]; split_ifs <;> rfl
      exact h3.symm
    rw [h1, h2, ← map_sub]
    calc ‖PfSqTrunc d n n (w n - fockTruncProj n ψ)‖
        ≤ ‖PfSqTrunc d n n‖ * ‖w n - fockTruncProj n ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖PfSqTrunc d n n‖ * (((n + 1 : ℝ) * M n))⁻¹ := by gcongr; exact hw_dist n
      _ ≤ ((n + 1 : ℝ))⁻¹ := by
          have hle : ‖PfSqTrunc d n n‖ ≤ M n := by
            dsimp only [M]
            have h1 : 0 ≤ ‖HfTrunc d n n‖ := norm_nonneg _
            have h2 : 0 ≤ ∑ μ : Fin d, ‖PfTrunc d n n μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            linarith
          rw [mul_inv, ← mul_assoc, mul_comm ‖PfSqTrunc d n n‖, mul_assoc, ← div_eq_mul_inv]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (hM_pos n)).mpr hle)

/-- `ballCore d` is an operator core of `H_f`. -/
theorem Hf_hasCore_ballCore (d : ℕ) : (Hf d).toPMap.HasCore (ballCore d) := by
  have hle : ballCore d ≤ (Hf d).toPMap.domain := ballCore_le_Hf_domain d
  have hcl : ((Hf d).toPMap.domRestrict (ballCore d)).IsClosable :=
    (Hf d).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨hle, le_antisymm ?_ ?_⟩
  · have h1 := (Hf d).isClosed.isClosable.closure_mono
      (LinearPMap.domRestrict_le : (Hf d).toPMap.domRestrict (ballCore d) ≤ (Hf d).toPMap)
    have hcl_eq : (Hf d).toPMap.closure = (Hf d).toPMap :=
      LinearPMap.eq_of_eq_graph
        ((Hf d).isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
          (Hf d).isClosed.submodule_topologicalClosure_eq)
    rwa [hcl_eq] at h1
  · apply LinearPMap.le_of_le_graph
    rintro ⟨x, y⟩ hxy
    rw [LinearPMap.mem_graph_iff] at hxy
    obtain ⟨ψ, rfl, rfl⟩ := hxy
    rw [← hcl.graph_closure_eq_closure_graph]
    let M : ℕ → ℝ := fun n => 1 + ‖HfTrunc d n n‖
    have hM_pos : ∀ n : ℕ, 0 < M n := fun n => by
      dsimp only [M]; linarith [norm_nonneg (HfTrunc d n n)]
    have hv_ex : ∀ (n k : ℕ), ∃ v : SymHilbert k (TransversePhotonSpace d),
        v ∈ symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)) ∧
        ‖v - ψ.1 k‖ < (((n + 1 : ℝ) ^ 2 * M n))⁻¹ := fun n k => by
      have hdense : Dense ((symCore k (⊤ : Submodule ℂ (TransversePhotonSpace d)) :
          Submodule ℂ (SymHilbert k (TransversePhotonSpace d))) :
          Set (SymHilbert k (TransversePhotonSpace d))) :=
        dense_symCore k dense_univ
      have hε : 0 < (((n + 1 : ℝ) ^ 2 * M n))⁻¹ := inv_pos.mpr (mul_pos (by positivity) (hM_pos n))
      obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp (hdense (ψ.1 k)) _ hε
      exact ⟨v, hv_mem, by simpa [dist_eq_norm, norm_sub_rev] using hv_dist⟩
    choose v hv_mem hv_norm using hv_ex
    let w : ℕ → FockSpace (TransversePhotonSpace d) := fun n =>
      ∑ k ∈ Finset.range (n + 1), sectorIncl k (v n k)
    let u : ℕ → FockSpace (TransversePhotonSpace d) := fun n => fockTruncBallProj d n n (w n)
    have hu : ∀ n, u n ∈ ballCore d := fun n => by
      dsimp only [u, w]
      rw [map_sum]
      refine Submodule.sum_mem _ fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpi : fockTruncBallProj d n n (sectorIncl k (v n k)) =
          sectorIncl k (SymHilbert.map k (ballCutOp d n) (v n k)) := by
        ext m
        rw [fockTruncBallProj_apply]
        by_cases hmk : m = k
        · subst hmk; simp [hkn, sectorIncl_apply_same]
        · simp only [sectorIncl_apply_ne hmk]; split_ifs <;> simp
      rw [hpi]
      exact Submodule.mem_iSup_of_mem k
        ⟨SymHilbert.map k (ballCutOp d n) (v n k),
          symHilbert_map_ballCutOp_mem_symCore k n (hv_mem n k), rfl⟩
    have hw_dist : ∀ n : ℕ, ‖w n - fockTruncProj n ψ.1‖ ≤ (((n + 1 : ℝ) * M n))⁻¹ := fun n => by
      have hP_sum : fockTruncProj n ψ.1 = ∑ k ∈ Finset.range (n + 1), sectorIncl k (ψ.1 k) := by
        ext m
        rw [fockTruncProj_apply]
        have hsum_m : (∑ k ∈ Finset.range (n + 1), sectorIncl k (ψ.1 k)) m =
            ∑ k ∈ Finset.range (n + 1), (sectorIncl k (ψ.1 k)) m := by
          have hfin : ∀ s : Finset ℕ, (∑ k ∈ s, sectorIncl k (ψ.1 k)) m =
              ∑ k ∈ s, (sectorIncl k (ψ.1 k)) m := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
          exact hfin (Finset.range (n + 1))
        rw [hsum_m]
        by_cases hm : m ≤ n
        · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          simp only [hm, ↓reduceIte]
          rw [Finset.sum_eq_single m]
          · exact (sectorIncl_apply_same m (ψ.1 m)).symm
          · intro k _ hkm; exact sectorIncl_apply_ne (Ne.symm hkm) (ψ.1 k)
          · intro hnm; exact absurd hmem hnm
        · simp only [hm, ↓reduceIte]
          refine (Finset.sum_eq_zero fun k hk => ?_).symm
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne : m ≠ k := fun h => hm (h ▸ hkn)
          exact sectorIncl_apply_ne hne (ψ.1 k)
      rw [hP_sum]
      dsimp only [w]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range (n + 1), (sectorIncl k (v n k) - sectorIncl k (ψ.1 k))‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖sectorIncl k (v n k) - sectorIncl k (ψ.1 k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (n + 1), ‖v n k - ψ.1 k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← map_sub, (sectorIncl k).norm_map]
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (((n + 1 : ℝ) ^ 2 * M n))⁻¹ :=
            Finset.sum_le_sum fun k _ => (hv_norm n k).le
        _ = ((n + 1 : ℝ) * (((n + 1 : ℝ) ^ 2 * M n))⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ = (((n + 1 : ℝ) * M n))⁻¹ := by
            have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
            have hMn : M n ≠ 0 := (hM_pos n).ne'
            field_simp [hn1, hMn]
    have hpi_P : ∀ n : ℕ, fockTruncBallProj d n n (fockTruncProj n ψ.1) = fockTruncBallProj d n n ψ.1 := fun n => by
      ext k; simp only [fockTruncBallProj_apply, fockTruncProj_apply]; split_ifs <;> simp
    have hinv_tend : Tendsto (fun n : ℕ => ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_of_bound : ∀ {L : ℕ → FockSpace (TransversePhotonSpace d)} {lim : FockSpace (TransversePhotonSpace d)},
        (∀ n, ‖L n - fockTruncBallProj d n n lim‖ ≤ ((n + 1 : ℝ))⁻¹) →
        Tendsto L atTop (𝓝 lim) := fun {L lim} hbd => by
      have hdiff : Tendsto (fun n => L n - fockTruncBallProj d n n lim) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (by
          simp only [sub_zero]
          exact squeeze_zero (fun _ => norm_nonneg _) hbd hinv_tend)
      have hadd := hdiff.add (fockTruncBallProj_diag_tendsto lim)
      simpa [sub_add_cancel] using hadd
    have hu_lim : Tendsto u atTop (𝓝 ψ.1) := htend_of_bound fun n => by
      have h1 : u n - fockTruncBallProj d n n ψ.1 = fockTruncBallProj d n n (w n - fockTruncProj n ψ.1) := by
        dsimp only [u]; rw [map_sub, hpi_P]
      rw [h1]
      calc ‖fockTruncBallProj d n n (w n - fockTruncProj n ψ.1)‖
          ≤ ‖fockTruncBallProj d n n‖ * ‖w n - fockTruncProj n ψ.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (((n + 1 : ℝ) * M n))⁻¹ :=
            mul_le_mul (norm_fockTruncBallProj_le d n n) (hw_dist n) (norm_nonneg _) zero_le_one
        _ ≤ ((n + 1 : ℝ))⁻¹ := by
            rw [one_mul]
            have hMge1 : (1 : ℝ) ≤ M n := by dsimp only [M]; linarith [norm_nonneg (HfTrunc d n n)]
            exact inv_anti₀ (by positivity) (by nlinarith)
    have hHf_lim : Tendsto (fun n => (Hf d).toPMap ⟨u n, hle (hu n)⟩) atTop (𝓝 ((Hf d).toPMap ψ)) :=
      htend_of_bound fun n => by
        have h1 : (Hf d).toPMap ⟨u n, hle (hu n)⟩ = HfTrunc d n n (w n) := by
          obtain ⟨hmem, heq⟩ := Hf_fockTruncBallProj d n n (w n)
          exact (congrArg (Hf d).toPMap (Subtype.ext rfl :
            (⟨u n, hle (hu n)⟩ : (Hf d).toPMap.domain) = ⟨fockTruncBallProj d n n (w n), hmem⟩)).trans heq
        have h2 : fockTruncBallProj d n n ((Hf d).toPMap ψ) = HfTrunc d n n (fockTruncProj n ψ.1) := by
          rw [fockTruncBallProj_Hf_comm d n n ψ]
          have h3 : HfTrunc d n n (fockTruncProj n ψ.1) = HfTrunc d n n ψ.1 := by
            ext k; simp only [HfTrunc, dGammaTrunc_apply, fockTruncProj_apply]; split_ifs <;> rfl
          exact h3.symm
        rw [h1, h2, ← map_sub]
        calc ‖HfTrunc d n n (w n - fockTruncProj n ψ.1)‖
            ≤ ‖HfTrunc d n n‖ * ‖w n - fockTruncProj n ψ.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖HfTrunc d n n‖ * (((n + 1 : ℝ) * M n))⁻¹ := by gcongr; exact hw_dist n
          _ ≤ ((n + 1 : ℝ))⁻¹ := by
              have hle' : ‖HfTrunc d n n‖ ≤ M n := by dsimp only [M]; linarith
              rw [mul_inv, ← mul_assoc, mul_comm ‖HfTrunc d n n‖, mul_assoc, ← div_eq_mul_inv]
              exact mul_le_of_le_one_right (by positivity) ((div_le_one (hM_pos n)).mpr hle')
    exact mem_closure_of_tendsto (hu_lim.prodMk_nhds hHf_lim) (Eventually.of_forall fun n => by
      change (u n, (Hf d).toPMap ⟨u n, hle (hu n)⟩) ∈ ((Hf d).toPMap.domRestrict (ballCore d)).graph
      rw [LinearPMap.mem_graph_iff]
      exact ⟨⟨u n, hu n, hle (hu n)⟩, rfl, rfl⟩)

end BallTruncation

/-! ### 2. Free Fiber Operator `H_0(P) = (c/2) (P - P_f)² + κ² H_f` -/

section FreeFiberOp

/-- Common quadratic form domain `Q(P_f²) ⊓ Q(H_f)` for all fiber Hamiltonians. -/
def fiberFormDomain (d : ℕ) : Submodule ℂ (FockSpace (TransversePhotonSpace d)) :=
  (pfSqForm d).domain ⊓ ((Hf d).form (Hf_bddBelow d)).domain

lemma fiberFormDomain_le_pfSqForm (d : ℕ) : fiberFormDomain d ≤ (pfSqForm d).domain :=
  inf_le_left

lemma fiberFormDomain_le_Hf_form (d : ℕ) :
    fiberFormDomain d ≤ ((Hf d).form (Hf_bddBelow d)).domain :=
  inf_le_right

lemma ballCore_le_fiberFormDomain (d : ℕ) : ballCore d ≤ fiberFormDomain d :=
  le_inf (fun _ h => (mem_iInf_submodule _ _).mpr fun μ => ballCore_le_Pf_domain d μ h)
    ((ballCore_le_Hf_domain d).trans ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain)

lemma fiberFormDomain_dense (d : ℕ) :
    Dense ((fiberFormDomain d : Submodule ℂ (FockSpace (TransversePhotonSpace d))) :
      Set (FockSpace (TransversePhotonSpace d))) := by
  have h1p : Dense ((ballSupportSubmodule d : Submodule ℂ (TransversePhotonSpace d)) :
      Set (TransversePhotonSpace d)) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro f
    exact mem_closure_of_tendsto (ballCutOp_tendsto f)
      (Eventually.of_forall fun R => Submodule.mem_iSup_of_mem R ⟨f, rfl⟩)
  exact (dense_finiteParticleCore h1p).mono (ballCore_le_fiberFormDomain d)

/-- Shifted photon momentum `(P_μ - P_{f, μ}) ψ` on `Q(P_f²) = ⨅ μ, D(P_{f, μ})`. -/
def shiftedPfMap {d : ℕ} (P : Vec d) (μ : Fin d) :
    (pfSqForm d).domain →ₗ[ℂ] FockSpace (TransversePhotonSpace d) where
  toFun ψ := ((P μ : ℝ) : ℂ) • (ψ : FockSpace (TransversePhotonSpace d)) -
    (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩
  map_add' φ ψ := by
    have hadd : (⟨(φ + ψ).1, (mem_iInf_submodule _ _).mp (φ + ψ).2 μ⟩ : (Pf d μ).toPMap.domain) =
        ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩ + ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩ := rfl
    rw [hadd, LinearPMap.map_add, Submodule.coe_add, smul_add]; abel
  map_smul' c ψ := by
    have hsm : (⟨(c • ψ).1, (mem_iInf_submodule _ _).mp (c • ψ).2 μ⟩ : (Pf d μ).toPMap.domain) =
        c • ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩ := rfl
    rw [hsm, LinearPMap.map_smul, SetLike.val_smul, RingHom.id_apply, smul_sub, smul_comm]

/-- Shifted squared photon momentum operator `(P - P_f)² ψ = ‖P‖² ψ - 2 ∑_μ P_μ P_{f, μ} ψ + P_f² ψ`
on `D(P_f²)`. -/
def shiftedPfSqOp {d : ℕ} (P : Vec d) :
    FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d) where
  domain := (PfSq d).toPMap.domain
  toFun :=
    { toFun := fun ψ =>
        ((‖P‖ ^ 2 : ℝ) : ℂ) • (ψ : FockSpace (TransversePhotonSpace d)) -
        (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩) +
        (PfSq d).toPMap ψ
      map_add' := fun φ ψ => by
        have hPf : ∀ μ : Fin d,
            (Pf d μ).toPMap ⟨(φ + ψ).1, (mem_iInf_submodule _ _).mp (φ + ψ).2.1 μ⟩ =
              (Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2.1 μ⟩ +
              (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ := fun μ =>
          (Pf d μ).toPMap.map_add ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2.1 μ⟩
            ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩
        simp_rw [hPf, smul_add, Finset.sum_add_distrib]
        rw [(PfSq d).toPMap.map_add, Submodule.coe_add, smul_add, smul_add]; abel
      map_smul' := fun c ψ => by
        have hPf : ∀ μ : Fin d,
            (Pf d μ).toPMap ⟨(c • ψ).1, (mem_iInf_submodule _ _).mp (c • ψ).2.1 μ⟩ =
              c • (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ := fun μ =>
          (Pf d μ).toPMap.map_smul c ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩
        simp_rw [hPf]
        rw [(PfSq d).toPMap.map_smul, SetLike.val_smul, RingHom.id_apply, smul_add, smul_sub,
          smul_comm ((‖P‖ ^ 2 : ℝ) : ℂ) c]
        congr 1; congr 1
        have hsum : ∑ μ : Fin d, ((P μ : ℝ) : ℂ) • c •
              (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ =
            c • ∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
              (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ => smul_comm _ c _
        rw [hsum, smul_comm (2 : ℂ) c] }

lemma mem_shiftedPfSqOp_domain {d : ℕ} (P : Vec d) {ψ : FockSpace (TransversePhotonSpace d)}
    (h : ψ ∈ (PfSq d).toPMap.domain) : ψ ∈ (shiftedPfSqOp P).domain := h

lemma shiftedPfSqOp_mem_PfSq_domain {d : ℕ} {P : Vec d} {ψ : FockSpace (TransversePhotonSpace d)}
    (h : ψ ∈ (shiftedPfSqOp P).domain) : ψ ∈ (PfSq d).toPMap.domain := h

lemma shiftedPfSqOp_inner {d : ℕ} (P : Vec d) (φ : (pfSqForm d).domain)
    (ψ : (shiftedPfSqOp P).domain) :
    ⟪(φ : FockSpace (TransversePhotonSpace d)), shiftedPfSqOp P ψ⟫_ℂ =
      ∑ μ : Fin d, ⟪shiftedPfMap P μ φ, shiftedPfMap P μ ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩⟫_ℂ := by
  have hPnorm : ((‖P‖ ^ 2 : ℝ) : ℂ) = ∑ μ : Fin d, ((P μ : ℝ) : ℂ) * ((P μ : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, sq]
  have hPfSq_inn : ⟪(φ : FockSpace (TransversePhotonSpace d)),
        (PfSq d).toPMap ⟨ψ.1, shiftedPfSqOp_mem_PfSq_domain ψ.2⟩⟫_ℂ =
      ∑ μ : Fin d, ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩,
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩⟫_ℂ :=
    SemiboundedForm.associatedPMap_inner (pfSqForm d) (pfSqForm_dense_domain d)
      ⟨ψ.1, shiftedPfSqOp_mem_PfSq_domain ψ.2⟩ φ
  change ⟪(φ : FockSpace (TransversePhotonSpace d)),
      ((‖P‖ ^ 2 : ℝ) : ℂ) • ψ.1 -
      (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩) +
      (PfSq d).toPMap ⟨ψ.1, shiftedPfSqOp_mem_PfSq_domain ψ.2⟩⟫_ℂ = _
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sum, hPnorm,
    hPfSq_inn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
  have hsym : ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩, ψ.1⟫_ℂ =
      ⟪φ.1, (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩⟫_ℂ :=
    (Pf d μ).isSymmetric ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩
      ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩
  rw [hsym]; ring

lemma shiftedPfSqOp_inner_self {d : ℕ} (P : Vec d) (ψ : (shiftedPfSqOp P).domain) :
    (⟪(ψ : FockSpace (TransversePhotonSpace d)), shiftedPfSqOp P ψ⟫_ℂ).re =
      ∑ μ : Fin d, ‖shiftedPfMap P μ ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩‖ ^ 2 := by
  have h := shiftedPfSqOp_inner P ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩ ψ
  have hre : (⟪(ψ : FockSpace (TransversePhotonSpace d)), shiftedPfSqOp P ψ⟫_ℂ).re =
      (∑ μ : Fin d, ⟪shiftedPfMap P μ ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩,
        shiftedPfMap P μ ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩⟫_ℂ).re :=
    congrArg Complex.re h
  rw [hre, Complex.re_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    inner_self_eq_norm_sq (𝕜 := ℂ) (shiftedPfMap P μ ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩)

lemma shiftedPfSqOp_isSymmetric {d : ℕ} (P : Vec d) : (shiftedPfSqOp P).IsSymmetric := fun φ ψ => by
  have h1 := shiftedPfSqOp_inner P ⟨ψ.1, (shiftedPfSqOp_mem_PfSq_domain ψ.2).1⟩ φ
  have h2 := shiftedPfSqOp_inner P ⟨φ.1, (shiftedPfSqOp_mem_PfSq_domain φ.2).1⟩ ψ
  rw [← inner_conj_symm, h1, h2, map_sum]
  exact Finset.sum_congr rfl fun μ _ => inner_conj_symm _ _

lemma shiftedPfSqOp_fockTruncBallProj {d : ℕ} (P : Vec d) (N R : ℕ)
    (ψ : FockSpace (TransversePhotonSpace d)) :
    shiftedPfSqOp P ⟨fockTruncBallProj d N R ψ,
        mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d N R ψ).1⟩ =
      ∑ μ : Fin d,
        ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d N R μ).comp
          (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d N R μ))
          (fockTruncBallProj d N R ψ) := by
  have hPnorm : ((‖P‖ ^ 2 : ℝ) : ℂ) = ∑ μ : Fin d, ((P μ : ℝ) : ℂ) * ((P μ : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, sq]
  change ((‖P‖ ^ 2 : ℝ) : ℂ) • fockTruncBallProj d N R ψ -
      (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨fockTruncBallProj d N R ψ, _⟩) +
      (PfSq d).toPMap ⟨fockTruncBallProj d N R ψ, (PfSq_fockTruncBallProj d N R ψ).1⟩ = _
  rw [(PfSq_fockTruncBallProj d N R ψ).2, hPnorm, Finset.sum_smul]
  have hPf_eq : ∀ μ : Fin d,
      (Pf d μ).toPMap ⟨fockTruncBallProj d N R ψ,
        (mem_iInf_submodule _ _).mp (PfSq_fockTruncBallProj d N R ψ).1.1 μ⟩ =
      PfTrunc d N R μ ψ := fun μ => by
    obtain ⟨h1, h2⟩ := Pf_fockTruncBallProj d N R μ ψ
    exact (congrArg (Pf d μ).toPMap (Subtype.ext rfl :
      (⟨fockTruncBallProj d N R ψ, _⟩ : (Pf d μ).toPMap.domain) = ⟨fockTruncBallProj d N R ψ, h1⟩)).trans h2
  simp_rw [hPf_eq]
  simp only [PfSqTrunc, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hpi : PfTrunc d N R μ (fockTruncBallProj d N R ψ) = PfTrunc d N R μ ψ :=
    congrArg (fun L => L ψ) (PfTrunc_comp_proj_self d N R μ)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, hpi]
  rw [smul_sub, smul_smul, smul_smul, two_mul, add_smul]
  abel

lemma fockTruncBallProj_shiftedPfSqOp_comm {d : ℕ} (P : Vec d) (N R : ℕ)
    (ψ : (shiftedPfSqOp P).domain) :
    fockTruncBallProj d N R (shiftedPfSqOp P ψ) =
      shiftedPfSqOp P ⟨fockTruncBallProj d N R ψ.1,
        mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d N R ψ.1).1⟩ := by
  change fockTruncBallProj d N R (((‖P‖ ^ 2 : ℝ) : ℂ) • ψ.1 -
      (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩) +
      (PfSq d).toPMap ⟨ψ.1, shiftedPfSqOp_mem_PfSq_domain ψ.2⟩) = _
  rw [map_add, map_sub, map_smul, map_smul, map_sum,
    fockTruncBallProj_PfSq_comm d N R ⟨ψ.1, shiftedPfSqOp_mem_PfSq_domain ψ.2⟩]
  change ((‖P‖ ^ 2 : ℝ) : ℂ) • fockTruncBallProj d N R ψ.1 -
      (2 : ℂ) • (∑ μ : Fin d, fockTruncBallProj d N R (((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩)) +
      PfSqTrunc d N R ψ.1 =
    ((‖P‖ ^ 2 : ℝ) : ℂ) • fockTruncBallProj d N R ψ.1 -
      (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨fockTruncBallProj d N R ψ.1, _⟩) +
      (PfSq d).toPMap ⟨fockTruncBallProj d N R ψ.1, (PfSq_fockTruncBallProj d N R ψ.1).1⟩
  rw [(PfSq_fockTruncBallProj d N R ψ.1).2]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, fockTruncBallProj_Pf_comm d N R μ
    ⟨ψ.1, (mem_iInf_submodule _ _).mp (shiftedPfSqOp_mem_PfSq_domain ψ.2).1 μ⟩]
  congr 1
  obtain ⟨h1, h2⟩ := Pf_fockTruncBallProj d N R μ ψ.1
  exact ((congrArg (Pf d μ).toPMap (Subtype.ext rfl :
    (⟨fockTruncBallProj d N R ψ.1, _⟩ : (Pf d μ).toPMap.domain) = ⟨fockTruncBallProj d N R ψ.1, h1⟩)).trans h2).symm

/-- Free fiber operator sum `H_0(P) = κ² H_f + (c/2) (P - P_f)²` on `D(H_f) ∩ D(P_f²)`. -/
def fiberFreeSumOp {d : ℕ} (c κ : ℝ) (P : Vec d) :
    FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d) where
  domain := (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain
  toFun :=
    { toFun := fun ψ =>
        ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ.1, ψ.2.2⟩
      map_add' := fun φ ψ => by
        have h1 : (Hf d).toPMap ⟨(φ + ψ).1, (φ + ψ).2.1⟩ =
            (Hf d).toPMap ⟨φ.1, φ.2.1⟩ + (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ :=
          (Hf d).toPMap.map_add ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
        have h2 : shiftedPfSqOp P ⟨(φ + ψ).1, (φ + ψ).2.2⟩ =
            shiftedPfSqOp P ⟨φ.1, φ.2.2⟩ + shiftedPfSqOp P ⟨ψ.1, ψ.2.2⟩ :=
          (shiftedPfSqOp P).map_add ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩
        rw [h1, h2, smul_add, smul_add]; abel
      map_smul' := fun a ψ => by
        have h1 : (Hf d).toPMap ⟨(a • ψ).1, (a • ψ).2.1⟩ = a • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ :=
          (Hf d).toPMap.map_smul a ⟨ψ.1, ψ.2.1⟩
        have h2 : shiftedPfSqOp P ⟨(a • ψ).1, (a • ψ).2.2⟩ = a • shiftedPfSqOp P ⟨ψ.1, ψ.2.2⟩ :=
          (shiftedPfSqOp P).map_smul a ⟨ψ.1, ψ.2.2⟩
        rw [h1, h2, RingHom.id_apply, smul_add, smul_comm ((κ ^ 2 : ℝ) : ℂ) a,
          smul_comm ((c / 2 : ℝ) : ℂ) a] }

/-- Bounded truncated free fiber operator `B_n = κ² H_{f, n, n} + (c/2) ∑_μ (P_μ - P_{f, μ, n, n})²`
acting on the full Fock space and commuting with `Π_{m, m}` for all `m ≤ n`. -/
private def fiberFreeTruncOp {d : ℕ} (c κ : ℝ) (P : Vec d) (n : ℕ) :
    FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
  ((κ ^ 2 : ℝ) : ℂ) • HfTrunc d n n +
  ((c / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
    ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ - PfTrunc d n n μ).comp
      (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ - PfTrunc d n n μ))

private lemma fiberFreeTruncOp_isSelfAdjoint {d : ℕ} (c κ : ℝ) (P : Vec d) (n : ℕ) :
    IsSelfAdjoint (fiberFreeTruncOp c κ P n) := by
  change ContinuousLinearMap.adjoint (fiberFreeTruncOp c κ P n) = fiberFreeTruncOp c κ P n
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  dsimp only [fiberFreeTruncOp]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1
  · congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show ContinuousLinearMap.adjoint (HfTrunc d n n) = HfTrunc d n n from
        HfTrunc_isSelfAdjoint d n n]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    let Q := ((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
      PfTrunc d n n μ
    have hQ : ContinuousLinearMap.adjoint Q = Q := by
      rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show ContinuousLinearMap.adjoint (PfTrunc d n n μ) = PfTrunc d n n μ from
          PfTrunc_isSelfAdjoint d n n μ]
    change ⟪Q (Q φ), ψ⟫_ℂ = ⟪φ, Q (Q ψ)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hQ, ← ContinuousLinearMap.adjoint_inner_right, hQ]

private lemma fiberFreeTruncOp_split_ineq {d : ℕ} {c κ : ℝ} (hc : 0 < c) (P : Vec d) (n : ℕ)
    (v : FockSpace (TransversePhotonSpace d)) :
    (κ ^ 2 * ‖HfTrunc d n n v‖) ^ 2 +
      ((c / 2) * ‖∑ μ : Fin d,
        ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d n n μ).comp
          (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d n n μ)) v‖) ^ 2 ≤
      ‖fiberFreeTruncOp c κ P n v‖ ^ 2 ∧
    (κ ^ 2 * ‖HfTrunc d n n v‖) ^ 2 +
      ((c / 2) * ‖∑ μ : Fin d,
        ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d n n μ).comp
          (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
            PfTrunc d n n μ)) v‖) ^ 2 +
      ‖v‖ ^ 2 ≤
      ‖fiberFreeTruncOp c κ P n v + v‖ ^ 2 := by
  let X := ((κ ^ 2 : ℝ) : ℂ) • HfTrunc d n n v
  let Q : Fin d → FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
    fun μ => ((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
      PfTrunc d n n μ
  let Y := ((c / 2 : ℝ) : ℂ) • ∑ μ : Fin d, Q μ (Q μ v)
  have hQ_sa : ∀ μ : Fin d, ContinuousLinearMap.adjoint (Q μ) = Q μ := fun μ => by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show ContinuousLinearMap.adjoint (PfTrunc d n n μ) = PfTrunc d n n μ from
        PfTrunc_isSelfAdjoint d n n μ]
  have hQ_comm : ∀ μ : Fin d, (Q μ).comp (HfTrunc d n n) = (HfTrunc d n n).comp (Q μ) := fun μ => by
    ext1 x
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul]
    congr 1
    exact (congrArg (fun L => L x) (HfTrunc_PfTrunc_comm d n n μ)).symm
  have hXY : 0 ≤ (⟪X, Y⟫_ℂ).re := by
    dsimp only [X, Y]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => ?_)
    have h1 : ⟪HfTrunc d n n v, Q μ (Q μ v)⟫_ℂ = ⟪HfTrunc d n n (Q μ v), Q μ v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQ_sa μ]
      have hc := congrArg (fun L => L v) (hQ_comm μ)
      simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun z => ⟪z, Q μ v⟫_ℂ) hc
    rw [h1, ← inner_conj_symm, Complex.conj_re]
    exact HfTrunc_nonneg d n n (Q μ v)
  have hXv : 0 ≤ (⟪X, v⟫_ℂ).re := by
    dsimp only [X]
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← inner_conj_symm,
      Complex.conj_re]
    exact mul_nonneg (sq_nonneg κ) (HfTrunc_nonneg d n n v)
  have hYv : 0 ≤ (⟪Y, v⟫_ℂ).re := by
    dsimp only [Y]
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, sum_inner, Complex.re_sum]
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun μ _ => ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right, hQ_sa μ]
    have hre : (⟪Q μ v, Q μ v⟫_ℂ).re = ‖Q μ v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hre]
    exact sq_nonneg _
  have hnormX : ‖X‖ = κ ^ 2 * ‖HfTrunc d n n v‖ := by
    dsimp only [X]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg κ)]
  have hnormY : ‖Y‖ = (c / 2) * ‖∑ μ : Fin d, (Q μ).comp (Q μ) v‖ := by
    dsimp only [Y]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rfl
  have hXY_eq : fiberFreeTruncOp c κ P n v = X + Y := by
    simp only [fiberFreeTruncOp, X, Y, Q, add_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply]
  have h1 : ‖X‖ ^ 2 + ‖Y‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ)]
    have hre : RCLike.re ⟪X, Y⟫_ℂ = (⟪X, Y⟫_ℂ).re := rfl
    rw [hre]; linarith only [hXY]
  have h2 : ‖X + Y‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖(X + Y) + v‖ ^ 2 := by
    conv_rhs => rw [norm_add_sq (𝕜 := ℂ)]
    have hre : RCLike.re ⟪X + Y, v⟫_ℂ = (⟪X, v⟫_ℂ).re + (⟪Y, v⟫_ℂ).re := by
      rw [inner_add_left]; exact Complex.add_re _ _
    rw [hre]; linarith only [hXv, hYv]
  rw [hXY_eq, ← hnormX]
  change ‖X‖ ^ 2 + ((c / 2) * ‖∑ μ : Fin d, (Q μ).comp (Q μ) v‖) ^ 2 ≤ ‖X + Y‖ ^ 2 ∧
    ‖X‖ ^ 2 + ((c / 2) * ‖∑ μ : Fin d, (Q μ).comp (Q μ) v‖) ^ 2 + ‖v‖ ^ 2 ≤ ‖X + Y + v‖ ^ 2
  rw [← hnormY]
  exact ⟨h1, by linarith only [h1, h2]⟩

/-- **Exact self-adjointness of `fiberFreeSumOp c κ P` on `D(H_f) ∩ D(P_f²)`** via the
real-shift criterion `range(H_0(P) + 1) = ⊤` using the commuting truncations `fiberFreeTruncOp`. -/
theorem fiberFreeSumOp_isSelfAdjoint {d : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    IsSelfAdjoint (fiberFreeSumOp c κ P) := by
  have hsym : (fiberFreeSumOp c κ P).IsSymmetric := fun φ ψ => by
    change ⟪((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨φ.1, φ.2.1⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨φ.1, φ.2.2⟩, ψ.1⟫_ℂ =
      ⟪φ.1, ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ.1, ψ.2.2⟩⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      (Hf d).isSymmetric ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩,
      shiftedPfSqOp_isSymmetric P ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩]
  refine isSelfAdjoint_of_range_subReal_eq_top hsym (-1 : ℝ) ?_
  rw [Submodule.eq_top_iff']
  intro η
  -- For each `n`, solve `(B_n + 1) ψ_n = Π_{n, n} η` using the bounded self-adjoint `B_n`.
  have hBn_nonneg : ∀ n : ℕ, (SelfAdjointOperator.ofCLM (fiberFreeTruncOp c κ P n)
      (fiberFreeTruncOp_isSelfAdjoint c κ P n)).toPMap.IsSemiboundedBelow 0 := fun n => by
    refine ⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun v => ?_⟩
    rw [zero_mul]
    -- Direct nonnegativity of `Re ⟪v, B_n v⟫`.
    change 0 ≤ (⟪v.1, fiberFreeTruncOp c κ P n v.1⟫_ℂ).re
    dsimp only [fiberFreeTruncOp]
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, inner_sum,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
    refine add_nonneg (mul_nonneg (sq_nonneg κ) (HfTrunc_nonneg d n n v.1))
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun μ _ => ?_))
    let Q := ((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
      PfTrunc d n n μ
    have hQ : ContinuousLinearMap.adjoint Q = Q := by
      rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show ContinuousLinearMap.adjoint (PfTrunc d n n μ) = PfTrunc d n n μ from
          PfTrunc_isSelfAdjoint d n n μ]
    change 0 ≤ (⟪v.1, Q (Q v.1)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_left, hQ]
    have hre : (⟪Q v.1, Q v.1⟫_ℂ).re = ‖Q v.1‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hre]
    exact sq_nonneg _
  have hres : ∀ n : ℕ, (-1 : ℂ) ∈ operatorResolventSet
      (SelfAdjointOperator.ofCLM (fiberFreeTruncOp c κ P n)
        (fiberFreeTruncOp_isSelfAdjoint c κ P n)).toPMap := fun n => by
    have h := (mem_operatorResolventSet_of_lt_lowerBound
      (SelfAdjointOperator.ofCLM _ _).isSelfAdjoint (hBn_nonneg n) (by norm_num : (-1 : ℝ) < 0)).1
    simpa using h
  let ψn : ℕ → FockSpace (TransversePhotonSpace d) := fun n =>
    resolvent (SelfAdjointOperator.ofCLM (fiberFreeTruncOp c κ P n)
      (fiberFreeTruncOp_isSelfAdjoint c κ P n)).toPMap (-1 : ℂ) (fockTruncBallProj d n n η)
  have hψn_eq : ∀ n : ℕ, fiberFreeTruncOp c κ P n (ψn n) + ψn n = fockTruncBallProj d n n η := fun n => by
    have h := subScalar_resolvent_apply (hres n) (fockTruncBallProj d n n η)
    simpa [ψn, SelfAdjointOperator.ofCLM, neg_smul, sub_neg_eq_add] using h
  have hcomm_proj : ∀ {m n : ℕ}, m ≤ n →
      (fockTruncBallProj d m m).comp (fiberFreeTruncOp c κ P n) =
        (fiberFreeTruncOp c κ P m).comp (fockTruncBallProj d m m) ∧
      (fiberFreeTruncOp c κ P n).comp (fockTruncBallProj d m m) =
        (fiberFreeTruncOp c κ P m).comp (fockTruncBallProj d m m) := fun {m n} hmn => by
    have hHfL := proj_comp_HfTrunc_le d m m n n hmn hmn
    have hHfR := HfTrunc_comp_proj_le d m m n n hmn hmn
    have hHfS := HfTrunc_comp_proj_self d m m
    have hPfL : ∀ μ, (fockTruncBallProj d m m).comp (PfTrunc d n n μ) = PfTrunc d m m μ :=
      fun μ => proj_comp_PfTrunc_le d m m n n hmn hmn μ
    have hPfR : ∀ μ, (PfTrunc d n n μ).comp (fockTruncBallProj d m m) = PfTrunc d m m μ :=
      fun μ => PfTrunc_comp_proj_le d m m n n hmn hmn μ
    have hPfS : ∀ μ, (PfTrunc d m m μ).comp (fockTruncBallProj d m m) = PfTrunc d m m μ :=
      fun μ => PfTrunc_comp_proj_self d m m μ
    have hQcomm : ∀ μ (v : FockSpace (TransversePhotonSpace d)),
        fockTruncBallProj d m m ((((P μ : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d n n μ) v) =
        (((P μ : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d m m μ)
          (fockTruncBallProj d m m v) ∧
        (((P μ : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d n n μ)
          (fockTruncBallProj d m m v) =
        (((P μ : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d m m μ)
          (fockTruncBallProj d m m v) := fun μ v => by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
      have h1 : fockTruncBallProj d m m (PfTrunc d n n μ v) = PfTrunc d m m μ v :=
        congrArg (fun L => L v) (hPfL μ)
      have h2 : PfTrunc d n n μ (fockTruncBallProj d m m v) = PfTrunc d m m μ v :=
        congrArg (fun L => L v) (hPfR μ)
      have h3 : PfTrunc d m m μ (fockTruncBallProj d m m v) = PfTrunc d m m μ v :=
        congrArg (fun L => L v) (hPfS μ)
      rw [h1, h2, h3]; exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · ext1 v
      simp only [ContinuousLinearMap.comp_apply, fiberFreeTruncOp, add_apply,
        smul_apply, FunLike.coe_sum, Finset.sum_apply, map_add, map_smul, map_sum]
      congr 1
      · congr 1
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hHfL, hHfS]
      · congr 1
        refine Finset.sum_congr rfl fun μ _ => by rw [(hQcomm μ _).1, (hQcomm μ _).1]
    · ext1 v
      simp only [ContinuousLinearMap.comp_apply, fiberFreeTruncOp, add_apply,
        smul_apply, FunLike.coe_sum, Finset.sum_apply]
      congr 1
      · congr 1
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hHfR, hHfS]
      · congr 1
        refine Finset.sum_congr rfl fun μ _ => by
          rw [(hQcomm μ v).2]
          have hpi : fockTruncBallProj d m m ((((P μ : ℝ) : ℂ) •
                ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
                PfTrunc d m m μ) (fockTruncBallProj d m m v)) =
              (((P μ : ℝ) : ℂ) •
                ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d m m μ)
                (fockTruncBallProj d m m v) := by
            have h := (hQcomm μ (fockTruncBallProj d m m v)).1
            have hpp : fockTruncBallProj d m m (fockTruncBallProj d m m v) =
                fockTruncBallProj d m m v :=
              congrArg (fun L => L v) (fockTruncBallProj_comp_self d m m)
            rw [hpp, (hQcomm μ v).2] at h
            exact h
          conv_lhs => rw [← hpi]
          exact ((hQcomm μ _).2).trans (congrArg _ hpi)
  have hBn_inj : ∀ n u, fiberFreeTruncOp c κ P n u + u = 0 → u = 0 := fun n u hu => by
    have h := (fiberFreeTruncOp_split_ineq hc (κ := κ) P n u).2
    rw [hu, norm_zero, zero_pow two_ne_zero] at h
    have hnn1 : 0 ≤ (κ ^ 2 * ‖HfTrunc d n n u‖) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ((c / 2) * ‖∑ μ : Fin d,
      ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
          PfTrunc d n n μ).comp
        (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
          PfTrunc d n n μ)) u‖) ^ 2 := sq_nonneg _
    have hu0 : ‖u‖ ^ 2 ≤ 0 := by linarith only [h, hnn1, hnn2]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu0 (sq_nonneg _)))
  have hψn_proj_le : ∀ {m n : ℕ}, m ≤ n → fockTruncBallProj d m m (ψn n) = ψn m := fun {m n} hmn => by
    apply sub_eq_zero.mp
    apply hBn_inj m
    rw [map_sub]
    have h1 : fiberFreeTruncOp c κ P m (fockTruncBallProj d m m (ψn n)) +
          fockTruncBallProj d m m (ψn n) = fockTruncBallProj d m m η := by
      have hcomm := congrArg (fun L => L (ψn n)) (hcomm_proj hmn).1
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [← hcomm, ← map_add, hψn_eq n, ← ContinuousLinearMap.comp_apply,
        fockTruncBallProj_comp_min, min_eq_left hmn]
    have h2 := hψn_eq m
    have h3 : (fiberFreeTruncOp c κ P m (fockTruncBallProj d m m (ψn n)) -
          fiberFreeTruncOp c κ P m (ψn m)) + (fockTruncBallProj d m m (ψn n) - ψn m) =
        (fiberFreeTruncOp c κ P m (fockTruncBallProj d m m (ψn n)) + fockTruncBallProj d m m (ψn n)) -
        (fiberFreeTruncOp c κ P m (ψn m) + ψn m) := by abel
    rw [h3, h1, h2, sub_self]
  have hψn_fixed : ∀ n : ℕ, fockTruncBallProj d n n (ψn n) = ψn n := fun n => hψn_proj_le le_rfl
  -- For `m ≤ n`, `(B_n + 1)(ψ_n - ψ_m) = Π_{n, n} η - Π_{m, m} η`!
  have hdiff_eq : ∀ {m n : ℕ}, m ≤ n →
      fiberFreeTruncOp c κ P n (ψn n - ψn m) + (ψn n - ψn m) =
        fockTruncBallProj d n n η - fockTruncBallProj d m m η := fun {m n} hmn => by
    have hBm : fiberFreeTruncOp c κ P n (ψn m) = fiberFreeTruncOp c κ P m (ψn m) := by
      conv_lhs => rw [← hψn_fixed m]
      have h := congrArg (fun L => L (ψn m)) (hcomm_proj hmn).2
      simpa only [ContinuousLinearMap.comp_apply, hψn_fixed m] using h
    rw [map_sub, hBm]
    have h3 : (fiberFreeTruncOp c κ P n (ψn n) - fiberFreeTruncOp c κ P m (ψn m)) + (ψn n - ψn m) =
        (fiberFreeTruncOp c κ P n (ψn n) + ψn n) - (fiberFreeTruncOp c κ P m (ψn m) + ψn m) := by abel
    rw [h3, hψn_eq n, hψn_eq m]
  -- Each `ψn n` lies in `D(H_f) ∩ D(P_f²)` with exact action of `H_f` and `shiftedPfSqOp P`.
  have hψn_Hf : ∀ n : ℕ, ψn n ∈ (Hf d).toPMap.domain := fun n =>
    hψn_fixed n ▸ (Hf_fockTruncBallProj d n n (ψn n)).1
  have hψn_PfSq : ∀ n : ℕ, ψn n ∈ (PfSq d).toPMap.domain := fun n =>
    hψn_fixed n ▸ (PfSq_fockTruncBallProj d n n (ψn n)).1
  have hψn_Hf_val : ∀ n : ℕ, (Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ = HfTrunc d n n (ψn n) := fun n => by
    obtain ⟨h1, h2⟩ := Hf_fockTruncBallProj d n n (ψn n)
    exact (congrArg (Hf d).toPMap (Subtype.ext (hψn_fixed n).symm :
      (⟨ψn n, hψn_Hf n⟩ : (Hf d).toPMap.domain) = ⟨fockTruncBallProj d n n (ψn n), h1⟩)).trans h2
  have hψn_sh_val : ∀ n : ℕ, shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ =
      ∑ μ : Fin d, ((((P μ : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d n n μ).comp
        (((P μ : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d n n μ))
        (ψn n) := fun n => by
    have h1 := shiftedPfSqOp_fockTruncBallProj P n n (ψn n)
    have hsub : (⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ : (shiftedPfSqOp P).domain) =
        ⟨fockTruncBallProj d n n (ψn n),
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n (ψn n)).1⟩ :=
      Subtype.ext (hψn_fixed n).symm
    rw [hsub, h1]
    simp_rw [hψn_fixed n]
  -- Deduce Cauchy property of `ψn`, `H_f ψn`, and `(P - P_f)² ψn` from `Π_{n, n} η → η`.
  have hη_cauchy : CauchySeq (fun n : ℕ => fockTruncBallProj d n n η) :=
    (fockTruncBallProj_diag_tendsto η).cauchySeq
  have hdiff_bounds : ∀ {m n : ℕ}, m ≤ n →
      ‖ψn n - ψn m‖ ≤ ‖fockTruncBallProj d n n η - fockTruncBallProj d m m η‖ ∧
      κ ^ 2 * ‖(Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ - (Hf d).toPMap ⟨ψn m, hψn_Hf m⟩‖ ≤
        ‖fockTruncBallProj d n n η - fockTruncBallProj d m m η‖ ∧
      (c / 2) * ‖shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ -
          shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩‖ ≤
        ‖fockTruncBallProj d n n η - fockTruncBallProj d m m η‖ := fun {m n} hmn => by
    have hsp := (fiberFreeTruncOp_split_ineq hc (κ := κ) P n (ψn n - ψn m)).2
    rw [hdiff_eq hmn] at hsp
    have hHf_diff : HfTrunc d n n (ψn n - ψn m) =
        (Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ - (Hf d).toPMap ⟨ψn m, hψn_Hf m⟩ := by
      rw [map_sub, hψn_Hf_val n, hψn_Hf_val m]
      congr 1
      conv_lhs => rw [← hψn_fixed m]
      rw [← ContinuousLinearMap.comp_apply, HfTrunc_comp_proj_le d m m n n hmn hmn]
    have hsh_diff : ∑ μ : Fin d,
          ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
              PfTrunc d n n μ).comp
            (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
              PfTrunc d n n μ)) (ψn n - ψn m) =
        shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ -
          shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ := by
      rw [hψn_sh_val n, hψn_sh_val m, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_sub]
      congr 1
      have h1 : PfTrunc d n n μ (ψn m) = PfTrunc d m m μ (ψn m) := by
        conv_lhs => rw [← hψn_fixed m]
        rw [← ContinuousLinearMap.comp_apply, PfTrunc_comp_proj_le d m m n n hmn hmn μ]
      have h2 : fockTruncBallProj d m m (PfTrunc d m m μ (ψn m)) = PfTrunc d m m μ (ψn m) :=
        congrArg (fun L => L (ψn m)) (proj_comp_PfTrunc_self d m m μ)
      have h3 : PfTrunc d n n μ (PfTrunc d m m μ (ψn m)) = PfTrunc d m m μ (PfTrunc d m m μ (ψn m)) := by
        conv_lhs => rw [← h2]
        rw [← ContinuousLinearMap.comp_apply, PfTrunc_comp_proj_le d m m n n hmn hmn μ]
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, h1, h3]
    rw [hHf_diff, hsh_diff] at hsp
    have hsq1 : 0 ≤ (κ ^ 2 * ‖(Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ - (Hf d).toPMap ⟨ψn m, hψn_Hf m⟩‖) ^ 2 :=
      sq_nonneg _
    have hsq2 : 0 ≤ ((c / 2) * ‖shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ -
        shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩‖) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ ‖ψn n - ψn m‖ ^ 2 := sq_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hsp, hsq1, hsq2])
    · exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by linarith only [hsp, hsq2, hsq3])
    · exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by linarith only [hsp, hsq1, hsq3])
  have hψn_cauchy : CauchySeq ψn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hη_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      exact (hdiff_bounds hmn).1.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
    · exact (hdiff_bounds hnm).1.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  have hHf_cauchy : CauchySeq (fun n => (Hf d).toPMap ⟨ψn n, hψn_Hf n⟩) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hη_cauchy (κ ^ 2 * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      have h1 := (hdiff_bounds hmn).2.1.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
      exact (mul_lt_mul_iff_right₀ hκ2).mp h1
    · have h1 := (hdiff_bounds hnm).2.1.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
      exact (mul_lt_mul_iff_right₀ hκ2).mp h1
  have hsh_cauchy : CauchySeq (fun n =>
      shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hη_cauchy ((c / 2) * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hc2 : 0 < c / 2 := by positivity
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      have h1 := (hdiff_bounds hmn).2.2.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
      exact (mul_lt_mul_iff_right₀ hc2).mp h1
    · have h1 := (hdiff_bounds hnm).2.2.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
      exact (mul_lt_mul_iff_right₀ hc2).mp h1
  -- Also `(P_μ - P_{f, μ}) ψ_n` is Cauchy (via `‖(P_μ - P_{f, μ}) (ψ_n - ψ_m)‖² ≤ ‖ψ_n - ψ_m‖ ‖(P - P_f)² (ψ_n - ψ_m)‖`),
  -- hence `P_{f, μ} ψ_n` and `P_f² ψ_n` converge!
  have hshμ_cauchy : ∀ μ : Fin d, CauchySeq (fun n => shiftedPfMap P μ ⟨ψn n, (hψn_PfSq n).1⟩) := fun μ => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hψn_cauchy ε hε
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp hsh_cauchy ε hε
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff_d : shiftedPfMap P μ ⟨ψn m, (hψn_PfSq m).1⟩ - shiftedPfMap P μ ⟨ψn n, (hψn_PfSq n).1⟩ =
        shiftedPfMap P μ (⟨ψn m, (hψn_PfSq m).1⟩ - ⟨ψn n, (hψn_PfSq n).1⟩) :=
      (shiftedPfMap P μ).map_sub _ _ |>.symm
    rw [hdiff_d]
    have hsq_le : ‖shiftedPfMap P μ (⟨ψn m, (hψn_PfSq m).1⟩ - ⟨ψn n, (hψn_PfSq n).1⟩)‖ ^ 2 ≤
        ‖ψn m - ψn n‖ * ‖shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ -
          shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩‖ := by
      let Δ : (shiftedPfSqOp P).domain :=
        ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ -
        ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩
      have h1 : ‖shiftedPfMap P μ ⟨Δ.1, (shiftedPfSqOp_mem_PfSq_domain Δ.2).1⟩‖ ^ 2 ≤
          ∑ ν : Fin d, ‖shiftedPfMap P ν ⟨Δ.1, (shiftedPfSqOp_mem_PfSq_domain Δ.2).1⟩‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun ν : Fin d => ‖shiftedPfMap P ν ⟨Δ.1, (shiftedPfSqOp_mem_PfSq_domain Δ.2).1⟩‖ ^ 2)
          (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
      have h2 : ∑ ν : Fin d, ‖shiftedPfMap P ν ⟨Δ.1, (shiftedPfSqOp_mem_PfSq_domain Δ.2).1⟩‖ ^ 2 =
          (⟪Δ.1, shiftedPfSqOp P Δ⟫_ℂ).re :=
        (shiftedPfSqOp_inner_self P Δ).symm
      have h3 : (⟪Δ.1, shiftedPfSqOp P Δ⟫_ℂ).re ≤
          ‖ψn m - ψn n‖ * ‖shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ -
            shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩‖ := by
        have h3a : (⟪Δ.1, shiftedPfSqOp P Δ⟫_ℂ).re ≤ ‖Δ.1‖ * ‖shiftedPfSqOp P Δ‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have h4 : shiftedPfSqOp P Δ =
            shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ -
              shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ :=
          (shiftedPfSqOp P).map_sub _ _
        exact h3a.trans_eq (by rw [h4]; rfl)
      exact h1.trans (h2.le.trans h3)
    have h1 := hN1 m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h2 := hN2 m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    rw [dist_eq_norm] at h1 h2
    have hprod : ‖ψn m - ψn n‖ * ‖shiftedPfSqOp P ⟨ψn m, mem_shiftedPfSqOp_domain P (hψn_PfSq m)⟩ -
        shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩‖ < ε ^ 2 := by
      rw [sq]; exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq_le.trans_lt hprod)
  -- Pass to limits using completeness + closedness of `H_f`, `P_{f, μ}`, and `P_f²`.
  obtain ⟨ψ, hψ_lim⟩ := cauchySeq_tendsto_of_complete hψn_cauchy
  obtain ⟨yHf, hyHf_lim⟩ := cauchySeq_tendsto_of_complete hHf_cauchy
  obtain ⟨ysh, hysh_lim⟩ := cauchySeq_tendsto_of_complete hsh_cauchy
  have hψn_Pf : ∀ (n : ℕ) (μ : Fin d), ψn n ∈ (Pf d μ).toPMap.domain := fun n μ =>
    (mem_iInf_submodule _ _).mp (hψn_PfSq n).1 μ
  have hPf_exists : ∀ μ : Fin d, ∃ yμ : FockSpace (TransversePhotonSpace d),
      Tendsto (fun n => (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩) atTop (𝓝 yμ) := fun μ => by
    obtain ⟨zμ, hzμ⟩ := cauchySeq_tendsto_of_complete (hshμ_cauchy μ)
    refine ⟨((P μ : ℝ) : ℂ) • ψ - zμ, ?_⟩
    have heq : (fun n => (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩) =
        fun n => ((P μ : ℝ) : ℂ) • ψn n - shiftedPfMap P μ ⟨ψn n, (hψn_PfSq n).1⟩ := by
      funext n; dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]; abel
    rw [heq]
    exact (tendsto_const_nhds.smul hψ_lim).sub hzμ
  choose yPf hyPf_lim using hPf_exists
  have hyPfSq_exists : ∃ yPfSq : FockSpace (TransversePhotonSpace d),
      Tendsto (fun n => (PfSq d).toPMap ⟨ψn n, hψn_PfSq n⟩) atTop (𝓝 yPfSq) := by
    refine ⟨ysh - ((‖P‖ ^ 2 : ℝ) : ℂ) • ψ + (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) • yPf μ), ?_⟩
    have heq : (fun n => (PfSq d).toPMap ⟨ψn n, hψn_PfSq n⟩) = fun n =>
        shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ - ((‖P‖ ^ 2 : ℝ) : ℂ) • ψn n +
        (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩) := by
      funext n
      change (PfSq d).toPMap ⟨ψn n, hψn_PfSq n⟩ =
        (((‖P‖ ^ 2 : ℝ) : ℂ) • ψn n -
          (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩) +
          (PfSq d).toPMap ⟨ψn n, hψn_PfSq n⟩) -
        ((‖P‖ ^ 2 : ℝ) : ℂ) • ψn n +
        (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩)
      abel
    rw [heq]
    exact (hysh_lim.sub (tendsto_const_nhds.smul hψ_lim)).add
      (tendsto_const_nhds.smul (tendsto_finsetSum Finset.univ fun μ _ =>
        tendsto_const_nhds.smul (hyPf_lim μ)))
  obtain ⟨yPfSq, hyPfSq_lim⟩ := hyPfSq_exists
  have hψ_Hf_mem : ∃ h : ψ ∈ (Hf d).toPMap.domain, (Hf d).toPMap ⟨ψ, h⟩ = yHf := by
    have hgr : (ψ, yHf) ∈ ((Hf d).toPMap.graph : Set _) := by
      rw [← (Hf d).isClosed.closure_eq]
      exact mem_closure_of_tendsto (hψ_lim.prodMk_nhds hyHf_lim)
        (Eventually.of_forall fun n => (Hf d).toPMap.mem_graph ⟨ψn n, hψn_Hf n⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    dsimp only at hw1 hw2
    exact ⟨hw1 ▸ w.2, by
      have hsub : (⟨ψ, hw1 ▸ w.2⟩ : (Hf d).toPMap.domain) = w := Subtype.ext hw1.symm
      rw [hsub, hw2]⟩
  obtain ⟨hψ_Hf, hHf_eq⟩ := hψ_Hf_mem
  have hψ_PfSq_mem : ∃ h : ψ ∈ (PfSq d).toPMap.domain, (PfSq d).toPMap ⟨ψ, h⟩ = yPfSq := by
    have hgr : (ψ, yPfSq) ∈ ((PfSq d).toPMap.graph : Set _) := by
      rw [← (PfSq d).isClosed.closure_eq]
      exact mem_closure_of_tendsto (hψ_lim.prodMk_nhds hyPfSq_lim)
        (Eventually.of_forall fun n => (PfSq d).toPMap.mem_graph ⟨ψn n, hψn_PfSq n⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    dsimp only at hw1 hw2
    exact ⟨hw1 ▸ w.2, by
      have hsub : (⟨ψ, hw1 ▸ w.2⟩ : (PfSq d).toPMap.domain) = w := Subtype.ext hw1.symm
      rw [hsub, hw2]⟩
  obtain ⟨hψ_PfSq, hPfSq_eq⟩ := hψ_PfSq_mem
  have hψ_Pf : ∀ μ : Fin d, ψ ∈ (Pf d μ).toPMap.domain := fun μ =>
    (mem_iInf_submodule _ _).mp hψ_PfSq.1 μ
  have hPf_lim : ∀ μ : Fin d, Tendsto (fun n => (Pf d μ).toPMap ⟨ψn n, hψn_Pf n μ⟩) atTop
      (𝓝 ((Pf d μ).toPMap ⟨ψ, hψ_Pf μ⟩)) := fun μ => by
    have hgr : (ψ, yPf μ) ∈ ((Pf d μ).toPMap.graph : Set _) := by
      rw [← (Pf d μ).isClosed.closure_eq]
      exact mem_closure_of_tendsto (hψ_lim.prodMk_nhds (hyPf_lim μ))
        (Eventually.of_forall fun n => (Pf d μ).toPMap.mem_graph ⟨ψn n, hψn_Pf n μ⟩)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    dsimp only at hw1 hw2
    have hsub : (⟨ψ, hψ_Pf μ⟩ : (Pf d μ).toPMap.domain) = w := Subtype.ext hw1.symm
    have hyeq : (Pf d μ).toPMap ⟨ψ, hψ_Pf μ⟩ = yPf μ := by rw [hsub, hw2]
    rw [hyeq]
    exact hyPf_lim μ
  have hysh_eq : shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hψ_PfSq⟩ = ysh := by
    have hlim_sh : Tendsto (fun n => shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩) atTop
        (𝓝 (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hψ_PfSq⟩)) := by
      change Tendsto (fun n => ((‖P‖ ^ 2 : ℝ) : ℂ) • ψn n -
          (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψn n, (mem_iInf_submodule _ _).mp (hψn_PfSq n).1 μ⟩) +
          (PfSq d).toPMap ⟨ψn n, hψn_PfSq n⟩) atTop
        (𝓝 (((‖P‖ ^ 2 : ℝ) : ℂ) • ψ -
          (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hψ_PfSq.1 μ⟩) +
          (PfSq d).toPMap ⟨ψ, hψ_PfSq⟩))
      rw [hPfSq_eq]
      exact (((hψ_lim.const_smul _).sub
        ((tendsto_finsetSum Finset.univ fun μ _ => (hPf_lim μ).const_smul _).const_smul _)).add
        hyPfSq_lim)
    exact tendsto_nhds_unique hlim_sh hysh_lim
  refine ⟨⟨ψ, hψ_Hf, hψ_PfSq⟩, ?_⟩
  change (((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ, hψ_Hf⟩ +
      ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hψ_PfSq⟩) -
      ((-1 : ℝ) : ℂ) • ψ = η
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
    hHf_eq, hysh_eq]
  have hsum_lim : Tendsto (fun n => ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ + ψn n) atTop
      (𝓝 (((κ ^ 2 : ℝ) : ℂ) • yHf + ((c / 2 : ℝ) : ℂ) • ysh + ψ)) :=
    ((hyHf_lim.const_smul _).add (hysh_lim.const_smul _)).add hψ_lim
  have hsum_eq : ∀ n, ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψn n, hψn_Hf n⟩ +
      ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψn n, mem_shiftedPfSqOp_domain P (hψn_PfSq n)⟩ + ψn n =
      fockTruncBallProj d n n η := fun n => by
    rw [hψn_Hf_val n, hψn_sh_val n]
    simpa [fiberFreeTruncOp] using hψn_eq n
  exact tendsto_nhds_unique (hsum_lim.congr hsum_eq) (fockTruncBallProj_diag_tendsto η)

/-- Free fiber self-adjoint operator `H_0(P) = κ² H_f + (c/2) (P - P_f)²` on
`D(H_f) ∩ D(P_f²)`. -/
def fiberFreeOp {d : ℕ} (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) where
  toPMap := fiberFreeSumOp c κ P
  isSelfAdjoint := fiberFreeSumOp_isSelfAdjoint hc hκ P

lemma fiberFreeOp_mem_Hf {d : ℕ} {c κ : ℝ} {hc : 0 < c} {hκ : 0 < κ} {P : Vec d}
    {ψ : FockSpace (TransversePhotonSpace d)} (h : ψ ∈ (fiberFreeOp c κ hc hκ P).toPMap.domain) :
    ψ ∈ (Hf d).toPMap.domain := h.1

lemma fiberFreeOp_mem_PfSq {d : ℕ} {c κ : ℝ} {hc : 0 < c} {hκ : 0 < κ} {P : Vec d}
    {ψ : FockSpace (TransversePhotonSpace d)} (h : ψ ∈ (fiberFreeOp c κ hc hκ P).toPMap.domain) :
    ψ ∈ (PfSq d).toPMap.domain := h.2

lemma mem_fiberFreeOp_domain {d : ℕ} {c κ : ℝ} {hc : 0 < c} {hκ : 0 < κ} {P : Vec d}
    {ψ : FockSpace (TransversePhotonSpace d)}
    (h1 : ψ ∈ (Hf d).toPMap.domain) (h2 : ψ ∈ (PfSq d).toPMap.domain) :
    ψ ∈ (fiberFreeOp c κ hc hκ P).toPMap.domain := ⟨h1, h2⟩

/-- `P`-uniform operator splitting on `D(H_f) ∩ D(P_f²)`:
`(κ² ‖H_f ψ‖)² + ((c/2) ‖(P - P_f)² ψ‖)² ≤ ‖fiberFreeOp c κ hc hκ P ψ‖²`. -/
theorem fiberFreeOp_split_sq_le {d : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (ψ : (fiberFreeOp c κ hc hκ P).toPMap.domain) :
    (κ ^ 2 * ‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖) ^ 2 +
      ((c / 2) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) ^ 2 ≤
      ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ ^ 2 := by
  have hL : Tendsto (fun n => (κ ^ 2 * ‖HfTrunc d n n ψ.1‖) ^ 2 +
        ((c / 2) * ‖shiftedPfSqOp P ⟨fockTruncBallProj d n n ψ.1,
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n ψ.1).1⟩‖) ^ 2) atTop
      (𝓝 ((κ ^ 2 * ‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖) ^ 2 +
        ((c / 2) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) ^ 2)) := by
    have h1 : Tendsto (fun n => HfTrunc d n n ψ.1) atTop
        (𝓝 ((Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩)) :=
      (fockTruncBallProj_diag_tendsto ((Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩)).congr
        fun n => fockTruncBallProj_Hf_comm d n n ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩
    have h2 : Tendsto (fun n => shiftedPfSqOp P ⟨fockTruncBallProj d n n ψ.1,
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n ψ.1).1⟩) atTop
        (𝓝 (shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩)) :=
      (fockTruncBallProj_diag_tendsto
          (shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩)).congr
        fun n => fockTruncBallProj_shiftedPfSqOp_comm P n n
          ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩
    exact ((tendsto_const_nhds.mul h1.norm).pow 2).add ((tendsto_const_nhds.mul h2.norm).pow 2)
  have hR : Tendsto (fun n => ‖fiberFreeTruncOp c κ P n (fockTruncBallProj d n n ψ.1)‖ ^ 2) atTop
      (𝓝 (‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ ^ 2)) := by
    have heq : ∀ n, fiberFreeTruncOp c κ P n (fockTruncBallProj d n n ψ.1) =
        fockTruncBallProj d n n ((fiberFreeOp c κ hc hκ P).toPMap ψ) := fun n => by
      have h1 : HfTrunc d n n (fockTruncBallProj d n n ψ.1) =
          fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩) := by
        rw [← ContinuousLinearMap.comp_apply, HfTrunc_comp_proj_self d n n,
          fockTruncBallProj_Hf_comm d n n ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩]
      have h2 := shiftedPfSqOp_fockTruncBallProj P n n ψ.1
      have h3 := fockTruncBallProj_shiftedPfSqOp_comm P n n
        ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩
      dsimp only [fiberFreeTruncOp]
      simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply]
      change ((κ ^ 2 : ℝ) : ℂ) • HfTrunc d n n (fockTruncBallProj d n n ψ.1) +
          ((c / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
            ((((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
                PfTrunc d n n μ).comp
              (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
                PfTrunc d n n μ))
              (fockTruncBallProj d n n ψ.1) =
        fockTruncBallProj d n n (((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩ +
          ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩)
      rw [map_add, map_smul, map_smul, h1, h3, h2]
    simp_rw [heq]
    exact (fockTruncBallProj_diag_tendsto _).norm.pow 2
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => ?_)
  dsimp only
  have h1 := (fiberFreeTruncOp_split_ineq hc (κ := κ) P n (fockTruncBallProj d n n ψ.1)).1
  have hHf_eq : HfTrunc d n n (fockTruncBallProj d n n ψ.1) = HfTrunc d n n ψ.1 :=
    congrArg (fun L => L ψ.1) (HfTrunc_comp_proj_self d n n)
  rw [hHf_eq, ← shiftedPfSqOp_fockTruncBallProj P n n ψ.1] at h1
  exact h1

lemma norm_Hf_le_fiberFreeOp {d : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (ψ : (fiberFreeOp c κ hc hκ P).toPMap.domain) :
    κ ^ 2 * ‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ ≤
      ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ := by
  have h := fiberFreeOp_split_sq_le hc hκ P ψ
  have hnn : 0 ≤ ((c / 2) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) ^ 2 :=
    sq_nonneg _
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by linarith only [h, hnn])

lemma norm_shiftedPfSq_le_fiberFreeOp {d : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (ψ : (fiberFreeOp c κ hc hκ P).toPMap.domain) :
    (c / 2) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖ ≤
      ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ := by
  have h := fiberFreeOp_split_sq_le hc hκ P ψ
  have hnn : 0 ≤ (κ ^ 2 * ‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖) ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by linarith only [h, hnn])

lemma fiberFreeOp_hasCore_ballCore {d : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberFreeOp c κ hc hκ P).toPMap.HasCore (ballCore d) := by
  have hle : ballCore d ≤ (fiberFreeOp c κ hc hκ P).toPMap.domain :=
    fun _ h => mem_fiberFreeOp_domain (ballCore_le_Hf_domain d h) (ballCore_le_PfSq_domain d h)
  have hcl : ((fiberFreeOp c κ hc hκ P).toPMap.domRestrict (ballCore d)).IsClosable :=
    (fiberFreeOp c κ hc hκ P).isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨hle, le_antisymm ?_ ?_⟩
  · have h1 := (fiberFreeOp c κ hc hκ P).isClosed.isClosable.closure_mono
      (LinearPMap.domRestrict_le : (fiberFreeOp c κ hc hκ P).toPMap.domRestrict (ballCore d) ≤
        (fiberFreeOp c κ hc hκ P).toPMap)
    have hcl_eq : (fiberFreeOp c κ hc hκ P).toPMap.closure = (fiberFreeOp c κ hc hκ P).toPMap :=
      LinearPMap.eq_of_eq_graph
        ((fiberFreeOp c κ hc hκ P).isClosed.isClosable.graph_closure_eq_closure_graph.symm.trans
          (fiberFreeOp c κ hc hκ P).isClosed.submodule_topologicalClosure_eq)
    rwa [hcl_eq] at h1
  · apply LinearPMap.le_of_le_graph
    rintro ⟨x, y⟩ hxy
    rw [LinearPMap.mem_graph_iff] at hxy
    obtain ⟨ψ, rfl, rfl⟩ := hxy
    rw [← hcl.graph_closure_eq_closure_graph]
    obtain ⟨u, hu, hu_lim, hHf_lim, hPf_lim, hPfSq_lim⟩ :=
      exists_seq_ballCore_tendsto_Hf_PfSq (fiberFreeOp_mem_Hf ψ.2) (fiberFreeOp_mem_PfSq ψ.2)
    have hsh_lim : Tendsto (fun n => shiftedPfSqOp P ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩) atTop
        (𝓝 (shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩)) := by
      change Tendsto (fun n => ((‖P‖ ^ 2 : ℝ) : ℂ) • u n -
          (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩) +
          (PfSq d).toPMap ⟨u n, ballCore_le_PfSq_domain d (hu n)⟩) atTop _
      have hPf_lim' : ∀ μ : Fin d, Tendsto (fun n =>
          (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩)
          atTop (𝓝 ((Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (fiberFreeOp_mem_PfSq ψ.2).1 μ⟩)) := fun μ =>
        (hPf_lim μ).congr fun n => congrArg (Pf d μ).toPMap (Subtype.ext rfl)
      exact (((hu_lim.const_smul _).sub
        ((tendsto_finsetSum Finset.univ fun μ _ => (hPf_lim' μ).const_smul _).const_smul _)).add
        hPfSq_lim)
    have hH0_lim : Tendsto (fun n => (fiberFreeOp c κ hc hκ P).toPMap ⟨u n, hle (hu n)⟩) atTop
        (𝓝 ((fiberFreeOp c κ hc hκ P).toPMap ψ)) := by
      have heq_n : ∀ n, (fiberFreeOp c κ hc hκ P).toPMap ⟨u n, hle (hu n)⟩ =
          ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ +
          ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩ := fun n =>
        congrArg₂ (· + ·)
          (congrArg (((κ ^ 2 : ℝ) : ℂ) • ·) (congrArg (Hf d).toPMap (Subtype.ext rfl)))
          (congrArg (((c / 2 : ℝ) : ℂ) • ·) (congrArg (shiftedPfSqOp P) (Subtype.ext rfl)))
      simp_rw [heq_n]
      exact (hHf_lim.const_smul _).add (hsh_lim.const_smul _)
    exact mem_closure_of_tendsto (hu_lim.prodMk_nhds hH0_lim) (Eventually.of_forall fun n => by
      change (u n, (fiberFreeOp c κ hc hκ P).toPMap ⟨u n, hle (hu n)⟩) ∈
        ((fiberFreeOp c κ hc hκ P).toPMap.domRestrict (ballCore d)).graph
      rw [LinearPMap.mem_graph_iff]
      exact ⟨⟨u n, hu n, hle (hu n)⟩, rfl, rfl⟩)

/-- **Cross-term form bound on `D(H_f) ∩ D(P_f²)`**:
for EVERY `ψ ∈ D(H_f) ∩ D(P_f²)` and `P : Vec d`, `(P_μ - P_{f, μ}) ψ ∈ Q(H_f)` with the
`P`-uniform bound `q_{H_f}[(P_μ - P_{f, μ}) ψ] ≤ ‖(P - P_f)² ψ‖ · ‖H_f ψ‖`. -/
theorem shiftedPf_mem_Hf_form_and_bound {d : ℕ} (P : Vec d) (μ : Fin d)
    {ψ : FockSpace (TransversePhotonSpace d)}
    (hHf : ψ ∈ (Hf d).toPMap.domain) (hPfSq : ψ ∈ (PfSq d).toPMap.domain) :
    ∃ hq : shiftedPfMap P μ ⟨ψ, hPfSq.1⟩ ∈ ((Hf d).form (Hf_bddBelow d)).domain,
      ((Hf d).form (Hf_bddBelow d)).eval ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq⟩ ≤
        ‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ * ‖(Hf d).toPMap ⟨ψ, hHf⟩‖ := by
  let qHf := (Hf d).form (Hf_bddBelow d)
  let hγ := Hf_form_isCoerciveShift_one d
  have : CompleteSpace (SemiboundedForm.FormSpace qHf 1 hγ) :=
    ((Hf d).form_isClosed (Hf_bddBelow d)).completeSpace hγ
  let w : ℕ → FockSpace (TransversePhotonSpace d) := fun n =>
    fockTruncBallProj d n n (shiftedPfMap P μ ⟨ψ, hPfSq.1⟩)
  have hw_Hf : ∀ n, w n ∈ (Hf d).toPMap.domain := fun n => (Hf_fockTruncBallProj d n n _).1
  have hw_q : ∀ n, w n ∈ qHf.domain := fun n =>
    ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hw_Hf n)
  let wf : ℕ → SemiboundedForm.FormSpace qHf 1 hγ := fun n => ⟨⟨w n, hw_q n⟩⟩
  have hw_eq_Q : ∀ n, w n = (((P μ : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) - PfTrunc d n n μ)
      (fockTruncBallProj d n n ψ) := fun n => by
    dsimp only [w, shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sub, map_smul, fockTruncBallProj_Pf_comm d n n μ ⟨ψ, (mem_iInf_submodule _ _).mp hPfSq.1 μ⟩]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    congr 1
    exact (congrArg (fun L => L ψ) (PfTrunc_comp_proj_self d n n μ)).symm
  -- Key truncated cross-term bound for any `u` fixed by `Π_{n, n}`:
  -- `Re ⟪Q_{n, μ} u, H_n (Q_{n, μ} u)⟫ ≤ ‖(P - P_f)_n² u‖ · ‖H_n u‖`.
  have htrunc_cross : ∀ (n : ℕ) (u : FockSpace (TransversePhotonSpace d)),
      fockTruncBallProj d n n u = u →
      (⟪(((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
          PfTrunc d n n μ) u,
        HfTrunc d n n ((((P μ : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
          PfTrunc d n n μ) u)⟫_ℂ).re ≤
      ‖shiftedPfSqOp P ⟨fockTruncBallProj d n n u,
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n u).1⟩‖ *
        ‖HfTrunc d n n u‖ := fun n u hu_fix => by
    let Q : Fin d → FockSpace (TransversePhotonSpace d) →L[ℂ] FockSpace (TransversePhotonSpace d) :=
      fun ν => ((P ν : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
        PfTrunc d n n ν
    have hQ_sa : ∀ ν, ContinuousLinearMap.adjoint (Q ν) = Q ν := fun ν => by
      rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 1
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show ContinuousLinearMap.adjoint (PfTrunc d n n ν) = PfTrunc d n n ν from
          PfTrunc_isSelfAdjoint d n n ν]
    have hQ_comm : ∀ ν, (Q ν).comp (HfTrunc d n n) = (HfTrunc d n n).comp (Q ν) := fun ν => by
      ext1 x
      simp only [Q, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul]
      congr 1
      exact (congrArg (fun L => L x) (HfTrunc_PfTrunc_comm d n n ν)).symm
    have h1 : (⟪Q μ u, HfTrunc d n n (Q μ u)⟫_ℂ).re ≤
        ∑ ν : Fin d, (⟪Q ν u, HfTrunc d n n (Q ν u)⟫_ℂ).re :=
      Finset.single_le_sum (fun ν _ => HfTrunc_nonneg d n n (Q ν u)) (Finset.mem_univ μ)
    have h2 : ∑ ν : Fin d, (⟪Q ν u, HfTrunc d n n (Q ν u)⟫_ℂ).re =
        (⟪∑ ν : Fin d, Q ν (Q ν u), HfTrunc d n n u⟫_ℂ).re := by
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hcomm := congrArg (fun L => L u) (hQ_comm ν)
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [← hcomm, ← ContinuousLinearMap.adjoint_inner_left, hQ_sa ν]
    have h3 : ∑ ν : Fin d, Q ν (Q ν u) =
        shiftedPfSqOp P ⟨fockTruncBallProj d n n u,
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n u).1⟩ := by
      rw [shiftedPfSqOp_fockTruncBallProj P n n u, hu_fix]
      rfl
    refine h1.trans (h2.le.trans ?_)
    rw [h3]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  -- Compute `qHf.eval (wf n - wf m)` for `m ≤ n`.
  have hdiff_eval : ∀ {m n : ℕ}, m ≤ n →
      qHf.eval (wf n - wf m).val ≤
        ‖fockTruncBallProj d n n (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩) -
          fockTruncBallProj d m m (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩)‖ *
        ‖fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩) -
          fockTruncBallProj d m m ((Hf d).toPMap ⟨ψ, hHf⟩)‖ := fun {m n} hmn => by
    let Δ := fockTruncBallProj d n n ψ - fockTruncBallProj d m m ψ
    have hΔ_fix : fockTruncBallProj d n n Δ = Δ := by
      dsimp only [Δ]; rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        fockTruncBallProj_comp_self, fockTruncBallProj_comp_min, min_eq_right hmn]
    have hw_sub : w n - w m =
        (((P μ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (FockSpace (TransversePhotonSpace d)) -
          PfTrunc d n n μ) Δ := by
      rw [hw_eq_Q n, hw_eq_Q m]
      dsimp only [Δ]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub]
      have h1 : PfTrunc d n n μ (fockTruncBallProj d m m ψ) = PfTrunc d m m μ (fockTruncBallProj d m m ψ) := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          PfTrunc_comp_proj_le d m m n n hmn hmn μ, PfTrunc_comp_proj_self d m m μ]
      rw [h1]
    have hw_sub_fix : fockTruncBallProj d n n (w n - w m) = w n - w m := by
      dsimp only [w]; rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        fockTruncBallProj_comp_self, fockTruncBallProj_comp_min, min_eq_right hmn]
    have hmem_sub : w n - w m ∈ (Hf d).toPMap.domain := Submodule.sub_mem _ (hw_Hf n) (hw_Hf m)
    have hev_sub : qHf.eval (wf n - wf m).val =
        (⟪w n - w m, HfTrunc d n n (w n - w m)⟫_ℂ).re := by
      have hsub1 : (wf n - wf m).val =
          ⟨w n - w m, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain hmem_sub⟩ :=
        Subtype.ext rfl
      rw [hsub1, (Hf d).form_eval_domain (Hf_bddBelow d) ⟨w n - w m, hmem_sub⟩]
      obtain ⟨h1, h2⟩ := Hf_fockTruncBallProj d n n (w n - w m)
      have hsub2 : (⟨w n - w m, hmem_sub⟩ : (Hf d).toPMap.domain) =
          ⟨fockTruncBallProj d n n (w n - w m), h1⟩ := Subtype.ext hw_sub_fix.symm
      rw [hsub2, h2]
      exact congrArg (fun z => (⟪z, HfTrunc d n n (w n - w m)⟫_ℂ).re) hw_sub_fix
    rw [hev_sub, hw_sub]
    have hbd := htrunc_cross n Δ hΔ_fix
    have hΔ_Hf : HfTrunc d n n Δ =
        fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩) -
        fockTruncBallProj d m m ((Hf d).toPMap ⟨ψ, hHf⟩) := by
      dsimp only [Δ]
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        HfTrunc_comp_proj_self, HfTrunc_comp_proj_le d m m n n hmn hmn,
        fockTruncBallProj_Hf_comm d n n ⟨ψ, hHf⟩, fockTruncBallProj_Hf_comm d m m ⟨ψ, hHf⟩]
    have hΔ_sh : shiftedPfSqOp P ⟨fockTruncBallProj d n n Δ,
          mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n Δ).1⟩ =
        fockTruncBallProj d n n (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩) -
        fockTruncBallProj d m m (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩) := by
      rw [fockTruncBallProj_shiftedPfSqOp_comm P n n ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩,
        fockTruncBallProj_shiftedPfSqOp_comm P m m ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩]
      have hsub : (⟨fockTruncBallProj d n n Δ,
            mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n Δ).1⟩ : (shiftedPfSqOp P).domain) =
          ⟨fockTruncBallProj d n n ψ, mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n ψ).1⟩ -
          ⟨fockTruncBallProj d m m ψ, mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d m m ψ).1⟩ :=
        Subtype.ext hΔ_fix
      rw [hsub, (shiftedPfSqOp P).map_sub]
    rwa [hΔ_Hf, hΔ_sh] at hbd
  -- Deduce `CauchySeq wf` in `FormSpace qHf 1`.
  have hwf_cauchy : CauchySeq wf := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := (fockTruncBallProj_diag_tendsto (shiftedPfMap P μ ⟨ψ, hPfSq.1⟩)).cauchySeq
    have hc2 := (fockTruncBallProj_diag_tendsto
      (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩)).cauchySeq
    have hc3 := (fockTruncBallProj_diag_tendsto ((Hf d).toPMap ⟨ψ, hHf⟩)).cauchySeq
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hc1 (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp hc2 (ε / 2) (by positivity)
    obtain ⟨N3, hN3⟩ := Metric.cauchySeq_iff.mp hc3 (ε / 2) (by positivity)
    refine ⟨max N1 (max N2 N3), fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖wf m - wf n‖ ^ 2 < ε ^ 2 := by
      have hnorm_sym : ‖wf m - wf n‖ ^ 2 =
          qHf.eval (wf m - wf n).val + 1 * ‖w m - w n‖ ^ 2 :=
        SemiboundedForm.FormSpace.norm_sq_eq (wf m - wf n)
      have h1 : ‖w m - w n‖ < ε / 2 := by
        have h := hN1 m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
        simpa [dist_eq_norm, w] using h
      have h2 : ‖fockTruncBallProj d m m (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩) -
          fockTruncBallProj d n n (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩)‖ < ε / 2 := by
        have h := hN2 m (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
          n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
        simpa [dist_eq_norm] using h
      have h3 : ‖fockTruncBallProj d m m ((Hf d).toPMap ⟨ψ, hHf⟩) -
          fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩)‖ < ε / 2 := by
        have h := hN3 m (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
          n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
        simpa [dist_eq_norm] using h
      have hq_lt : qHf.eval (wf m - wf n).val < (ε / 2) * (ε / 2) := by
        rcases le_total m n with hmn | hnm
        · have hsym_ev : qHf.eval (wf m - wf n).val = qHf.eval (wf n - wf m).val := by
            have hneg : (wf m - wf n).val = -(wf n - wf m).val := by
              apply Subtype.ext; change w m - w n = -(w n - w m); abel
            rw [hneg]; simp [SemiboundedForm.eval]
          rw [hsym_ev]
          refine (hdiff_eval hmn).trans_lt ?_
          rw [norm_sub_rev (fockTruncBallProj d n n _), norm_sub_rev (fockTruncBallProj d n n _)]
          exact mul_lt_mul'' h2 h3 (norm_nonneg _) (norm_nonneg _)
        · exact (hdiff_eval hnm).trans_lt (mul_lt_mul'' h2 h3 (norm_nonneg _) (norm_nonneg _))
      rw [hnorm_sym, one_mul]
      have h1sq : ‖w m - w n‖ ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      nlinarith only [hq_lt, h1sq, hε]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hwf_cauchy
  have hz_fock : Tendsto w atTop (𝓝 (z.val : FockSpace (TransversePhotonSpace d))) :=
    (SemiboundedForm.FormSpace.toHilbert qHf 1 hγ).continuous.tendsto z |>.comp hz_lim
  have hz_eq : (z.val : FockSpace (TransversePhotonSpace d)) = shiftedPfMap P μ ⟨ψ, hPfSq.1⟩ :=
    tendsto_nhds_unique hz_fock (fockTruncBallProj_diag_tendsto _)
  have hq_mem : shiftedPfMap P μ ⟨ψ, hPfSq.1⟩ ∈ qHf.domain := hz_eq ▸ z.val.2
  refine ⟨hq_mem, ?_⟩
  have hq_tend : Tendsto (fun n => qHf.eval (wf n).val) atTop
      (𝓝 (qHf.eval ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq_mem⟩)) := by
    have hnorm_t : Tendsto (fun n => ‖wf n‖ ^ 2 - ‖w n‖ ^ 2) atTop
        (𝓝 (‖z‖ ^ 2 - ‖(z.val : FockSpace (TransversePhotonSpace d))‖ ^ 2)) :=
      (hz_lim.norm.pow 2).sub (hz_fock.norm.pow 2)
    have heq_n : ∀ n, ‖wf n‖ ^ 2 - ‖w n‖ ^ 2 = qHf.eval (wf n).val := fun n => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]; ring
    have heq_z : ‖z‖ ^ 2 - ‖(z.val : FockSpace (TransversePhotonSpace d))‖ ^ 2 =
        qHf.eval ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq_mem⟩ := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
      have hsub : z.val = ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq_mem⟩ := Subtype.ext hz_eq
      rw [hsub]; ring
    simpa only [heq_n, heq_z] using hnorm_t
  have hR_tend : Tendsto (fun n =>
        ‖fockTruncBallProj d n n (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩)‖ *
        ‖fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩)‖) atTop
      (𝓝 (‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ * ‖(Hf d).toPMap ⟨ψ, hHf⟩‖)) :=
    (fockTruncBallProj_diag_tendsto _).norm.mul (fockTruncBallProj_diag_tendsto _).norm
  refine le_of_tendsto_of_tendsto hq_tend hR_tend (Eventually.of_forall fun n => ?_)
  dsimp only
  have hsub1 : (wf n).val =
      ⟨w n, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain (hw_Hf n)⟩ :=
    Subtype.ext rfl
  rw [hsub1, (Hf d).form_eval_domain (Hf_bddBelow d) ⟨w n, hw_Hf n⟩]
  have hw_fix : fockTruncBallProj d n n (w n) = w n :=
    congrArg (fun L => L (shiftedPfMap P μ ⟨ψ, hPfSq.1⟩)) (fockTruncBallProj_comp_self d n n)
  obtain ⟨h1, h2⟩ := Hf_fockTruncBallProj d n n (w n)
  have hsub2 : (⟨w n, hw_Hf n⟩ : (Hf d).toPMap.domain) =
      ⟨fockTruncBallProj d n n (w n), h1⟩ := Subtype.ext hw_fix.symm
  rw [hsub2, h2]
  have hinner_fix : (⟪fockTruncBallProj d n n (w n), HfTrunc d n n (w n)⟫_ℂ).re =
      (⟪w n, HfTrunc d n n (w n)⟫_ℂ).re :=
    congrArg (fun z => (⟪z, HfTrunc d n n (w n)⟫_ℂ).re) hw_fix
  rw [hinner_fix, hw_eq_Q n]
  have hbd := htrunc_cross n (fockTruncBallProj d n n ψ)
    (congrArg (fun L => L ψ) (fockTruncBallProj_comp_self d n n))
  have hHf_n : HfTrunc d n n (fockTruncBallProj d n n ψ) =
      fockTruncBallProj d n n ((Hf d).toPMap ⟨ψ, hHf⟩) := by
    rw [← ContinuousLinearMap.comp_apply, HfTrunc_comp_proj_self d n n,
      fockTruncBallProj_Hf_comm d n n ⟨ψ, hHf⟩]
  have hsh_n : shiftedPfSqOp P ⟨fockTruncBallProj d n n (fockTruncBallProj d n n ψ),
        mem_shiftedPfSqOp_domain P (PfSq_fockTruncBallProj d n n (fockTruncBallProj d n n ψ)).1⟩ =
      fockTruncBallProj d n n (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩) := by
    rw [fockTruncBallProj_shiftedPfSqOp_comm P n n ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩]
    exact congrArg (shiftedPfSqOp P) (Subtype.ext (congrArg (fun L => L ψ) (fockTruncBallProj_comp_self d n n)))
  rwa [hHf_n, hsh_n] at hbd

/-- `P`-uniform `ε`-relative bound for the cross-term operator `A_μ(0) (P_μ - P_{f, μ})` on
`D(H_f) ∩ D(P_f²)`: for every `ε > 0`, there exists `C_ε ≥ 0` (independent of `P`) such that
`‖A_μ(0) ((P_μ - P_{f, μ}) ψ)‖ ≤ ε ‖(P - P_f)² ψ‖ + C_ε (‖H_f ψ‖ + ‖ψ‖)`. -/
theorem norm_fieldOp_shiftedPf_eps_bound {d : ℕ} (data : CouplingData d) (μ : Fin d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : Vec d) {ψ : FockSpace (TransversePhotonSpace d)}
        (hHf : ψ ∈ (Hf d).toPMap.domain) (hPfSq : ψ ∈ (PfSq d).toPMap.domain),
        ‖fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩‖ ≤
          ε * ‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ +
          C * (‖(Hf d).toPMap ⟨ψ, hHf⟩‖ + ‖ψ‖) := by
  let c0 : ℝ := ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let u0 : ℝ := ‖couplingVec data 0 μ‖ ^ 2
  let C : ℝ := Real.sqrt (8 * c0 ^ 2 / ε ^ 2 + 2 * u0 ^ 2 / ε ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun P ψ hHf hPfSq => ?_⟩
  obtain ⟨hq, hq_le⟩ := shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq
  have hA := norm_fieldOp_couplingVec_sq_le_Hf_form data 0 μ ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq⟩
  have hsh_sq : ‖shiftedPfMap P μ ⟨ψ, hPfSq.1⟩‖ ^ 2 ≤
      ‖ψ‖ * ‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ := by
    have h1 : ‖shiftedPfMap P μ ⟨ψ, hPfSq.1⟩‖ ^ 2 ≤
        ∑ ν : Fin d, ‖shiftedPfMap P ν ⟨ψ, hPfSq.1⟩‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun ν : Fin d => ‖shiftedPfMap P ν ⟨ψ, hPfSq.1⟩‖ ^ 2)
        (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
    have h2 : ∑ ν : Fin d, ‖shiftedPfMap P ν ⟨ψ, hPfSq.1⟩‖ ^ 2 =
        (⟪ψ, shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩⟫_ℂ).re :=
      (shiftedPfSqOp_inner_self P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩).symm
    exact h1.trans (h2.le.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))
  -- Pure real-algebra reduction: no `FockSpace` terms in `nlinarith`.
  have halg : ∀ {a S H n : ℝ}, 0 ≤ a → 0 ≤ S → 0 ≤ H → 0 ≤ n →
      a ^ 2 ≤ 4 * c0 * (S * H) + 2 * u0 * (n * S) →
      a ≤ ε * S + C * (H + n) := fun {a S H n} ha hS hH hn hraw => by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hc0 : 0 ≤ c0 := sq_nonneg _
    have hu0 : 0 ≤ u0 := sq_nonneg _
    have h1 : 4 * c0 * (S * H) ≤ (1 / 2) * ε ^ 2 * S ^ 2 + (8 * c0 ^ 2 / ε ^ 2) * H ^ 2 := by
      have hsq : 0 ≤ (ε * S / Real.sqrt 2 - 2 * Real.sqrt 2 * c0 * H / ε) ^ 2 := sq_nonneg _
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hexp : (ε * S / Real.sqrt 2 - 2 * Real.sqrt 2 * c0 * H / ε) ^ 2 =
          (1 / 2) * ε ^ 2 * S ^ 2 + (8 * c0 ^ 2 / ε ^ 2) * H ^ 2 - 4 * c0 * (S * H) := by
        field_simp [hε.ne', hr2]; rw [hsq2]; ring
      linarith
    have h2 : 2 * u0 * (n * S) ≤ (1 / 2) * ε ^ 2 * S ^ 2 + (2 * u0 ^ 2 / ε ^ 2) * n ^ 2 := by
      have hsq : 0 ≤ (ε * S / Real.sqrt 2 - Real.sqrt 2 * u0 * n / ε) ^ 2 := sq_nonneg _
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hexp : (ε * S / Real.sqrt 2 - Real.sqrt 2 * u0 * n / ε) ^ 2 =
          (1 / 2) * ε ^ 2 * S ^ 2 + (2 * u0 ^ 2 / ε ^ 2) * n ^ 2 - 2 * u0 * (n * S) := by
        field_simp [hε.ne', hr2]; rw [hsq2]; ring
      linarith
    have hC2 : C ^ 2 = 8 * c0 ^ 2 / ε ^ 2 + 2 * u0 ^ 2 / ε ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsq_le : a ^ 2 ≤ (ε * S + C * (H + n)) ^ 2 := by
      have h3 : (8 * c0 ^ 2 / ε ^ 2) * H ^ 2 + (2 * u0 ^ 2 / ε ^ 2) * n ^ 2 ≤
          C ^ 2 * (H + n) ^ 2 := by
        rw [hC2]
        have hHle : H ^ 2 ≤ (H + n) ^ 2 := by nlinarith
        have hnle : n ^ 2 ≤ (H + n) ^ 2 := by nlinarith
        have ha1 : 0 ≤ 8 * c0 ^ 2 / ε ^ 2 := by positivity
        have ha2 : 0 ≤ 2 * u0 ^ 2 / ε ^ 2 := by positivity
        nlinarith
      have hcross : 0 ≤ 2 * (ε * S) * (C * (H + n)) := by
        have hCnn : 0 ≤ C := Real.sqrt_nonneg _
        positivity
      nlinarith
    have hRnn : 0 ≤ ε * S + C * (H + n) := by
      have hCnn : 0 ≤ C := Real.sqrt_nonneg _
      positivity
    nlinarith
  have hraw : ‖fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ hq⟩‖ ^ 2 ≤
      4 * c0 * (‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ * ‖(Hf d).toPMap ⟨ψ, hHf⟩‖) +
      2 * u0 * (‖ψ‖ * ‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖) := by
    have h1 := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 4 * c0)
    have h2 := mul_le_mul_of_nonneg_left hsh_sq (by positivity : 0 ≤ 2 * u0)
    have hA' : ‖fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ hq⟩‖ ^ 2 ≤
        4 * c0 * ((Hf d).form (Hf_bddBelow d)).eval ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩, hq⟩ +
        2 * u0 * ‖shiftedPfMap P μ ⟨ψ, hPfSq.1⟩‖ ^ 2 := hA
    linarith only [hA', h1, h2]
  exact halg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hraw

end FreeFiberOp

/-! ### 3. Fiber Hamiltonian `H(P) = (c/2) (P - P_f - e A(0))² + κ² H_f` -/

section FiberHamiltonian

private lemma inner_self_re_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma fieldOp_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} (h : f = g) {ψ φ : FockSpace ℌ} (hψ : ψ = φ)
    (h1 : ψ ∈ createDomain f) (h2 : φ ∈ createDomain g) :
    fieldOp f ⟨ψ, h1⟩ = fieldOp g ⟨φ, h2⟩ := by
  subst h; subst hψ; rfl

private lemma conjField_eq_of_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {f g : ℌ} (h : f = g) {ψ φ : FockSpace ℌ} (hψ : ψ = φ)
    (h1 : ψ ∈ createDomain f) (h2 : φ ∈ createDomain g) :
    conjField f ⟨ψ, h1⟩ = conjField g ⟨φ, h2⟩ := by
  subst h; subst hψ; rfl

/-- Component minimal-coupling kinetic operator `ψ ↦ (P_μ - P_{f, μ} - e A_μ(0)) ψ`
on the common fiber form domain `fiberFormDomain d = Q(P_f²) ⊓ Q(H_f)`. -/
def fiberKinMap {d : ℕ} (data : CouplingData d) (e : ℝ) (P : Vec d) (μ : Fin d) :
    fiberFormDomain d →ₗ[ℂ] FockSpace (TransversePhotonSpace d) where
  toFun ψ := shiftedPfMap P μ ⟨ψ.1, ψ.2.1⟩ -
    (e : ℂ) • fieldOp (couplingVec data 0 μ)
      ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩
  map_add' φ ψ := by
    have hP := (shiftedPfMap P μ).map_add ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
    have hA := (fieldOp (couplingVec data 0 μ)).map_add
      ⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ.2.2⟩
      ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩
    change shiftedPfMap P μ (⟨φ.1, φ.2.1⟩ + ⟨ψ.1, ψ.2.1⟩) -
        (e : ℂ) • fieldOp (couplingVec data 0 μ)
          (⟨φ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ.2.2⟩ +
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩) = _
    rw [hP, hA, smul_add]; abel
  map_smul' a ψ := by
    have hP := (shiftedPfMap P μ).map_smul a ⟨ψ.1, ψ.2.1⟩
    have hA := (fieldOp (couplingVec data 0 μ)).map_smul a
      ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩
    change shiftedPfMap P μ (a • ⟨ψ.1, ψ.2.1⟩) -
        (e : ℂ) • fieldOp (couplingVec data 0 μ)
          (a • ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩) = _
    rw [hP, hA, RingHom.id_apply, smul_sub, smul_comm (e : ℂ) a]

private def fiberSesq {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (P : Vec d) :
    fiberFormDomain d →ₗ⋆[ℂ] fiberFormDomain d →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun := fun ψ =>
        (((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fiberKinMap data e P μ φ, fiberKinMap data e P μ ψ⟫_ℂ) +
        (((κ ^ 2 : ℝ) : ℂ) * ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩)
      map_add' := fun ψ₁ ψ₂ => by
        have hH := (((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩).map_add
          ⟨ψ₁.1, ψ₁.2.2⟩ ⟨ψ₂.1, ψ₂.2.2⟩
        simp only [map_add, inner_add_right, Finset.sum_add_distrib, mul_add]
        change _ + ((κ ^ 2 : ℝ) : ℂ) *
            ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩ (⟨ψ₁.1, ψ₁.2.2⟩ + ⟨ψ₂.1, ψ₂.2.2⟩) = _
        rw [hH, mul_add]; abel
      map_smul' := fun a ψ => by
        have hH := (((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩).map_smul a ⟨ψ.1, ψ.2.2⟩
        simp only [map_smul, inner_smul_right, ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply]
        change _ + ((κ ^ 2 : ℝ) : ℂ) *
            ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩ (a • ⟨ψ.1, ψ.2.2⟩) = _
        rw [hH, smul_eq_mul]; ring }
  map_add' φ₁ φ₂ := by
    ext ψ
    have hH := ((Hf d).form (Hf_bddBelow d)).toSesq.map_add ⟨φ₁.1, φ₁.2.2⟩ ⟨φ₂.1, φ₂.2.2⟩
    have hH' := congrArg (fun L => L ⟨ψ.1, ψ.2.2⟩) hH
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left,
      Finset.sum_add_distrib, mul_add]
    change _ + ((κ ^ 2 : ℝ) : ℂ) *
        ((Hf d).form (Hf_bddBelow d)).toSesq (⟨φ₁.1, φ₁.2.2⟩ + ⟨φ₂.1, φ₂.2.2⟩) ⟨ψ.1, ψ.2.2⟩ = _
    rw [hH', LinearMap.add_apply, mul_add]; abel
  map_smul' a φ := by
    ext ψ
    have hH : ((Hf d).form (Hf_bddBelow d)).toSesq (a • (⟨φ.1, φ.2.2⟩ : ((Hf d).form (Hf_bddBelow d)).domain)) =
        (starRingEnd ℂ a) • ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩ :=
      map_smulₛₗ ((Hf d).form (Hf_bddBelow d)).toSesq a ⟨φ.1, φ.2.2⟩
    have hH' := congrArg (fun L => L ⟨ψ.1, ψ.2.2⟩) hH
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      inner_smul_left, ← Finset.mul_sum, smul_eq_mul]
    change _ + ((κ ^ 2 : ℝ) : ℂ) *
        ((Hf d).form (Hf_bddBelow d)).toSesq (a • ⟨φ.1, φ.2.2⟩) ⟨ψ.1, ψ.2.2⟩ = _
    rw [hH', LinearMap.smul_apply, smul_eq_mul]; ring

private lemma fiberSesq_re_self {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (P : Vec d)
    (ψ : fiberFormDomain d) :
    (fiberSesq data c e κ P ψ ψ).re =
      (c / 2) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2) +
      κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ := by
  change ((((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d, ⟪fiberKinMap data e P μ ψ, fiberKinMap data e P μ ψ⟫_ℂ) +
      (((κ ^ 2 : ℝ) : ℂ) * ((Hf d).form (Hf_bddBelow d)).toSesq ⟨ψ.1, ψ.2.2⟩ ⟨ψ.1, ψ.2.2⟩)).re = _
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [inner_self_re_eq]; rfl

/-- Nonnegative quadratic form of the fiber Hamiltonian at total momentum `P`:
`q_P[ψ] = (c/2) ∑_μ ‖(P_μ - P_{f, μ} - e A_μ(0)) ψ‖² + κ² q_{H_f}[ψ]` on `Q(P_f²) ⊓ Q(H_f)`. -/
def fiberForm {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (_hκ : 0 < κ) (P : Vec d) :
    SemiboundedForm (FockSpace (TransversePhotonSpace d)) where
  domain := fiberFormDomain d
  toSesq := fiberSesq data c e κ P
  isHermitian := fun φ ψ => by
    change starRingEnd ℂ ((((c / 2 : ℝ) : ℂ) * ∑ μ : Fin d,
        ⟪fiberKinMap data e P μ φ, fiberKinMap data e P μ ψ⟫_ℂ) +
      (((κ ^ 2 : ℝ) : ℂ) * ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩)) = _
    simp only [map_add, map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm,
      ((Hf d).form (Hf_bddBelow d)).isHermitian]
    rfl
  bddBelow := ⟨0, fun ψ => by
    rw [zero_mul, fiberSesq_re_self]
    exact add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg κ) (Hf_form_eval_nonneg ⟨ψ.1, ψ.2.2⟩))⟩

lemma fiberForm_mem_pfSqForm {d : ℕ} {data : CouplingData d} {c e κ : ℝ}
    {hc : 0 < c} {hκ : 0 < κ} {P : Vec d} {x : FockSpace (TransversePhotonSpace d)}
    (hx : x ∈ (fiberForm data c e κ hc hκ P).domain) :
    x ∈ (pfSqForm d).domain := hx.1

lemma fiberForm_mem_Hf_form {d : ℕ} {data : CouplingData d} {c e κ : ℝ}
    {hc : 0 < c} {hκ : 0 < κ} {P : Vec d} {x : FockSpace (TransversePhotonSpace d)}
    (hx : x ∈ (fiberForm data c e κ hc hκ P).domain) :
    x ∈ ((Hf d).form (Hf_bddBelow d)).domain := hx.2

lemma fiberForm_eval {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (P : Vec d) (ψ : (fiberForm data c e κ hc hκ P).domain) :
    (fiberForm data c e κ hc hκ P).eval ψ =
      (c / 2) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
      κ ^ 2 * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ :=
  fiberSesq_re_self data c e κ P ⟨ψ.1, ψ.2⟩

lemma fiberForm_eval_nonneg {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (P : Vec d) (ψ : (fiberForm data c e κ hc hκ P).domain) :
    0 ≤ (fiberForm data c e κ hc hκ P).eval ψ := by
  rw [fiberForm_eval]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (sq_nonneg κ) (Hf_form_eval_nonneg ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩))

lemma fiberForm_isCoerciveShift_one {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberForm data c e κ hc hκ P).IsCoerciveShift 1 := fun ψ => by
  have hnn := fiberForm_eval_nonneg data c e κ hc hκ P ψ
  linarith

private lemma norm_sq_three_terms_le {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have htr : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htr
  have halg : ∀ a b r : ℝ, (a + b + r) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + r ^ 2) := fun a b r => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - r), sq_nonneg (r - a)]
  exact hsq.trans (halg ‖x‖ ‖y‖ ‖z‖)

/-- The fiber quadratic form `fiberForm` is closed on `Q(P_f²) ⊓ Q(H_f)`. -/
theorem fiberForm_isClosed {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberForm data c e κ hc hκ P).IsClosed := by
  let q₀ : SemiboundedForm (FockSpace (TransversePhotonSpace d)) :=
    pfSqForm d + (Hf d).form (Hf_bddBelow d)
  have hq₀_closed : q₀.IsClosed :=
    SemiboundedForm.IsClosed.add (pfSqForm_isClosed d) ((Hf d).form_isClosed (Hf_bddBelow d))
  have hq₀_eval : ∀ ψ : q₀.domain,
      q₀.eval ψ = (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ + ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ :=
    fun ψ => SemiboundedForm.add_eval (pfSqForm d) ((Hf d).form (Hf_bddBelow d)) ψ
  have hpf_nn : ∀ ψ : (pfSqForm d).domain, 0 ≤ (pfSqForm d).eval ψ := fun ψ => by
    have hev := sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ψ
    rw [show (pfSqForm d).eval ψ = _ from hev]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ₀ : q₀.IsCoerciveShift 1 := fun ψ => by
    rw [hq₀_eval]
    have h1 := hpf_nn ⟨ψ.1, ψ.2.1⟩
    have h2 := Hf_form_eval_nonneg ⟨ψ.1, ψ.2.2⟩
    linarith
  let K_H : ℝ := 3 * e ^ 2 * ∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let K_0 : ℝ := 3 * ∑ μ : Fin d, ((P μ) ^ 2 + e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2))
  have hKH_nn : 0 ≤ K_H := by
    dsimp only [K_H]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hK0_nn : 0 ≤ K_0 := by
    dsimp only [K_0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  -- Pointwise bounds relating `∑ ‖(P_μ - P_{f, μ} - e A_μ(0)) ψ‖²` and `pfSqForm.eval ψ`.
  have hA_sum : ∀ ψ : fiberFormDomain d,
      3 * e ^ 2 * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 ≤
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2)) * ‖ψ.1‖ ^ 2 := fun ψ => by
    have hsum : ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 ≤
        (∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖ψ.1‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun μ _ =>
        norm_fieldOp_couplingVec_sq_le_Hf_form data 0 μ ⟨ψ.1, ψ.2.2⟩
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3 * e ^ 2)
    have hrhs : 3 * e ^ 2 * ((∑ μ : Fin d, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) *
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (∑ μ : Fin d, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖ψ.1‖ ^ 2) =
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2)) * ‖ψ.1‖ ^ 2 := by
      dsimp only [K_H]
      rw [mul_add, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_assoc (3 : ℝ) (e ^ 2), Finset.mul_sum]
    exact hmul.trans_eq hrhs
  have hkin_upper : ∀ ψ : fiberFormDomain d,
      ∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2 ≤
        3 * (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ +
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ + K_0 * ‖ψ.1‖ ^ 2 := fun ψ => by
    have hstep : ∀ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2 ≤
        3 * ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2 +
        3 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 +
        3 * (P μ) ^ 2 * ‖ψ.1‖ ^ 2 := fun μ => by
      have heq : fiberKinMap data e P μ ψ =
          ((P μ : ℝ) : ℂ) • ψ.1 + (-(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩) +
          (-((e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩)) := by
        change ((P μ : ℝ) : ℂ) • ψ.1 - (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ -
          (e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩ = _
        abel
      rw [heq]
      have h3 := norm_sq_three_terms_le (((P μ : ℝ) : ℂ) • ψ.1)
        (-(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩)
        (-((e : ℂ) • fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩))
      simp only [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h3
      linarith only [h3]
    have hsum : ∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2 ≤
        3 * (∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2) +
        3 * e ^ 2 * (∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2) +
        (3 * ∑ μ : Fin d, (P μ) ^ 2) * ‖ψ.1‖ ^ 2 := by
      calc ∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2
          ≤ ∑ μ : Fin d, (3 * ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2 +
              3 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 +
              3 * (P μ) ^ 2 * ‖ψ.1‖ ^ 2) := Finset.sum_le_sum fun μ _ => hstep μ
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hev_pf : ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2 =
        (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ :=
      (sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ⟨ψ.1, ψ.2.1⟩).symm
    have hA := hA_sum ψ
    have hK0_eq : (3 * ∑ μ : Fin d, (P μ) ^ 2) +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2)) = K_0 := by
      dsimp only [K_0]; rw [← mul_add, ← Finset.sum_add_distrib]
    rw [hev_pf] at hsum
    linarith only [hsum, hA, show ((3 * ∑ μ : Fin d, (P μ) ^ 2) +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2))) * ‖ψ.1‖ ^ 2 = K_0 * ‖ψ.1‖ ^ 2 from
      congrArg (· * ‖ψ.1‖ ^ 2) hK0_eq]
  have hpf_upper : ∀ ψ : fiberFormDomain d,
      (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ ≤
        3 * (∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2) +
        K_H * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, ψ.2.2⟩ + K_0 * ‖ψ.1‖ ^ 2 := fun ψ => by
    have hstep : ∀ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2 ≤
        3 * ‖fiberKinMap data e P μ ψ‖ ^ 2 +
        3 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 +
        3 * (P μ) ^ 2 * ‖ψ.1‖ ^ 2 := fun μ => by
      have heq : (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ =
          (-fiberKinMap data e P μ ψ) + ((P μ : ℝ) : ℂ) • ψ.1 +
          (-((e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩)) := by
        change (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ =
          -(((P μ : ℝ) : ℂ) • ψ.1 - (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ -
            (e : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩) +
          ((P μ : ℝ) : ℂ) • ψ.1 +
          (-((e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩))
        abel
      rw [heq]
      have h3 := norm_sq_three_terms_le (-fiberKinMap data e P μ ψ) (((P μ : ℝ) : ℂ) • ψ.1)
        (-((e : ℂ) • fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩))
      simp only [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h3
      linarith only [h3]
    have hsum : (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ ≤
        3 * (∑ μ : Fin d, ‖fiberKinMap data e P μ ψ‖ ^ 2) +
        3 * e ^ 2 * (∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2) +
        (3 * ∑ μ : Fin d, (P μ) ^ 2) * ‖ψ.1‖ ^ 2 := by
      have hev_pf : (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ =
          ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2 :=
        sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ⟨ψ.1, ψ.2.1⟩
      rw [hev_pf]
      calc ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩‖ ^ 2
          ≤ ∑ μ : Fin d, (3 * ‖fiberKinMap data e P μ ψ‖ ^ 2 +
              3 * e ^ 2 * ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ ψ.2.2⟩‖ ^ 2 +
              3 * (P μ) ^ 2 * ‖ψ.1‖ ^ 2) := Finset.sum_le_sum fun μ _ => hstep μ
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hA := hA_sum ψ
    have hK0_eq : (3 * ∑ μ : Fin d, (P μ) ^ 2) +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2)) = K_0 := by
      dsimp only [K_0]; rw [← mul_add, ← Finset.sum_add_distrib]
    linarith only [hsum, hA, show ((3 * ∑ μ : Fin d, (P μ) ^ 2) +
        (3 * ∑ μ : Fin d, e ^ 2 * (2 * ‖couplingVec data 0 μ‖ ^ 2))) * ‖ψ.1‖ ^ 2 = K_0 * ‖ψ.1‖ ^ 2 from
      congrArg (· * ‖ψ.1‖ ^ 2) hK0_eq]
  -- Assemble the norm equivalence constants.
  let m : ℝ := min (c / 6) (κ ^ 2 / (K_H + 1))
  have hm_pos : 0 < m := lt_min (by positivity) (div_pos (sq_pos_of_pos hκ) (by linarith))
  let γ : ℝ := 1 + m + m * K_0
  have hγ_ge1 : 1 ≤ γ := by dsimp only [γ]; nlinarith [hm_pos.le, hK0_nn]
  have hγ : (fiberForm data c e κ hc hκ P).IsCoerciveShift γ := fun ψ => by
    have hnn := fiberForm_eval_nonneg data c e κ hc hκ P ψ
    have hsq : 0 ≤ ‖ψ.1‖ ^ 2 := sq_nonneg _
    nlinarith only [hnn, hγ_ge1, hsq]
  let c₂ : ℝ := max (3 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) + ((c / 2) * K_0 + γ) + 1
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]
    have h1 : 0 ≤ max (3 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_of_le_left (by positivity)
    have h2 : 0 ≤ (c / 2) * K_0 + γ := by positivity
    linarith
  refine isClosed_of_equiv_norm hq₀_closed (by rfl) hγ hγ₀ hm_pos hc₂_pos (fun ψ => ?_) (fun ψ => ?_)
  · -- Lower bound: `m * (q₀[ψ] + ‖ψ‖²) ≤ fiberForm[ψ] + γ * ‖ψ‖²`.
    rw [hq₀_eval, fiberForm_eval]
    have hpf := hpf_upper ⟨ψ.1, ψ.2⟩
    have hSnn : 0 ≤ ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hHnn : 0 ≤ ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ :=
      Hf_form_eval_nonneg ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
    have hNnn : 0 ≤ ‖ψ.1‖ ^ 2 := sq_nonneg _
    have hm1 : 3 * m ≤ c / 2 := by
      have h : m ≤ c / 6 := min_le_left _ _
      linarith
    have hm2 : m * (K_H + 1) ≤ κ ^ 2 := by
      have h : m ≤ κ ^ 2 / (K_H + 1) := min_le_right _ _
      have hpos : 0 < K_H + 1 := by linarith
      exact (le_div_iff₀ hpos).mp h
    have hmul : m * (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ ≤
        (3 * m) * (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
        (m * K_H) * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ +
        (m * K_0) * ‖ψ.1‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpf hm_pos.le
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_right hm1 hSnn
    have h2 := mul_le_mul_of_nonneg_right hm2 hHnn
    have h3 : m + m * K_0 ≤ γ := by dsimp only [γ]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hNnn
    linarith only [hmul, h1, h2, h4]
  · -- Upper bound: `fiberForm[ψ] + γ * ‖ψ‖² ≤ c₂ * (q₀[ψ] + ‖ψ‖²)`.
    rw [hq₀_eval, fiberForm_eval]
    have hkin := hkin_upper ⟨ψ.1, ψ.2⟩
    have hPnn : 0 ≤ (pfSqForm d).eval ⟨ψ.1, ψ.2.1⟩ := hpf_nn ⟨ψ.1, ψ.2.1⟩
    have hHnn : 0 ≤ ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ :=
      Hf_form_eval_nonneg ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
    have hNnn : 0 ≤ ‖ψ.1‖ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : 0 ≤ c / 2)
    have hcP : 3 * (c / 2) ≤ c₂ := by
      dsimp only [c₂]
      have h1 : 3 * (c / 2) ≤ max (3 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_left _ _
      have h2 : 0 ≤ (c / 2) * K_0 + γ := by positivity
      linarith
    have hcH : κ ^ 2 + (c / 2) * K_H ≤ c₂ := by
      dsimp only [c₂]
      have h1 : κ ^ 2 + (c / 2) * K_H ≤ max (3 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_right _ _
      have h2 : 0 ≤ (c / 2) * K_0 + γ := by positivity
      linarith
    have hcN : (c / 2) * K_0 + γ ≤ c₂ := by
      dsimp only [c₂]
      have h1 : 0 ≤ max (3 * (c / 2)) (κ ^ 2 + (c / 2) * K_H) := le_max_of_le_left (by positivity)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcP hPnn
    have h2 := mul_le_mul_of_nonneg_right hcH hHnn
    have h3 := mul_le_mul_of_nonneg_right hcN hNnn
    linarith only [hmul, h1, h2, h3]

lemma fiberForm_dense_domain {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    Dense ((fiberForm data c e κ hc hκ P).domain : Set (FockSpace (TransversePhotonSpace d))) :=
  fiberFormDomain_dense d

/-- Fiber Hamiltonian `H(P) = (c/2) (P - P_f - e A(0))² + κ² H_f` on
`FockSpace (TransversePhotonSpace d)`, defined as the Friedrichs self-adjoint operator of the
closed nonnegative quadratic form `fiberForm`. -/
def fiberHamiltonian {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) :=
  (fiberForm data c e κ hc hκ P).toSelfAdjointOperator
    (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)

lemma fiberHamiltonian_isSemiboundedBelow_zero {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap.IsSemiboundedBelow 0 :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow (fiberForm_dense_domain data c e κ hc hκ P)
    fun ψ => by
      rw [zero_mul]
      exact fiberForm_eval_nonneg data c e κ hc hκ P ψ

lemma fiberHamiltonian_bddBelow {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap.BddBelow :=
  ⟨0, fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P⟩

theorem fiberHamiltonian_form_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).form (fiberHamiltonian_bddBelow data c e κ hc hκ P) =
      fiberForm data c e κ hc hκ P := by
  have hcl := fiberForm_isClosed data c e κ hc hκ P
  have hD := fiberForm_dense_domain data c e κ hc hκ P
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((fiberHamiltonian data c e κ hc hκ P).form_isClosed _) hcl
    ((fiberHamiltonian data c e κ hc hκ P).form_hasFormCore_domain _)
    (SemiboundedForm.hasFormCore_associatedDomain hcl hD) fun ψ => ?_
  rw [(fiberHamiltonian data c e κ hc hκ P).form_eval_domain]
  exact congrArg Complex.re
    (SemiboundedForm.associatedPMap_inner (fiberForm data c e κ hc hκ P) hD ψ
      ⟨ψ.1, (fiberForm data c e κ hc hκ P).associatedDomain_le ψ.2⟩)

/-! #### Explicit Perturbation Operators `V₁(P)`, `V₂`, A Priori Bound, and Exact Domain -/

/-- Cross-term perturbation `V₁(P) ψ = -(c * e) ∑_μ A_μ(0) ((P_μ - P_{f, μ}) ψ)` on
`D(H_f) ∩ D(P_f²)`. -/
def fiberCrossOp {d : ℕ} (data : CouplingData d) (c e : ℝ) (P : Vec d) :
    FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d) where
  domain := (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain
  toFun :=
    { toFun := fun ψ => -(((c * e : ℝ) : ℂ) • ∑ μ : Fin d,
        fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩)
      map_add' := fun φ ψ => by
        have hterm : ∀ μ : Fin d,
            fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨(φ + ψ).1, (φ + ψ).2.2.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ (φ + ψ).2.1 (φ + ψ).2.2).1⟩ =
            fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ φ.2.1 φ.2.2).1⟩ +
            fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩ := fun μ => by
          have hP : shiftedPfMap P μ ⟨(φ + ψ).1, (φ + ψ).2.2.1⟩ =
              shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩ + shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩ :=
            (shiftedPfMap P μ).map_add ⟨φ.1, φ.2.2.1⟩ ⟨ψ.1, ψ.2.2.1⟩
          have hA := (fieldOp (couplingVec data 0 μ)).map_add
            ⟨shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ φ.2.1 φ.2.2).1⟩
            ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩
          exact (fieldOp_eq_of_eq rfl hP _ _).trans hA
        simp_rw [hterm, Finset.sum_add_distrib, smul_add, neg_add]
      map_smul' := fun a ψ => by
        rw [RingHom.id_apply]
        have hterm : ∀ μ : Fin d,
            fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨(a • ψ).1, (a • ψ).2.2.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ (a • ψ).2.1 (a • ψ).2.2).1⟩ =
            a • fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩ := fun μ => by
          have hP : shiftedPfMap P μ ⟨(a • ψ).1, (a • ψ).2.2.1⟩ =
              a • shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩ :=
            (shiftedPfMap P μ).map_smul a ⟨ψ.1, ψ.2.2.1⟩
          have hA := (fieldOp (couplingVec data 0 μ)).map_smul a
            ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩
          exact (fieldOp_eq_of_eq rfl hP _ _).trans hA
        simp_rw [hterm, ← Finset.smul_sum, smul_neg, smul_comm ((c * e : ℝ) : ℂ) a] }

/-- Quadratic field perturbation `V₂ ψ = (c * e² / 2) ∑_μ A_μ(0)² ψ` on `D(H_f) ∩ D(P_f²)`. -/
def fiberQuadOp {d : ℕ} (data : CouplingData d) (c e : ℝ) :
    FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d) where
  domain := (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain
  toFun :=
    { toFun := fun ψ => (((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
        fieldOp (couplingVec data 0 μ)
          ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
            fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩)
      map_add' := fun φ ψ => by
        have hterm : ∀ μ : Fin d,
            fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ)
                  ⟨(φ + ψ).1, Hf_domain_le_createDomain_couplingVec data 0 μ (φ + ψ).2.1⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨(φ + ψ).1, (φ + ψ).2.1⟩⟩ =
            fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ)
                  ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨φ.1, φ.2.1⟩⟩ +
            fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ)
                  ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩ := fun μ => by
          have h1 : fieldOp (couplingVec data 0 μ)
                ⟨(φ + ψ).1, Hf_domain_le_createDomain_couplingVec data 0 μ (φ + ψ).2.1⟩ =
              fieldOp (couplingVec data 0 μ) ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩ +
              fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩ :=
            (fieldOp (couplingVec data 0 μ)).map_add
              ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩
              ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩
          have h2 := (fieldOp (couplingVec data 0 μ)).map_add
            ⟨fieldOp (couplingVec data 0 μ) ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨φ.1, φ.2.1⟩⟩
            ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩
          exact (fieldOp_eq_of_eq rfl h1 _ _).trans h2
        simp_rw [hterm, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a ψ => by
        rw [RingHom.id_apply]
        have hterm : ∀ μ : Fin d,
            fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ)
                  ⟨(a • ψ).1, Hf_domain_le_createDomain_couplingVec data 0 μ (a • ψ).2.1⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨(a • ψ).1, (a • ψ).2.1⟩⟩ =
            a • fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ)
                  ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩ := fun μ => by
          have h1 : fieldOp (couplingVec data 0 μ)
                ⟨(a • ψ).1, Hf_domain_le_createDomain_couplingVec data 0 μ (a • ψ).2.1⟩ =
              a • fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩ :=
            (fieldOp (couplingVec data 0 μ)).map_smul a
              ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩
          have h2 := (fieldOp (couplingVec data 0 μ)).map_smul a
            ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩
          exact (fieldOp_eq_of_eq rfl h1 _ _).trans h2
        simp_rw [hterm, ← Finset.smul_sum, smul_comm ((c * e ^ 2 / 2 : ℝ) : ℂ) a] }

/-- Explicit operator sum `H_0(P) + V₁(P) + V₂` on `D(H_f) ∩ D(P_f²)`. -/
def fiberSumOp {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (P : Vec d) :
    FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d) where
  domain := (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain
  toFun :=
    { toFun := fun ψ =>
        fiberFreeSumOp c κ P ψ + fiberCrossOp data c e P ψ + fiberQuadOp data c e ψ
      map_add' := fun φ ψ => by
        change fiberFreeSumOp c κ P (⟨φ.1, φ.2⟩ + ⟨ψ.1, ψ.2⟩) +
            fiberCrossOp data c e P (⟨φ.1, φ.2⟩ + ⟨ψ.1, ψ.2⟩) +
            fiberQuadOp data c e (⟨φ.1, φ.2⟩ + ⟨ψ.1, ψ.2⟩) =
          fiberFreeSumOp c κ P ⟨φ.1, φ.2⟩ + fiberCrossOp data c e P ⟨φ.1, φ.2⟩ +
            fiberQuadOp data c e ⟨φ.1, φ.2⟩ +
          (fiberFreeSumOp c κ P ⟨ψ.1, ψ.2⟩ + fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ +
            fiberQuadOp data c e ⟨ψ.1, ψ.2⟩)
        rw [(fiberFreeSumOp c κ P).map_add, (fiberCrossOp data c e P).map_add,
          (fiberQuadOp data c e).map_add]
        abel
      map_smul' := fun a ψ => by
        change fiberFreeSumOp c κ P (a • ⟨ψ.1, ψ.2⟩) +
            fiberCrossOp data c e P (a • ⟨ψ.1, ψ.2⟩) +
            fiberQuadOp data c e (a • ⟨ψ.1, ψ.2⟩) =
          a • (fiberFreeSumOp c κ P ⟨ψ.1, ψ.2⟩ + fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ +
            fiberQuadOp data c e ⟨ψ.1, ψ.2⟩)
        rw [(fiberFreeSumOp c κ P).map_smul, (fiberCrossOp data c e P).map_smul,
          (fiberQuadOp data c e).map_smul, smul_add, smul_add] }

/-- Coulomb-gauge inner product identity on `fiberFormDomain d × (D(H_f) ∩ D(P_f²))`:
`∑_μ ⟪(P_μ - P_{f, μ}) φ, A_μ(0) ψ⟫ = ∑_μ ⟪φ, A_μ(0) ((P_μ - P_{f, μ}) ψ)⟫`. -/
private lemma sum_inner_shiftedPf_fieldOp {d : ℕ} (data : CouplingData d) (P : Vec d)
    (φ : fiberFormDomain d) {ψ : FockSpace (TransversePhotonSpace d)}
    (hHf : ψ ∈ (Hf d).toPMap.domain) (hPfSq : ψ ∈ (PfSq d).toPMap.domain) :
    ∑ μ : Fin d,
        ⟪shiftedPfMap P μ ⟨φ.1, φ.2.1⟩,
          fieldOp (couplingVec data 0 μ) ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hHf⟩⟫_ℂ =
      ∑ μ : Fin d,
        ⟪φ.1, fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩⟫_ℂ := by
  have hcore : ∀ {u : FockSpace (TransversePhotonSpace d)} (hu : u ∈ ballCore d),
      ∑ μ : Fin d,
          ⟪shiftedPfMap P μ ⟨φ.1, φ.2.1⟩,
            fieldOp (couplingVec data 0 μ)
              ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩⟫_ℂ =
        ∑ μ : Fin d,
          ⟪φ.1, fieldOp (couplingVec data 0 μ)
            ⟨shiftedPfMap P μ ⟨u, (ballCore_le_PfSq_domain d hu).1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d hu)
                  (ballCore_le_PfSq_domain d hu)).1⟩⟫_ℂ := fun {u} hu => by
    have hu_iInf := ballCore_le_Pf_iInf_core d hu
    have hA_Pf : ∀ μ : Fin d,
        fieldOp (couplingVec data 0 μ)
          ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ ∈
          (Pf d μ).toPMap.domain := fun μ =>
      mem_Pf_of_core μ (Submodule.add_mem _
        (create_mem_finiteParticleCore (couplingVec_mem_photonMomentumOp_domain data 0 μ μ)
          (mem_Pf_core_of_iInf μ hu_iInf))
        (annihilate_mem_finiteParticleCore (couplingVec data 0 μ) (mem_Pf_core_of_iInf μ hu_iInf)))
    have hLHS : ∑ μ : Fin d,
          ⟪shiftedPfMap P μ ⟨φ.1, φ.2.1⟩,
            fieldOp (couplingVec data 0 μ)
              ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩⟫_ℂ =
        ⟪φ.1, ∑ μ : Fin d, (((P μ : ℝ) : ℂ) •
          fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ -
          (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩,
            hA_Pf μ⟩)⟫_ℂ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 1
      exact (Pf d μ).isSymmetric ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2.1 μ⟩
        ⟨fieldOp (couplingVec data 0 μ)
          ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩, hA_Pf μ⟩
    have hRHS : ∑ μ : Fin d,
          ⟪φ.1, fieldOp (couplingVec data 0 μ)
            ⟨shiftedPfMap P μ ⟨u, (ballCore_le_PfSq_domain d hu).1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d hu)
                  (ballCore_le_PfSq_domain d hu)).1⟩⟫_ℂ =
        ⟪φ.1, ∑ μ : Fin d, (((P μ : ℝ) : ℂ) •
          fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ -
          fieldOp (couplingVec data 0 μ)
            ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
              Hf_domain_le_createDomain_couplingVec data 0 μ
                (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩)⟫_ℂ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      have h1 : fieldOp (couplingVec data 0 μ)
            ⟨shiftedPfMap P μ ⟨u, (ballCore_le_PfSq_domain d hu).1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d hu)
                  (ballCore_le_PfSq_domain d hu)).1⟩ =
          fieldOp (couplingVec data 0 μ)
            (((P μ : ℝ) : ℂ) • ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ -
              ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                Hf_domain_le_createDomain_couplingVec data 0 μ
                  (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩) :=
        congrArg (fieldOp (couplingVec data 0 μ)) (Subtype.ext rfl)
      rw [h1, (fieldOp (couplingVec data 0 μ)).map_sub, (fieldOp (couplingVec data 0 μ)).map_smul]
    rw [hLHS, hRHS]
    congr 1
    have hdiff : (∑ μ : Fin d, (((P μ : ℝ) : ℂ) •
          fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ -
          (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩,
            hA_Pf μ⟩)) -
        (∑ μ : Fin d, (((P μ : ℝ) : ℂ) •
          fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩ -
          fieldOp (couplingVec data 0 μ)
            ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
              Hf_domain_le_createDomain_couplingVec data 0 μ
                (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩)) =
        -(∑ μ : Fin d, pfFieldCommTerm data 0 μ hu_iInf) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hcomm_eq : pfFieldCommTerm data 0 μ hu_iInf =
          (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
              ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hu)⟩,
              hA_Pf μ⟩ -
          fieldOp (couplingVec data 0 μ)
            ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
              Hf_domain_le_createDomain_couplingVec data 0 μ
                (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩ :=
        congrArg₂ (· - ·)
          (congrArg (Pf d μ).toPMap (Subtype.ext (fieldOp_eq_of_eq rfl rfl _ _)))
          (fieldOp_eq_of_eq rfl (congrArg (Pf d μ).toPMap (Subtype.ext rfl)) _ _)
      rw [hcomm_eq]; abel
    rw [sum_commutator_Pf_fieldOp_eq_zero data 0 hu_iInf, neg_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  -- Extend from `ballCore d` to `D(H_f) ∩ D(P_f²)` via simultaneous graph-norm approximation.
  obtain ⟨u, hu, hu_lim, hHf_lim, hPf_lim, hPfSq_lim⟩ :=
    exists_seq_ballCore_tendsto_Hf_PfSq hHf hPfSq
  have hshSq_lim : Tendsto (fun n => shiftedPfSqOp P
      ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩) atTop
      (𝓝 (shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩)) := by
    change Tendsto (fun n => ((‖P‖ ^ 2 : ℝ) : ℂ) • u n -
        (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩) +
        (PfSq d).toPMap ⟨u n, ballCore_le_PfSq_domain d (hu n)⟩) atTop _
    have hPf_lim' : ∀ μ : Fin d, Tendsto (fun n =>
        (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩)
        atTop (𝓝 ((Pf d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hPfSq.1 μ⟩)) := fun μ =>
      (hPf_lim μ).congr fun n => congrArg (Pf d μ).toPMap (Subtype.ext rfl)
    exact (((hu_lim.const_smul _).sub
      ((tendsto_finsetSum Finset.univ fun μ _ => (hPf_lim' μ).const_smul _).const_smul _)).add
      hPfSq_lim)
  have hA_lim : ∀ μ : Fin d, Tendsto (fun n => fieldOp (couplingVec data 0 μ)
        ⟨u n, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d (hu n))⟩) atTop
      (𝓝 (fieldOp (couplingVec data 0 μ)
        ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hHf⟩)) := fun μ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n => ‖fieldOp (couplingVec data 0 μ)
          ⟨u n, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d (hu n))⟩ -
        fieldOp (couplingVec data 0 μ)
          ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hHf⟩‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) (by
        have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
        have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hHf_lim
        simpa using ((tendsto_const_nhds (x := 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2)).mul
          (h1.mul h2)).add ((tendsto_const_nhds (x := 2 * ‖couplingVec data 0 μ‖ ^ 2)).mul (h1.pow 2)))
      let dψ : (Hf d).toPMap.domain := ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ - ⟨ψ, hHf⟩
      have hsub : fieldOp (couplingVec data 0 μ)
            ⟨u n, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d (hu n))⟩ -
          fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hHf⟩ =
          fieldOp (couplingVec data 0 μ)
            ⟨dψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ dψ.2⟩ :=
        ((fieldOp (couplingVec data 0 μ)).map_sub _ _).symm
      rw [hsub]
      have hbd := norm_fieldOp_couplingVec_sq_le_Hf data 0 μ dψ
      have hcs : (⟪dψ.1, (Hf d).toPMap dψ⟫_ℂ).re ≤ ‖dψ.1‖ * ‖(Hf d).toPMap dψ‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hHf_sub : (Hf d).toPMap dψ =
          (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ - (Hf d).toPMap ⟨ψ, hHf⟩ :=
        (Hf d).toPMap.map_sub _ _
      have hnorm_d : ‖dψ.1‖ = ‖u n - ψ‖ := rfl
      rw [hHf_sub] at hbd hcs
      rw [hnorm_d] at hbd hcs
      have hm := mul_le_mul_of_nonneg_left hcs
        (by positivity : 0 ≤ 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2)
      exact hbd.trans (by linarith only [hm])
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  have hAP_lim : ∀ μ : Fin d, Tendsto (fun n => fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨u n, (ballCore_le_PfSq_domain d (hu n)).1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d (hu n))
              (ballCore_le_PfSq_domain d (hu n))).1⟩) atTop
      (𝓝 (fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩)) := fun μ => by
    obtain ⟨C, _, hC⟩ := norm_fieldOp_shiftedPf_eps_bound data μ zero_lt_one
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hshSq_lim
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hHf_lim
      have h3 := tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).mul h1).add
        ((tendsto_const_nhds (x := C)).mul (h2.add h3)))
    have hHf_sub : u n - ψ ∈ (Hf d).toPMap.domain :=
      Submodule.sub_mem _ (ballCore_le_Hf_domain d (hu n)) hHf
    have hPfSq_sub : u n - ψ ∈ (PfSq d).toPMap.domain :=
      Submodule.sub_mem _ (ballCore_le_PfSq_domain d (hu n)) hPfSq
    have hPsub : shiftedPfMap P μ ⟨u n, (ballCore_le_PfSq_domain d (hu n)).1⟩ -
        shiftedPfMap P μ ⟨ψ, hPfSq.1⟩ = shiftedPfMap P μ ⟨u n - ψ, hPfSq_sub.1⟩ :=
      ((shiftedPfMap P μ).map_sub ⟨u n, (ballCore_le_PfSq_domain d (hu n)).1⟩ ⟨ψ, hPfSq.1⟩).symm
    have hAsub : fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨u n, (ballCore_le_PfSq_domain d (hu n)).1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d (hu n))
                (ballCore_le_PfSq_domain d (hu n))).1⟩ -
        fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩ =
        fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨u n - ψ, hPfSq_sub.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf_sub hPfSq_sub).1⟩ :=
      ((fieldOp (couplingVec data 0 μ)).map_sub _ _).symm.trans (fieldOp_eq_of_eq rfl hPsub _ _)
    rw [hAsub]
    have hbd := hC P hHf_sub hPfSq_sub
    have hsh_eq : shiftedPfSqOp P ⟨u n - ψ, mem_shiftedPfSqOp_domain P hPfSq_sub⟩ =
        shiftedPfSqOp P ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩ -
        shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩ :=
      (shiftedPfSqOp P).map_sub
        ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩
        ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩
    have hHf_eq : (Hf d).toPMap ⟨u n - ψ, hHf_sub⟩ =
        (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ - (Hf d).toPMap ⟨ψ, hHf⟩ :=
      (Hf d).toPMap.map_sub ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ ⟨ψ, hHf⟩
    simpa [one_mul, hsh_eq, hHf_eq] using hbd
  have hL_tend : Tendsto (fun n => ∑ μ : Fin d,
        ⟪shiftedPfMap P μ ⟨φ.1, φ.2.1⟩,
          fieldOp (couplingVec data 0 μ)
            ⟨u n, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d (hu n))⟩⟫_ℂ)
      atTop (𝓝 (∑ μ : Fin d,
        ⟪shiftedPfMap P μ ⟨φ.1, φ.2.1⟩,
          fieldOp (couplingVec data 0 μ) ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hHf⟩⟫_ℂ)) :=
    tendsto_finsetSum Finset.univ fun μ _ => tendsto_const_nhds.inner (hA_lim μ)
  have hR_tend : Tendsto (fun n => ∑ μ : Fin d,
        ⟪φ.1, fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨u n, (ballCore_le_PfSq_domain d (hu n)).1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ (ballCore_le_Hf_domain d (hu n))
                (ballCore_le_PfSq_domain d (hu n))).1⟩⟫_ℂ)
      atTop (𝓝 (∑ μ : Fin d,
        ⟪φ.1, fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩⟫_ℂ)) :=
    tendsto_finsetSum Finset.univ fun μ _ => tendsto_const_nhds.inner (hAP_lim μ)
  exact tendsto_nhds_unique hL_tend (hR_tend.congr fun n => (hcore (hu n)).symm)

lemma fiberCrossOp_isSymmetric {d : ℕ} (data : CouplingData d) (c e : ℝ) (P : Vec d) :
    (fiberCrossOp data c e P).IsSymmetric := fun φ ψ => by
  change ⟪-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ φ.2.1 φ.2.2).1⟩), ψ.1⟫_ℂ =
    ⟪φ.1, -(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩)⟫_ℂ
  rw [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    sum_inner, inner_sum]
  congr 2
  have h1 : ∀ μ : Fin d,
      ⟪fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ φ.2.1 φ.2.2).1⟩, ψ.1⟫_ℂ =
        ⟪shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
          fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩⟫_ℂ := fun μ =>
    fieldOp_isFormalAdjoint (couplingVec data 0 μ)
      ⟨shiftedPfMap P μ ⟨φ.1, φ.2.2.1⟩,
        Hf_form_domain_le_createDomain_couplingVec data 0 μ
          (shiftedPf_mem_Hf_form_and_bound P μ φ.2.1 φ.2.2).1⟩
      ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩
  simp_rw [h1]
  have hφ_form : φ.1 ∈ fiberFormDomain d :=
    ⟨φ.2.2.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain φ.2.1⟩
  exact sum_inner_shiftedPf_fieldOp data P ⟨φ.1, hφ_form⟩ ψ.2.1 ψ.2.2

lemma fiberQuadOp_isSymmetric {d : ℕ} (data : CouplingData d) (c e : ℝ) :
    (fiberQuadOp data c e).IsSymmetric := fun φ ψ => by
  change ⟪(((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
      fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨φ.1, φ.2.1⟩⟩), ψ.1⟫_ℂ =
    ⟪φ.1, (((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
      fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 := fieldOp_isFormalAdjoint (couplingVec data 0 μ)
    ⟨fieldOp (couplingVec data 0 μ) ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩,
      fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨φ.1, φ.2.1⟩⟩
    ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩
  have h2 := fieldOp_isFormalAdjoint (couplingVec data 0 μ)
    ⟨φ.1, Hf_domain_le_createDomain_couplingVec data 0 μ φ.2.1⟩
    ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩,
      fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, ψ.2.1⟩⟩
  exact h1.trans h2

/-- `P`-uniform `H_0(P)`-bound for `fiberCrossOp`: for every `ε > 0` (in particular `ε = 1/2`),
there exists `K ≥ 0` independent of `P` such that
`‖V₁(P) ψ‖ ≤ (1/2) ‖H_0(P) ψ‖ + K (‖H_f ψ‖ + ‖ψ‖)` for all `ψ ∈ D(H_f) ∩ D(P_f²)`. -/
private lemma fiberCrossOp_bound_unif {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (P : Vec d) (ψ : (fiberFreeOp c κ hc hκ P).toPMap.domain),
        ‖fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩‖ ≤
          (1 / 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ +
          K * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖) := by
  let ε₁ : ℝ := 1 / (4 * (1 + |e| * (d : ℝ)))
  have hε₁ : 0 < ε₁ := by positivity
  have hex : ∀ μ : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : Vec d) {ψ : FockSpace (TransversePhotonSpace d)}
        (hHf : ψ ∈ (Hf d).toPMap.domain) (hPfSq : ψ ∈ (PfSq d).toPMap.domain),
        ‖fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ, hPfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hHf hPfSq).1⟩‖ ≤
          ε₁ * ‖shiftedPfSqOp P ⟨ψ, mem_shiftedPfSqOp_domain P hPfSq⟩‖ +
          C * (‖(Hf d).toPMap ⟨ψ, hHf⟩‖ + ‖ψ‖) := fun μ =>
    norm_fieldOp_shiftedPf_eps_bound data μ hε₁
  choose Cμ hCμ_nn hCμ using hex
  let K : ℝ := c * |e| * ∑ μ : Fin d, Cμ μ
  refine ⟨K, mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => hCμ_nn μ), fun P ψ => ?_⟩
  have hnorm_V1 : ‖fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩‖ ≤
      c * |e| * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, (fiberFreeOp_mem_PfSq ψ.2).1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ (fiberFreeOp_mem_Hf ψ.2)
              (fiberFreeOp_mem_PfSq ψ.2)).1⟩‖ := by
    change ‖-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, _)‖ ≤ _
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsum : ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, (fiberFreeOp_mem_PfSq ψ.2).1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ (fiberFreeOp_mem_Hf ψ.2)
              (fiberFreeOp_mem_PfSq ψ.2)).1⟩‖ ≤
      ((d : ℝ) * ε₁) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖ +
      (∑ μ : Fin d, Cμ μ) * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖) := by
    calc ∑ μ : Fin d, _ ≤ ∑ μ : Fin d,
          (ε₁ * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖ +
            Cμ μ * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖)) :=
          Finset.sum_le_sum fun μ _ =>
            hCμ μ P (fiberFreeOp_mem_Hf ψ.2) (fiberFreeOp_mem_PfSq ψ.2)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul, mul_assoc]
  have hsh := norm_shiftedPfSq_le_fiberFreeOp hc hκ P ψ
  have hcoeff : 2 * |e| * (d : ℝ) * ε₁ ≤ 1 / 2 := by
    dsimp only [ε₁]
    have hden : 0 < 4 * (1 + |e| * (d : ℝ)) := by positivity
    rw [mul_one_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg (abs_nonneg e) (Nat.cast_nonneg d)]
  have hmul_sum := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ c * |e|)
  have hstep1 : c * |e| * (((d : ℝ) * ε₁) *
        ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) ≤
      (1 / 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ := by
    have hrew : c * |e| * (((d : ℝ) * ε₁) *
          ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) =
        (2 * |e| * (d : ℝ) * ε₁) *
          ((c / 2) * ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) := by
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hsh (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have hK_eq : c * |e| * ((∑ μ : Fin d, Cμ μ) *
        (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖)) =
      K * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖) := by
    dsimp only [K]; ring
  calc ‖fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩‖
      ≤ c * |e| * _ := hnorm_V1
    _ ≤ c * |e| * (((d : ℝ) * ε₁) *
          ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖ +
          (∑ μ : Fin d, Cμ μ) * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖)) := hmul_sum
    _ = c * |e| * (((d : ℝ) * ε₁) *
          ‖shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩‖) +
        K * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖) := by rw [mul_add, hK_eq]
    _ ≤ (1 / 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ +
        K * (‖(Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩‖ + ‖ψ.1‖) := by linarith only [hstep1]

/-- `P`-uniform `H_f`-bound for `fiberQuadOp`. -/
private lemma fiberQuadOp_bound_unif {d : ℕ} (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (ψ : (Hf d).toPMap.domain) (hPfSq : ψ.1 ∈ (PfSq d).toPMap.domain),
        ‖fiberQuadOp data c e ⟨ψ.1, ψ.2, hPfSq⟩‖ ≤
          K * (‖(Hf d).toPMap ψ‖ + ‖ψ.1‖) := by
  have hex : ∀ μ : Fin d, ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ (x : Vec d) (ψ : (Hf d).toPMap.domain),
        ‖fieldOp (couplingVec data x μ)
          ⟨fieldOp (couplingVec data x μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data x μ ψ.2⟩,
            fieldOp_couplingVec_mem_createDomain_of_Hf_domain data x μ ψ⟩‖ ≤
          M₁ * ‖(Hf d).toPMap ψ‖ + M₂ * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ :=
    fun μ => norm_fieldOp_sq_couplingVec_le_Hf data μ
  choose M₁ M₂ hM₁_nn hM₂_nn hM using hex
  let K : ℝ := (c * e ^ 2 / 2) * ∑ μ : Fin d, (M₁ μ + M₂ μ)
  refine ⟨K, mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => add_nonneg (hM₁_nn μ) (hM₂_nn μ)),
    fun ψ hPfSq => ?_⟩
  have hnorm : ‖fiberQuadOp data c e ⟨ψ.1, ψ.2, hPfSq⟩‖ ≤
      (c * e ^ 2 / 2) * ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ψ⟩‖ := by
    change ‖(((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d,
      fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ψ⟩)‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsum : ∑ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ψ⟩‖ ≤
      (∑ μ : Fin d, (M₁ μ + M₂ μ)) * (‖(Hf d).toPMap ψ‖ + ‖ψ.1‖) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    have h1 := hM μ 0 ψ
    have h2 : 0 ≤ M₁ μ * ‖ψ.1‖ := mul_nonneg (hM₁_nn μ) (norm_nonneg _)
    have h3 : 0 ≤ M₂ μ * ‖(Hf d).toPMap ψ‖ := mul_nonneg (hM₂_nn μ) (norm_nonneg _)
    linarith only [h1, h2, h3]
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [K]; ring))

/-- Pure real-algebra quadratic reduction for the commutator a priori bound. -/
private lemma quad_commutator_reduction {κ K₁ K₂ K₃ X Y N : ℝ}
    (hκ : 0 < κ) (_hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hN : 0 ≤ N)
    (hineq : κ ^ 2 * X ^ 2 ≤ X * Y + K₁ * N * X + K₂ * N ^ 2 + K₃ * N * Y) :
    X ≤ Real.sqrt (2 * (1 / κ ^ 2 + K₁ ^ 2 / κ ^ 2 + K₂ + K₃) / κ ^ 2) * (Y + N) := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hy1 : X * Y ≤ (κ ^ 2 / 4) * X ^ 2 + (1 / κ ^ 2) * Y ^ 2 := by
    have hsq : 0 ≤ (κ * X / 2 - Y / κ) ^ 2 := sq_nonneg _
    have hexp : (κ * X / 2 - Y / κ) ^ 2 = (κ ^ 2 / 4) * X ^ 2 + (1 / κ ^ 2) * Y ^ 2 - X * Y := by
      field_simp [hκ.ne']; ring
    linarith only [hsq, hexp]
  have hy2 : K₁ * N * X ≤ (κ ^ 2 / 4) * X ^ 2 + (K₁ ^ 2 / κ ^ 2) * N ^ 2 := by
    have hsq : 0 ≤ (κ * X / 2 - K₁ * N / κ) ^ 2 := sq_nonneg _
    have hexp : (κ * X / 2 - K₁ * N / κ) ^ 2 =
        (κ ^ 2 / 4) * X ^ 2 + (K₁ ^ 2 / κ ^ 2) * N ^ 2 - K₁ * N * X := by
      field_simp [hκ.ne']; ring
    linarith only [hsq, hexp]
  have hy3 : K₃ * N * Y ≤ (K₃ / 2) * N ^ 2 + (K₃ / 2) * Y ^ 2 := by
    have hsq : 0 ≤ (N - Y) ^ 2 := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ K₃ / 2)
    linarith only [hm]
  let a : ℝ := 1 / κ ^ 2 + K₃ / 2
  let b : ℝ := K₁ ^ 2 / κ ^ 2 + K₂ + K₃ / 2
  let M : ℝ := 1 / κ ^ 2 + K₁ ^ 2 / κ ^ 2 + K₂ + K₃
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hM_eq : a + b = M := by dsimp only [a, b, M]; ring
  have hY2 : Y ^ 2 ≤ (Y + N) ^ 2 := by nlinarith
  have hN2 : N ^ 2 ≤ (Y + N) ^ 2 := by nlinarith
  have hstep : (κ ^ 2 / 2) * X ^ 2 ≤ M * (Y + N) ^ 2 := by
    have h1 : (κ ^ 2 / 2) * X ^ 2 ≤ a * Y ^ 2 + b * N ^ 2 := by
      dsimp only [a, b]; linarith only [hineq, hy1, hy2, hy3]
    have h2 : a * Y ^ 2 ≤ a * (Y + N) ^ 2 := mul_le_mul_of_nonneg_left hY2 ha
    have h3 : b * N ^ 2 ≤ b * (Y + N) ^ 2 := mul_le_mul_of_nonneg_left hN2 hb
    linarith only [h1, h2, h3, show (a + b) * (Y + N) ^ 2 = M * (Y + N) ^ 2 from
      congrArg (· * (Y + N) ^ 2) hM_eq]
  have hX2 : X ^ 2 ≤ (Real.sqrt (2 * M / κ ^ 2) * (Y + N)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 / κ ^ 2)
    have hl : (2 / κ ^ 2) * ((κ ^ 2 / 2) * X ^ 2) = X ^ 2 := by field_simp [hκ2.ne']
    have hr : (2 / κ ^ 2) * (M * (Y + N) ^ 2) = (2 * M / κ ^ 2) * (Y + N) ^ 2 := by ring
    linarith only [hmul, hl, hr]
  exact (sq_le_sq₀ hX (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hY hN))).mp hX2

/-- **`P`-uniform and `t ∈ [0, 1]`-uniform commutator a priori bound**:
there exists `C ≥ 0` (independent of `P : Vec d` and `t ∈ [0, 1]`) such that for all
`ψ ∈ D(H_f) ∩ D(P_f²)`,
`‖H_0(P) ψ‖ ≤ C * (‖H_0(P) ψ + t V₁(P) ψ + t² V₂ ψ‖ + ‖ψ‖)`. -/
theorem fiber_apriori_bound_unif {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : Vec d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ψ : (fiberFreeOp c κ hc hκ P).toPMap.domain,
          ‖(fiberFreeOp c κ hc hκ P).toPMap ψ‖ ≤
            C * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ +
              (t : ℂ) • fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ +
              ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨ψ.1, ψ.2⟩‖ + ‖ψ.1‖) := by
  let α : ℝ := ∑ μ : Fin d, ‖couplingVecSqrtOmega data 0 μ‖ ^ 2
  let β : ℝ := ∑ μ : Fin d, ‖couplingVecOmega data 0 μ‖ ^ 2
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let K₁ : ℝ := c * |e| * α
  let K₂ : ℝ := (c / 2) * |e| * β
  let K₃ : ℝ := (1 / 2) * |e|
  let C_Hf : ℝ := Real.sqrt (2 * (1 / κ ^ 2 + K₁ ^ 2 / κ ^ 2 + K₂ + K₃) / κ ^ 2)
  have hCHf_nn : 0 ≤ C_Hf := Real.sqrt_nonneg _
  obtain ⟨K_V1, hKV1_nn, hKV1⟩ := fiberCrossOp_bound_unif data c e κ hc hκ
  obtain ⟨K_V2, hKV2_nn, hKV2⟩ := fiberQuadOp_bound_unif data c e hc
  let C : ℝ := 2 * (1 + (K_V1 + K_V2) * (C_Hf + 1))
  have hC_nn : 0 ≤ C := by positivity
  -- Step 1: prove the uniform `H_f` bound `‖H_f u‖ ≤ C_Hf * (‖H_t(P) u‖ + ‖u‖)` on `ballCore d`.
  have hcore_Hf : ∀ (P : Vec d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : FockSpace (TransversePhotonSpace d)} (hu : u ∈ ballCore d),
        ‖(Hf d).toPMap ⟨u, ballCore_le_Hf_domain d hu⟩‖ ≤
          C_Hf * (‖(fiberFreeOp c κ hc hκ P).toPMap
              ⟨u, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hu) (ballCore_le_PfSq_domain d hu)⟩ +
            (t : ℂ) • fiberCrossOp data c e P ⟨u, ballCore_le_Hf_domain d hu, ballCore_le_PfSq_domain d hu⟩ +
            ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨u, ballCore_le_Hf_domain d hu, ballCore_le_PfSq_domain d hu⟩‖ +
            ‖u‖) := fun P t ht {u} hu => by
    let e' : ℝ := t * e
    have he'_abs : |e'| ≤ |e| := by
      dsimp only [e']; rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg e) ht.2
    have hu_Hf : u ∈ (Hf d).toPMap.domain := ballCore_le_Hf_domain d hu
    have hu_PfSq : u ∈ (PfSq d).toPMap.domain := ballCore_le_PfSq_domain d hu
    have hu_Hfc : u ∈ finiteParticleCore (photonEnergyOp d).toPMap.domain := ballCore_le_Hf_core d hu
    have hu_Pfi : u ∈ finiteParticleCore (⨅ ν : Fin d, (photonMomentumOp d ν).toPMap.domain) :=
      ballCore_le_Pf_iInf_core d hu
    have hu_fin : u ∈ finiteParticle (TransversePhotonSpace d) :=
      finiteParticleCore_le_finiteParticle _ hu_Hfc
    let Hfu : FockSpace (TransversePhotonSpace d) := (Hf d).toPMap ⟨u, hu_Hf⟩
    have hHfu_ball : Hfu ∈ ballCore d := Hf_mem_ballCore hu
    have hHfu_Hf : Hfu ∈ (Hf d).toPMap.domain := ballCore_le_Hf_domain d hHfu_ball
    have hHfu_PfSq : Hfu ∈ (PfSq d).toPMap.domain := ballCore_le_PfSq_domain d hHfu_ball
    let Tu : Fin d → FockSpace (TransversePhotonSpace d) := fun μ =>
      shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
      (e' : ℂ) • fieldOp (couplingVec data 0 μ) ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩
    let THfu : Fin d → FockSpace (TransversePhotonSpace d) := fun μ =>
      shiftedPfMap P μ ⟨Hfu, hHfu_PfSq.1⟩ -
      (e' : ℂ) • fieldOp (couplingVec data 0 μ) ⟨Hfu, Hf_domain_le_createDomain_couplingVec data 0 μ hHfu_Hf⟩
    -- Domain memberships for `Tu μ`.
    have hAu_Hf : ∀ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ ∈ (Hf d).toPMap.domain := fun μ =>
      mem_Hf_of_core (Submodule.add_mem _
        (create_mem_finiteParticleCore (couplingVec_mem_photonEnergyOp_domain data 0 μ) hu_Hfc)
        (annihilate_mem_finiteParticleCore (couplingVec data 0 μ) hu_Hfc))
    have hAu_Pf : ∀ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ ∈ (Pf d μ).toPMap.domain := fun μ =>
      mem_Pf_of_core μ (Submodule.add_mem _
        (create_mem_finiteParticleCore (couplingVec_mem_photonMomentumOp_domain data 0 μ μ)
          (mem_Pf_core_of_iInf μ hu_Pfi))
        (annihilate_mem_finiteParticleCore (couplingVec data 0 μ) (mem_Pf_core_of_iInf μ hu_Pfi)))
    have hsh_ball : ∀ μ : Fin d, shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ ∈ ballCore d := fun μ =>
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hu) (Pf_mem_ballCore μ hu)
    have hTu_Hf : ∀ μ : Fin d, Tu μ ∈ (Hf d).toPMap.domain := fun μ =>
      Submodule.sub_mem _ (ballCore_le_Hf_domain d (hsh_ball μ)) (Submodule.smul_mem _ _ (hAu_Hf μ))
    have hTu_Pf : ∀ μ : Fin d, Tu μ ∈ (Pf d μ).toPMap.domain := fun μ =>
      Submodule.sub_mem _ (ballCore_le_Pf_domain d μ (hsh_ball μ)) (Submodule.smul_mem _ _ (hAu_Pf μ))
    have hTu_cr : ∀ μ : Fin d, Tu μ ∈ createDomain (couplingVec data 0 μ) := fun μ =>
      Hf_domain_le_createDomain_couplingVec data 0 μ (hTu_Hf μ)
    let TTu : Fin d → FockSpace (TransversePhotonSpace d) := fun μ =>
      ((P μ : ℝ) : ℂ) • Tu μ - (Pf d μ).toPMap ⟨Tu μ, hTu_Pf μ⟩ -
      (e' : ℂ) • fieldOp (couplingVec data 0 μ) ⟨Tu μ, hTu_cr μ⟩
    let Htu : FockSpace (TransversePhotonSpace d) :=
      (fiberFreeOp c κ hc hκ P).toPMap ⟨u, mem_fiberFreeOp_domain hu_Hf hu_PfSq⟩ +
      (t : ℂ) • fiberCrossOp data c e P ⟨u, hu_Hf, hu_PfSq⟩ +
      ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨u, hu_Hf, hu_PfSq⟩
    -- Exact factorization `H_t(P) u = κ² H_f u + (c / 2) ∑_μ T_μ (T_μ u)` on `ballCore d`.
    have hHtu_eq : Htu = ((κ ^ 2 : ℝ) : ℂ) • Hfu + ((c / 2 : ℝ) : ℂ) • ∑ μ : Fin d, TTu μ := by
      have hsum_TT : ∑ μ : Fin d, TTu μ =
          shiftedPfSqOp P ⟨u, mem_shiftedPfSqOp_domain P hu_PfSq⟩ -
          ((2 * e' : ℝ) : ℂ) • (∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
            ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩) +
          ((e' ^ 2 : ℝ) : ℂ) • (∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
            ⟨fieldOp (couplingVec data 0 μ) ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨u, hu_Hf⟩⟩) := by
        have hterm : ∀ μ : Fin d, TTu μ =
            (((P μ : ℝ) : ℂ) • shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
              (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                ballCore_le_Pf_domain d μ (hsh_ball μ)⟩) -
            (e' : ℂ) • (((P μ : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
                ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ -
              (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
                ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩) -
            (e' : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ +
            ((e' ^ 2 : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨fieldOp (couplingVec data 0 μ) ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩,
                fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨u, hu_Hf⟩⟩ := fun μ => by
          dsimp only [TTu, Tu]
          have hPf_sub : (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
                (e' : ℂ) • fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hTu_Pf μ⟩ =
              (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Pf_domain d μ (hsh_ball μ)⟩ -
              (e' : ℂ) • (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
                ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩ := by
            have h1 : (⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
                  (e' : ℂ) • fieldOp (couplingVec data 0 μ)
                    ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hTu_Pf μ⟩ :
                  (Pf d μ).toPMap.domain) =
                ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Pf_domain d μ (hsh_ball μ)⟩ -
                (e' : ℂ) • ⟨fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩ :=
              Subtype.ext rfl
            rw [h1, (Pf d μ).toPMap.map_sub, (Pf d μ).toPMap.map_smul]
          have hA_sub : fieldOp (couplingVec data 0 μ) ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
                (e' : ℂ) • fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hTu_cr μ⟩ =
              fieldOp (couplingVec data 0 μ)
                ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                  Hf_form_domain_le_createDomain_couplingVec data 0 μ
                    (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ -
              (e' : ℂ) • fieldOp (couplingVec data 0 μ)
                ⟨fieldOp (couplingVec data 0 μ) ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩,
                  fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨u, hu_Hf⟩⟩ := by
            have h1 : fieldOp (couplingVec data 0 μ) ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
                  (e' : ℂ) • fieldOp (couplingVec data 0 μ)
                    ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hTu_cr μ⟩ =
                fieldOp (couplingVec data 0 μ)
                  (⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                      Hf_form_domain_le_createDomain_couplingVec data 0 μ
                        (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ -
                    (e' : ℂ) • ⟨fieldOp (couplingVec data 0 μ)
                      ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩,
                      fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨u, hu_Hf⟩⟩) :=
              congrArg (fieldOp (couplingVec data 0 μ)) (Subtype.ext rfl)
            rw [h1, (fieldOp (couplingVec data 0 μ)).map_sub, (fieldOp (couplingVec data 0 μ)).map_smul]
          rw [hPf_sub, hA_sub, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
          have hsq : ((e' : ℂ) * (e' : ℂ)) = ((e' ^ 2 : ℝ) : ℂ) := by push_cast; ring
          have hcomm_ce : ((P μ : ℝ) : ℂ) * (e' : ℂ) = (e' : ℂ) * ((P μ : ℝ) : ℂ) := mul_comm _ _
          rw [hsq, hcomm_ce]; abel
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
        have h1 : ∑ μ : Fin d, (((P μ : ℝ) : ℂ) • shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
              (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                ballCore_le_Pf_domain d μ (hsh_ball μ)⟩) =
            shiftedPfSqOp P ⟨u, mem_shiftedPfSqOp_domain P hu_PfSq⟩ := by
          have hstep : ∀ μ : Fin d, ((P μ : ℝ) : ℂ) • shiftedPfMap P μ ⟨u, hu_PfSq.1⟩ -
                (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                  ballCore_le_Pf_domain d μ (hsh_ball μ)⟩ =
              (((P μ) ^ 2 : ℝ) : ℂ) • u - (2 : ℂ) • (((P μ : ℝ) : ℂ) •
                (Pf d μ).toPMap ⟨u, (mem_iInf_submodule _ _).mp hu_PfSq.1 μ⟩) +
              (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hu)⟩ := fun μ => by
            have hPf_sh : (Pf d μ).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                  ballCore_le_Pf_domain d μ (hsh_ball μ)⟩ =
                ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩ -
                (Pf d μ).toPMap ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                  ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hu)⟩ := by
              have hs : (⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                    ballCore_le_Pf_domain d μ (hsh_ball μ)⟩ : (Pf d μ).toPMap.domain) =
                  ((P μ : ℝ) : ℂ) • ⟨u, ballCore_le_Pf_domain d μ hu⟩ -
                  ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                    ballCore_le_Pf_domain d μ (Pf_mem_ballCore μ hu)⟩ := Subtype.ext rfl
              rw [hs, (Pf d μ).toPMap.map_sub, (Pf d μ).toPMap.map_smul]
            rw [hPf_sh]
            dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
            rw [smul_sub, smul_smul]
            have hsqP : ((P μ : ℝ) : ℂ) * ((P μ : ℝ) : ℂ) = (((P μ) ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
            have hPf_smul : ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩ =
                ((P μ : ℝ) : ℂ) • (Pf d μ).toPMap ⟨u, (mem_iInf_submodule _ _).mp hu_PfSq.1 μ⟩ :=
              congrArg (((P μ : ℝ) : ℂ) • ·) (congrArg (Pf d μ).toPMap (Subtype.ext rfl))
            rw [hsqP, hPf_smul, two_smul]; abel
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
            ← PfSq_apply_ballCore hu]
          have hnormP : (∑ μ : Fin d, (((P μ) ^ 2 : ℝ) : ℂ)) = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
          rw [hnormP]; rfl
        have h2 : ∑ μ : Fin d, (((P μ : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
                ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ -
              (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
                ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩) =
            ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
              ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ := by
          have hsub0 : (∑ μ : Fin d, (((P μ : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ -
                (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩)) -
              (∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
                ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                  Hf_form_domain_le_createDomain_couplingVec data 0 μ
                    (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩) =
              -(∑ μ : Fin d, pfFieldCommTerm data 0 μ hu_Pfi) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hA_sh : fieldOp (couplingVec data 0 μ)
                  ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                    Hf_form_domain_le_createDomain_couplingVec data 0 μ
                      (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ =
                ((P μ : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
                  ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ -
                fieldOp (couplingVec data 0 μ)
                  ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                    Hf_domain_le_createDomain_couplingVec data 0 μ
                      (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩ := by
              have hs : fieldOp (couplingVec data 0 μ)
                    ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩,
                      Hf_form_domain_le_createDomain_couplingVec data 0 μ
                        (shiftedPf_mem_Hf_form_and_bound P μ hu_Hf hu_PfSq).1⟩ =
                  fieldOp (couplingVec data 0 μ)
                    (((P μ : ℝ) : ℂ) • ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩ -
                      ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                        Hf_domain_le_createDomain_couplingVec data 0 μ
                          (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩) :=
                congrArg (fieldOp (couplingVec data 0 μ)) (Subtype.ext rfl)
              rw [hs, (fieldOp (couplingVec data 0 μ)).map_sub, (fieldOp (couplingVec data 0 μ)).map_smul]
            have hcomm : pfFieldCommTerm data 0 μ hu_Pfi =
                (Pf d μ).toPMap ⟨fieldOp (couplingVec data 0 μ)
                    ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Pf μ⟩ -
                fieldOp (couplingVec data 0 μ)
                  ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
                    Hf_domain_le_createDomain_couplingVec data 0 μ
                      (ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu))⟩ :=
              congrArg₂ (· - ·)
                (congrArg (Pf d μ).toPMap (Subtype.ext (fieldOp_eq_of_eq rfl rfl _ _)))
                (fieldOp_eq_of_eq rfl (congrArg (Pf d μ).toPMap (Subtype.ext rfl)) _ _)
            rw [hA_sh, hcomm]; abel
          rw [sum_commutator_Pf_fieldOp_eq_zero data 0 hu_Pfi, neg_zero] at hsub0
          exact sub_eq_zero.mp hsub0
        rw [h1, h2]
        have h2e : ((2 * e' : ℝ) : ℂ) = (e' : ℂ) + (e' : ℂ) := by push_cast; ring
        rw [h2e, add_smul]; abel
      rw [hsum_TT]
      dsimp only [Htu, Hfu]
      change (((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨u, hu_Hf⟩ +
            ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨u, mem_shiftedPfSqOp_domain P hu_PfSq⟩) +
          (t : ℂ) • (-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, _)) +
          ((t ^ 2 : ℝ) : ℂ) • (((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d, _) = _
      rw [smul_add, smul_sub, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
      have hce1 : (t : ℂ) * ((c * e : ℝ) : ℂ) = ((c / 2 : ℝ) : ℂ) * ((2 * e' : ℝ) : ℂ) := by
        dsimp only [e']; push_cast; ring
      have hce2 : ((t ^ 2 : ℝ) : ℂ) * ((c * e ^ 2 / 2 : ℝ) : ℂ) =
          ((c / 2 : ℝ) : ℂ) * ((e' ^ 2 : ℝ) : ℂ) := by
        dsimp only [e']; push_cast; ring
      rw [hce1, hce2]; abel
    -- Symmetry of `T_μ`: `⟪w, T_μ (T_μ u)⟫ = ⟪T_μ w, T_μ u⟫` for `w ∈ {u, Hfu}`.
    have hsym_T : ∀ (μ : Fin d) {w : FockSpace (TransversePhotonSpace d)} (hw : w ∈ ballCore d),
        ⟪w, TTu μ⟫_ℂ =
          ⟪shiftedPfMap P μ ⟨w, (ballCore_le_PfSq_domain d hw).1⟩ -
            (e' : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨w, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hw)⟩,
            Tu μ⟫_ℂ := fun μ {w} hw => by
      dsimp only [TTu]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have h1 : ⟪shiftedPfMap P μ ⟨w, (ballCore_le_PfSq_domain d hw).1⟩, Tu μ⟫_ℂ =
          ((P μ : ℝ) : ℂ) * ⟪w, Tu μ⟫_ℂ - ⟪w, (Pf d μ).toPMap ⟨Tu μ, hTu_Pf μ⟩⟫_ℂ := by
        dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        congr 1
        exact (Pf d μ).isSymmetric ⟨w, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d hw).1 μ⟩
          ⟨Tu μ, hTu_Pf μ⟩
      have h2 : ⟪fieldOp (couplingVec data 0 μ)
              ⟨w, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hw)⟩,
            Tu μ⟫_ℂ =
          ⟪w, fieldOp (couplingVec data 0 μ) ⟨Tu μ, hTu_cr μ⟩⟫_ℂ :=
        fieldOp_isFormalAdjoint (couplingVec data 0 μ)
          ⟨w, Hf_domain_le_createDomain_couplingVec data 0 μ (ballCore_le_Hf_domain d hw)⟩
          ⟨Tu μ, hTu_cr μ⟩
      rw [h1, h2]
    -- Bound (1): `∑_μ ‖T_μ u‖² ≤ (2 / c) * ‖u‖ * ‖H_t(P) u‖`.
    have hT_sq_le : ∑ μ : Fin d, ‖Tu μ‖ ^ 2 ≤ (2 / c) * (‖u‖ * ‖Htu‖) := by
      have hinner_u : (⟪u, Htu⟫_ℂ).re =
          κ ^ 2 * (⟪u, Hfu⟫_ℂ).re + (c / 2) * ∑ μ : Fin d, ‖Tu μ‖ ^ 2 := by
        rw [hHtu_eq, inner_add_right, inner_smul_right, inner_smul_right, inner_sum,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
        congr 2
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hsym_T μ hu, inner_self_re_eq]
      have hHf_nn : 0 ≤ (⟪u, Hfu⟫_ℂ).re := by
        simpa [Hfu, zero_mul] using (Hf_isSemiboundedBelow_zero d).2 ⟨u, hu_Hf⟩
      have hcs : (⟪u, Htu⟫_ℂ).re ≤ ‖u‖ * ‖Htu‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hhalf : (c / 2) * ∑ μ : Fin d, ‖Tu μ‖ ^ 2 ≤ ‖u‖ * ‖Htu‖ := by
        have h1 : 0 ≤ κ ^ 2 * (⟪u, Hfu⟫_ℂ).re := mul_nonneg (sq_nonneg κ) hHf_nn
        linarith only [hinner_u, h1, hcs]
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / c)
      have hl : (2 / c) * ((c / 2) * ∑ μ : Fin d, ‖Tu μ‖ ^ 2) = ∑ μ : Fin d, ‖Tu μ‖ ^ 2 := by
        field_simp [hc.ne']
      linarith only [hmul, hl]
    -- Commutator identity: `T_μ (H_f u) = H_f (T_μ u) + e' • conjField (ω u_μ(0)) u`.
    have hcomm_T : ∀ μ : Fin d, THfu μ = (Hf d).toPMap ⟨Tu μ, hTu_Hf μ⟩ +
        (e' : ℂ) • conjField (couplingVecOmega data 0 μ)
          ⟨u, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
            (Hf_form_domain_le_createDomain_couplingVecOmega data 0 μ) hu_Hf⟩ := fun μ => by
      have hHf_Tu : (Hf d).toPMap ⟨Tu μ, hTu_Hf μ⟩ =
          (Hf d).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Hf_domain d (hsh_ball μ)⟩ -
          (e' : ℂ) • (Hf d).toPMap ⟨fieldOp (couplingVec data 0 μ)
            ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Hf μ⟩ := by
        have hs : (⟨Tu μ, hTu_Hf μ⟩ : (Hf d).toPMap.domain) =
            ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Hf_domain d (hsh_ball μ)⟩ -
            (e' : ℂ) • ⟨fieldOp (couplingVec data 0 μ)
              ⟨u, Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf⟩, hAu_Hf μ⟩ := Subtype.ext rfl
        rw [hs, (Hf d).toPMap.map_sub, (Hf d).toPMap.map_smul]
      have hHf_sh : (Hf d).toPMap ⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Hf_domain d (hsh_ball μ)⟩ =
          shiftedPfMap P μ ⟨Hfu, hHfu_PfSq.1⟩ := by
        have hs : (⟨shiftedPfMap P μ ⟨u, hu_PfSq.1⟩, ballCore_le_Hf_domain d (hsh_ball μ)⟩ :
              (Hf d).toPMap.domain) =
            ((P μ : ℝ) : ℂ) • ⟨u, hu_Hf⟩ -
            ⟨(Pf d μ).toPMap ⟨u, ballCore_le_Pf_domain d μ hu⟩,
              ballCore_le_Hf_domain d (Pf_mem_ballCore μ hu)⟩ := Subtype.ext rfl
        rw [hs, (Hf d).toPMap.map_sub, (Hf d).toPMap.map_smul]
        dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk, Hfu]
        congr 1
        have hc1 := Hf_Pf_comm_ballCore μ hu
        have hPf_eq : (Pf d μ).toPMap ⟨(Hf d).toPMap ⟨u, hu_Hf⟩,
              ballCore_le_Pf_domain d μ (Hf_mem_ballCore hu)⟩ =
            (Pf d μ).toPMap ⟨(Hf d).toPMap ⟨u, hu_Hf⟩,
              (mem_iInf_submodule _ _).mp hHfu_PfSq.1 μ⟩ :=
          congrArg (Pf d μ).toPMap (Subtype.ext rfl)
        exact hc1.trans hPf_eq
      have hHf_A := commutator_Hf_fieldOp_couplingVec data 0 μ hu_Hfc
        (Hf_domain_le_createDomain_couplingVec data 0 μ hu_Hf)
        (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
          (Hf_form_domain_le_createDomain_couplingVecOmega data 0 μ) hu_Hf)
        hu_Hf (hAu_Hf μ) (Hf_domain_le_createDomain_couplingVec data 0 μ hHfu_Hf)
      rw [hHf_Tu, hHf_sh]
      dsimp only [THfu, Hfu]
      rw [← hHf_A, smul_sub]; abel
    -- Bound (2): `κ² ‖H_f u‖² ≤ ‖H_f u‖ ‖H_t(P) u‖ + (c / 2) |e| ∑_μ ‖B_μ u‖ ‖T_μ u‖`.
    let Bu : Fin d → FockSpace (TransversePhotonSpace d) := fun μ =>
      conjField (couplingVecOmega data 0 μ)
        ⟨u, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain.trans
          (Hf_form_domain_le_createDomain_couplingVecOmega data 0 μ) hu_Hf⟩
    have hB_sq_le : ∑ μ : Fin d, ‖Bu μ‖ ^ 2 ≤ 4 * α * (‖u‖ * ‖Hfu‖) + 2 * β * ‖u‖ ^ 2 := by
      have hcs_Hf : (⟪u, Hfu⟫_ℂ).re ≤ ‖u‖ * ‖Hfu‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h1 : ∑ μ : Fin d, ‖Bu μ‖ ^ 2 ≤
          4 * α * (⟪u, Hfu⟫_ℂ).re + 2 * β * ‖u‖ ^ 2 := by
        dsimp only [α, β]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun μ _ => ?_
        have h := norm_conjField_couplingVecOmega_sq_le_Hf data 0 μ ⟨u, hu_Hf⟩
        simpa only [Bu, Hfu, mul_assoc] using h
      have h2 := mul_le_mul_of_nonneg_left hcs_Hf (by positivity : 0 ≤ 4 * α)
      linarith only [h1, h2]
    have hmain : κ ^ 2 * ‖Hfu‖ ^ 2 ≤
        ‖Hfu‖ * ‖Htu‖ + K₁ * ‖u‖ * ‖Hfu‖ + K₂ * ‖u‖ ^ 2 + K₃ * ‖u‖ * ‖Htu‖ := by
      have hinner_Hf : (⟪Hfu, Htu⟫_ℂ).re =
          κ ^ 2 * ‖Hfu‖ ^ 2 + (c / 2) * ∑ μ : Fin d, (⟪THfu μ, Tu μ⟫_ℂ).re := by
        rw [hHtu_eq, inner_add_right, inner_smul_right, inner_smul_right, inner_sum,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum,
          inner_self_re_eq]
        congr 2
        refine Finset.sum_congr rfl fun μ _ => ?_
        exact congrArg Complex.re (hsym_T μ hHfu_ball)
      have hterm_ge : ∀ μ : Fin d,
          -(|e| * ((1 / 2) * ‖Bu μ‖ ^ 2 + (1 / 2) * ‖Tu μ‖ ^ 2)) ≤ (⟪THfu μ, Tu μ⟫_ℂ).re := fun μ => by
        rw [hcomm_T μ, inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
          Complex.re_ofReal_mul]
        have hHf_nn : 0 ≤ (⟪(Hf d).toPMap ⟨Tu μ, hTu_Hf μ⟩, Tu μ⟫_ℂ).re := by
          have hs := (Hf d).isSymmetric ⟨Tu μ, hTu_Hf μ⟩ ⟨Tu μ, hTu_Hf μ⟩
          rw [hs]
          simpa [zero_mul] using (Hf_isSemiboundedBelow_zero d).2 ⟨Tu μ, hTu_Hf μ⟩
        have hcs_BT : |e' * (⟪Bu μ, Tu μ⟫_ℂ).re| ≤ |e| * (‖Bu μ‖ * ‖Tu μ‖) := by
          rw [abs_mul]
          calc |e'| * |(⟪Bu μ, Tu μ⟫_ℂ).re|
              ≤ |e| * |(⟪Bu μ, Tu μ⟫_ℂ).re| := mul_le_mul_of_nonneg_right he'_abs (abs_nonneg _)
            _ ≤ |e| * (‖Bu μ‖ * ‖Tu μ‖) :=
                mul_le_mul_of_nonneg_left
                  ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (abs_nonneg e)
        have hneg_le : -(|e| * (‖Bu μ‖ * ‖Tu μ‖)) ≤ e' * (⟪Bu μ, Tu μ⟫_ℂ).re := by
          have := neg_abs_le (e' * (⟪Bu μ, Tu μ⟫_ℂ).re); linarith only [this, hcs_BT]
        have hamgm : ‖Bu μ‖ * ‖Tu μ‖ ≤ (1 / 2) * ‖Bu μ‖ ^ 2 + (1 / 2) * ‖Tu μ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Bu μ‖ - ‖Tu μ‖)]
        have hamgm' := mul_le_mul_of_nonneg_left hamgm (abs_nonneg e)
        linarith only [hHf_nn, hneg_le, hamgm']
      have hsum_ge : -(|e| * ((1 / 2) * ∑ μ : Fin d, ‖Bu μ‖ ^ 2 + (1 / 2) * ∑ μ : Fin d, ‖Tu μ‖ ^ 2)) ≤
          ∑ μ : Fin d, (⟪THfu μ, Tu μ⟫_ℂ).re := by
        calc -(|e| * ((1 / 2) * ∑ μ : Fin d, ‖Bu μ‖ ^ 2 + (1 / 2) * ∑ μ : Fin d, ‖Tu μ‖ ^ 2))
            = ∑ μ : Fin d, -(|e| * ((1 / 2) * ‖Bu μ‖ ^ 2 + (1 / 2) * ‖Tu μ‖ ^ 2)) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ∑ μ : Fin d, (⟪THfu μ, Tu μ⟫_ℂ).re := Finset.sum_le_sum fun μ _ => hterm_ge μ
      have hcs_H : (⟪Hfu, Htu⟫_ℂ).re ≤ ‖Hfu‖ * ‖Htu‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hstep_c := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ c / 2)
      have hB_c := mul_le_mul_of_nonneg_left hB_sq_le (by positivity : 0 ≤ (c / 2) * |e| * (1 / 2))
      have hT_c := mul_le_mul_of_nonneg_left hT_sq_le (by positivity : 0 ≤ (c / 2) * |e| * (1 / 2))
      have hT_simp : (c / 2) * |e| * (1 / 2) * ((2 / c) * (‖u‖ * ‖Htu‖)) = K₃ * ‖u‖ * ‖Htu‖ := by
        dsimp only [K₃]; field_simp [hc.ne']
      have hB_simp : (c / 2) * |e| * (1 / 2) * (4 * α * (‖u‖ * ‖Hfu‖) + 2 * β * ‖u‖ ^ 2) =
          K₁ * ‖u‖ * ‖Hfu‖ + K₂ * ‖u‖ ^ 2 := by
        dsimp only [K₁, K₂]; ring
      linarith only [hinner_Hf, hcs_H, hstep_c, hB_c, hT_c, hT_simp, hB_simp]
    exact quad_commutator_reduction hκ (by positivity) (by positivity) (by positivity)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hmain
  -- Step 2: deduce `‖H_0(P) u‖ ≤ C * (‖H_t(P) u‖ + ‖u‖)` on `ballCore d`.
  have hcore_H0 : ∀ (P : Vec d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : FockSpace (TransversePhotonSpace d)} (hu : u ∈ ballCore d),
        ‖(fiberFreeOp c κ hc hκ P).toPMap
            ⟨u, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hu) (ballCore_le_PfSq_domain d hu)⟩‖ ≤
          C * (‖(fiberFreeOp c κ hc hκ P).toPMap
              ⟨u, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hu) (ballCore_le_PfSq_domain d hu)⟩ +
            (t : ℂ) • fiberCrossOp data c e P ⟨u, ballCore_le_Hf_domain d hu, ballCore_le_PfSq_domain d hu⟩ +
            ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨u, ballCore_le_Hf_domain d hu, ballCore_le_PfSq_domain d hu⟩‖ +
            ‖u‖) := fun P t ht {u} hu => by
    let u0 : (fiberFreeOp c κ hc hκ P).toPMap.domain :=
      ⟨u, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d hu) (ballCore_le_PfSq_domain d hu)⟩
    let H0u := (fiberFreeOp c κ hc hκ P).toPMap u0
    let V1u := fiberCrossOp data c e P ⟨u, u0.2⟩
    let V2u := fiberQuadOp data c e ⟨u, u0.2⟩
    let Htu := H0u + (t : ℂ) • V1u + ((t ^ 2 : ℝ) : ℂ) • V2u
    have hsplit : H0u = Htu - (t : ℂ) • V1u - ((t ^ 2 : ℝ) : ℂ) • V2u := by
      dsimp only [Htu]; abel
    have htr : ‖H0u‖ ≤ ‖Htu‖ + ‖V1u‖ + ‖V2u‖ := by
      rw [hsplit]
      have h1 : ‖Htu - (t : ℂ) • V1u - ((t ^ 2 : ℝ) : ℂ) • V2u‖ ≤
          ‖Htu‖ + ‖(t : ℂ) • V1u‖ + ‖((t ^ 2 : ℝ) : ℂ) • V2u‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      have ht1 : ‖(t : ℂ) • V1u‖ ≤ ‖V1u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have ht2 : ‖((t ^ 2 : ℝ) : ℂ) • V2u‖ ≤ ‖V2u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [ht.1, ht.2])
      linarith only [h1, ht1, ht2]
    have hV1 := hKV1 P u0
    have hV2 := hKV2 ⟨u, ballCore_le_Hf_domain d hu⟩ (ballCore_le_PfSq_domain d hu)
    have hHf := hcore_Hf P t ht hu
    have hKV_mul := mul_le_mul_of_nonneg_left hHf (add_nonneg hKV1_nn hKV2_nn)
    have hC_eq : C * (‖Htu‖ + ‖u‖) = 2 * (‖Htu‖ + ‖u‖ + (K_V1 + K_V2) * (C_Hf * (‖Htu‖ + ‖u‖) + ‖u‖)) +
        2 * ((K_V1 + K_V2) * ‖Htu‖) := by dsimp only [C]; ring
    have hnn1 : 0 ≤ ‖u‖ := norm_nonneg _
    have hnn2 : 0 ≤ (K_V1 + K_V2) * ‖Htu‖ := mul_nonneg (add_nonneg hKV1_nn hKV2_nn) (norm_nonneg _)
    linarith only [htr, hV1, hV2, hKV_mul, hC_eq, hnn1, hnn2]
  -- Step 3: extend from `ballCore d` to all `ψ ∈ D(H_f) ∩ D(P_f²)` via `exists_seq_ballCore_tendsto_Hf_PfSq`.
  refine ⟨C, hC_nn, fun P t ht ψ => ?_⟩
  obtain ⟨u, hu, hu_lim, hHf_lim, hPf_lim, hPfSq_lim⟩ :=
    exists_seq_ballCore_tendsto_Hf_PfSq (fiberFreeOp_mem_Hf ψ.2) (fiberFreeOp_mem_PfSq ψ.2)
  have hshSq_lim : Tendsto (fun n => shiftedPfSqOp P
      ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩) atTop
      (𝓝 (shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P (fiberFreeOp_mem_PfSq ψ.2)⟩)) := by
    change Tendsto (fun n => ((‖P‖ ^ 2 : ℝ) : ℂ) • u n -
        (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩) +
        (PfSq d).toPMap ⟨u n, ballCore_le_PfSq_domain d (hu n)⟩) atTop _
    have hPf_lim' : ∀ μ : Fin d, Tendsto (fun n =>
        (Pf d μ).toPMap ⟨u n, (mem_iInf_submodule _ _).mp (ballCore_le_PfSq_domain d (hu n)).1 μ⟩)
        atTop (𝓝 ((Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (fiberFreeOp_mem_PfSq ψ.2).1 μ⟩)) :=
      fun μ => (hPf_lim μ).congr fun n => congrArg (Pf d μ).toPMap (Subtype.ext rfl)
    exact (((hu_lim.const_smul _).sub
      ((tendsto_finsetSum Finset.univ fun μ _ => (hPf_lim' μ).const_smul _).const_smul _)).add
      hPfSq_lim)
  have hH0_lim : Tendsto (fun n => (fiberFreeOp c κ hc hκ P).toPMap
      ⟨u n, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d (hu n)) (ballCore_le_PfSq_domain d (hu n))⟩)
      atTop (𝓝 ((fiberFreeOp c κ hc hκ P).toPMap ψ)) := by
    have heq : ∀ n, (fiberFreeOp c κ hc hκ P).toPMap
        ⟨u n, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d (hu n)) (ballCore_le_PfSq_domain d (hu n))⟩ =
        ((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P
          ⟨u n, mem_shiftedPfSqOp_domain P (ballCore_le_PfSq_domain d (hu n))⟩ := fun n =>
      congrArg₂ (· + ·)
        (congrArg (((κ ^ 2 : ℝ) : ℂ) • ·) (congrArg (Hf d).toPMap (Subtype.ext rfl)))
        (congrArg (((c / 2 : ℝ) : ℂ) • ·) (congrArg (shiftedPfSqOp P) (Subtype.ext rfl)))
    simp_rw [heq]
    exact (hHf_lim.const_smul _).add (hshSq_lim.const_smul _)
  have hV1_lim : Tendsto (fun n => fiberCrossOp data c e P
      ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩) atTop
      (𝓝 (fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hH0_lim
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hHf_lim
      have h3 := tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1).add
        ((tendsto_const_nhds (x := K_V1)).mul (h2.add h3)))
    let dψ : (fiberFreeOp c κ hc hκ P).toPMap.domain :=
      ⟨u n, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d (hu n)) (ballCore_le_PfSq_domain d (hu n))⟩ - ψ
    have hsubV : fiberCrossOp data c e P
          ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩ -
        fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ = fiberCrossOp data c e P ⟨dψ.1, dψ.2⟩ :=
      ((fiberCrossOp data c e P).map_sub _ _).symm
    have hsubH0 : (fiberFreeOp c κ hc hκ P).toPMap dψ =
        (fiberFreeOp c κ hc hκ P).toPMap
          ⟨u n, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d (hu n)) (ballCore_le_PfSq_domain d (hu n))⟩ -
        (fiberFreeOp c κ hc hκ P).toPMap ψ :=
      (fiberFreeOp c κ hc hκ P).toPMap.map_sub _ _
    have hsubHf : (Hf d).toPMap ⟨dψ.1, fiberFreeOp_mem_Hf dψ.2⟩ =
        (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ -
        (Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩ := by
      have hd : (⟨dψ.1, fiberFreeOp_mem_Hf dψ.2⟩ : (Hf d).toPMap.domain) =
          ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ - ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩ := Subtype.ext rfl
      rw [hd, (Hf d).toPMap.map_sub]
    rw [hsubV]
    have hbd := hKV1 P dψ
    have hnorm_d : ‖dψ.1‖ = ‖u n - ψ.1‖ := rfl
    simpa [one_div, hsubH0, hsubHf, hnorm_d] using hbd
  have hV2_lim : Tendsto (fun n => fiberQuadOp data c e
      ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩) atTop
      (𝓝 (fiberQuadOp data c e ⟨ψ.1, ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hHf_lim
      have h3 := tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
      simpa using (tendsto_const_nhds (x := K_V2)).mul (h2.add h3))
    let dψ : (Hf d).toPMap.domain :=
      ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ - ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩
    have hdPfSq : dψ.1 ∈ (PfSq d).toPMap.domain :=
      Submodule.sub_mem _ (ballCore_le_PfSq_domain d (hu n)) (fiberFreeOp_mem_PfSq ψ.2)
    have hsubV : fiberQuadOp data c e
          ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩ -
        fiberQuadOp data c e ⟨ψ.1, ψ.2⟩ = fiberQuadOp data c e ⟨dψ.1, dψ.2, hdPfSq⟩ :=
      ((fiberQuadOp data c e).map_sub _ _).symm
    have hsubHf : (Hf d).toPMap dψ =
        (Hf d).toPMap ⟨u n, ballCore_le_Hf_domain d (hu n)⟩ -
        (Hf d).toPMap ⟨ψ.1, fiberFreeOp_mem_Hf ψ.2⟩ :=
      (Hf d).toPMap.map_sub _ _
    rw [hsubV]
    have hbd := hKV2 dψ hdPfSq
    rwa [hsubHf] at hbd
  have hR_lim : Tendsto (fun n => C * (‖(fiberFreeOp c κ hc hκ P).toPMap
        ⟨u n, mem_fiberFreeOp_domain (ballCore_le_Hf_domain d (hu n)) (ballCore_le_PfSq_domain d (hu n))⟩ +
      (t : ℂ) • fiberCrossOp data c e P ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩ +
      ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨u n, ballCore_le_Hf_domain d (hu n), ballCore_le_PfSq_domain d (hu n)⟩‖ +
      ‖u n‖)) atTop
      (𝓝 (C * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ +
        (t : ℂ) • fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ +
        ((t ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨ψ.1, ψ.2⟩‖ + ‖ψ.1‖))) :=
    tendsto_const_nhds.mul
      ((((hH0_lim.add (tendsto_const_nhds.smul hV1_lim)).add (tendsto_const_nhds.smul hV2_lim)).norm).add
        hu_lim.norm)
  exact le_of_tendsto_of_tendsto hH0_lim.norm hR_lim (Eventually.of_forall fun n => hcore_H0 P t ht (hu n))

private lemma fiber_katoRellich_aux {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    IsSelfAdjoint (fiberSumOp data c e κ P) ∧
    (fiberSumOp data c e κ P).domain = (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain ∧
    (fiberSumOp data c e κ P).HasCore (ballCore d) := by
  obtain ⟨K₁, hK₁, hV₁⟩ := fiberCrossOp_bound_unif data c e κ hc hκ
  obtain ⟨K₂, hK₂, hV₂⟩ := fiberQuadOp_bound_unif data c e hc
  obtain ⟨C, hC, hap⟩ := fiber_apriori_bound_unif data c e κ hc hκ
  have hKR := katoRellichContinuationQuad_of_eq
    (H₀ := fiberFreeOp c κ hc hκ P)
    (V₁ := fiberCrossOp data c e P)
    (V₂ := fiberQuadOp data c e)
    (S := fiberSumOp data c e κ P)
    (fiberCrossOp_isSymmetric data c e P)
    (fiberQuadOp_isSymmetric data c e)
    (fun _ h => h)
    (fun _ h => h)
    (by positivity : 0 ≤ (1 / 2 : ℝ) + K₁ / κ ^ 2) hK₁
    (div_nonneg hK₂ (sq_nonneg κ)) hK₂ hC
    (fun x => by
      have h1 := hV₁ P x
      have hHf := norm_Hf_le_fiberFreeOp hc hκ P x
      have hHf' : ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖ ≤
          (1 / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖ := by
        have hmul := mul_le_mul_of_nonneg_left hHf (by positivity : 0 ≤ 1 / κ ^ 2)
        have hl : (1 / κ ^ 2) * (κ ^ 2 * ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖) =
            ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖ := by field_simp [hκ.ne']
        linarith only [hmul, hl]
      have hm := mul_le_mul_of_nonneg_left hHf' hK₁
      have hrew : K₁ * ((1 / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖) =
          (K₁ / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖ := by ring
      linarith only [h1, hm, hrew])
    (fun x => by
      have h2 := hV₂ ⟨x.1, fiberFreeOp_mem_Hf x.2⟩ (fiberFreeOp_mem_PfSq x.2)
      have hHf := norm_Hf_le_fiberFreeOp hc hκ P x
      have hHf' : ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖ ≤
          (1 / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖ := by
        have hmul := mul_le_mul_of_nonneg_left hHf (by positivity : 0 ≤ 1 / κ ^ 2)
        have hl : (1 / κ ^ 2) * (κ ^ 2 * ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖) =
            ‖(Hf d).toPMap ⟨x.1, fiberFreeOp_mem_Hf x.2⟩‖ := by field_simp [hκ.ne']
        linarith only [hmul, hl]
      have hm := mul_le_mul_of_nonneg_left hHf' hK₂
      have hrew : K₂ * ((1 / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖) =
          (K₂ / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap x‖ := by ring
      linarith only [h2, hm, hrew])
    (fun t ht x => hap P t ht x)
    (Submodule.ext fun _ => Iff.rfl)
    (fun _ => rfl)
  exact ⟨hKR.1, Submodule.ext fun _ => Iff.rfl, hKR.2.2 (ballCore d) (fiberFreeOp_hasCore_ballCore hc hκ P)⟩

private lemma fiberForm_toSesq_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (φ ψ : (fiberForm data c e κ hc hκ P).domain) :
    (fiberForm data c e κ hc hκ P).toSesq φ ψ =
      ((c / 2 : ℝ) : ℂ) * (∑ μ : Fin d, ⟪fiberKinMap data e P μ ⟨φ.1, φ.2⟩,
        fiberKinMap data e P μ ⟨ψ.1, ψ.2⟩⟫_ℂ) +
      ((κ ^ 2 : ℝ) : ℂ) * ((Hf d).form (Hf_bddBelow d)).toSesq
        ⟨φ.1, fiberForm_mem_Hf_form φ.2⟩ ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := rfl

private lemma shiftedPf_toSesq_eq_inner {d : ℕ} (P : Vec d) (φ : (pfSqForm d).domain)
    (ψ : (PfSq d).toPMap.domain) :
    ∑ μ : Fin d, ⟪shiftedPfMap P μ φ, shiftedPfMap P μ ⟨ψ.1, ψ.2.1⟩⟫_ℂ =
      ⟪φ.1, shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P ψ.2⟩⟫_ℂ := by
  have hterm : ∀ μ : Fin d, ⟪shiftedPfMap P μ φ, shiftedPfMap P μ ⟨ψ.1, ψ.2.1⟩⟫_ℂ =
      (((P μ) ^ 2 : ℝ) : ℂ) * ⟪φ.1, ψ.1⟫_ℂ -
      (2 : ℂ) * (((P μ : ℝ) : ℂ) * ⟪φ.1, (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩⟫_ℂ) +
      ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩,
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩⟫_ℂ := fun μ => by
    dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hsym := (Pf d μ).isSymmetric ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩
      ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩
    rw [hsym]
    have hsq : ((P μ : ℝ) : ℂ) * (((P μ : ℝ) : ℂ) * ⟪φ.1, ψ.1⟫_ℂ) =
        (((P μ) ^ 2 : ℝ) : ℂ) * ⟪φ.1, ψ.1⟫_ℂ := by push_cast; ring
    rw [hsq]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hnormP : (∑ μ : Fin d, (((P μ) ^ 2 : ℝ) : ℂ)) = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hpf_sesq : ∑ μ : Fin d, ⟪(Pf d μ).toPMap ⟨φ.1, (mem_iInf_submodule _ _).mp φ.2 μ⟩,
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩⟫_ℂ =
      ⟪φ.1, (PfSq d).toPMap ψ⟫_ℂ := by
    have h1 := SemiboundedForm.associatedPMap_inner (pfSqForm d) (pfSqForm_dense_domain d) ψ φ
    exact h1.symm
  rw [hnormP, hpf_sesq]
  change _ = ⟪φ.1, ((‖P‖ ^ 2 : ℝ) : ℂ) • ψ.1 -
      (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
        (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩) + (PfSq d).toPMap ψ⟫_ℂ
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sum]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun μ _ => (inner_smul_right _ _ _).symm

private lemma fiberForm_toSesq_eq_inner_sum {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (φ : (fiberForm data c e κ hc hκ P).domain)
    (ψ : ↥((Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain))
    (hψq : ψ.1 ∈ (fiberForm data c e κ hc hκ P).domain) :
    (fiberForm data c e κ hc hκ P).toSesq φ ⟨ψ.1, hψq⟩ =
      ⟪φ.1, fiberSumOp data c e κ P ⟨ψ.1, ψ.2⟩⟫_ℂ := by
  have hψ_Hf : ψ.1 ∈ (Hf d).toPMap.domain := ψ.2.1
  have hψ_PfSq : ψ.1 ∈ (PfSq d).toPMap.domain := ψ.2.2
  let φ' : fiberFormDomain d := ⟨φ.1, φ.2⟩
  rw [fiberForm_toSesq_eq]
  have hHf_sesq : ((Hf d).form (Hf_bddBelow d)).toSesq ⟨φ.1, fiberForm_mem_Hf_form φ.2⟩
        ⟨ψ.1, fiberForm_mem_Hf_form hψq⟩ = ⟪φ.1, (Hf d).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ :=
    selfAdjoint_form_toSesq_eq_inner (Hf_bddBelow d) ⟨φ.1, fiberForm_mem_Hf_form φ.2⟩ ⟨ψ.1, hψ_Hf⟩
  have hkin_sum : ∑ μ : Fin d, ⟪fiberKinMap data e P μ φ',
        fiberKinMap data e P μ ⟨ψ.1, hψq⟩⟫_ℂ =
      ⟪φ.1, shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P hψ_PfSq⟩⟫_ℂ -
      (2 : ℂ) * (e : ℂ) * (∑ μ : Fin d, ⟪φ.1, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ hψ_Hf hψ_PfSq).1⟩⟫_ℂ) +
      ((e ^ 2 : ℝ) : ℂ) * (∑ μ : Fin d, ⟪φ.1, fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, hψ_Hf⟩⟩⟫_ℂ) := by
    have hexp : ∀ μ : Fin d, ⟪fiberKinMap data e P μ φ',
          fiberKinMap data e P μ ⟨ψ.1, hψq⟩⟫_ℂ =
        ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩, shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩⟫_ℂ -
        (e : ℂ) * ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩,
          fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩⟫_ℂ -
        (e : ℂ) * ⟪φ.1, fieldOp (couplingVec data 0 μ)
          ⟨shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩,
            Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (shiftedPf_mem_Hf_form_and_bound P μ hψ_Hf hψ_PfSq).1⟩⟫_ℂ +
        ((e ^ 2 : ℝ) : ℂ) * ⟪φ.1, fieldOp (couplingVec data 0 μ)
          ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩,
            fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, hψ_Hf⟩⟩⟫_ℂ := fun μ => by
      dsimp only [fiberKinMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hP1 : shiftedPfMap P μ ⟨ψ.1, hψq.1⟩ = shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩ :=
        congrArg (shiftedPfMap P μ) (Subtype.ext rfl)
      have hA1 : fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψq.2⟩ =
          fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩ :=
        fieldOp_eq_of_eq rfl rfl _ _
      have hA2 : ⟪fieldOp (couplingVec data 0 μ)
              ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩,
            shiftedPfMap P μ ⟨ψ.1, hψq.1⟩⟫_ℂ =
          ⟪φ.1, fieldOp (couplingVec data 0 μ)
            ⟨shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ hψ_Hf hψ_PfSq).1⟩⟫_ℂ :=
        (congrArg (⟪fieldOp (couplingVec data 0 μ)
            ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩, ·⟫_ℂ) hP1).trans
          (fieldOp_isFormalAdjoint (couplingVec data 0 μ)
            ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩
            ⟨shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ hψ_Hf hψ_PfSq).1⟩)
      have hA3 : ⟪fieldOp (couplingVec data 0 μ)
              ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩,
            fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψq.2⟩⟫_ℂ =
          ⟪φ.1, fieldOp (couplingVec data 0 μ)
            ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, hψ_Hf⟩⟩⟫_ℂ :=
        (congrArg (⟪fieldOp (couplingVec data 0 μ)
            ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩, ·⟫_ℂ) hA1).trans
          (fieldOp_isFormalAdjoint (couplingVec data 0 μ)
            ⟨φ'.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ φ'.2.2⟩
            ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩,
              fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, hψ_Hf⟩⟩)
      have hP0 : ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩, shiftedPfMap P μ ⟨ψ.1, hψq.1⟩⟫_ℂ =
          ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩, shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩⟫_ℂ :=
        congrArg (⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩, ·⟫_ℂ) hP1
      have hA1' : ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩,
            fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ hψq.2⟩⟫_ℂ =
          ⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩,
            fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩⟫_ℂ :=
        congrArg (⟪shiftedPfMap P μ ⟨φ'.1, φ'.2.1⟩, ·⟫_ℂ) hA1
      rw [hP0, hA1', hA2, hA3]
      have halg : ∀ a b r s : ℂ, a - (e : ℂ) * b - ((e : ℂ) * r - (e : ℂ) * ((e : ℂ) * s)) =
          a - (e : ℂ) * b - (e : ℂ) * r + ((e ^ 2 : ℝ) : ℂ) * s := fun a b r s => by
        push_cast; ring
      exact halg _ _ _ _
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      shiftedPf_toSesq_eq_inner P ⟨φ'.1, φ'.2.1⟩ ⟨ψ.1, hψ_PfSq⟩,
      sum_inner_shiftedPf_fieldOp data P φ' hψ_Hf hψ_PfSq]
    have halg1 : ∀ a b r : ℂ, a - (e : ℂ) * b - (e : ℂ) * b + ((e ^ 2 : ℝ) : ℂ) * r =
        a - (2 : ℂ) * (e : ℂ) * b + ((e ^ 2 : ℝ) : ℂ) * r := fun a b r => by ring
    exact halg1 _ _ _
  rw [hkin_sum, hHf_sesq]
  have hval : fiberSumOp data c e κ P ⟨ψ.1, ψ.2⟩ =
      (((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, hψ_Hf⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P hψ_PfSq⟩) +
      (-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, hψ_PfSq.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ hψ_Hf hψ_PfSq).1⟩)) +
      (((c * e ^ 2 / 2 : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨fieldOp (couplingVec data 0 μ) ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_Hf⟩,
          fieldOp_couplingVec_mem_createDomain_of_Hf_domain data 0 μ ⟨ψ.1, hψ_Hf⟩⟩) := rfl
  rw [hval, inner_add_right, inner_add_right, inner_add_right, inner_neg_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_sum, inner_sum]
  have halg2 : ∀ a b r s : ℂ,
      ((c / 2 : ℝ) : ℂ) * (a - (2 : ℂ) * (e : ℂ) * b + ((e ^ 2 : ℝ) : ℂ) * r) + ((κ ^ 2 : ℝ) : ℂ) * s =
      (((κ ^ 2 : ℝ) : ℂ) * s + ((c / 2 : ℝ) : ℂ) * a) + -(((c * e : ℝ) : ℂ) * b) +
        ((c * e ^ 2 / 2 : ℝ) : ℂ) * r := fun a b r s => by push_cast; ring
  exact halg2 _ _ _ _

/-- Exact operator identification of `fiberHamiltonian` as `H_0(P) + V₁(P) + V₂` on
`D(H_f) ∩ D(P_f²)`, yielding both `fiberHamiltonian_domain_eq` and
`fiberHamiltonian_hasCore_ballCore`. -/
theorem fiberHamiltonian_eq_sum {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap = fiberSumOp data c e κ P ∧
    (fiberHamiltonian data c e κ hc hκ P).toPMap.domain =
      (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain ∧
    (fiberHamiltonian data c e κ hc hκ P).toPMap.HasCore (ballCore d) := by
  obtain ⟨hSA, hS_dom, hS_core⟩ := fiber_katoRellich_aux data c e κ hc hκ P
  let S : SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) :=
    ⟨fiberSumOp data c e κ P, hSA⟩
  have hS_qdom : S.toPMap.domain ≤ (fiberForm data c e κ hc hκ P).domain := fun x hx =>
    ⟨hx.2.1, ((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain hx.1⟩
  have hS_eq : S = fiberHamiltonian data c e κ hc hκ P :=
    SemiboundedForm.eq_toSelfAdjointOperator_of_inner_eq
      (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)
      hS_qdom fun ψ φ => fiberForm_toSesq_eq_inner_sum data c e κ hc hκ P φ ⟨ψ.1, ψ.2⟩ (hS_qdom ψ.2)
  refine ⟨congrArg SelfAdjointOperator.toPMap hS_eq.symm, ?_, ?_⟩
  · rw [← hS_eq]; exact hS_dom
  · rw [← hS_eq]; exact hS_core

/-- Exact operator domain of the fiber Hamiltonian: `D(H(P)) = D(H_f) ∩ D(P_f²)`. -/
theorem fiberHamiltonian_domain_eq {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap.domain =
      (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain :=
  (fiberHamiltonian_eq_sum data c e κ hc hκ P).2.1

/-- `ballCore d` is an operator core of `fiberHamiltonian`. -/
theorem fiberHamiltonian_hasCore_ballCore {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap.HasCore (ballCore d) :=
  (fiberHamiltonian_eq_sum data c e κ hc hκ P).2.2

lemma fiberHamiltonian_mem_inter {d : ℕ} {data : CouplingData d} {c e κ : ℝ}
    {hc : 0 < c} {hκ : 0 < κ} {P : Vec d} {ψ : FockSpace (TransversePhotonSpace d)}
    (h : ψ ∈ (fiberHamiltonian data c e κ hc hκ P).toPMap.domain) :
    ψ ∈ (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain := by
  rw [← fiberHamiltonian_domain_eq data c e κ hc hκ P]; exact h

/-- Exact action of `fiberHamiltonian` on `D(H_f) ∩ D(P_f²)`: `H(P) ψ = fiberSumOp ψ`. -/
lemma fiberHamiltonian_apply_eq_sum {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (ψ : (fiberHamiltonian data c e κ hc hκ P).toPMap.domain) :
    (fiberHamiltonian data c e κ hc hκ P).toPMap ψ =
      fiberSumOp data c e κ P ⟨ψ.1, fiberHamiltonian_mem_inter ψ.2⟩ := by
  have hgen : ∀ (A B : FockSpace (TransversePhotonSpace d) →ₗ.[ℂ] FockSpace (TransversePhotonSpace d))
      (_heq : A = B) (x : A.domain) (hxB : x.1 ∈ B.domain), A x = B ⟨x.1, hxB⟩ := by
    rintro A _ rfl x hxB; rfl
  exact hgen _ _ (fiberHamiltonian_eq_sum data c e κ hc hκ P).1 ψ _

/-- `P`-uniform a priori bound for `fiberHamiltonian`: there exists `C ≥ 0` independent of `P`
such that `‖H_0(P) ψ‖ ≤ C * (‖H(P) ψ‖ + ‖ψ‖)` for all `P` and `ψ ∈ D(H(P))`. -/
theorem fiberHamiltonian_apriori_unif {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : Vec d) (ψ : (fiberHamiltonian data c e κ hc hκ P).toPMap.domain),
        ‖(fiberFreeOp c κ hc hκ P).toPMap
            ⟨ψ.1, mem_fiberFreeOp_domain (fiberHamiltonian_mem_inter ψ.2).1
              (fiberHamiltonian_mem_inter ψ.2).2⟩‖ ≤
          C * (‖(fiberHamiltonian data c e κ hc hκ P).toPMap ψ‖ + ‖ψ.1‖) := by
  obtain ⟨C, hC, hap⟩ := fiber_apriori_bound_unif data c e κ hc hκ
  refine ⟨C, hC, fun P ψ => ?_⟩
  have hmem := fiberHamiltonian_mem_inter ψ.2
  have h1 := hap P 1 ⟨zero_le_one, le_rfl⟩ ⟨ψ.1, mem_fiberFreeOp_domain hmem.1 hmem.2⟩
  have heq : (fiberFreeOp c κ hc hκ P).toPMap ⟨ψ.1, mem_fiberFreeOp_domain hmem.1 hmem.2⟩ +
      ((1 : ℝ) : ℂ) • fiberCrossOp data c e P ⟨ψ.1, hmem⟩ +
      ((1 ^ 2 : ℝ) : ℂ) • fiberQuadOp data c e ⟨ψ.1, hmem⟩ =
      (fiberHamiltonian data c e κ hc hκ P).toPMap ψ := by
    rw [fiberHamiltonian_apply_eq_sum]
    simp only [one_pow, Complex.ofReal_one, one_smul]
    rfl
  rw [heq] at h1
  exact h1

/-- Reverse `P`-uniform a priori bound for `fiberHamiltonian`: there exists `C ≥ 0` independent of `P`
such that `‖H(P) ψ‖ ≤ C * (‖H_0(P) ψ‖ + ‖ψ‖)` for all `P` and `ψ ∈ D(H(P))`. -/
theorem fiberHamiltonian_le_fiberFreeOp_unif {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : Vec d) (ψ : (fiberHamiltonian data c e κ hc hκ P).toPMap.domain),
        ‖(fiberHamiltonian data c e κ hc hκ P).toPMap ψ‖ ≤
          C * (‖(fiberFreeOp c κ hc hκ P).toPMap
              ⟨ψ.1, mem_fiberFreeOp_domain (fiberHamiltonian_mem_inter ψ.2).1
                (fiberHamiltonian_mem_inter ψ.2).2⟩‖ + ‖ψ.1‖) := by
  obtain ⟨K1, hK1, hV1⟩ := fiberCrossOp_bound_unif data c e κ hc hκ
  obtain ⟨K2, hK2, hV2⟩ := fiberQuadOp_bound_unif data c e hc
  let C : ℝ := 3 / 2 + (K1 + K2) * (1 / κ ^ 2 + 1)
  refine ⟨C, by positivity, fun P ψ => ?_⟩
  have hmem := fiberHamiltonian_mem_inter ψ.2
  let ψ0 : (fiberFreeOp c κ hc hκ P).toPMap.domain := mem_fiberFreeOp_domain hmem.1 hmem.2 |> fun h => ⟨ψ.1, h⟩
  have happ : (fiberHamiltonian data c e κ hc hκ P).toPMap ψ =
      (fiberFreeOp c κ hc hκ P).toPMap ψ0 + fiberCrossOp data c e P ⟨ψ.1, hmem⟩ +
      fiberQuadOp data c e ⟨ψ.1, hmem⟩ := by
    rw [fiberHamiltonian_apply_eq_sum]; rfl
  have htri : ‖(fiberHamiltonian data c e κ hc hκ P).toPMap ψ‖ ≤
      ‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖fiberCrossOp data c e P ⟨ψ.1, hmem⟩‖ +
      ‖fiberQuadOp data c e ⟨ψ.1, hmem⟩‖ := by
    rw [happ]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hb1 := hV1 P ψ0
  have hb2 := hV2 ⟨ψ.1, hmem.1⟩ hmem.2
  have hHf_le : ‖(Hf d).toPMap ⟨ψ.1, hmem.1⟩‖ ≤ (1 / κ ^ 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ := by
    have h := norm_Hf_le_fiberFreeOp hc hκ P ψ0
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    rw [one_div_mul_eq_div, le_div_iff₀ hκ2, mul_comm]
    exact h
  have hsub1 : (⟨ψ.1, fiberFreeOp_mem_Hf ψ0.2⟩ : (Hf d).toPMap.domain) = ⟨ψ.1, hmem.1⟩ := Subtype.ext rfl
  rw [hsub1] at hb1
  have hcomb : (K1 + K2) * (‖(Hf d).toPMap ⟨ψ.1, hmem.1⟩‖ + ‖ψ.1‖) ≤
      (K1 + K2) * (1 / κ ^ 2 + 1) * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) := by
    have hinner : ‖(Hf d).toPMap ⟨ψ.1, hmem.1⟩‖ + ‖ψ.1‖ ≤
        (1 / κ ^ 2 + 1) * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) := by
      have h1 : 0 ≤ (1 / κ ^ 2) * ‖ψ.1‖ := by positivity
      have h2 : 0 ≤ ‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ := norm_nonneg _
      nlinarith
    have := mul_le_mul_of_nonneg_left hinner (add_nonneg hK1 hK2)
    linarith
  have hmain : (3 / 2) * ‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ ≤
      (3 / 2) * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) := by
    linarith [norm_nonneg ψ.1]
  have hC_exp : C * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) =
      (3 / 2) * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) +
      (K1 + K2) * (1 / κ ^ 2 + 1) * (‖(fiberFreeOp c κ hc hκ P).toPMap ψ0‖ + ‖ψ.1‖) := by
    dsimp only [C]; ring
  linarith

/-! #### Resolvent Continuity, Measurability, and Continuity of `P ↦ inf σ(H(P))` -/

/-- Exact difference of two fiber Hamiltonians on `D(H_f) ∩ D(P_f²)`:
`H(P) ψ - H(Q) ψ = (c/2) ‖P - Q‖² ψ + c ∑_μ (P_μ - Q_μ) ((Q_μ - P_{f, μ}) ψ - e A_μ(0) ψ)`. -/
lemma fiberSumOp_sub {d : ℕ} (data : CouplingData d) (c e κ : ℝ) (P Q : Vec d)
    (ψ : ↥((Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain)) :
    fiberSumOp data c e κ P ⟨ψ.1, ψ.2⟩ - fiberSumOp data c e κ Q ⟨ψ.1, ψ.2⟩ =
      (((c / 2) * ‖P - Q‖ ^ 2 : ℝ) : ℂ) • ψ.1 +
      (c : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
        (shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩)) := by
  have hsh_diff : shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P ψ.2.2⟩ -
      shiftedPfSqOp Q ⟨ψ.1, mem_shiftedPfSqOp_domain Q ψ.2.2⟩ =
      ((‖P - Q‖ ^ 2 : ℝ) : ℂ) • ψ.1 +
      (2 : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) • shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩) := by
    have hnorm_id : ‖P‖ ^ 2 - ‖Q‖ ^ 2 = ‖P - Q‖ ^ 2 + 2 * ∑ μ : Fin d, (P μ - Q μ) * Q μ := by
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    change (((‖P‖ ^ 2 : ℝ) : ℂ) • ψ.1 -
          (2 : ℂ) • (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) +
          (PfSq d).toPMap ⟨ψ.1, ψ.2.2⟩) -
        (((‖Q‖ ^ 2 : ℝ) : ℂ) • ψ.1 -
          (2 : ℂ) • (∑ μ : Fin d, ((Q μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) +
          (PfSq d).toPMap ⟨ψ.1, ψ.2.2⟩) = _
    have hRHS_exp : (2 : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) • shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩) =
        (((2 * ∑ μ : Fin d, (P μ - Q μ) * Q μ : ℝ) : ℂ) • ψ.1) -
        (2 : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) := by
      have hterm : ∀ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) • shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩) =
          ((((P μ - Q μ) * Q μ : ℝ) : ℂ) • ψ.1) -
          (((P μ - Q μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) := fun μ => by
        dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [smul_sub, smul_smul]; push_cast; rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, smul_sub, smul_smul]
      congr 2
      push_cast; rfl
    rw [hRHS_exp, ← add_sub_assoc, ← add_smul, ← Complex.ofReal_add, ← hnorm_id]
    have hPf_diff : (∑ μ : Fin d, ((P μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) -
        (∑ μ : Fin d, ((Q μ : ℝ) : ℂ) •
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) =
        ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
          (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.2.1 μ⟩) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => by rw [← sub_smul]; push_cast; rfl
    rw [Complex.ofReal_sub, sub_smul, ← hPf_diff, smul_sub]
    abel
  have hV1_diff : fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ - fiberCrossOp data c e Q ⟨ψ.1, ψ.2⟩ =
      -((c * e : ℝ) : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
        fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩) := by
    change (-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩)) -
      (-(((c * e : ℝ) : ℂ) • ∑ μ : Fin d, fieldOp (couplingVec data 0 μ)
        ⟨shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ
            (shiftedPf_mem_Hf_form_and_bound Q μ ψ.2.1 ψ.2.2).1⟩)) = _
    rw [neg_smul, neg_sub_neg, ← smul_sub, ← Finset.sum_sub_distrib,
      ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hPsub : shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩ - shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩ =
        (-((P μ - Q μ : ℝ) : ℂ)) • ψ.1 := by
      dsimp only [shiftedPfMap, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ((Q μ : ℝ) : ℂ) • ψ.1 - ((P μ : ℝ) : ℂ) • ψ.1 =
          (-((P μ - Q μ : ℝ) : ℂ)) • ψ.1 := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [← h1]; abel
    have hAsub := ((fieldOp (couplingVec data 0 μ)).map_sub
      ⟨shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩,
        Hf_form_domain_le_createDomain_couplingVec data 0 μ
          (shiftedPf_mem_Hf_form_and_bound Q μ ψ.2.1 ψ.2.2).1⟩
      ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
        Hf_form_domain_le_createDomain_couplingVec data 0 μ
          (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩).symm
    have hAeq : fieldOp (couplingVec data 0 μ)
          (⟨shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound Q μ ψ.2.1 ψ.2.2).1⟩ -
            ⟨shiftedPfMap P μ ⟨ψ.1, ψ.2.2.1⟩,
              Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (shiftedPf_mem_Hf_form_and_bound P μ ψ.2.1 ψ.2.2).1⟩) =
        (-((P μ - Q μ : ℝ) : ℂ)) • fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩ :=
      (fieldOp_eq_of_eq rfl hPsub _ _).trans
        ((fieldOp (couplingVec data 0 μ)).map_smul (-((P μ - Q μ : ℝ) : ℂ))
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩)
    rw [hAsub, hAeq, neg_smul]
  have hdef : ∀ R : Vec d, fiberSumOp data c e κ R ⟨ψ.1, ψ.2⟩ =
      (((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ +
        ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp R ⟨ψ.1, mem_shiftedPfSqOp_domain R ψ.2.2⟩) +
      fiberCrossOp data c e R ⟨ψ.1, ψ.2⟩ + fiberQuadOp data c e ⟨ψ.1, ψ.2⟩ := fun _ => rfl
  rw [hdef P, hdef Q]
  have hcancel : ((((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ +
          ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P ψ.2.2⟩) +
        fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ + fiberQuadOp data c e ⟨ψ.1, ψ.2⟩) -
      ((((κ ^ 2 : ℝ) : ℂ) • (Hf d).toPMap ⟨ψ.1, ψ.2.1⟩ +
          ((c / 2 : ℝ) : ℂ) • shiftedPfSqOp Q ⟨ψ.1, mem_shiftedPfSqOp_domain Q ψ.2.2⟩) +
        fiberCrossOp data c e Q ⟨ψ.1, ψ.2⟩ + fiberQuadOp data c e ⟨ψ.1, ψ.2⟩) =
      ((c / 2 : ℝ) : ℂ) • (shiftedPfSqOp P ⟨ψ.1, mem_shiftedPfSqOp_domain P ψ.2.2⟩ -
        shiftedPfSqOp Q ⟨ψ.1, mem_shiftedPfSqOp_domain Q ψ.2.2⟩) +
      (fiberCrossOp data c e P ⟨ψ.1, ψ.2⟩ - fiberCrossOp data c e Q ⟨ψ.1, ψ.2⟩) := by
    rw [smul_sub]; abel
  rw [hcancel, hsh_diff, hV1_diff, smul_add, smul_smul, smul_smul]
  have hsum_split : (c : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
        (shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩ -
          (e : ℂ) • fieldOp (couplingVec data 0 μ)
            ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩)) =
      (c : ℂ) • (∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) • shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩)) -
      ((c * e : ℝ) : ℂ) • (∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
        fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩)) := by
    have hterm : ∀ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
          (shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩ -
            (e : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩)) =
        (((P μ - Q μ : ℝ) : ℂ) • shiftedPfMap Q μ ⟨ψ.1, ψ.2.2.1⟩) -
        (e : ℂ) • (((P μ - Q μ : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
          ⟨ψ.1, Hf_domain_le_createDomain_couplingVec data 0 μ ψ.2.1⟩) := fun μ => by
      rw [smul_sub, smul_comm ((P μ - Q μ : ℝ) : ℂ) (e : ℂ)]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_smul]
    push_cast; rfl
  rw [hsum_split]
  have hc1 : ((c / 2 : ℝ) : ℂ) * ((‖P - Q‖ ^ 2 : ℝ) : ℂ) = (((c / 2) * ‖P - Q‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hc2 : ((c / 2 : ℝ) : ℂ) * (2 : ℂ) = (c : ℂ) := by push_cast; ring
  rw [hc1, hc2, neg_smul]; abel

/-- Uniform operator-norm continuity of the resolvent `P ↦ (H(P) + 1)⁻¹`. -/
theorem continuous_resolvent_fiberHamiltonian {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    Continuous (fun P : Vec d =>
      resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)) := by
  obtain ⟨C, hC, hap⟩ := fiberHamiltonian_apriori_unif data c e κ hc hκ
  let K_P : ℝ := Real.sqrt (6 * C / c)
  let K_A : Fin d → ℝ := fun μ =>
    Real.sqrt (4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2 * (3 * C / κ ^ 2) +
      2 * ‖couplingVec data 0 μ‖ ^ 2)
  let L₁ : ℝ := c * ∑ μ : Fin d, (K_P + |e| * K_A μ)
  have hL₁_nn : 0 ≤ L₁ := mul_nonneg hc.le
    (Finset.sum_nonneg fun μ _ => add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg e) (Real.sqrt_nonneg _)))
  have hdiff_op : ∀ P Q : Vec d,
      ‖resolvent (fiberHamiltonian data c e κ hc hκ Q).toPMap ((-1 : ℝ) : ℂ) -
        resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)‖ ≤
        (c / 2) * ‖P - Q‖ ^ 2 + L₁ * ‖P - Q‖ := fun P Q => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    have hresP := mem_operatorResolventSet_of_lt_lowerBound
      (fiberHamiltonian data c e κ hc hκ P).isSelfAdjoint
      (fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P) (by norm_num : (-1 : ℝ) < 0)
    have hresQ := mem_operatorResolventSet_of_lt_lowerBound
      (fiberHamiltonian data c e κ hc hκ Q).isSelfAdjoint
      (fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ Q) (by norm_num : (-1 : ℝ) < 0)
    have hRP_le : ‖resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)‖ ≤ 1 := by
      simpa using hresP.2
    have hRQ_le : ‖resolvent (fiberHamiltonian data c e κ hc hκ Q).toPMap ((-1 : ℝ) : ℂ)‖ ≤ 1 := by
      simpa using hresQ.2
    let ψ := resolvent (fiberHamiltonian data c e κ hc hκ Q).toPMap ((-1 : ℝ) : ℂ) η
    have hψ_Q : ψ ∈ (fiberHamiltonian data c e κ hc hκ Q).toPMap.domain :=
      resolvent_mem_domain hresQ.1 η
    have hψ_dom : ψ ∈ (Hf d).toPMap.domain ⊓ (PfSq d).toPMap.domain :=
      fiberHamiltonian_mem_inter hψ_Q
    have hψ_P : ψ ∈ (fiberHamiltonian data c e κ hc hκ P).toPMap.domain := by
      rw [fiberHamiltonian_domain_eq data c e κ hc hκ P]; exact hψ_dom
    -- Resolvent identity `R(Q) η - R(P) η = R(P) ((H(P) - H(Q)) ψ)`.
    have hHQ_eq : (fiberHamiltonian data c e κ hc hκ Q).toPMap ⟨ψ, hψ_Q⟩ + ψ = η := by
      have h := subScalar_resolvent_apply hresQ.1 η
      have hsub : (⟨resolvent (fiberHamiltonian data c e κ hc hκ Q).toPMap ((-1 : ℝ) : ℂ) η,
          resolvent_mem_domain hresQ.1 η⟩ : (fiberHamiltonian data c e κ hc hκ Q).toPMap.domain) =
          ⟨ψ, hψ_Q⟩ := Subtype.ext rfl
      have hψ_def : resolvent (fiberHamiltonian data c e κ hc hκ Q).toPMap ((-1 : ℝ) : ℂ) η = ψ := rfl
      rw [hsub, hψ_def] at h
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] using h
    have hres_id : ψ - resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ) η =
        resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)
          (fiberSumOp data c e κ P ⟨ψ, hψ_dom⟩ - fiberSumOp data c e κ Q ⟨ψ, hψ_dom⟩) := by
      have h1 := resolvent_subScalar_apply hresP.1 ⟨ψ, hψ_P⟩
      have hsub : (fiberHamiltonian data c e κ hc hκ P).toPMap ⟨ψ, hψ_P⟩ - ((-1 : ℝ) : ℂ) • ψ =
          η + (fiberSumOp data c e κ P ⟨ψ, hψ_dom⟩ - fiberSumOp data c e κ Q ⟨ψ, hψ_dom⟩) := by
        rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
          ← hHQ_eq, fiberHamiltonian_apply_eq_sum data c e κ hc hκ P ⟨ψ, hψ_P⟩,
          fiberHamiltonian_apply_eq_sum data c e κ hc hκ Q ⟨ψ, hψ_Q⟩]
        abel
      rw [hsub, map_add] at h1
      exact sub_eq_of_eq_add' h1.symm
    change ‖ψ - resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ) η‖ ≤ _
    rw [hres_id]
    have hstep0 : ‖resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)
          (fiberSumOp data c e κ P ⟨ψ, hψ_dom⟩ - fiberSumOp data c e κ Q ⟨ψ, hψ_dom⟩)‖ ≤
        ‖fiberSumOp data c e κ P ⟨ψ, hψ_dom⟩ - fiberSumOp data c e κ Q ⟨ψ, hψ_dom⟩‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hRP_le)
    -- Uniform bounds on `‖ψ‖`, `‖H_0(Q) ψ‖`, `‖H_f ψ‖`, `‖(Q - P_f)² ψ‖`.
    have hψ_norm : ‖ψ‖ ≤ ‖η‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hRQ_le)
    have hHQ_norm : ‖(fiberHamiltonian data c e κ hc hκ Q).toPMap ⟨ψ, hψ_Q⟩‖ ≤ 2 * ‖η‖ := by
      have h1 : (fiberHamiltonian data c e κ hc hκ Q).toPMap ⟨ψ, hψ_Q⟩ = η - ψ :=
        eq_sub_of_add_eq hHQ_eq
      rw [h1]
      exact (norm_sub_le η ψ).trans (by linarith only [hψ_norm])
    have hH0Q_norm : ‖(fiberFreeOp c κ hc hκ Q).toPMap ⟨ψ, hψ_dom⟩‖ ≤ 3 * C * ‖η‖ := by
      have h1 := hap Q ⟨ψ, hψ_Q⟩
      have h2 : ‖(fiberHamiltonian data c e κ hc hκ Q).toPMap ⟨ψ, hψ_Q⟩‖ + ‖ψ‖ ≤ 3 * ‖η‖ := by
        linarith only [hHQ_norm, hψ_norm]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans_eq (by ring))
    have hHf_norm : ‖(Hf d).toPMap ⟨ψ, hψ_dom.1⟩‖ ≤ (3 * C / κ ^ 2) * ‖η‖ := by
      have h1 := norm_Hf_le_fiberFreeOp hc hκ Q ⟨ψ, hψ_dom⟩
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hH0Q_norm) (by positivity : 0 ≤ 1 / κ ^ 2)
      have hl : (1 / κ ^ 2) * (κ ^ 2 * ‖(Hf d).toPMap ⟨ψ, hψ_dom.1⟩‖) = ‖(Hf d).toPMap ⟨ψ, hψ_dom.1⟩‖ := by
        field_simp [hκ.ne']
      have hr : (1 / κ ^ 2) * (3 * C * ‖η‖) = (3 * C / κ ^ 2) * ‖η‖ := by ring
      linarith only [hmul, hl, hr]
    have hshQ_norm : ‖shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩‖ ≤ (6 * C / c) * ‖η‖ := by
      have h1 := norm_shiftedPfSq_le_fiberFreeOp hc hκ Q ⟨ψ, hψ_dom⟩
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hH0Q_norm) (by positivity : 0 ≤ 2 / c)
      have hl : (2 / c) * ((c / 2) * ‖shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩‖) =
          ‖shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩‖ := by field_simp [hc.ne']
      have hr : (2 / c) * (3 * C * ‖η‖) = (6 * C / c) * ‖η‖ := by ring
      linarith only [hmul, hl, hr]
    have hshμ_norm : ∀ μ : Fin d, ‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ ≤ K_P * ‖η‖ := fun μ => by
      have hsq : ‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ ^ 2 ≤ (K_P * ‖η‖) ^ 2 := by
        have h1 : ‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ ^ 2 ≤
            ∑ ν : Fin d, ‖shiftedPfMap Q ν ⟨ψ, hψ_dom.2.1⟩‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun ν : Fin d => ‖shiftedPfMap Q ν ⟨ψ, hψ_dom.2.1⟩‖ ^ 2)
            (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
        have h2 : ∑ ν : Fin d, ‖shiftedPfMap Q ν ⟨ψ, hψ_dom.2.1⟩‖ ^ 2 =
            (⟪ψ, shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩⟫_ℂ).re :=
          (shiftedPfSqOp_inner_self Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩).symm
        have h3 : (⟪ψ, shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩⟫_ℂ).re ≤
            ‖ψ‖ * ‖shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have h4 : ‖ψ‖ * ‖shiftedPfSqOp Q ⟨ψ, mem_shiftedPfSqOp_domain Q hψ_dom.2⟩‖ ≤
            ‖η‖ * ((6 * C / c) * ‖η‖) :=
          mul_le_mul hψ_norm hshQ_norm (norm_nonneg _) (norm_nonneg _)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact (h1.trans (h2.le.trans (h3.trans h4))).trans_eq (by ring)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hAμ_norm : ∀ μ : Fin d, ‖fieldOp (couplingVec data 0 μ)
        ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖ ≤ K_A μ * ‖η‖ := fun μ => by
      have hsq : ‖fieldOp (couplingVec data 0 μ)
            ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖ ^ 2 ≤
          (K_A μ * ‖η‖) ^ 2 := by
        have h1 := norm_fieldOp_couplingVec_sq_le_Hf data 0 μ ⟨ψ, hψ_dom.1⟩
        have hcs : (⟪ψ, (Hf d).toPMap ⟨ψ, hψ_dom.1⟩⟫_ℂ).re ≤ ‖ψ‖ * ‖(Hf d).toPMap ⟨ψ, hψ_dom.1⟩‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have h2 : ‖ψ‖ * ‖(Hf d).toPMap ⟨ψ, hψ_dom.1⟩‖ ≤ ‖η‖ * ((3 * C / κ ^ 2) * ‖η‖) :=
          mul_le_mul hψ_norm hHf_norm (norm_nonneg _) (norm_nonneg _)
        have h3 : ‖ψ‖ ^ 2 ≤ ‖η‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hψ_norm
        have h4 := mul_le_mul_of_nonneg_left (hcs.trans h2)
          (by positivity : 0 ≤ 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2)
        have h5 := mul_le_mul_of_nonneg_left h3
          (by positivity : 0 ≤ 2 * ‖couplingVec data 0 μ‖ ^ 2)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith only [h1, h4, h5]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    refine hstep0.trans ?_
    rw [fiberSumOp_sub data c e κ P Q ⟨ψ, hψ_dom⟩]
    have htr : ‖(((c / 2) * ‖P - Q‖ ^ 2 : ℝ) : ℂ) • ψ +
          (c : ℂ) • ∑ μ : Fin d, (((P μ - Q μ : ℝ) : ℂ) •
            (shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩ -
              (e : ℂ) • fieldOp (couplingVec data 0 μ)
                ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩))‖ ≤
        (c / 2) * ‖P - Q‖ ^ 2 * ‖ψ‖ +
        c * ∑ μ : Fin d, |P μ - Q μ| *
          (‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ + |e| *
            ‖fieldOp (couplingVec data 0 μ)
              ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)) hc.le
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (norm_sub_le _ _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
    have h1 : (c / 2) * ‖P - Q‖ ^ 2 * ‖ψ‖ ≤ (c / 2) * ‖P - Q‖ ^ 2 * ‖η‖ :=
      mul_le_mul_of_nonneg_left hψ_norm (by positivity)
    have h2 : c * ∑ μ : Fin d, |P μ - Q μ| *
          (‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ + |e| *
            ‖fieldOp (couplingVec data 0 μ)
              ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖) ≤
        L₁ * ‖P - Q‖ * ‖η‖ := by
      have hterm : ∀ μ : Fin d, |P μ - Q μ| *
            (‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ + |e| *
              ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖) ≤
          (K_P + |e| * K_A μ) * (‖P - Q‖ * ‖η‖) := fun μ => by
        have hcoord : |P μ - Q μ| ≤ ‖P - Q‖ := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (P - Q) μ
        have hsum_le : ‖shiftedPfMap Q μ ⟨ψ, hψ_dom.2.1⟩‖ + |e| *
              ‖fieldOp (couplingVec data 0 μ)
                ⟨ψ, Hf_domain_le_createDomain_couplingVec data 0 μ hψ_dom.1⟩‖ ≤
            (K_P + |e| * K_A μ) * ‖η‖ := by
          have ha := hshμ_norm μ
          have hb := mul_le_mul_of_nonneg_left (hAμ_norm μ) (abs_nonneg e)
          linarith only [ha, hb]
        exact (mul_le_mul hcoord hsum_le (by positivity) (norm_nonneg _)).trans_eq (by ring)
      calc c * ∑ μ : Fin d, _ ≤ c * ∑ μ : Fin d, ((K_P + |e| * K_A μ) * (‖P - Q‖ * ‖η‖)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hterm μ) hc.le
        _ = L₁ * ‖P - Q‖ * ‖η‖ := by dsimp only [L₁]; rw [← Finset.sum_mul]; ring
    exact htr.trans (by linarith only [h1, h2])
  rw [Metric.continuous_iff]
  intro P ε hε
  let M : ℝ := c / 2 + L₁ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun Q hQP => ?_⟩
  rw [dist_eq_norm] at hQP ⊢
  have hPQ : ‖P - Q‖ = ‖Q - P‖ := norm_sub_rev P Q
  have hle1 : ‖P - Q‖ < 1 := hPQ.symm ▸ hQP.trans_le (min_le_left _ _)
  have hle2 : ‖P - Q‖ < ε / M := hPQ.symm ▸ hQP.trans_le (min_le_right _ _)
  have hsq_le : ‖P - Q‖ ^ 2 ≤ ‖P - Q‖ := by nlinarith [norm_nonneg (P - Q)]
  have h1 := hdiff_op P Q
  have h2 : (c / 2) * ‖P - Q‖ ^ 2 + L₁ * ‖P - Q‖ ≤ M * ‖P - Q‖ := by
    have ha := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ c / 2)
    have hb : 0 ≤ ‖P - Q‖ := norm_nonneg _
    dsimp only [M]; linarith only [ha, hb]
  have h3 : M * ‖P - Q‖ < ε := by
    have := mul_lt_mul_of_pos_left hle2 hM
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  exact h1.trans_lt (h2.trans_lt h3)

/-- The fiber Hamiltonian family `P ↦ H(P)` is a measurable operator family with respect to
Lebesgue measure on `ℝ^d`. -/
theorem fiberHamiltonian_isMeasurableOperatorFamily {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    IsMeasurableOperatorFamily (volume : Measure (Vec d)) (fiberHamiltonian data c e κ hc hκ) :=
  isMeasurableOperatorFamily_of_resolvent_real
    (Eventually.of_forall fun P => fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
    (by norm_num : (-1 : ℝ) < 0)
    fun v => ((ContinuousLinearMap.apply ℂ _ v).continuous.comp
      (continuous_resolvent_fiberHamiltonian data c e κ hc hκ)).aestronglyMeasurable

/-- Continuity of the fiber ground-state energy `P ↦ inf σ(H(P))`. -/
theorem continuous_infSpectrum_fiberHamiltonian {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) :
    Continuous (fun P : Vec d => infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap) := by
  have heq : (fun P : Vec d => infSpectrum (fiberHamiltonian data c e κ hc hκ P).toPMap) =
      fun P : Vec d => (-1 : ℝ) +
        ‖resolvent (fiberHamiltonian data c e κ hc hκ P).toPMap ((-1 : ℝ) : ℂ)‖⁻¹ := by
    funext P
    exact (infSpectrum_eq_add_inv_norm_resolvent
      (fiberHamiltonian data c e κ hc hκ P).isSelfAdjoint
      (fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
      (by norm_num : (-1 : ℝ) < 0)).1
  rw [heq]
  refine continuous_const.add
    ((continuous_resolvent_fiberHamiltonian data c e κ hc hκ).norm.inv₀ fun P => ?_)
  exact (resolvent_real_norm_pos (fiberHamiltonian data c e κ hc hκ P).isSelfAdjoint
    (mem_operatorResolventSet_of_lt_lowerBound
      (fiberHamiltonian data c e κ hc hκ P).isSelfAdjoint
      (fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)
      (by norm_num : (-1 : ℝ) < 0)).1).ne'

end FiberHamiltonian

/-! ### 4. Fiber Hamiltonian Symmetries and Polarization-Frame Equivalence -/

section FiberSymmetries

private lemma conjUnitary_smul_mem_and_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {a : ℝ} (ha : 0 < a)
    {T₁ : SelfAdjointOperator H₁} {T₂ : SelfAdjointOperator H₂}
    (hU : SelfAdjointOperator.conjUnitary U T₁ = smulRealSelfAdjoint a ha T₂) :
    (∀ y : H₂, y ∈ T₂.toPMap.domain ↔ U.symm y ∈ T₁.toPMap.domain) ∧
    ∀ (y : H₂) (hy2 : y ∈ T₂.toPMap.domain) (hy1 : U.symm y ∈ T₁.toPMap.domain),
      U (T₁.toPMap ⟨U.symm y, hy1⟩) = (a : ℂ) • T₂.toPMap ⟨y, hy2⟩ := by
  have heq : LinearPMap.conjUnitary U T₁.toPMap = (smulRealSelfAdjoint a ha T₂).toPMap :=
    congrArg SelfAdjointOperator.toPMap hU
  have hdom_eq : (LinearPMap.conjUnitary U T₁.toPMap).domain = T₂.toPMap.domain :=
    congrArg (fun S : SelfAdjointOperator H₂ => S.toPMap.domain) hU
  have hmem : ∀ y : H₂, y ∈ T₂.toPMap.domain ↔ U.symm y ∈ T₁.toPMap.domain := fun y => by
    rw [← hdom_eq]
    constructor
    · intro h
      rcases Submodule.mem_map.mp h with ⟨x, hx, hxy⟩
      have hx_eq : U.symm y = x := by rw [← hxy]; exact U.symm_apply_apply x
      rwa [hx_eq]
    · intro h
      have h' := conjUnitary_mem U T₁.toPMap h
      rwa [U.apply_symm_apply] at h'
  refine ⟨hmem, fun y hy2 hy1 => ?_⟩
  have hmem_c : y ∈ (LinearPMap.conjUnitary U T₁.toPMap).domain := hdom_eq.symm ▸ hy2
  have hgen : ∀ (A B : H₂ →ₗ.[ℂ] H₂) (_h : A = B) (h1 : y ∈ A.domain) (h2 : y ∈ B.domain),
      A ⟨y, h1⟩ = B ⟨y, h2⟩ := by rintro A _ rfl h1 h2; rfl
  have happ : LinearPMap.conjUnitary U T₁.toPMap ⟨y, hmem_c⟩ = (a : ℂ) • T₂.toPMap ⟨y, hy2⟩ :=
    hgen _ _ heq hmem_c hy2
  have hsub : (⟨y, hmem_c⟩ : (LinearPMap.conjUnitary U T₁.toPMap).domain) =
      ⟨U (U.symm y), conjUnitary_mem U T₁.toPMap hy1⟩ :=
    Subtype.ext (U.apply_symm_apply y).symm
  have hconj : LinearPMap.conjUnitary U T₁.toPMap ⟨y, hmem_c⟩ = U (T₁.toPMap ⟨U.symm y, hy1⟩) :=
    (congrArg (LinearPMap.conjUnitary U T₁.toPMap) hsub).trans
      (conjUnitary_apply U T₁.toPMap ⟨U.symm y, hy1⟩)
  exact hconj.symm.trans happ

/-- Charge-sign symmetry of the fiber Hamiltonian under field reflection `Γ(-1)`:
`Γ(-1) H(e, P) Γ(-1)⁻¹ = H(-e, P)`. -/
theorem fiberHamiltonian_charge_sign {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SelfAdjointOperator.conjUnitary (fieldReflection (TransversePhotonSpace d))
        (fiberHamiltonian data c e κ hc hκ P) =
      fiberHamiltonian data c (-e) κ hc hκ P := by
  let U := fieldReflection (TransversePhotonSpace d)
  have hHfU : SelfAdjointOperator.conjUnitary U (Hf d) = smulRealSelfAdjoint 1 zero_lt_one (Hf d) := by
    rw [smulRealSelfAdjoint_one]; exact Hf_fieldReflection d
  have hPfU : ∀ μ : Fin d, SelfAdjointOperator.conjUnitary U (Pf d μ) =
      smulRealSelfAdjoint 1 zero_lt_one (Pf d μ) := fun μ => by
    rw [smulRealSelfAdjoint_one]; exact Pf_fieldReflection d μ
  have hdom_Hf := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have heval_Hf := selfAdjoint_form_eval_conjUnitary_smul U zero_lt_one (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have hdom_Pf : ∀ μ : Fin d, ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (Pf d μ).toPMap.domain ↔ U.symm y ∈ (Pf d μ).toPMap.domain := fun μ =>
    (conjUnitary_smul_mem_and_apply U zero_lt_one (hPfU μ)).1
  have happ_Pf : ∀ (μ : Fin d) (y : FockSpace (TransversePhotonSpace d))
      (hy2 : y ∈ (Pf d μ).toPMap.domain) (hy1 : U.symm y ∈ (Pf d μ).toPMap.domain),
      U ((Pf d μ).toPMap ⟨U.symm y, hy1⟩) = (Pf d μ).toPMap ⟨y, hy2⟩ := fun μ y hy2 hy1 => by
    simpa only [Complex.ofReal_one, one_smul] using
      (conjUnitary_smul_mem_and_apply U zero_lt_one (hPfU μ)).2 y hy2 hy1
  have hdom : ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (fiberForm data c (-e) κ hc hκ P).domain ↔ U.symm y ∈ (fiberForm data c e κ hc hκ P).domain := by
    intro y
    change (y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain) ∧ y ∈ ((Hf d).form (Hf_bddBelow d)).domain ↔
      (U.symm y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain) ∧ U.symm y ∈ ((Hf d).form (Hf_bddBelow d)).domain
    rw [mem_iInf_submodule, mem_iInf_submodule]
    exact and_congr (forall_congr' fun μ => hdom_Pf μ y) (hdom_Hf y)
  have h1 := toSelfAdjointOperator_conjUnitary_smul U zero_lt_one
    (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)
    (fiberForm_isClosed data c (-e) κ hc hκ P) (fiberForm_dense_domain data c (-e) κ hc hκ P)
    hdom fun ψ => by
      rw [one_mul, fiberForm_eval, fiberForm_eval]
      have hHf_eq : ((Hf d).form (Hf_bddBelow d)).eval
            ⟨U.symm ψ.1, fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2)⟩ =
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := by
        simpa [one_mul] using heval_Hf ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
      rw [hHf_eq]
      congr 2
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hnorm : ‖fiberKinMap data e P μ ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩‖ =
          ‖fiberKinMap data (-e) P μ ⟨ψ.1, ψ.2⟩‖ := by
        rw [← U.norm_map]
        congr 1
        change U (((P μ : ℝ) : ℂ) • U.symm ψ.1 -
            (Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ⟩ -
            (e : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
          ((P μ : ℝ) : ℂ) • ψ.1 -
            (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ -
            ((-e : ℝ) : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ (fiberForm_mem_Hf_form ψ.2)⟩
        rw [map_sub, map_sub, map_smul, map_smul, U.apply_symm_apply,
          happ_Pf μ ψ.1 ((mem_iInf_submodule _ _).mp ψ.2.1 μ)
            ((mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ)]
        have hF : U (fieldOp (couplingVec data 0 μ)
              ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
            -fieldOp (couplingVec data 0 μ)
              ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ (fiberForm_mem_Hf_form ψ.2)⟩ := by
          have ha := fieldReflection_fieldOp (couplingVec data 0 μ)
            ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩
          have hb := fieldOp_eq_of_eq rfl (U.apply_symm_apply ψ.1)
            (fieldReflection_mem_createDomain (couplingVec data 0 μ)
              (Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))))
            (Hf_form_domain_le_createDomain_couplingVec data 0 μ (fiberForm_mem_Hf_form ψ.2))
          exact ha.trans (congrArg (-·) hb)
        rw [hF, smul_neg, Complex.ofReal_neg, neg_smul]
      exact congrArg (· ^ 2) hnorm
  rwa [smulRealSelfAdjoint_one] at h1

/-- Orthogonal `O(d)` rotation covariance of the fiber Hamiltonian for an `R`-invariant form factor:
`Γ(U_R) H(P) Γ(U_R)⁻¹ = H(R P)`. -/
theorem fiberHamiltonian_rotUnitary {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (hinv : ∀ᵐ k ∂(volume : Measure (Vec d)),
      data.formFactor (orthVecEquiv R⁻¹ k) = data.formFactor k) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (rotUnitary R))
        (fiberHamiltonian data c e κ hc hκ P) =
      fiberHamiltonian data c e κ hc hκ (orthVecEquiv R P) := by
  let U := secondQuantUnitary (rotUnitary R)
  have hHfU : SelfAdjointOperator.conjUnitary U (Hf d) = smulRealSelfAdjoint 1 zero_lt_one (Hf d) := by
    rw [smulRealSelfAdjoint_one]; exact Hf_rotUnitary R
  have hdom_Hf := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have heval_Hf := selfAdjoint_form_eval_conjUnitary_smul U zero_lt_one (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have hdom_PfSq : ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (pfSqForm d).domain ↔ U.symm y ∈ (pfSqForm d).domain := by
    intro y
    constructor
    · intro hy
      change U.symm y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
      rw [mem_iInf_submodule]
      exact fun μ => (Pf_rotUnitary_apply R μ hy).1
    · intro hUy
      change y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
      rw [mem_iInf_submodule]
      intro μ
      have h := (Pf_rotUnitary_apply R⁻¹ μ hUy).1
      have heq : (secondQuantUnitary (rotUnitary R⁻¹)).symm (U.symm y) = y := by
        have h1 : (secondQuantUnitary (rotUnitary R⁻¹)).symm = U := by
          ext φ n; simp only [U, secondQuantUnitary_apply]; rfl
        rw [h1, U.apply_symm_apply]
      rwa [heq] at h
  have hdom : ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (fiberForm data c e κ hc hκ (orthVecEquiv R P)).domain ↔
        U.symm y ∈ (fiberForm data c e κ hc hκ P).domain := fun y =>
    and_congr (hdom_PfSq y) (hdom_Hf y)
  have hP_rot : ∀ μ : Fin d, P μ = ∑ ν : Fin d, R.1 ν μ * (orthVecEquiv R P) ν := fun μ => by
    have hmul : R.1ᵀ * R.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1
    have h1 : (R.1ᵀ.mulVec (R.1.mulVec (WithLp.ofLp P))) μ = P μ := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, orthVecEquiv] using h1.symm
  have h1 := toSelfAdjointOperator_conjUnitary_smul U zero_lt_one
    (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)
    (fiberForm_isClosed data c e κ hc hκ (orthVecEquiv R P))
    (fiberForm_dense_domain data c e κ hc hκ (orthVecEquiv R P))
    hdom fun ψ => by
      rw [one_mul, fiberForm_eval, fiberForm_eval]
      have hHf_eq : ((Hf d).form (Hf_bddBelow d)).eval
            ⟨U.symm ψ.1, fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2)⟩ =
          ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := by
        simpa [one_mul] using heval_Hf ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
      rw [hHf_eq]
      congr 2
      have hterm : ∀ μ : Fin d,
          ‖fiberKinMap data e P μ ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩‖ ^ 2 =
            ‖∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) •
              fiberKinMap data e (orthVecEquiv R P) ν ⟨ψ.1, ψ.2⟩‖ ^ 2 := fun μ => by
        rw [← U.norm_map]
        congr 2
        change U (((P μ : ℝ) : ℂ) • U.symm ψ.1 -
            (Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ⟩ -
            (e : ℂ) • fieldOp (couplingVec data 0 μ)
              ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
          ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) •
            (((orthVecEquiv R P ν : ℝ) : ℂ) • ψ.1 -
              (Pf d ν).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 ν⟩ -
              (e : ℂ) • fieldOp (couplingVec data 0 ν)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 ν (fiberForm_mem_Hf_form ψ.2)⟩)
        rw [map_sub, map_sub, map_smul, map_smul, U.apply_symm_apply]
        have hPf_rot : U ((Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ⟩) =
            ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • (Pf d ν).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 ν⟩ := by
          obtain ⟨hU, hUeq⟩ := Pf_rotUnitary_apply R μ ψ.2.1
          exact (congrArg U (congrArg (Pf d μ).toPMap (Subtype.ext rfl))).trans hUeq
        have hA_rot : U (fieldOp (couplingVec data 0 μ)
              ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
            ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) •
              fieldOp (couplingVec data 0 ν)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 ν (fiberForm_mem_Hf_form ψ.2)⟩ := by
          have hF := secondQuantUnitary_fieldOp (rotUnitary R) (couplingVec data 0 μ)
            ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩
          have hrot_u : rotUnitary R (couplingVec data 0 μ) =
              ∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • couplingVec data 0 ν := by
            simpa using rotUnitary_couplingVec data R hinv 0 μ
          have hmem_sum : ψ.1 ∈ createDomain (∑ ν : Fin d, ((R.1 ν μ : ℝ) : ℂ) • couplingVec data 0 ν) := by
            rw [← hrot_u]
            have h := secondQuantUnitary_mem_createDomain (rotUnitary R) (couplingVec data 0 μ)
              (Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2)))
            rwa [U.apply_symm_apply] at h
          have heq1 := fieldOp_eq_of_eq hrot_u (U.apply_symm_apply ψ.1)
            (secondQuantUnitary_mem_createDomain (rotUnitary R) (couplingVec data 0 μ)
              (Hf_form_domain_le_createDomain_couplingVec data 0 μ
                (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2)))) hmem_sum
          exact hF.trans (heq1.trans
            (fieldOp_sum_real_smul Finset.univ (fun ν => R.1 ν μ) (fun ν => couplingVec data 0 ν)
              (fun ν => Hf_form_domain_le_createDomain_couplingVec data 0 ν (fiberForm_mem_Hf_form ψ.2))
              hmem_sum))
        rw [hPf_rot, hA_rot, hP_rot μ]
        push_cast
        rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm (e : ℂ), ← smul_smul, ← smul_smul]
      simp_rw [hterm]
      exact sum_norm_sq_orth_smul R (fun ν => fiberKinMap data e (orthVecEquiv R P) ν ⟨ψ.1, ψ.2⟩)
  rwa [smulRealSelfAdjoint_one] at h1

/-- Momentum dilation scaling of the fiber Hamiltonian: for every `a > 0`,
`Γ(D_a) H(data, c, e, κ, P) Γ(D_a)⁻¹ = a² • H(data.dilate ha, c, a⁻¹ * e, κ / √a, a⁻¹ • P)`. -/
theorem fiberHamiltonian_dilateUnitary {d : ℕ} (data : CouplingData d) (c e κ : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary (d := d) ha))
        (fiberHamiltonian data c e κ hc hκ P) =
      smulRealSelfAdjoint (a ^ 2) (sq_pos_of_pos ha)
        (fiberHamiltonian (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a)
          hc (div_pos hκ (Real.sqrt_pos.mpr ha)) (a⁻¹ • P)) := by
  let U := secondQuantUnitary (dilateUnitary (d := d) ha)
  have hHfU := Hf_dilateUnitary (d := d) ha
  have hdom_Hf := selfAdjoint_form_mem_conjUnitary_smul U ha (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have heval_Hf := selfAdjoint_form_eval_conjUnitary_smul U ha (Hf_bddBelow d) (Hf_bddBelow d) hHfU
  have hdom_Pf : ∀ μ : Fin d, ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (Pf d μ).toPMap.domain ↔ U.symm y ∈ (Pf d μ).toPMap.domain := fun μ =>
    (conjUnitary_smul_mem_and_apply U ha (Pf_dilateUnitary (d := d) ha μ)).1
  have happ_Pf : ∀ (μ : Fin d) (y : FockSpace (TransversePhotonSpace d))
      (hy2 : y ∈ (Pf d μ).toPMap.domain) (hy1 : U.symm y ∈ (Pf d μ).toPMap.domain),
      U ((Pf d μ).toPMap ⟨U.symm y, hy1⟩) = (a : ℂ) • (Pf d μ).toPMap ⟨y, hy2⟩ := fun μ =>
    (conjUnitary_smul_mem_and_apply U ha (Pf_dilateUnitary (d := d) ha μ)).2
  have hκ' : 0 < κ / Real.sqrt a := div_pos hκ (Real.sqrt_pos.mpr ha)
  have hdom : ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (fiberForm (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a) hc hκ' (a⁻¹ • P)).domain ↔
        U.symm y ∈ (fiberForm data c e κ hc hκ P).domain := by
    intro y
    change (y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain) ∧ y ∈ ((Hf d).form (Hf_bddBelow d)).domain ↔
      (U.symm y ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain) ∧ U.symm y ∈ ((Hf d).form (Hf_bddBelow d)).domain
    rw [mem_iInf_submodule, mem_iInf_submodule]
    exact and_congr (forall_congr' fun μ => hdom_Pf μ y) (hdom_Hf y)
  exact toSelfAdjointOperator_conjUnitary_smul U (sq_pos_of_pos ha)
    (fiberForm_isClosed data c e κ hc hκ P) (fiberForm_dense_domain data c e κ hc hκ P)
    (fiberForm_isClosed (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a) hc hκ' (a⁻¹ • P))
    (fiberForm_dense_domain (data.dilate ha) c (a⁻¹ * e) (κ / Real.sqrt a) hc hκ' (a⁻¹ • P))
    hdom fun ψ => by
      rw [fiberForm_eval, fiberForm_eval]
      have hHf_eq : ((Hf d).form (Hf_bddBelow d)).eval
            ⟨U.symm ψ.1, fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2)⟩ =
          a * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ :=
        heval_Hf ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩
      rw [hHf_eq]
      have hκ_eq : a ^ 2 * (κ / Real.sqrt a) ^ 2 = κ ^ 2 * a := by
        rw [div_pow, Real.sq_sqrt ha.le]; field_simp [ha.ne']
      have hkin : ∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩‖ ^ 2 =
          a ^ 2 * ∑ μ : Fin d,
            ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hvec : U (fiberKinMap data e P μ ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩) =
            (a : ℂ) • fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩ := by
          change U (((P μ : ℝ) : ℂ) • U.symm ψ.1 -
              (Pf d μ).toPMap ⟨U.symm ψ.1, (mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ⟩ -
              (e : ℂ) • fieldOp (couplingVec data 0 μ)
                ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
            (a : ℂ) • ((((a⁻¹ • P) μ : ℝ) : ℂ) • ψ.1 -
              (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2.1 μ⟩ -
              ((a⁻¹ * e : ℝ) : ℂ) • fieldOp (couplingVec (data.dilate ha) 0 μ)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (data.dilate ha) 0 μ
                  (fiberForm_mem_Hf_form ψ.2)⟩)
          rw [map_sub, map_sub, map_smul, map_smul, U.apply_symm_apply,
            happ_Pf μ ψ.1 ((mem_iInf_submodule _ _).mp ψ.2.1 μ)
              ((mem_iInf_submodule _ _).mp ((hdom ψ.1).mp ψ.2).1 μ)]
          have hF := secondQuantUnitary_fieldOp (dilateUnitary (d := d) ha) (couplingVec data 0 μ)
            ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
              (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩
          have hdil_u : dilateUnitary ha (couplingVec data 0 μ) =
              couplingVec (data.dilate ha) 0 μ := by
            simpa using dilateUnitary_couplingVec data ha 0 μ
          have hA_eq : U (fieldOp (couplingVec data 0 μ)
                ⟨U.symm ψ.1, Hf_form_domain_le_createDomain_couplingVec data 0 μ
                  (fiberForm_mem_Hf_form ((hdom ψ.1).mp ψ.2))⟩) =
              fieldOp (couplingVec (data.dilate ha) 0 μ)
                ⟨ψ.1, Hf_form_domain_le_createDomain_couplingVec (data.dilate ha) 0 μ
                  (fiberForm_mem_Hf_form ψ.2)⟩ :=
            hF.trans (fieldOp_eq_of_eq hdil_u (U.apply_symm_apply ψ.1) _ _)
          rw [hA_eq, smul_sub, smul_sub, smul_smul, smul_smul]
          simp only [PiLp.smul_apply, smul_eq_mul]
          congr 1
          · congr 1
            congr 1; push_cast; field_simp [ha.ne']
          · congr 1; push_cast; field_simp [ha.ne']
        have hnorm : ‖fiberKinMap data e P μ ⟨U.symm ψ.1, (hdom ψ.1).mp ψ.2⟩‖ =
            a * ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ := by
          rw [← U.norm_map, hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        rw [hnorm, mul_pow]
      rw [hkin]
      calc (c / 2) * (a ^ 2 * ∑ μ : Fin d,
              ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            κ ^ 2 * (a * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩)
          = a ^ 2 * ((c / 2) * ∑ μ : Fin d,
              ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            (κ ^ 2 * a) * ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := by ring
        _ = a ^ 2 * ((c / 2) * ∑ μ : Fin d,
              ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ ^ 2) +
            (a ^ 2 * (κ / Real.sqrt a) ^ 2) *
              ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩ := by rw [← hκ_eq]
        _ = a ^ 2 * ((c / 2) * ∑ μ : Fin d,
              ‖fiberKinMap (data.dilate ha) (a⁻¹ * e) (a⁻¹ • P) μ ⟨ψ.1, ψ.2⟩‖ ^ 2 +
            (κ / Real.sqrt a) ^ 2 *
              ((Hf d).form (Hf_bddBelow d)).eval ⟨ψ.1, fiberForm_mem_Hf_form ψ.2⟩) := by ring

end FiberSymmetries

/-! ### 5. Polarized-Frame Fiber Hamiltonian and `polEquiv` Unitary Equivalence -/

section PolarizedFiber

/-- Polarized-frame coupling vector `(polEquiv pol)⁻¹ (couplingVec data x μ) ∈ PhotonSpace d`. -/
def couplingVecPol {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (x : Vec d) (μ : Fin d) : PhotonSpace d :=
  (polEquiv pol).symm (couplingVec data x μ)

lemma HfPol_isSemiboundedBelow_zero (d : ℕ) : (HfPol d).toPMap.IsSemiboundedBelow 0 :=
  dGamma_isSemiboundedBelow_zero (photonEnergyOpPol d)
    (multOp_isSemiboundedBelow
      ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) ℂ
      (continuous_norm.measurable.comp measurable_fst)
      (Eventually.of_forall fun p => norm_nonneg p.1))

lemma HfPol_bddBelow (d : ℕ) : (HfPol d).toPMap.BddBelow :=
  ⟨0, HfPol_isSemiboundedBelow_zero d⟩

lemma HfPol_form_eval_nonneg {d : ℕ} (ψ : ((HfPol d).form (HfPol_bddBelow d)).domain) :
    0 ≤ ((HfPol d).form (HfPol_bddBelow d)).eval ψ := by
  simpa only [zero_mul] using
    selfAdjoint_form_eval_ge (HfPol d) (HfPol_isSemiboundedBelow_zero d) (HfPol_bddBelow d) ψ

lemma HfPol_form_domain_le_createDomain_couplingVecPol {d : ℕ} (pol : PolarizationFrame d)
    (data : CouplingData d) (x : Vec d) (μ : Fin d) :
    ((HfPol d).form (HfPol_bddBelow d)).domain ≤ createDomain (couplingVecPol pol data x μ) := by
  let U := secondQuantUnitary (polEquiv pol)
  have hHfU : SelfAdjointOperator.conjUnitary U (HfPol d) = smulRealSelfAdjoint 1 zero_lt_one (Hf d) := by
    rw [smulRealSelfAdjoint_one]; exact Hf_polEquiv pol
  have hdom := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one
    (HfPol_bddBelow d) (Hf_bddBelow d) hHfU
  intro ψ hψ
  have hUψ : U ψ ∈ ((Hf d).form (Hf_bddBelow d)).domain :=
    (hdom (U ψ)).mpr (by rwa [U.symm_apply_apply])
  have hcr : U ψ ∈ createDomain (couplingVec data x μ) :=
    Hf_form_domain_le_createDomain_couplingVec data x μ hUψ
  have hback := secondQuantUnitary_mem_createDomain (polEquiv pol).symm (couplingVec data x μ) hcr
  have hsym : secondQuantUnitary (polEquiv pol).symm (U ψ) = ψ := U.symm_apply_apply ψ
  rwa [hsym] at hback

/-- Common quadratic form domain `(⨅ μ, D(P_{f, μ}^{pol})) ⊓ Q(H_f^{pol})` in a polarization frame. -/
def fiberFormDomainPol (d : ℕ) : Submodule ℂ (FockSpace (PhotonSpace d)) :=
  (⨅ μ : Fin d, (PfPol d μ).toPMap.domain) ⊓ ((HfPol d).form (HfPol_bddBelow d)).domain

/-- Polarized-frame fiber quadratic form on `FockSpace (PhotonSpace d)`, defined via pullback along
`Γ(polEquiv pol)` and identified explicitly below on `fiberFormDomainPol d` as
`(c/2) ∑_μ ‖(P_μ - P_{f, μ}^{pol} - e A_μ^{pol}(0)) ψ‖² + κ² q_{H_f^{pol}}[ψ]`. -/
def fiberFormPol {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SemiboundedForm (FockSpace (PhotonSpace d)) :=
  pullbackForm (secondQuantUnitary (polEquiv pol)).symm 1 zero_lt_one
    (fiberForm data c e κ hc hκ P)

/-- Polarized-frame fiber Hamiltonian on `FockSpace (PhotonSpace d)`:
`H^{pol}(P) = Γ(polEquiv pol)⁻¹ H(P) Γ(polEquiv pol)`. -/
def fiberHamiltonianPol {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SelfAdjointOperator (FockSpace (PhotonSpace d)) :=
  (fiberHamiltonian data c e κ hc hκ P).conjUnitary (secondQuantUnitary (polEquiv pol)).symm

/-- Exact unitary equivalence between the polarized-frame fiber Hamiltonian and the
polarization-independent transverse fiber Hamiltonian for EVERY measurable `pol : PolarizationFrame d`:
`Γ(polEquiv pol) H^{pol}(P) Γ(polEquiv pol)⁻¹ = H(P)`. -/
theorem fiberHamiltonian_polEquiv {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol))
        (fiberHamiltonianPol pol data c e κ hc hκ P) =
      fiberHamiltonian data c e κ hc hκ P := by
  let U := secondQuantUnitary (polEquiv pol)
  let H := fiberHamiltonian data c e κ hc hκ P
  apply SelfAdjointOperator.ext
  refine LinearPMap.ext ?_ ?_
  · ext x
    change x ∈ (H.toPMap.domain.map U.symm.toLinearMap).map U.toLinearMap ↔ x ∈ H.toPMap.domain
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hwx⟩
      rcases Submodule.mem_map.mp hw with ⟨z, hz, hzw⟩
      have h1 : x = z := by
        calc x = U w := hwx.symm
          _ = U (U.symm z) := congrArg U hzw.symm
          _ = z := U.apply_symm_apply z
      rwa [h1]
    · intro hx
      exact ⟨U.symm x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, U.apply_symm_apply x⟩
  · intro x hx1 hx2
    have hx_sym : U.symm x ∈ (LinearPMap.conjUnitary U.symm H.toPMap).domain :=
      Submodule.mem_map.mpr ⟨x, hx2, rfl⟩
    have hx_sub : (⟨x, hx1⟩ : (LinearPMap.conjUnitary U (LinearPMap.conjUnitary U.symm H.toPMap)).domain) =
        ⟨U (U.symm x), conjUnitary_mem U _ hx_sym⟩ :=
      Subtype.ext (U.apply_symm_apply x).symm
    have h1 : LinearPMap.conjUnitary U (LinearPMap.conjUnitary U.symm H.toPMap) ⟨x, hx1⟩ =
        U (LinearPMap.conjUnitary U.symm H.toPMap ⟨U.symm x, hx_sym⟩) :=
      (congrArg (LinearPMap.conjUnitary U (LinearPMap.conjUnitary U.symm H.toPMap)) hx_sub).trans
        (conjUnitary_apply U _ ⟨U.symm x, hx_sym⟩)
    have h2 : LinearPMap.conjUnitary U.symm H.toPMap ⟨U.symm x, hx_sym⟩ =
        U.symm (H.toPMap ⟨x, hx2⟩) :=
      conjUnitary_apply U.symm H.toPMap ⟨x, hx2⟩
    change LinearPMap.conjUnitary U (LinearPMap.conjUnitary U.symm H.toPMap) ⟨x, hx1⟩ = H.toPMap ⟨x, hx2⟩
    rw [h1, h2, U.apply_symm_apply]

lemma fiberHamiltonianPol_isSemiboundedBelow_zero {d : ℕ} (pol : PolarizationFrame d)
    (data : CouplingData d) (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonianPol pol data c e κ hc hκ P).toPMap.IsSemiboundedBelow 0 :=
  conjUnitary_isSemiboundedBelow (secondQuantUnitary (polEquiv pol)).symm
    (fiberHamiltonian_isSemiboundedBelow_zero data c e κ hc hκ P)

lemma fiberHamiltonianPol_bddBelow {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonianPol pol data c e κ hc hκ P).toPMap.BddBelow :=
  ⟨0, fiberHamiltonianPol_isSemiboundedBelow_zero pol data c e κ hc hκ P⟩

/-- Identification of the quadratic form of `fiberHamiltonianPol` with `fiberFormPol`. -/
theorem fiberHamiltonianPol_form_eq {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberHamiltonianPol pol data c e κ hc hκ P).form
        (fiberHamiltonianPol_bddBelow pol data c e κ hc hκ P) =
      fiberFormPol pol data c e κ hc hκ P := by
  have h1 := pullbackForm_eq_selfAdjoint_form (secondQuantUnitary (polEquiv pol)).symm zero_lt_one
    (fiberHamiltonian_bddBelow data c e κ hc hκ P)
    (fiberHamiltonianPol_bddBelow pol data c e κ hc hκ P)
    (by rw [smulRealSelfAdjoint_one]; rfl)
  rw [fiberHamiltonian_form_eq data c e κ hc hκ P] at h1
  exact h1.symm

/-- Exact domain of the polarized fiber form: `Q(H^{pol}(P)) = (⨅ μ, D(P_{f, μ}^{pol})) ⊓ Q(H_f^{pol})`. -/
theorem fiberFormPol_domain_eq {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d) :
    (fiberFormPol pol data c e κ hc hκ P).domain = fiberFormDomainPol d := by
  let U := secondQuantUnitary (polEquiv pol)
  have hHfU : SelfAdjointOperator.conjUnitary U (HfPol d) = smulRealSelfAdjoint 1 zero_lt_one (Hf d) := by
    rw [smulRealSelfAdjoint_one]; exact Hf_polEquiv pol
  have hPfU : ∀ μ : Fin d, SelfAdjointOperator.conjUnitary U (PfPol d μ) =
      smulRealSelfAdjoint 1 zero_lt_one (Pf d μ) := fun μ => by
    rw [smulRealSelfAdjoint_one]; exact Pf_polEquiv pol μ
  have hdom_Hf := selfAdjoint_form_mem_conjUnitary_smul U zero_lt_one (HfPol_bddBelow d) (Hf_bddBelow d) hHfU
  have hdom_Pf : ∀ μ : Fin d, ∀ y : FockSpace (TransversePhotonSpace d),
      y ∈ (Pf d μ).toPMap.domain ↔ U.symm y ∈ (PfPol d μ).toPMap.domain := fun μ =>
    (conjUnitary_smul_mem_and_apply U zero_lt_one (hPfU μ)).1
  ext ψ
  rw [fiberFormPol, pullbackForm_mem_iff]
  have hsym : U.symm.symm ψ = U ψ := rfl
  rw [hsym]
  change ((U ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain) ∧ U ψ ∈ ((Hf d).form (Hf_bddBelow d)).domain) ↔
    (ψ ∈ ⨅ μ : Fin d, (PfPol d μ).toPMap.domain) ∧ ψ ∈ ((HfPol d).form (HfPol_bddBelow d)).domain
  rw [mem_iInf_submodule, mem_iInf_submodule]
  refine and_congr (forall_congr' fun μ => ?_) ?_
  · simpa only [U.symm_apply_apply] using hdom_Pf μ (U ψ)
  · simpa only [U.symm_apply_apply] using hdom_Hf (U ψ)

lemma fiberFormPol_mem_domain {d : ℕ} {pol : PolarizationFrame d} {data : CouplingData d}
    {c e κ : ℝ} {hc : 0 < c} {hκ : 0 < κ} {P : Vec d} {ψ : FockSpace (PhotonSpace d)}
    (h : ψ ∈ (fiberFormPol pol data c e κ hc hκ P).domain) :
    ψ ∈ fiberFormDomainPol d := by
  rw [← fiberFormPol_domain_eq pol data c e κ hc hκ P]; exact h

private lemma pullbackForm_symm_one_eval {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (q : SemiboundedForm H₂)
    (ψ : (pullbackForm U.symm 1 zero_lt_one q).domain)
    (hU : U ψ.1 ∈ q.domain) :
    (pullbackForm U.symm 1 zero_lt_one q).eval ψ = q.eval ⟨U ψ.1, hU⟩ := by
  have h1 := pullbackForm_eval U.symm 1 zero_lt_one q ψ
  rw [inv_one, one_mul] at h1
  exact h1.trans (congrArg q.eval (Subtype.ext rfl))

private lemma lie_norm_sub_sub_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F)
    (a b : ℂ) {x y z : E} {y' z' : F} (hy : U y = y') (hz : U z = z') :
    ‖a • U x - y' - b • z'‖ = ‖a • x - y - b • z‖ := by
  rw [← U.norm_map, map_sub, map_sub, map_smul, map_smul, hy, hz]

private lemma fiberFormPol_kin_norm {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (e : ℝ) (P : Vec d) (μ : Fin d)
    (ψ : FockSpace (PhotonSpace d))
    (hdom : ψ ∈ fiberFormDomainPol d)
    (hU_mem : secondQuantUnitary (polEquiv pol) ψ ∈ fiberFormDomain d) :
    ‖fiberKinMap data e P μ ⟨secondQuantUnitary (polEquiv pol) ψ, hU_mem⟩‖ =
      ‖((P μ : ℝ) : ℂ) • ψ -
        (PfPol d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hdom.1 μ⟩ -
        (e : ℂ) • fieldOp (couplingVecPol pol data 0 μ)
          ⟨ψ, HfPol_form_domain_le_createDomain_couplingVecPol pol data 0 μ hdom.2⟩‖ := by
  have hPfU : SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol)) (PfPol d μ) =
      smulRealSelfAdjoint 1 zero_lt_one (Pf d μ) := by
    rw [smulRealSelfAdjoint_one]; exact Pf_polEquiv pol μ
  have hP_eq : secondQuantUnitary (polEquiv pol)
        ((PfPol d μ).toPMap ⟨ψ, (mem_iInf_submodule _ _).mp hdom.1 μ⟩) =
      (Pf d μ).toPMap ⟨secondQuantUnitary (polEquiv pol) ψ, (mem_iInf_submodule _ _).mp hU_mem.1 μ⟩ := by
    have hmem1 : (secondQuantUnitary (polEquiv pol)).symm (secondQuantUnitary (polEquiv pol) ψ) ∈
        (PfPol d μ).toPMap.domain := by
      rw [(secondQuantUnitary (polEquiv pol)).symm_apply_apply]
      exact (mem_iInf_submodule _ _).mp hdom.1 μ
    have h1 := (conjUnitary_smul_mem_and_apply (secondQuantUnitary (polEquiv pol)) zero_lt_one hPfU).2
      (secondQuantUnitary (polEquiv pol) ψ) ((mem_iInf_submodule _ _).mp hU_mem.1 μ) hmem1
    simp only [Complex.ofReal_one, one_smul] at h1
    have hsub : (⟨ψ, (mem_iInf_submodule _ _).mp hdom.1 μ⟩ : (PfPol d μ).toPMap.domain) =
        ⟨(secondQuantUnitary (polEquiv pol)).symm (secondQuantUnitary (polEquiv pol) ψ), hmem1⟩ :=
      Subtype.ext ((secondQuantUnitary (polEquiv pol)).symm_apply_apply ψ).symm
    exact (congrArg (fun x => secondQuantUnitary (polEquiv pol) ((PfPol d μ).toPMap x)) hsub).trans h1
  have hA_eq : secondQuantUnitary (polEquiv pol)
        (fieldOp (couplingVecPol pol data 0 μ)
          ⟨ψ, HfPol_form_domain_le_createDomain_couplingVecPol pol data 0 μ hdom.2⟩) =
      fieldOp (couplingVec data 0 μ)
        ⟨secondQuantUnitary (polEquiv pol) ψ,
          Hf_form_domain_le_createDomain_couplingVec data 0 μ hU_mem.2⟩ := by
    have hF := secondQuantUnitary_fieldOp (polEquiv pol) (couplingVecPol pol data 0 μ)
      ⟨ψ, HfPol_form_domain_le_createDomain_couplingVecPol pol data 0 μ hdom.2⟩
    have hu : polEquiv pol (couplingVecPol pol data 0 μ) = couplingVec data 0 μ :=
      (polEquiv pol).apply_symm_apply (couplingVec data 0 μ)
    exact hF.trans (fieldOp_eq_of_eq hu rfl _ _)
  exact lie_norm_sub_sub_smul (secondQuantUnitary (polEquiv pol)) ((P μ : ℝ) : ℂ) (e : ℂ) hP_eq hA_eq

/-- Explicit polarized-frame formula for the quadratic form of `H^{pol}(P)`:
`q_P^{pol}[ψ] = (c/2) ∑_μ ‖(P_μ - P_{f, μ}^{pol} - e A_μ^{pol}(0)) ψ‖² + κ² q_{H_f^{pol}}[ψ]`. -/
theorem fiberFormPol_eval {d : ℕ} (pol : PolarizationFrame d) (data : CouplingData d)
    (c e κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (P : Vec d)
    (ψ : (fiberFormPol pol data c e κ hc hκ P).domain) :
    (fiberFormPol pol data c e κ hc hκ P).eval ψ =
      (c / 2) * (∑ μ : Fin d, ‖((P μ : ℝ) : ℂ) • ψ.1 -
          (PfPol d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp (fiberFormPol_mem_domain ψ.2).1 μ⟩ -
          (e : ℂ) • fieldOp (couplingVecPol pol data 0 μ)
            ⟨ψ.1, HfPol_form_domain_le_createDomain_couplingVecPol pol data 0 μ
              (fiberFormPol_mem_domain ψ.2).2⟩‖ ^ 2) +
      κ ^ 2 * ((HfPol d).form (HfPol_bddBelow d)).eval ⟨ψ.1, (fiberFormPol_mem_domain ψ.2).2⟩ := by
  have hdom : ψ.1 ∈ fiberFormDomainPol d := fiberFormPol_mem_domain ψ.2
  have hU_mem : secondQuantUnitary (polEquiv pol) ψ.1 ∈ (fiberForm data c e κ hc hκ P).domain :=
    (pullbackForm_mem_iff (secondQuantUnitary (polEquiv pol)).symm 1 zero_lt_one
      (fiberForm data c e κ hc hκ P) ψ.1).mp ψ.2
  have hpb : (fiberFormPol pol data c e κ hc hκ P).eval ψ =
      (fiberForm data c e κ hc hκ P).eval ⟨secondQuantUnitary (polEquiv pol) ψ.1, hU_mem⟩ :=
    pullbackForm_symm_one_eval (secondQuantUnitary (polEquiv pol))
      (fiberForm data c e κ hc hκ P) ψ hU_mem
  have hHfU : SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol)) (HfPol d) =
      smulRealSelfAdjoint 1 zero_lt_one (Hf d) := by
    rw [smulRealSelfAdjoint_one]; exact Hf_polEquiv pol
  have hHf_eq : ((Hf d).form (Hf_bddBelow d)).eval
        ⟨secondQuantUnitary (polEquiv pol) ψ.1, fiberForm_mem_Hf_form hU_mem⟩ =
      ((HfPol d).form (HfPol_bddBelow d)).eval ⟨ψ.1, hdom.2⟩ := by
    have h1 := selfAdjoint_form_eval_conjUnitary_smul (secondQuantUnitary (polEquiv pol))
      zero_lt_one (HfPol_bddBelow d) (Hf_bddBelow d) hHfU
      ⟨secondQuantUnitary (polEquiv pol) ψ.1, fiberForm_mem_Hf_form hU_mem⟩
    rw [one_mul] at h1
    have hsub : (⟨(secondQuantUnitary (polEquiv pol)).symm (secondQuantUnitary (polEquiv pol) ψ.1),
          (selfAdjoint_form_mem_conjUnitary_smul (secondQuantUnitary (polEquiv pol)) zero_lt_one
            (HfPol_bddBelow d) (Hf_bddBelow d) hHfU (secondQuantUnitary (polEquiv pol) ψ.1)).mp
            (fiberForm_mem_Hf_form hU_mem)⟩ : ((HfPol d).form (HfPol_bddBelow d)).domain) =
        ⟨ψ.1, hdom.2⟩ :=
      Subtype.ext ((secondQuantUnitary (polEquiv pol)).symm_apply_apply ψ.1)
    rw [hsub] at h1
    exact h1.symm
  have hsum_eq : (∑ μ : Fin d, ‖fiberKinMap data e P μ ⟨secondQuantUnitary (polEquiv pol) ψ.1, hU_mem⟩‖ ^ 2) =
      ∑ μ : Fin d, ‖((P μ : ℝ) : ℂ) • ψ.1 -
        (PfPol d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp hdom.1 μ⟩ -
        (e : ℂ) • fieldOp (couplingVecPol pol data 0 μ)
          ⟨ψ.1, HfPol_form_domain_le_createDomain_couplingVecPol pol data 0 μ hdom.2⟩‖ ^ 2 :=
    Finset.sum_congr rfl fun μ _ => congrArg (· ^ 2) (fiberFormPol_kin_norm pol data e P μ ψ.1 hdom hU_mem)
  exact (hpb.trans (fiberForm_eval data c e κ hc hκ P ⟨secondQuantUnitary (polEquiv pol) ψ.1, hU_mem⟩)).trans
    (congrArg₂ (fun s t => (c / 2) * s + κ ^ 2 * t) hsum_eq hHf_eq)

end PolarizedFiber

end PauliFierzUV.Foundations.MinimalCoupling
