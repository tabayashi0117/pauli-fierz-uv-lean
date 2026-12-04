import PauliFierzUV.PaperII.PartI.MainTheorem
import PauliFierzUV.PaperII.PartII.SubGaussianBridge

/-!
# Paper II, Part II: Concrete Heat-State Sub-Gaussian & Ground-State Uniqueness Bridge

This module bridges the concrete minimal-coupling Pauli–Fierz fiber Hamiltonian
(`Foundations.MinimalCoupling.fiberHamiltonian` and `PaperII.PartI.pfFiberHamiltonian`) directly
into the Q-space heat-semigroup sub-Gaussian and Perron–Frobenius machinery of
`Foundations.Gaussian.{PositivityDiamagnetic, SubGaussian}` and
`PaperII.PartII.SubGaussianBridge`:

1. **Polymorphic Heat-Semigroup Package (arbitrary countable `reflectionConj`-real basis `(ι, b, hb)`)**:
   - `fiberHamiltonian_zero_hasCore_expVec`: exponential-vector core `span {expVec h | h ∈ ballSupportSubmodule d}`.
   - `fiberHamiltonian_zero_tendsto_chernoff`: strong convergence of the Chernoff product formula to
     `expNegSemigroup (fiberHamiltonian data c e 1 hc one_pos 0) _ t`.
   - `fiberHamiltonian_zero_isPositivityPreservingQ`: Q-space positivity preservation of
     `conjQ (reflectionConj d) b hb (expNegSemigroup H(0) _ t)` for all `t ≥ 0`.
   - `fiberHamiltonian_zero_heatApproxState_package` and `pfFiberHamiltonian_zero_heatApproxState_package`:
     instantiates `SubGaussianBridge.heatApproxState_subgaussian_and_residual_tendsto_zero` directly
     for ANY countable `reflectionConj`-real basis `(ι, b, hb)` with zero domain assumptions on `b`,
     yielding for every `t > 0` the normalized approximate ground state
     `ψ_t = heatApproxState H(0) hB Ω t ∈ D(H(0))` satisfying `IsSubGaussianState`,
     `‖H(0) ψ_t - E₀ ψ_t‖ → 0`, and `Re ⟪ψ_t, H(0) ψ_t⟫ - E₀ → 0` as `t → ∞`.
2. **Unconditional Ground-State Simplicity & Sub-Gaussian Domination (`thm:facts(iii)`, `lem:subgauss`)**:
   - Constructs a countable `reflectionConj d`-real Hilbert basis `b_ann` of `TransversePhotonSpace d`
     decomposed into dyadic momentum annuli `{2^n ≤ ‖k‖ < 2^(n+1)}` (`n : ℤ`), so every basis
     vector lies in `D(ω^{-1/2})` and satisfies `D(H(0)) ≤ Q(H_f) ≤ createDomain (b_ann i)`.
   - Discharges `fiberHamiltonian_zero_ground_state_unique` and
     `pfFiberHamiltonian_zero_ground_state_unique` unconditionally (simplicity of `ker(H(0) - E₀)`,
     nonvanishing vacuum overlap `⟪Ω, ζ • ψ₀⟫ > 0`, and Fock-space convergence
     `heatApproxState H(0) hB Ω t → ζ • ψ₀`).
   - Transfers Fock-space convergence via Fatou's lemma to prove
     `fiberHamiltonian_zero_ground_state_subgaussian` and
     `pfFiberHamiltonian_zero_ground_state_subgaussian` (Paper II, Lemma E.1 `lem:subgauss`) for ANY
     countable `reflectionConj`-real basis `(ι, b, hb)` with zero `createDomain` hypothesis on `b`.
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
open PauliFierzUV.PaperII.PartI

/-! ### 1. Dyadic-Annulus `reflectionConj`-Real Hilbert Basis (`D(H_f) ≤ createDomain (b i)`) -/

section DyadicAnnulusBasis

/-- Dyadic momentum annulus `{k : Vec d | 2^n ≤ ‖k‖ < 2^(n+1)}` (`n : ℤ`). -/
private def dyadicAnnulus (d : ℕ) (n : ℤ) : Set (Vec d) :=
  {k : Vec d | (2 : ℝ) ^ n ≤ ‖k‖ ∧ ‖k‖ < (2 : ℝ) ^ (n + 1)}

private lemma dyadicAnnulus_measurable (d : ℕ) (n : ℤ) : MeasurableSet (dyadicAnnulus d n) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

private lemma dyadicAnnulus_neg_iff (d : ℕ) (n : ℤ) (k : Vec d) :
    -k ∈ dyadicAnnulus d n ↔ k ∈ dyadicAnnulus d n := by
  simp only [dyadicAnnulus, Set.mem_ofPred_eq, norm_neg]

private lemma dyadicAnnulus_disjoint {d : ℕ} {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (dyadicAnnulus d m) (dyadicAnnulus d n) := by
  rw [Set.disjoint_left]
  intro k hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : m + 1 ≤ n := Int.add_one_le_of_lt hlt
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hm.2, hn.1]
  · have hle : n + 1 ≤ m := Int.add_one_le_of_lt hgt
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hn.2, hm.1]

private lemma exists_dyadicAnnulus_of_ne_zero {d : ℕ} {k : Vec d} (hk : k ≠ 0) :
    ∃ n : ℤ, k ∈ dyadicAnnulus d n := by
  have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n : ℤ := ⌊Real.log ‖k‖ / Real.log 2⌋
  refine ⟨n, ?_, ?_⟩
  · have h1 : (n : ℝ) ≤ Real.log ‖k‖ / Real.log 2 := Int.floor_le _
    have hmul : Real.log 2 * (n : ℝ) ≤ Real.log ‖k‖ := by
      have := (le_div_iff₀ hlog2).mp h1; linarith
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_intCast 2 n).symm
      _ = Real.exp (Real.log 2 * (n : ℝ)) := Real.rpow_def_of_pos (by norm_num) _
      _ ≤ Real.exp (Real.log ‖k‖) := Real.exp_le_exp.mpr hmul
      _ = ‖k‖ := Real.exp_log hr
  · have h2 : Real.log ‖k‖ / Real.log 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : Real.log ‖k‖ < Real.log 2 * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hlog2).mp h2; linarith
    calc ‖k‖ = Real.exp (Real.log ‖k‖) := (Real.exp_log hr).symm
      _ < Real.exp (Real.log 2 * ((n : ℝ) + 1)) := Real.exp_lt_exp.mpr hmul
      _ = (2 : ℝ) ^ ((n : ℝ) + 1) := (Real.rpow_def_of_pos (by norm_num) _).symm
      _ = (2 : ℝ) ^ ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (n + 1) := Real.rpow_intCast 2 (n + 1)

private lemma annulusCut_memLp {d : ℕ} (n : ℤ) (f : TransversePhotonSpace d) :
    MemLp (Set.indicator (dyadicAnnulus d n) f.toLp) 2 (volume : Measure (Vec d)) :=
  (Lp.memLp f.toLp).indicator (dyadicAnnulus_measurable d n).nullMeasurableSet

private lemma annulusCut_ae_transverse {d : ℕ} (n : ℤ) (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * ((annulusCut_memLp n f).toLp _ : Vec d → VecC d) k μ = 0 := by
  filter_upwards [(annulusCut_memLp n f).coeFn_toLp, f.ae_transverse] with k h1 h2
  rw [h1]
  by_cases hk : k ∈ dyadicAnnulus d n
  · rw [Set.indicator_of_mem hk]; exact h2
  · rw [Set.indicator_of_notMem hk]; simp

/-- Orthogonal projection onto the dyadic momentum annulus `2^n ≤ ‖k‖ < 2^(n+1)` in
`TransversePhotonSpace d`. -/
private def annulusCutOp (d : ℕ) (n : ℤ) :
    TransversePhotonSpace d →L[ℂ] TransversePhotonSpace d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        TransversePhotonSpace.mk ((annulusCut_memLp n f).toLp _) (annulusCut_ae_transverse n f)
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(annulusCut_memLp n (f + g)).coeFn_toLp,
          Lp.coeFn_add ((annulusCut_memLp n f).toLp _) ((annulusCut_memLp n g).toLp _),
          (annulusCut_memLp n f).coeFn_toLp, (annulusCut_memLp n g).coeFn_toLp,
          Lp.coeFn_add f.toLp g.toLp] with k hfg hadd hf hg hfg0
        simp only [TransversePhotonSpace.toLp_mk, TransversePhotonSpace.toLp_add,
          Pi.add_apply] at hfg hadd hfg0 ⊢
        rw [hfg, hadd, hf, hg]
        by_cases hk : k ∈ dyadicAnnulus d n
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Set.indicator_of_mem hk]
          exact hfg0
        · simp [Set.indicator_of_notMem hk]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        filter_upwards [(annulusCut_memLp n (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((annulusCut_memLp n f).toLp _),
          (annulusCut_memLp n f).coeFn_toLp, Lp.coeFn_smul c f.toLp] with k hcf hsm hf hcf0
        simp only [TransversePhotonSpace.toLp_mk, TransversePhotonSpace.toLp_smul,
          RingHom.id_apply, Pi.smul_apply] at hcf hsm hcf0 ⊢
        rw [hcf, hsm, hf]
        by_cases hk : k ∈ dyadicAnnulus d n
        · simp [Set.indicator_of_mem hk, hcf0]
        · simp [Set.indicator_of_notMem hk] }
    1 (fun f => by
      rw [one_mul]
      have hsq : ‖TransversePhotonSpace.mk ((annulusCut_memLp n f).toLp _)
          (annulusCut_ae_transverse n f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have h1 : ‖((annulusCut_memLp n f).toLp _)‖ ^ 2 =
            ∫ k : Vec d, ‖((annulusCut_memLp n f).toLp _ : Vec d → VecC d) k‖ ^ 2 ∂volume := by
          have ha : ‖(annulusCut_memLp n f).toLp _‖ ^ 2 =
              (⟪(annulusCut_memLp n f).toLp _, (annulusCut_memLp n f).toLp _⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          rw [ha, L2.inner_def, ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
          exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
        have h2 : ‖f.toLp‖ ^ 2 = ∫ k : Vec d, ‖f.toLp k‖ ^ 2 ∂volume := by
          have ha : ‖f.toLp‖ ^ 2 = (⟪f.toLp, f.toLp⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
          rw [ha, L2.inner_def, ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
          exact integral_congr_ae (Eventually.of_forall fun k => inner_self_eq_norm_sq (𝕜 := ℂ) _)
        change ‖(annulusCut_memLp n f).toLp _‖ ^ 2 ≤ ‖f.toLp‖ ^ 2
        rw [h1, h2]
        refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp f.toLp).norm.integrable_sq) ?_
        filter_upwards [(annulusCut_memLp n f).coeFn_toLp] with k hk
        rw [hk]
        by_cases hmem : k ∈ dyadicAnnulus d n
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero]
          exact sq_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

private lemma annulusCutOp_coeFn_ae (d : ℕ) (n : ℤ) (f : TransversePhotonSpace d) :
    ((annulusCutOp d n f).toLp : Vec d → VecC d) =ᵐ[volume]
      Set.indicator (dyadicAnnulus d n) f.toLp :=
  (annulusCut_memLp n f).coeFn_toLp

private lemma annulusCutOp_comm_reflectionConj (d : ℕ) (n : ℤ) (f : TransversePhotonSpace d) :
    annulusCutOp d n ((reflectionConj d).toEquiv f) =
      (reflectionConj d).toEquiv (annulusCutOp d n f) := by
  apply TransversePhotonSpace.ext_ae
  have hneg : QuasiMeasurePreserving (fun k : Vec d => -k) (volume : Measure (Vec d)) volume :=
    (Measure.measurePreserving_neg (volume : Measure (Vec d))).quasiMeasurePreserving
  filter_upwards [annulusCutOp_coeFn_ae d n ((reflectionConj d).toEquiv f),
    reflectionConj_coeFn_ae f, reflectionConj_coeFn_ae (annulusCutOp d n f),
    hneg.ae_eq_comp (annulusCutOp_coeFn_ae d n f)] with k h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h3, h4]
  by_cases hk : k ∈ dyadicAnnulus d n
  · have hk' : -k ∈ dyadicAnnulus d n := (dyadicAnnulus_neg_iff d n k).mpr hk
    rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk', h2]
  · have hk' : -k ∉ dyadicAnnulus d n := fun h => hk ((dyadicAnnulus_neg_iff d n k).mp h)
    rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk']
    ext i; simp

private lemma inner_annulusCutOp_left (d : ℕ) (n : ℤ) (f g : TransversePhotonSpace d) :
    ⟪annulusCutOp d n f, g⟫_ℂ = ⟪f, annulusCutOp d n g⟫_ℂ := by
  change ⟪(annulusCutOp d n f).toLp, g.toLp⟫_ℂ = ⟪f.toLp, (annulusCutOp d n g).toLp⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [annulusCutOp_coeFn_ae d n f, annulusCutOp_coeFn_ae d n g] with k hf hg
  rw [hf, hg]
  by_cases hk : k ∈ dyadicAnnulus d n
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, inner_zero_left, inner_zero_right]

/-- Subspace of transverse photon states supported a.e. on the `n`-th dyadic annulus. -/
private def annulusSubmodule (d : ℕ) (n : ℤ) : Submodule ℂ (TransversePhotonSpace d) where
  carrier := {f | annulusCutOp d n f = f}
  add_mem' {f g} hf hg := by change annulusCutOp d n (f + g) = f + g; rw [map_add, hf, hg]
  zero_mem' := map_zero _
  smul_mem' c {f} hf := by change annulusCutOp d n (c • f) = c • f; rw [map_smul, hf]

private lemma annulusSubmodule_isClosed (d : ℕ) (n : ℤ) :
    IsClosed (annulusSubmodule d n : Set (TransversePhotonSpace d)) :=
  isClosed_eq (annulusCutOp d n).continuous continuous_id

private lemma annulusCutOp_mem_annulusSubmodule (d : ℕ) (n : ℤ) (f : TransversePhotonSpace d) :
    annulusCutOp d n f ∈ annulusSubmodule d n := by
  change annulusCutOp d n (annulusCutOp d n f) = annulusCutOp d n f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [annulusCutOp_coeFn_ae d n (annulusCutOp d n f),
    annulusCutOp_coeFn_ae d n f] with k h1 h2
  rw [h1]
  by_cases hk : k ∈ dyadicAnnulus d n
  · rw [Set.indicator_of_mem hk, h2, Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk, h2, Set.indicator_of_notMem hk]

private lemma annulusSubmodule_ortho {d : ℕ} {m n : ℤ} (hmn : m ≠ n)
    {f g : TransversePhotonSpace d} (hf : f ∈ annulusSubmodule d m) (hg : g ∈ annulusSubmodule d n) :
    ⟪f, g⟫_ℂ = 0 := by
  have hf' : annulusCutOp d m f = f := hf
  have hg' : annulusCutOp d n g = g := hg
  rw [← hf', ← hg']
  change ⟪(annulusCutOp d m f).toLp, (annulusCutOp d n g).toLp⟫_ℂ = 0
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero (Vec d) ℂ)
  filter_upwards [annulusCutOp_coeFn_ae d m f, annulusCutOp_coeFn_ae d n g] with k h1 h2
  rw [h1, h2]
  by_cases hm : k ∈ dyadicAnnulus d m
  · have hn : k ∉ dyadicAnnulus d n := Set.disjoint_left.mp (dyadicAnnulus_disjoint hmn) hm
    rw [Set.indicator_of_notMem hn, inner_zero_right]
  · rw [Set.indicator_of_notMem hm, inner_zero_left]

/-- Every element of `annulusSubmodule d n` satisfies `Q(H_f) ≤ createDomain f`. -/
private lemma Hf_form_domain_le_createDomain_of_mem_annulus {d : ℕ} {n : ℤ}
    {f : TransversePhotonSpace d} (hf : f ∈ annulusSubmodule d n) :
    ((Hf d).form (Hf_bddBelow d)).domain ≤ createDomain f := by
  have hf_eq : annulusCutOp d n f = f := hf
  have hf_ae : (f.toLp : Vec d → VecC d) =ᵐ[volume] Set.indicator (dyadicAnnulus d n) f.toLp := by
    have h := annulusCutOp_coeFn_ae d n f
    rw [hf_eq] at h
    exact h
  let c : ℝ := (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let gFun : Vec d → VecC d :=
    Set.indicator (dyadicAnnulus d n) (fun k => ((Real.sqrt ‖k‖)⁻¹ : ℂ) • f.toLp k)
  have hg_meas : AEStronglyMeasurable gFun (volume : Measure (Vec d)) := by
    have h1 : AEStronglyMeasurable (fun k : Vec d => ((Real.sqrt ‖k‖)⁻¹ : ℂ) • f.toLp k) volume :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).inv.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f.toLp)
    exact h1.indicator (dyadicAnnulus_measurable d n)
  have hg_memLp : MemLp gFun 2 (volume : Measure (Vec d)) := by
    refine ((Lp.memLp f.toLp).norm.const_mul c).mono' hg_meas (Eventually.of_forall fun k => ?_)
    dsimp only [gFun]
    by_cases hk : k ∈ dyadicAnnulus d n
    · rw [Set.indicator_of_mem hk, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h2pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
      have hsq_le : Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt ‖k‖ := Real.sqrt_le_sqrt hk.1
      have hinv_le : (Real.sqrt ‖k‖)⁻¹ ≤ c :=
        inv_anti₀ (Real.sqrt_pos.mpr h2pos) hsq_le
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
    · rw [Set.indicator_of_notMem hk, norm_zero]
      exact mul_nonneg hc_nn (norm_nonneg _)
  have hg_tr : ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * (hg_memLp.toLp gFun : Vec d → VecC d) k μ = 0 := by
    filter_upwards [hg_memLp.coeFn_toLp, f.ae_transverse] with k h1 h2
    rw [h1]
    dsimp only [gFun]
    by_cases hk : k ∈ dyadicAnnulus d n
    · rw [Set.indicator_of_mem hk]
      have hsum : ∑ μ : Fin d, (k μ : ℂ) * (((Real.sqrt ‖k‖ : ℂ)⁻¹) • f.toLp k) μ =
          ((Real.sqrt ‖k‖ : ℂ)⁻¹) * ∑ μ : Fin d, (k μ : ℂ) * f.toLp k μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp [PiLp.smul_apply]; ring
      rw [hsum, h2, mul_zero]
    · rw [Set.indicator_of_notMem hk]; simp
  let g : TransversePhotonSpace d := TransversePhotonSpace.mk (hg_memLp.toLp gFun) hg_tr
  have hfg : ∀ᵐ k ∂(volume : Measure (Vec d)), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖ := by
    filter_upwards [hf_ae, hg_memLp.coeFn_toLp] with k h1 h2
    change ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖(hg_memLp.toLp gFun : Vec d → VecC d) k‖
    rw [h2]
    dsimp only [gFun]
    by_cases hk : k ∈ dyadicAnnulus d n
    · rw [Set.indicator_of_mem hk, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
      have hpos : 0 < Real.sqrt ‖k‖ :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le (zpow_pos (by norm_num) n) hk.1)
      rw [mul_inv_cancel₀ hpos.ne', one_mul]
    · rw [h1, Set.indicator_of_notMem hk, norm_zero]
      positivity
  have hdom_bd : ∀ x : (photonEnergyOp d).toPMap.domain,
      ‖⟪f, (x : TransversePhotonSpace d)⟫_ℂ‖ ^ 2 ≤
        ‖g‖ ^ 2 * (⟪(x : TransversePhotonSpace d), (photonEnergyOp d).toPMap x⟫_ℂ).re := fun x =>
    multOp_inner_sq_le (volume : Measure (Vec d)) (VecC d) continuous_norm.measurable
      (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨x.1.toLp, x.2⟩
  exact dGamma_form_domain_le_createDomain (photonEnergyOp d)
    (photonEnergyOp_isSemiboundedBelow_zero d) f hdom_bd

/-- Existence of a countable `reflectionConj d`-real Hilbert basis of `TransversePhotonSpace d`
whose every basis vector satisfies `Q(H_f) ≤ createDomain (b i)`. -/
private lemma exists_countable_annulus_real_hilbertBasis (d : ℕ) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ (TransversePhotonSpace d)),
      (∀ i : ι, (reflectionConj d).toEquiv (b i) = b i) ∧
      (∀ i : ι, ((Hf d).form (Hf_bddBelow d)).domain ≤ createDomain (b i)) := by
  classical
  by_cases hd : d = 0
  · subst hd
    have hsub : Subsingleton (TransversePhotonSpace 0) := by
      refine ⟨fun f g => TransversePhotonSpace.ext_ae ?_⟩
      exact Eventually.of_forall fun k => by ext i; exact Fin.elim0 i
    let b : HilbertBasis Empty ℂ (TransversePhotonSpace 0) :=
      HilbertBasis.mkOfOrthogonalEqBot (v := (Empty.elim : Empty → TransversePhotonSpace 0))
        (by rw [orthonormal_iff_ite]; rintro ⟨⟩)
        (by rw [Submodule.eq_bot_iff]; intro w _; exact Subsingleton.elim w 0)
    exact ⟨Empty, inferInstance, b, fun i => Empty.elim i, fun i => Empty.elim i⟩
  · have hNontriv : Nontrivial (Vec d) := by
      have hpos : 0 < d := Nat.pos_of_ne_zero hd
      refine ⟨0, stdBasis ⟨0, hpos⟩, fun h => ?_⟩
      have := congrArg (fun v : Vec d => v ⟨0, hpos⟩) h
      simp at this
    have h0_ae : ∀ᵐ k : Vec d ∂volume, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : Vec d)
    have hsecond : SecondCountableTopology (TransversePhotonSpace d) :=
      UniformSpace.secondCountable_of_separable (TransversePhotonSpace d)
    -- On each dyadic annulus `A_n`, restrict `reflectionConj d` and pick a countable real basis.
    have hex_n : ∀ n : ℤ,
        ∃ (ι_n : Type) (_ : Countable ι_n) (b_n : HilbertBasis ι_n ℂ (annulusSubmodule d n)),
          ∀ i : ι_n, (reflectionConj d).toEquiv ((b_n i : annulusSubmodule d n) : TransversePhotonSpace d) =
            ((b_n i : annulusSubmodule d n) : TransversePhotonSpace d) := fun n => by
      have : CompleteSpace (annulusSubmodule d n) :=
        (annulusSubmodule_isClosed d n).completeSpace_coe
      have : TopologicalSpace.SeparableSpace (annulusSubmodule d n) := inferInstance
      let J_n : Conjugation (annulusSubmodule d n) :=
        { toEquiv :=
            { toFun := fun x =>
                ⟨(reflectionConj d).toEquiv x.1, by
                  change annulusCutOp d n ((reflectionConj d).toEquiv x.1) = (reflectionConj d).toEquiv x.1
                  rw [annulusCutOp_comm_reflectionConj, x.2]⟩
              invFun := fun x =>
                ⟨(reflectionConj d).toEquiv x.1, by
                  change annulusCutOp d n ((reflectionConj d).toEquiv x.1) = (reflectionConj d).toEquiv x.1
                  rw [annulusCutOp_comm_reflectionConj, x.2]⟩
              left_inv := fun x => Subtype.ext ((reflectionConj d).involutive x.1)
              right_inv := fun x => Subtype.ext ((reflectionConj d).involutive x.1)
              map_add' := fun x y => Subtype.ext (map_add (reflectionConj d).toEquiv x.1 y.1)
              map_smul' := fun c x => Subtype.ext (map_smulₛₗ (reflectionConj d).toEquiv c x.1)
              norm_map' := fun x => (reflectionConj d).toEquiv.norm_map x.1 }
          involutive := fun x => Subtype.ext ((reflectionConj d).involutive x.1) }
      obtain ⟨ι_n, hcnt, b_n, hreal⟩ := exists_countable_real_hilbertBasis J_n
      exact ⟨ι_n, hcnt, b_n, fun i => congrArg Subtype.val (hreal i)⟩
    choose ι_n hcnt_n b_n hreal_n using hex_n
    let ι : Type := Σ n : ℤ, ι_n n
    have hcnt : Countable ι := inferInstance
    let v : ι → TransversePhotonSpace d := fun p => ((b_n p.1 p.2 : annulusSubmodule d p.1) : TransversePhotonSpace d)
    have horth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      rintro ⟨m, i⟩ ⟨n, j⟩
      by_cases hmn : m = n
      · subst hmn
        have h1 := (orthonormal_iff_ite.mp (b_n m).orthonormal) i j
        change ⟪b_n m i, b_n m j⟫_ℂ = _
        rw [h1]
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd (congrArg (Sigma.mk m) h1') h2'
        · exfalso; exact h1' (by cases h2'; rfl)
        · rfl
      · have hne : (⟨m, i⟩ : ι) ≠ ⟨n, j⟩ := fun h => hmn (congrArg Sigma.fst h)
        rw [ite_eq_right_iff.mpr fun h => absurd h hne]
        exact annulusSubmodule_ortho hmn (b_n m i).2 (b_n n j).2
    have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hw_ann : ∀ n : ℤ, annulusCutOp d n w = 0 := fun n => by
        let wn : annulusSubmodule d n := ⟨annulusCutOp d n w, annulusCutOp_mem_annulusSubmodule d n w⟩
        have hwn0 : wn = 0 := (b_n n).repr.injective (by
          ext i
          rw [(b_n n).repr_apply_apply]
          have h1 : ⟪b_n n i, wn⟫_ℂ = ⟪v ⟨n, i⟩, w⟫_ℂ := by
            change ⟪v ⟨n, i⟩, annulusCutOp d n w⟫_ℂ = ⟪v ⟨n, i⟩, w⟫_ℂ
            rw [← inner_annulusCutOp_left]
            have hv : annulusCutOp d n (v ⟨n, i⟩) = v ⟨n, i⟩ := (b_n n i).2
            rw [hv]
          rw [h1, (Submodule.mem_orthogonal _ _).mp hw (v ⟨n, i⟩) (Submodule.subset_span ⟨⟨n, i⟩, rfl⟩)]
          simp)
        exact congrArg Subtype.val hwn0
      apply TransversePhotonSpace.ext_ae
      have hall : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ n : ℤ,
          ((annulusCutOp d n w).toLp : Vec d → VecC d) k = Set.indicator (dyadicAnnulus d n) w.toLp k :=
        ae_all_iff.mpr fun n => annulusCutOp_coeFn_ae d n w
      have hzero_all : ∀ᵐ k ∂(volume : Measure (Vec d)), ∀ n : ℤ,
          ((annulusCutOp d n w).toLp : Vec d → VecC d) k = 0 :=
        ae_all_iff.mpr fun n => by
          rw [hw_ann n, TransversePhotonSpace.toLp_zero]
          exact Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))
      filter_upwards [h0_ae, hall, hzero_all, Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))]
        with k hk hcut hcut0 hz
      rw [TransversePhotonSpace.toLp_zero, hz]
      obtain ⟨n, hn⟩ := exists_dyadicAnnulus_of_ne_zero hk
      have hkn := hcut n
      rw [hcut0 n, Set.indicator_of_mem hn] at hkn
      exact hkn.symm
    let b : HilbertBasis ι ℂ (TransversePhotonSpace d) := HilbertBasis.mkOfOrthogonalEqBot horth hbot
    have hb_coe : ∀ p : ι, b p = v p := fun p => by simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
    refine ⟨ι, hcnt, b, fun p => by rw [hb_coe p]; exact hreal_n p.1 p.2, fun p => ?_⟩
    rw [hb_coe p]
    exact Hf_form_domain_le_createDomain_of_mem_annulus (b_n p.1 p.2).2

end DyadicAnnulusBasis

/-! ### 2. General `MinimalCoupling.fiberHamiltonian` Heat-State & Ground-State Bridge -/

section GeneralHeatStateBridge

/-- Exponential-vector core of the zero-momentum fiber Hamiltonian `H(0)` on `ballSupportSubmodule d`. -/
theorem fiberHamiltonian_zero_hasCore_expVec {d : ℕ} (data : CouplingData d) (c e : ℝ)
    (hc : 0 < c) :
    (fiberHamiltonian data c e 1 hc one_pos 0).toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace (TransversePhotonSpace d) |
        ∃ h : ballSupportSubmodule d, ψ = expVec h.1}) :=
  (hasCore_expVec_of_hasCore_finiteParticleCore (fiberHamiltonian data c e 1 hc one_pos 0)
    (ballSupportSubmodule d)
    (fiberHamiltonian_hasCore_ballCore data c e 1 hc one_pos 0)
    (fiberHamiltonian_sectorIncl_expVec_summable data c e hc 0)).2

/-- Chernoff product formula convergence to `expNegSemigroup (fiberHamiltonian data c e 1 hc one_pos 0) _ t`. -/
theorem fiberHamiltonian_zero_tendsto_chernoff {d : ℕ} (data : CouplingData d) (c e : ℝ)
    (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) (ψ : FockSpace (TransversePhotonSpace d)) :
    Tendsto
      (fun n : ℕ =>
        ((chernoffDataOfCoupling data c e hc).chernoffStep 0 (t / (n : ℝ)) ^ n) ψ)
      atTop
      (𝓝 (expNegSemigroup (fiberHamiltonian data c e 1 hc one_pos 0)
        (fiberHamiltonian_bddBelow data c e 1 hc one_pos 0) t ψ)) :=
  (chernoffDataOfCoupling data c e hc).tendsto_chernoff_fiber
    (hasChernoffCouplingDerivOfCoupling data c e hc) 0
    (fiberHamiltonian data c e 1 hc one_pos 0)
    (fiberHamiltonian_isSemiboundedBelow_zero data c e 1 hc one_pos 0)
    (ballSupportSubmodule d)
    (fiberHamiltonian_zero_hasCore_expVec data c e hc)
    (smoothChernoffVecOfBallSupport data c e hc)
    (fun h => fiberHamiltonian_apply_expVec data c e hc 0 h _) t ht ψ

/-- Q-space positivity preservation of the heat semigroup `e^{-t H(0)}` in ANY countable
`reflectionConj d`-real Hilbert basis `(ι, b, hb)`. -/
theorem fiberHamiltonian_zero_isPositivityPreservingQ {d : ℕ} {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (TransversePhotonSpace d))
    (hb : ∀ i : ι, (reflectionConj d).toEquiv (b i) = b i)
    (data : CouplingData d) (c e : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreservingQ
      (conjQ (reflectionConj d) b hb
        (expNegSemigroup (fiberHamiltonian data c e 1 hc one_pos 0)
          (fiberHamiltonian_bddBelow data c e 1 hc one_pos 0) t)) :=
  (realChernoffDataOfCoupling data c e hc).isPositivityPreservingQ_expNegSemigroup_fiber_zero
    (hasChernoffCouplingDerivOfCoupling data c e hc) b hb
    (fiberHamiltonian data c e 1 hc one_pos 0)
    (fiberHamiltonian_isSemiboundedBelow_zero data c e 1 hc one_pos 0)
    (ballSupportSubmodule d)
    (fiberHamiltonian_zero_hasCore_expVec data c e hc)
    (smoothChernoffVecOfBallSupport data c e hc)
    (fun h => fiberHamiltonian_apply_expVec data c e hc 0 h _) ht

/-- **General Heat-Semigroup Approximate Ground-State Package** (polymorphic in ANY countable
`reflectionConj d`-real basis `(ι, b, hb)` with zero `createDomain` assumptions on `b`):
for `H₀ := fiberHamiltonian data c e 1 hc one_pos 0`, the heat-evolved vacuum state
`ψ_t = heatApproxState H₀ hB Ω t` satisfies for all `t > 0`:
1. `‖ψ_t‖ = 1`, `ψ_t ∈ D(H₀)`, and `IsSubGaussianState (reflectionConj d) b hb ψ_t`;
2. `‖H₀ ψ_t - E₀ ψ_t‖ → 0` and `Re ⟪ψ_t, H₀ ψ_t⟫ - E₀ → 0` as `t → ∞`. -/
theorem fiberHamiltonian_zero_heatApproxState_package {d : ℕ} {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (TransversePhotonSpace d))
    (hb : ∀ i : ι, (reflectionConj d).toEquiv (b i) = b i)
    (data : CouplingData d) (c e : ℝ) (hc : 0 < c) :
    let H₀ := fiberHamiltonian data c e 1 hc one_pos 0
    let hB := fiberHamiltonian_bddBelow data c e 1 hc one_pos 0
    (∀ t : ℝ, 0 < t →
      ‖heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t‖ = 1 ∧
      heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t ∈ H₀.toPMap.domain ∧
      IsSubGaussianState (reflectionConj d) b hb
        (heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t)) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        ‖H₀.toPMap ⟨heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t,
            heatApproxState_mem_domain H₀ hB (vacuum (TransversePhotonSpace d)) ht⟩ -
          (infSpectrum H₀.toPMap : ℂ) • heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t‖
      else 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        (⟪heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t,
          H₀.toPMap ⟨heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t,
            heatApproxState_mem_domain H₀ hB (vacuum (TransversePhotonSpace d)) ht⟩⟫_ℂ).re -
          infSpectrum H₀.toPMap
      else 0) atTop (𝓝 0) :=
  heatApproxState_subgaussian_and_residual_tendsto_zero (reflectionConj d) b hb
    (realChernoffDataOfCoupling data c e hc)
    (fiberHamiltonian data c e 1 hc one_pos 0)
    (fiberHamiltonian_bddBelow data c e 1 hc one_pos 0)
    (fun _ ht => fiberHamiltonian_zero_tendsto_chernoff data c e hc ht (vacuum _))
    (fun _ ht => fiberHamiltonian_zero_isPositivityPreservingQ b hb data c e hc ht)
    (ballSupportSubmodule d)
    (fiberHamiltonian_zero_hasCore_expVec data c e hc)

/-- Vacuum belongs to `D(fiberHamiltonian data c e 1 hc one_pos 0)`. -/
lemma vacuum_mem_fiberHamiltonian_domain {d : ℕ} (data : CouplingData d) (c e : ℝ)
    (hc : 0 < c) (P : Vec d) :
    vacuum (TransversePhotonSpace d) ∈ (fiberHamiltonian data c e 1 hc one_pos P).toPMap.domain := by
  have hmem : vacuum (TransversePhotonSpace d) ∈ ballCore d := by
    have h0 := sectorIncl_expVec_mem_finiteParticleCore (ballSupportSubmodule d)
      (ballSupportSubmodule d).zero_mem 0
    have hvac : sectorIncl 0 (expVec (0 : TransversePhotonSpace d) 0) =
        vacuum (TransversePhotonSpace d) := by
      rw [vacuum]
      congr 1
      simp
    rwa [hvac] at h0
  exact (fiberHamiltonian_hasCore_ballCore data c e 1 hc one_pos P).le_domain hmem

/-- **Unconditional Ground-State Uniqueness, Positive Vacuum Overlap, & Heat Convergence** for
`H₀ := fiberHamiltonian data c e 1 hc one_pos 0`:
1. Every nonzero ground state `ψ₀` has a unit phase `ζ` (`‖ζ‖ = 1`) with
   `0 < Re ⟪Ω, ζ • ψ₀⟫`, `Im ⟪Ω, ζ • ψ₀⟫ = 0`, and
   `heatApproxState H₀ hB Ω t → ζ • ψ₀` in `FockSpace` (when `‖ψ₀‖ = 1`).
2. `ker(H₀ - E₀)` has dimension `≤ 1` (any two ground states with `ψ₁ ≠ 0` satisfy `ψ₂ = c • ψ₁`). -/
theorem fiberHamiltonian_zero_ground_state_unique {d : ℕ} (data : CouplingData d) (c e : ℝ)
    (hc : 0 < c) :
    let H₀ := fiberHamiltonian data c e 1 hc one_pos 0
    let hB := fiberHamiltonian_bddBelow data c e 1 hc one_pos 0
    let E₀ := infSpectrum H₀.toPMap
    (∀ (ψ₀ : H₀.toPMap.domain), H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : FockSpace (TransversePhotonSpace d)) →
        (ψ₀ : FockSpace (TransversePhotonSpace d)) ≠ 0 →
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          0 < (⟪vacuum (TransversePhotonSpace d), ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))⟫_ℂ).re ∧
          (⟪vacuum (TransversePhotonSpace d), ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))⟫_ℂ).im = 0 ∧
          (‖(ψ₀ : FockSpace (TransversePhotonSpace d))‖ = 1 →
            Tendsto (fun t : ℝ => heatApproxState H₀ hB (vacuum (TransversePhotonSpace d)) t)
              atTop (𝓝 (ζ • (ψ₀ : FockSpace (TransversePhotonSpace d)))))) ∧
    (∀ (ψ₁ ψ₂ : H₀.toPMap.domain),
        H₀.toPMap ψ₁ = (E₀ : ℂ) • (ψ₁ : FockSpace (TransversePhotonSpace d)) →
        H₀.toPMap ψ₂ = (E₀ : ℂ) • (ψ₂ : FockSpace (TransversePhotonSpace d)) →
        (ψ₁ : FockSpace (TransversePhotonSpace d)) ≠ 0 →
        ∃ z : ℂ, (ψ₂ : FockSpace (TransversePhotonSpace d)) =
          z • (ψ₁ : FockSpace (TransversePhotonSpace d))) := by
  intro H₀ hB E₀
  obtain ⟨ι, hcnt, b, hb, hdom_form⟩ := exists_countable_annulus_real_hilbertBasis d
  have hvac : vacuum (TransversePhotonSpace d) ∈ H₀.toPMap.domain :=
    vacuum_mem_fiberHamiltonian_domain data c e hc 0
  have hdom : ∀ i : ι, H₀.toPMap.domain ≤ createDomain (b i) := fun i ψ hψ =>
    hdom_form i (((Hf d).form_hasFormCore_domain (Hf_bddBelow d)).le_domain
      (fiberHamiltonian_mem_inter hψ).1)
  have hpos : ∀ t : ℝ, 0 ≤ t →
      IsPositivityPreservingQ (conjQ (reflectionConj d) b hb (expNegSemigroup H₀ hB t)) :=
    fun _ ht => fiberHamiltonian_zero_isPositivityPreservingQ b hb data c e hc ht
  have huniq := fiber_ground_state_unique (reflectionConj d) b hb H₀ hB hvac hdom hpos
  refine ⟨fun ψ₀ hψ₀_eig hψ₀_ne => ?_, huniq.2⟩
  obtain ⟨ζ, hζ_norm, _, hvac_re, hvac_im⟩ := huniq.1 ψ₀ hψ₀_eig hψ₀_ne
  refine ⟨ζ, hζ_norm, hvac_re, hvac_im, fun hψ₀_norm => ?_⟩
  let ψ_pos : H₀.toPMap.domain := ⟨ζ • (ψ₀ : FockSpace (TransversePhotonSpace d)), H₀.toPMap.domain.smul_mem ζ ψ₀.2⟩
  have hψ_pos_norm : ‖(ψ_pos : FockSpace (TransversePhotonSpace d))‖ = 1 := by
    change ‖ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))‖ = 1
    rw [norm_smul, hζ_norm, hψ₀_norm, one_mul]
  have hψ_pos_eig : H₀.toPMap ψ_pos = (E₀ : ℂ) • (ψ_pos : FockSpace (TransversePhotonSpace d)) := by
    have hmap := H₀.toPMap.map_smul ζ ψ₀
    change H₀.toPMap ψ_pos = ζ • H₀.toPMap ψ₀ at hmap
    rw [hmap, hψ₀_eig, smul_comm]
  exact tendsto_heatApproxState_groundState (reflectionConj d) b hb H₀ hB hvac hdom hpos
    ψ_pos hψ_pos_norm hψ_pos_eig hvac_re hvac_im

/-- **Unconditional Ground-State Sub-Gaussian Domination (`lem:subgauss`)** in ANY countable
`reflectionConj d`-real Hilbert basis `(ι, b, hb)` (zero `createDomain` hypothesis on `b`!):
every normalized ground state `ψ₀` of `H₀ = fiberHamiltonian data c e 1 hc one_pos 0` satisfies
`IsSubGaussianState (reflectionConj d) b hb ψ₀`. -/
theorem fiberHamiltonian_zero_ground_state_subgaussian {d : ℕ} {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (TransversePhotonSpace d))
    (hb : ∀ i : ι, (reflectionConj d).toEquiv (b i) = b i)
    (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (ψ₀ : (fiberHamiltonian data c e 1 hc one_pos 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : FockSpace (TransversePhotonSpace d))‖ = 1)
    (hψ₀_eig : (fiberHamiltonian data c e 1 hc one_pos 0).toPMap ψ₀ =
      (infSpectrum (fiberHamiltonian data c e 1 hc one_pos 0).toPMap : ℂ) •
        (ψ₀ : FockSpace (TransversePhotonSpace d))) :
    IsSubGaussianState (reflectionConj d) b hb (ψ₀ : FockSpace (TransversePhotonSpace d)) := by
  let H₀ := fiberHamiltonian data c e 1 hc one_pos 0
  let hB := fiberHamiltonian_bddBelow data c e 1 hc one_pos 0
  have hψ₀_ne : (ψ₀ : FockSpace (TransversePhotonSpace d)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
  obtain ⟨ζ, hζ_norm, _, _, hlim⟩ :=
    (fiberHamiltonian_zero_ground_state_unique data c e hc).1 ψ₀ hψ₀_eig hψ₀_ne
  have hlim_pos := hlim hψ₀_norm
  rw [isSubGaussianState_iff_qField]
  intro h hh s
  have hw_meas : AEMeasurable
      (fun q : QSpace ι => ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)))
      (qMeasure ι) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_re.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (qField b h)).aemeasurable)))
  have hbound_pos : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
        ‖(wisEquiv (reflectionConj d) b hb (ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))) : QSpace ι → ℂ) q‖ₑ ^
          (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) :=
    lintegral_weight_mul_sq_le_of_tendsto_Lp hw_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
      ((wisEquiv (reflectionConj d) b hb).continuous.tendsto _ |>.comp hlim_pos)
      tendsto_const_nhds
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact subgaussian_domination_heatApproxState (reflectionConj d) b hb
          (realChernoffDataOfCoupling data c e hc) H₀ hB
          (fun _ htr => fiberHamiltonian_zero_tendsto_chernoff data c e hc htr (vacuum _)) hh s ht)
  refine le_trans (le_of_eq ?_) hbound_pos
  refine lintegral_congr_ae ?_
  have hmap : wisEquiv (reflectionConj d) b hb (ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))) =
      ζ • wisEquiv (reflectionConj d) b hb (ψ₀ : FockSpace (TransversePhotonSpace d)) :=
    map_smul _ ζ _
  rw [hmap]
  filter_upwards [Lp.coeFn_smul ζ (wisEquiv (reflectionConj d) b hb (ψ₀ : FockSpace (TransversePhotonSpace d)))]
    with q hq
  rw [hq, Pi.smul_apply, smul_eq_mul, enorm_mul, ← ofReal_norm ζ, hζ_norm, ENNReal.ofReal_one, one_mul]

/-- Strictly positive Q-space ground-state representative in a specific basis `(ι, b, hb)` satisfying
`hdom : ∀ i, H₀.domain ≤ createDomain (b i)`. -/
theorem fiberHamiltonian_zero_ground_state_strictlyPosQ_of_basis {d : ℕ} {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (TransversePhotonSpace d))
    (hb : ∀ i : ι, (reflectionConj d).toEquiv (b i) = b i)
    (data : CouplingData d) (c e : ℝ) (hc : 0 < c)
    (hdom : ∀ i : ι, (fiberHamiltonian data c e 1 hc one_pos 0).toPMap.domain ≤ createDomain (b i))
    (ψ₀ : (fiberHamiltonian data c e 1 hc one_pos 0).toPMap.domain)
    (hψ₀_eig : (fiberHamiltonian data c e 1 hc one_pos 0).toPMap ψ₀ =
      (infSpectrum (fiberHamiltonian data c e 1 hc one_pos 0).toPMap : ℂ) •
        (ψ₀ : FockSpace (TransversePhotonSpace d)))
    (hψ₀_ne : (ψ₀ : FockSpace (TransversePhotonSpace d)) ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (∀ᵐ q ∂qMeasure ι,
        0 < ((qSpaceEquiv (reflectionConj d) b hb (ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))) :
              QSpace ι → ℂ) q).re ∧
        ((qSpaceEquiv (reflectionConj d) b hb (ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))) :
              QSpace ι → ℂ) q).im = 0) ∧
      0 < (⟪vacuum (TransversePhotonSpace d), ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))⟫_ℂ).re ∧
      (⟪vacuum (TransversePhotonSpace d), ζ • (ψ₀ : FockSpace (TransversePhotonSpace d))⟫_ℂ).im = 0 :=
  (fiber_ground_state_unique (reflectionConj d) b hb
    (fiberHamiltonian data c e 1 hc one_pos 0)
    (fiberHamiltonian_bddBelow data c e 1 hc one_pos 0)
    (vacuum_mem_fiberHamiltonian_domain data c e hc 0)
    hdom
    (fun _ ht => fiberHamiltonian_zero_isPositivityPreservingQ b hb data c e hc ht)).1
    ψ₀ hψ₀_eig hψ₀_ne

end GeneralHeatStateBridge

/-! ### 3. Concrete 3D Sharp-Cutoff Specializations (`pfFiberHamiltonian`) -/

section ConcreteSharpCutoffBridge

/-- Q-space positivity preservation of `expNegSemigroup (pfFiberHamiltonian m Λ e hm hΛ 0) _ t`
in ANY countable `reflectionConj 3`-real Hilbert basis `(ι, b, hb)`. -/
theorem pfFiberHamiltonian_zero_isPositivityPreservingQ {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ Phot3)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreservingQ
      (conjQ (reflectionConj 3) b hb
        (expNegSemigroup (pfFiberHamiltonian m Λ e hm hΛ 0)
          (fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0) t)) :=
  fiberHamiltonian_zero_isPositivityPreservingQ b hb (pfSharpCutoffData Λ hΛ) (1 / m) e
    (by positivity) ht

/-- **Paper II, Part II Concrete Heat-State Sub-Gaussian & Residual-Decay Package** (polymorphic in
ANY countable `reflectionConj 3`-real Hilbert basis `(ι, b, hb)` with zero `createDomain`
assumptions on `b`):
for `H₀ = pfFiberHamiltonian m Λ e hm hΛ 0`, the normalized heat-evolved vacuum state
`ψ_t = heatApproxState H₀ hB Ω t` satisfies for all `t > 0`:
1. `‖ψ_t‖ = 1`, `ψ_t ∈ D(H₀)`, and `IsSubGaussianState (reflectionConj 3) b hb ψ_t`;
2. `‖H₀ ψ_t - E₀ ψ_t‖ → 0` and `Re ⟪ψ_t, H₀ ψ_t⟫ - E₀ → 0` as `t → ∞`. -/
theorem pfFiberHamiltonian_heatApproxState_package {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ Phot3)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
    let hB := fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
    (∀ t : ℝ, 0 < t →
      ‖heatApproxState H₀ hB (vacuum Phot3) t‖ = 1 ∧
      heatApproxState H₀ hB (vacuum Phot3) t ∈ H₀.toPMap.domain ∧
      IsSubGaussianState (reflectionConj 3) b hb (heatApproxState H₀ hB (vacuum Phot3) t)) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        ‖H₀.toPMap ⟨heatApproxState H₀ hB (vacuum Phot3) t,
            heatApproxState_mem_domain H₀ hB (vacuum Phot3) ht⟩ -
          (infSpectrum H₀.toPMap : ℂ) • heatApproxState H₀ hB (vacuum Phot3) t‖
      else 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        (⟪heatApproxState H₀ hB (vacuum Phot3) t,
          H₀.toPMap ⟨heatApproxState H₀ hB (vacuum Phot3) t,
            heatApproxState_mem_domain H₀ hB (vacuum Phot3) ht⟩⟫_ℂ).re -
          infSpectrum H₀.toPMap
      else 0) atTop (𝓝 0) :=
  fiberHamiltonian_zero_heatApproxState_package b hb (pfSharpCutoffData Λ hΛ) (1 / m) e (by positivity)

/-- **Paper II, Theorem 2.1(iii) (`thm:facts(iii)` / `fact:gs`, Unconditional Ground-State
Uniqueness)** for `pfFiberHamiltonian m Λ e hm hΛ 0`:
1. Every nonzero ground state `ψ₀` has a unit phase `ζ` (`‖ζ‖ = 1`) with `0 < Re ⟪Ω, ζ • ψ₀⟫`,
   `Im ⟪Ω, ζ • ψ₀⟫ = 0`, and `heatApproxState H₀ hB Ω t → ζ • ψ₀` (when `‖ψ₀‖ = 1`).
2. `ker(H₀ - E₀)` has dimension `≤ 1`. -/
theorem pfFiberHamiltonian_ground_state_unique {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ) :
    let H₀ := pfFiberHamiltonian m Λ e hm hΛ 0
    let hB := fiberHamiltonian_bddBelow (pfSharpCutoffData Λ hΛ) (1 / m) e 1 (by positivity) one_pos 0
    let E₀ := infSpectrum H₀.toPMap
    (∀ (ψ₀ : H₀.toPMap.domain), H₀.toPMap ψ₀ = (E₀ : ℂ) • (ψ₀ : Fock3) →
        (ψ₀ : Fock3) ≠ 0 →
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          0 < (⟪vacuum Phot3, ζ • (ψ₀ : Fock3)⟫_ℂ).re ∧
          (⟪vacuum Phot3, ζ • (ψ₀ : Fock3)⟫_ℂ).im = 0 ∧
          (‖(ψ₀ : Fock3)‖ = 1 →
            Tendsto (fun t : ℝ => heatApproxState H₀ hB (vacuum Phot3) t)
              atTop (𝓝 (ζ • (ψ₀ : Fock3))))) ∧
    (∀ (ψ₁ ψ₂ : H₀.toPMap.domain),
        H₀.toPMap ψ₁ = (E₀ : ℂ) • (ψ₁ : Fock3) →
        H₀.toPMap ψ₂ = (E₀ : ℂ) • (ψ₂ : Fock3) →
        (ψ₁ : Fock3) ≠ 0 →
        ∃ z : ℂ, (ψ₂ : Fock3) = z • (ψ₁ : Fock3)) :=
  fiberHamiltonian_zero_ground_state_unique (pfSharpCutoffData Λ hΛ) (1 / m) e (by positivity)

/-- **Paper II, Lemma E.1 (`lem:subgauss`) on Ground States** (polymorphic in ANY countable
`reflectionConj 3`-real Hilbert basis `(ι, b, hb)` with zero `createDomain` hypothesis on `b`):
every normalized ground state `ψ₀` of `pfFiberHamiltonian m Λ e hm hΛ 0` satisfies
`IsSubGaussianState (reflectionConj 3) b hb ψ₀`. -/
theorem pfFiberHamiltonian_ground_state_subgaussian {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ Phot3)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_norm : ‖(ψ₀ : Fock3)‖ = 1)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : Fock3)) :
    IsSubGaussianState (reflectionConj 3) b hb (ψ₀ : Fock3) :=
  fiberHamiltonian_zero_ground_state_subgaussian b hb (pfSharpCutoffData Λ hΛ) (1 / m) e
    (by positivity) ψ₀ hψ₀_norm hψ₀_eig

/-- Strictly positive Q-space ground-state representative of `pfFiberHamiltonian m Λ e hm hΛ 0` in a
specific basis `(ι, b, hb)` satisfying `hdom : ∀ i, H₀.domain ≤ createDomain (b i)`. -/
theorem pfFiberHamiltonian_ground_state_strictlyPosQ_of_basis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ Phot3)
    (hb : ∀ i : ι, (reflectionConj 3).toEquiv (b i) = b i)
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (e : ℝ)
    (hdom : ∀ i : ι, (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain ≤ createDomain (b i))
    (ψ₀ : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap.domain)
    (hψ₀_eig : (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap ψ₀ =
      (infSpectrum (pfFiberHamiltonian m Λ e hm hΛ 0).toPMap : ℂ) • (ψ₀ : Fock3))
    (hψ₀_ne : (ψ₀ : Fock3) ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (∀ᵐ q ∂qMeasure ι,
        0 < ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ₀ : Fock3)) : QSpace ι → ℂ) q).re ∧
        ((qSpaceEquiv (reflectionConj 3) b hb (ζ • (ψ₀ : Fock3)) : QSpace ι → ℂ) q).im = 0) ∧
      0 < (⟪vacuum Phot3, ζ • (ψ₀ : Fock3)⟫_ℂ).re ∧
      (⟪vacuum Phot3, ζ • (ψ₀ : Fock3)⟫_ℂ).im = 0 :=
  fiberHamiltonian_zero_ground_state_strictlyPosQ_of_basis b hb (pfSharpCutoffData Λ hΛ) (1 / m) e
    (by positivity) hdom ψ₀ hψ₀_eig hψ₀_ne

end ConcreteSharpCutoffBridge

end PauliFierzUV.PaperII
