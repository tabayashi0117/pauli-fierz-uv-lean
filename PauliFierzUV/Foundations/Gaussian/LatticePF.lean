import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PauliFierzUV.Foundations.Fock.Basic
import PauliFierzUV.Foundations.Fock.CreationAnnihilation
import PauliFierzUV.Foundations.Fock.PhotonSpace
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Fock.Weyl
import PauliFierzUV.Foundations.Gaussian.ChernoffPF
import PauliFierzUV.Foundations.Gaussian.PositivityDiamagnetic
import PauliFierzUV.Foundations.Operators.Friedrichs
import PauliFierzUV.Foundations.Operators.Perturbation
import PauliFierzUV.Foundations.Operators.QuadraticForm
import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.Foundations.Operators.Unbounded

/-!
# Finite-Mode Lattice Pauli–Fierz Model and Ground-State Existence Toolkit

This module develops:
1. **Abstract Hilbert-space compactness and variational ground-state tools**:
   - Cantor diagonalization in proper metric spaces (`exists_subseq_tendsto_of_proper`),
   - Sequential weak compactness of bounded sequences in arbitrary Hilbert spaces
     (`exists_weak_tendsto_subseq_of_bounded`),
   - Weak lower semicontinuity of closed semibounded quadratic forms (`form_weak_lsc`),
   - Variational ground-state characterization (`form_minimizer_is_ground_state`),
   - Finite-rank approximation precompactness (`exists_strong_subseq_of_finRank_approx`),
   - Finite-dimensionality of `SymHilbert n ℌ`, Fock sector cutoffs (`sectorCutoffCLM`), and
     existence of finite `J`-real orthonormal bases (`exists_real_hilbertBasis`).
2. **Finite-mode momentum-lattice 1-photon space `LatSpace Λ L`** (`1 ≤ L`, UV cutoff `Λ > 0`):
   - Transverse fiber Hilbert space over `(2π / L) ℤ³ ∩ {0 < ‖κ‖ ≤ Λ}`,
   - Reflection conjugation `latConj`, bounded energy `latOmegaCLM`, momentum `latMomCLM`,
     translation unitaries `latShiftU`, real transverse coupling vectors `latCouplingVec`
     satisfying exact Coulomb gauge,
   - Full `ChernoffFiberData`, `RealChernoffData`, `HasChernoffCouplingDeriv`, and
     `SmoothChernoffVec` on `LatSpace Λ L`.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology NNReal ENNReal
open Filter Metric MeasureTheory
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Abstract Hilbert-Space Compactness, Weak LSC & Variational Ground States -/

section HilbertCompactness

/-- **Cantor diagonalization in proper metric spaces**: given countably many sequences
`f k : ℕ → X k` valued in closed balls of proper metric spaces, there exists a single strictly
monotone subsequence `φ : ℕ → ℕ` along which `f k (φ j)` converges for every `k : ℕ`. -/
theorem exists_subseq_tendsto_of_proper
    {X : ℕ → Type*} [∀ k, PseudoMetricSpace (X k)] [∀ k, ProperSpace (X k)]
    (f : ∀ k : ℕ, ℕ → X k) (x₀ : ∀ k, X k) (R : ℕ → ℝ)
    (hbd : ∀ k n, dist (f k n) (x₀ k) ≤ R k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ y : X k, Tendsto (fun j => f k (φ j)) atTop (𝓝 y) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ y : X k, Tendsto (fun j => f k (ψ (τ j))) atTop (𝓝 y) := by
    intro k ψ
    have hmem : ∀ n, f k (ψ n) ∈ closedBall (x₀ k) (R k) := fun n =>
      mem_closedBall.mpr (hbd k (ψ n))
    obtain ⟨y, _, τ, hτ_mono, hτ_lim⟩ :=
      (isCompact_closedBall (x₀ k) (R k)).tendsto_subseq hmem
    exact ⟨τ, hτ_mono, y, hτ_lim⟩
  -- Recursively define nested subsequences via `Nat.rec` so `build (k + 1)` reduces definitionally.
  let build : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      ⟨prev.1 ∘ Classical.choose (hstep k prev.1),
        prev.2.comp (Classical.choose_spec (hstep k prev.1)).1⟩
  have hconv : ∀ k, ∃ y : X k, Tendsto (fun j => f k ((build (k + 1)).1 j)) atTop (𝓝 y) := fun k =>
    (Classical.choose_spec (hstep k (build k).1)).2
  have hfactor : ∀ a b : ℕ, a ≤ b →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, (build b).1 j = (build a).1 (σ j) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step m _ ih =>
      obtain ⟨σ, hσ_mono, hσ_eq⟩ := ih
      let τ := Classical.choose (hstep m (build m).1)
      have hτ_mono : StrictMono τ := (Classical.choose_spec (hstep m (build m).1)).1
      refine ⟨σ ∘ τ, hσ_mono.comp hτ_mono, fun j => hσ_eq (τ j)⟩
  let φ : ℕ → ℕ := fun j => (build j).1 j
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    let τ := Classical.choose (hstep j (build j).1)
    have hτ_mono : StrictMono τ := (Classical.choose_spec (hstep j (build j).1)).1
    have hlt : j < τ (j + 1) := lt_of_le_of_lt (hτ_mono.id_le j) (hτ_mono (Nat.lt_succ_self j))
    exact (build j).2 hlt
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  obtain ⟨y, hy⟩ := hconv k
  have htail : ∀ m : ℕ, ∃ r : ℕ, m + (k + 1) ≤ r ∧ φ (m + (k + 1)) = (build (k + 1)).1 r := by
    intro m
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := hfactor (k + 1) (m + (k + 1)) (Nat.le_add_left _ _)
    exact ⟨σ (m + (k + 1)), hσ_mono.id_le _, hσ_eq (m + (k + 1))⟩
  let r : ℕ → ℕ := fun m => Classical.choose (htail m)
  have hr_ge : ∀ m, m + (k + 1) ≤ r m := fun m => (Classical.choose_spec (htail m)).1
  have hr_eq : ∀ m, φ (m + (k + 1)) = (build (k + 1)).1 (r m) := fun m =>
    (Classical.choose_spec (htail m)).2
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr_ge (tendsto_add_atTop_nat (k + 1))
  have hlim_shift : Tendsto (fun m => f k (φ (m + (k + 1)))) atTop (𝓝 y) := by
    simpa only [Function.comp_def, hr_eq] using hy.comp hr_top
  exact ⟨y, (tendsto_add_atTop_iff_nat (k + 1)).mp hlim_shift⟩

/-- **Sequential weak compactness in any Hilbert space**: every norm-bounded sequence `u : ℕ → K`
admits a strictly monotone subsequence `u ∘ φ` converging weakly to some `x : K`, with weak
lower semicontinuity of the norm `‖x‖ ≤ C` whenever `‖u (φ j)‖ ≤ C` eventually. -/
theorem exists_weak_tendsto_subseq_of_bounded
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : ℕ → K) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (x : K),
      StrictMono φ ∧
      (∀ y : K, Tendsto (fun j => ⟪y, u (φ j)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ)) ∧
      (∀ C : ℝ, (∀ᶠ j in atTop, ‖u (φ j)‖ ≤ C) → ‖x‖ ≤ C) := by
  have hbd_inner : ∀ k n, dist ⟪u k, u n⟫_ℂ (0 : ℂ) ≤ B * B := fun k n => by
    rw [dist_zero_right]
    calc ‖⟪u k, u n⟫_ℂ‖ ≤ ‖u k‖ * ‖u n‖ := norm_inner_le_norm _ _
      _ ≤ B * B := mul_le_mul (hu k) (hu n) (norm_nonneg _) hB
  obtain ⟨φ, hφ_mono, hconv_u⟩ :=
    exists_subseq_tendsto_of_proper (fun k n => ⟪u k, u n⟫_ℂ) (fun _ => (0 : ℂ)) (fun _ => B * B)
      hbd_inner
  let S₀ : Submodule ℂ K := Submodule.span ℂ (Set.range u)
  have hconv_S₀ : ∀ y ∈ S₀, ∃ c : ℂ, Tendsto (fun j => ⟪y, u (φ j)⟫_ℂ) atTop (𝓝 c) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, rfl⟩
      exact hconv_u k
    | zero =>
      exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁
      obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by simpa only [inner_add_left] using hc₁.add hc₂⟩
    | smul a y₁ _ ih =>
      obtain ⟨c₁, hc₁⟩ := ih
      exact ⟨starRingEnd ℂ a * c₁, by
        simpa only [inner_smul_left] using tendsto_const_nhds.mul hc₁⟩
  let S : Submodule ℂ K := S₀.topologicalClosure
  have hconv_S : ∀ y ∈ S, ∃ c : ℂ, Tendsto (fun j => ⟪y, u (φ j)⟫_ℂ) atTop (𝓝 c) := by
    intro y hy
    have hcauchy : CauchySeq (fun j => ⟪y, u (φ j)⟫_ℂ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hB1 : 0 < B + 1 := by linarith
      obtain ⟨z, hz_mem, hz_dist⟩ :=
        Metric.mem_closure_iff.mp hy (ε / (3 * (B + 1))) (by positivity)
      obtain ⟨c, hc⟩ := hconv_S₀ z hz_mem
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : ‖⟪y - z, u (φ m)⟫_ℂ‖ < ε / 3 := by
        calc ‖⟪y - z, u (φ m)⟫_ℂ‖ ≤ ‖y - z‖ * ‖u (φ m)‖ := norm_inner_le_norm _ _
          _ = dist y z * ‖u (φ m)‖ := by rw [dist_eq_norm]
          _ ≤ dist y z * B := mul_le_mul_of_nonneg_left (hu _) dist_nonneg
          _ < (ε / (3 * (B + 1))) * (B + 1) := by
            have hle : dist y z * B ≤ dist y z * (B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
            exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hz_dist hB1)
          _ = ε / 3 := by field_simp [hB1.ne']
      have h2 : ‖⟪y - z, u (φ n)⟫_ℂ‖ < ε / 3 := by
        calc ‖⟪y - z, u (φ n)⟫_ℂ‖ ≤ ‖y - z‖ * ‖u (φ n)‖ := norm_inner_le_norm _ _
          _ = dist y z * ‖u (φ n)‖ := by rw [dist_eq_norm]
          _ ≤ dist y z * B := mul_le_mul_of_nonneg_left (hu _) dist_nonneg
          _ < (ε / (3 * (B + 1))) * (B + 1) := by
            have hle : dist y z * B ≤ dist y z * (B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
            exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hz_dist hB1)
          _ = ε / 3 := by field_simp [hB1.ne']
      have h3 : ‖⟪z, u (φ m)⟫_ℂ - ⟪z, u (φ n)⟫_ℂ‖ < ε / 3 := by
        simpa [dist_eq_norm] using hN m hm n hn
      rw [dist_eq_norm]
      have hdecomp : ⟪y, u (φ m)⟫_ℂ - ⟪y, u (φ n)⟫_ℂ =
          ⟪y - z, u (φ m)⟫_ℂ + (⟪z, u (φ m)⟫_ℂ - ⟪z, u (φ n)⟫_ℂ) - ⟪y - z, u (φ n)⟫_ℂ := by
        rw [inner_sub_left, inner_sub_left]; ring
      rw [hdecomp]
      calc ‖⟪y - z, u (φ m)⟫_ℂ + (⟪z, u (φ m)⟫_ℂ - ⟪z, u (φ n)⟫_ℂ) - ⟪y - z, u (φ n)⟫_ℂ‖
          ≤ ‖⟪y - z, u (φ m)⟫_ℂ + (⟪z, u (φ m)⟫_ℂ - ⟪z, u (φ n)⟫_ℂ)‖ +
            ‖⟪y - z, u (φ n)⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖⟪y - z, u (φ m)⟫_ℂ‖ + ‖⟪z, u (φ m)⟫_ℂ - ⟪z, u (φ n)⟫_ℂ‖ +
            ‖⟪y - z, u (φ n)⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact cauchySeq_tendsto_of_complete hcauchy
  have : CompleteSpace S := S₀.isClosed_topologicalClosure.completeSpace_coe
  have : S.HasOrthogonalProjection := inferInstance
  have hconv_all : ∀ y : K, ∃ c : ℂ, Tendsto (fun j => ⟪y, u (φ j)⟫_ℂ) atTop (𝓝 c) := by
    intro y
    let y₁ : K := S.starProjection y
    let y₂ : K := y - y₁
    have hy₁ : y₁ ∈ S := Submodule.starProjection_apply_mem S y
    have hy₂ : y₂ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal y
    obtain ⟨c, hc⟩ := hconv_S y₁ hy₁
    refine ⟨c, hc.congr fun j => ?_⟩
    have hu_mem : u (φ j) ∈ S :=
      Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨φ j, rfl⟩)
    have horth : ⟪y₂, u (φ j)⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hu_mem hy₂
    have hy_eq : y = y₁ + y₂ := by dsimp only [y₂]; abel
    conv_rhs => rw [hy_eq, inner_add_left, horth, add_zero]
  let val : K → ℂ := fun y => Classical.choose (hconv_all y)
  have hval : ∀ y : K, Tendsto (fun j => ⟪y, u (φ j)⟫_ℂ) atTop (𝓝 (val y)) := fun y =>
    Classical.choose_spec (hconv_all y)
  let L_lin : K →ₗ[ℂ] ℂ :=
    { toFun := fun y => starRingEnd ℂ (val y)
      map_add' := fun y₁ y₂ => by
        have hsum : Tendsto (fun j => ⟪y₁ + y₂, u (φ j)⟫_ℂ) atTop (𝓝 (val y₁ + val y₂)) := by
          simpa only [inner_add_left] using (hval y₁).add (hval y₂)
        rw [tendsto_nhds_unique (hval (y₁ + y₂)) hsum, map_add]
      map_smul' := fun a y => by
        have hsm : Tendsto (fun j => ⟪a • y, u (φ j)⟫_ℂ) atTop (𝓝 (starRingEnd ℂ a * val y)) := by
          simpa only [inner_smul_left] using tendsto_const_nhds.mul (hval y)
        rw [tendsto_nhds_unique (hval (a • y)) hsm, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        simp }
  have hL_bd : ∀ y : K, ‖L_lin y‖ ≤ B * ‖y‖ := fun y => by
    change ‖starRingEnd ℂ (val y)‖ ≤ B * ‖y‖
    rw [Complex.norm_conj]
    refine le_of_tendsto (hval y).norm (Eventually.of_forall fun j => ?_)
    calc ‖⟪y, u (φ j)⟫_ℂ‖ ≤ ‖y‖ * ‖u (φ j)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * B := mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)
      _ = B * ‖y‖ := mul_comm _ _
  let L : StrongDual ℂ K := L_lin.mkContinuous B hL_bd
  let x : K := (InnerProductSpace.toDual ℂ K).symm L
  have hx_inner : ∀ y : K, ⟪y, x⟫_ℂ = val y := fun y => by
    have h1 : ⟪x, y⟫_ℂ = L y := by
      change (InnerProductSpace.toDual ℂ K x) y = L y
      rw [LinearIsometryEquiv.apply_symm_apply]
    have h2 : ⟪y, x⟫_ℂ = starRingEnd ℂ (L y) := by
      rw [← h1, inner_conj_symm]
    rw [h2]
    change starRingEnd ℂ (starRingEnd ℂ (val y)) = val y
    simp
  refine ⟨φ, x, hφ_mono, fun y => by rw [hx_inner y]; exact hval y, fun C hC => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    obtain ⟨j, hj⟩ := hC.exists
    exact le_trans (norm_nonneg _) hj
  · have hlim_norm : Tendsto (fun j => ‖⟪x, u (φ j)⟫_ℂ‖) atTop (𝓝 (‖x‖ ^ 2)) := by
      have h1 := (by rw [hx_inner x]; exact hval x :
        Tendsto (fun j => ⟪x, u (φ j)⟫_ℂ) atTop (𝓝 ⟪x, x⟫_ℂ)).norm
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg x)] at h1
      exact h1
    have hle_sq : ‖x‖ ^ 2 ≤ ‖x‖ * C := by
      refine le_of_tendsto hlim_norm ?_
      filter_upwards [hC] with j hj
      calc ‖⟪x, u (φ j)⟫_ℂ‖ ≤ ‖x‖ * ‖u (φ j)‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * C := mul_le_mul_of_nonneg_left hj (norm_nonneg _)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    nlinarith

/-- **Weak lower semicontinuity of closed semibounded quadratic forms**:
if `q` is a closed semibounded quadratic form on `H`, `u : ℕ → q.domain` converges in `H` to `x`,
and `q.eval (u n) ≤ C` eventually, then `x ∈ q.domain` and `q.eval ⟨x, _⟩ ≤ C`. -/
theorem form_weak_lsc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {q : SemiboundedForm H} (hq : q.IsClosed)
    (u : ℕ → q.domain) {x : H} (hu : Tendsto (fun n => (u n : H)) atTop (𝓝 x))
    {C : ℝ} (hbd : ∀ᶠ n in atTop, q.eval (u n) ≤ C) :
    ∃ hx : x ∈ q.domain, q.eval ⟨x, hx⟩ ≤ C := by
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have : CompleteSpace (SemiboundedForm.FormSpace q γ hγ) := hq.completeSpace hγ
  have hnorm_ev : ∀ᶠ n in atTop, ‖(u n : H)‖ ≤ ‖x‖ + 1 :=
    hu.norm.eventually (ge_mem_nhds (lt_add_one ‖x‖))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbd.and hnorm_ev)
  let v : ℕ → SemiboundedForm.FormSpace q γ hγ := fun n => ⟨u (n + N)⟩
  have hB_sq : ∀ n, ‖v n‖ ^ 2 ≤ max C 0 + max γ 0 * (‖x‖ + 1) ^ 2 := fun n => by
    have h1 := (hN (n + N) (Nat.le_add_left N n)).1
    have h2 := (hN (n + N) (Nat.le_add_left N n)).2
    rw [SemiboundedForm.FormSpace.norm_sq_eq]
    have hγ_le : γ * ‖(u (n + N) : H)‖ ^ 2 ≤ max γ 0 * (‖x‖ + 1) ^ 2 := by
      calc γ * ‖(u (n + N) : H)‖ ^ 2
          ≤ max γ 0 * ‖(u (n + N) : H)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max γ 0 * (‖x‖ + 1) ^ 2 := by gcongr
    have hC_le : q.eval (u (n + N)) ≤ max C 0 := h1.trans (le_max_left _ _)
    linarith
  let B : ℝ := Real.sqrt (max C 0 + max γ 0 * (‖x‖ + 1) ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hv_bd : ∀ n, ‖v n‖ ≤ B := fun n => by
    rw [← Real.sqrt_sq (norm_nonneg (v n))]
    exact Real.sqrt_le_sqrt (hB_sq n)
  obtain ⟨φ, z, hφ_mono, hz_weak, hz_lsc⟩ :=
    exists_weak_tendsto_subseq_of_bounded v hB_nn hv_bd
  have hz_eq : (z.val : H) = x := by
    refine ext_inner_left ℂ fun y => ?_
    let f_y : StrongDual ℂ (SemiboundedForm.FormSpace q γ hγ) :=
      (innerSL ℂ y).comp (SemiboundedForm.FormSpace.toHilbert q γ hγ)
    let w_y : SemiboundedForm.FormSpace q γ hγ :=
      (InnerProductSpace.toDual ℂ (SemiboundedForm.FormSpace q γ hγ)).symm f_y
    have hinner_w : ∀ w : SemiboundedForm.FormSpace q γ hγ, ⟪w_y, w⟫_ℂ = ⟪y, (w.val : H)⟫_ℂ := fun w => by
      change (InnerProductSpace.toDual ℂ (SemiboundedForm.FormSpace q γ hγ) w_y) w = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    have h1 : Tendsto (fun j => ⟪y, ((v (φ j)).val : H)⟫_ℂ) atTop (𝓝 ⟪y, (z.val : H)⟫_ℂ) := by
      simpa only [hinner_w] using hz_weak w_y
    have h2 : Tendsto (fun j => ⟪y, ((v (φ j)).val : H)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) := by
      have hsub : Tendsto (fun j => (u (φ j + N) : H)) atTop (𝓝 x) :=
        hu.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
      exact (innerSL ℂ y).continuous.tendsto x |>.comp hsub
    exact tendsto_nhds_unique h1 h2
  refine ⟨hz_eq ▸ z.val.2, ?_⟩
  have hz_sq_le : ‖z‖ ^ 2 ≤ C + γ * ‖x‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont : Tendsto (fun j => γ * ‖((v (φ j)).val : H)‖ ^ 2) atTop (𝓝 (γ * ‖x‖ ^ 2)) := by
      have hsub : Tendsto (fun j => (u (φ j + N) : H)) atTop (𝓝 x) :=
        hu.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
      exact tendsto_const_nhds.mul (hsub.norm.pow 2)
    have hev_γ : ∀ᶠ j in atTop, γ * ‖((v (φ j)).val : H)‖ ^ 2 ≤ γ * ‖x‖ ^ 2 + ε :=
      hcont.eventually (ge_mem_nhds (by linarith))
    have hrad_nn : 0 ≤ C + γ * ‖x‖ ^ 2 + ε := by
      obtain ⟨j, hj⟩ := hev_γ.exists
      have h1 : q.eval (v (φ j)).val ≤ C := (hN (φ j + N) (Nat.le_add_left N _)).1
      have hnn := sq_nonneg ‖v (φ j)‖
      rw [SemiboundedForm.FormSpace.norm_sq_eq] at hnn
      linarith
    have hnorm_le : ‖z‖ ≤ Real.sqrt (C + γ * ‖x‖ ^ 2 + ε) := by
      refine hz_lsc _ ?_
      filter_upwards [hev_γ] with j hj
      rw [← Real.sqrt_sq (norm_nonneg (v (φ j)))]
      refine Real.sqrt_le_sqrt ?_
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      have h1 : q.eval (v (φ j)).val ≤ C := (hN (φ j + N) (Nat.le_add_left N _)).1
      linarith
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (C + γ * ‖x‖ ^ 2 + ε)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (C + γ * ‖x‖ ^ 2 + ε)]) hnorm_le
      _ = C + γ * ‖x‖ ^ 2 + ε := Real.sq_sqrt hrad_nn
  have hnorm_z := SemiboundedForm.FormSpace.norm_sq_eq z
  have hval_eq : q.eval ⟨x, hz_eq ▸ z.val.2⟩ = q.eval z.val := by
    congr 1; exact Subtype.ext hz_eq.symm
  rw [hval_eq]
  rw [hz_eq] at hnorm_z
  linarith

/-- **Variational ground-state theorem**: if `ψ₀` in the form domain of a semibounded
self-adjoint operator `T` has unit norm and satisfies `q_T(ψ₀) ≤ infSpectrum T`, then
`ψ₀ ∈ D(T)` and `T ψ₀ = (infSpectrum T) • ψ₀`. -/
theorem form_minimizer_is_ground_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow)
    (ψ₀ : (T.form hB).domain) (hnorm : ‖(ψ₀ : H)‖ = 1)
    (hmin : (T.form hB).eval ψ₀ ≤ infSpectrum T.toPMap) :
    ∃ hmem : (ψ₀ : H) ∈ T.toPMap.domain,
      T.toPMap ⟨(ψ₀ : H), hmem⟩ = (infSpectrum T.toPMap : ℂ) • (ψ₀ : H) := by
  let q := T.form hB
  let E := infSpectrum T.toPMap
  have hE_eq : E = q.formInf := T.infSpectrum_eq_formInf hB
  have hge : ∀ φ : q.domain, E * ‖(φ : H)‖ ^ 2 ≤ q.eval φ := by
    intro φ
    by_cases h0 : (φ : H) = 0
    · have hφ0 : φ = 0 := Subtype.ext h0
      rw [hφ0]; simp [q.eval_zero]
    · have hpos : 0 < ‖(φ : H)‖ := norm_pos_iff.mpr h0
      let u : q.domain := ((‖(φ : H)‖⁻¹ : ℝ) : ℂ) • φ
      have hu_norm : ‖(u : H)‖ = 1 := by
        change ‖((‖(φ : H)‖⁻¹ : ℝ) : ℂ) • (φ : H)‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨m₀, hm₀⟩ := q.bddBelow
      have hbdd : BddBelow { r : ℝ | ∃ x : q.domain, ‖(x : H)‖ = 1 ∧ r = q.eval x } :=
        ⟨m₀, by
          rintro r ⟨x, hx, rfl⟩
          have := hm₀ x
          rw [hx, one_pow, mul_one] at this
          exact this⟩
      have hinf_le : E ≤ q.eval u := by
        rw [hE_eq]
        exact csInf_le hbdd ⟨u, hu_norm, rfl⟩
      have hu_eval : q.eval u = (‖(φ : H)‖ ^ 2)⁻¹ * q.eval φ := by
        dsimp only [u]
        rw [q.eval_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_pow]
      rw [hu_eval, le_inv_mul_iff₀ (sq_pos_of_pos hpos)] at hinf_le
      linarith
  have heq : q.eval ψ₀ = E := le_antisymm hmin (by simpa [hnorm] using hge ψ₀)
  have hvar : ∀ φ : q.domain, q.toSesq φ ψ₀ = (E : ℂ) * ⟪(φ : H), (ψ₀ : H)⟫_ℂ := by
    intro φ
    let z : ℂ := q.toSesq φ ψ₀ - (E : ℂ) * ⟪(φ : H), (ψ₀ : H)⟫_ℂ
    suffices hz : z = 0 from sub_eq_zero.mp hz
    by_contra hz_ne
    let w : q.domain := z • φ
    have hlin_re : (q.toSesq ψ₀ w - (E : ℂ) * ⟪(ψ₀ : H), (w : H)⟫_ℂ).re = ‖z‖ ^ 2 := by
      have h1 : q.toSesq ψ₀ w = z * q.toSesq ψ₀ φ := by
        dsimp only [w]; exact (q.toSesq ψ₀).map_smul z φ
      have h2 : ⟪(ψ₀ : H), (w : H)⟫_ℂ = z * ⟪(ψ₀ : H), (φ : H)⟫_ℂ := by
        change ⟪(ψ₀ : H), z • (φ : H)⟫_ℂ = _; exact inner_smul_right _ _ _
      have hconj : q.toSesq ψ₀ φ - (E : ℂ) * ⟪(ψ₀ : H), (φ : H)⟫_ℂ = starRingEnd ℂ z := by
        dsimp only [z]
        rw [map_sub, map_mul, Complex.conj_ofReal, q.isHermitian φ ψ₀, inner_conj_symm]
      rw [h1, h2]
      have hfac : z * q.toSesq ψ₀ φ - (E : ℂ) * (z * ⟪(ψ₀ : H), (φ : H)⟫_ℂ) =
          z * (q.toSesq ψ₀ φ - (E : ℂ) * ⟪(ψ₀ : H), (φ : H)⟫_ℂ) := by ring
      rw [hfac, hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖z‖ ^ 2 + t ^ 2 * (q.eval w - E * ‖(w : H)‖ ^ 2) := by
      intro t
      have h := hge (ψ₀ + (t : ℂ) • w)
      have hE_add : q.eval (ψ₀ + (t : ℂ) • w) =
          q.eval ψ₀ + 2 * t * (q.toSesq ψ₀ w).re + t ^ 2 * q.eval w := by
        rw [q.eval_add, q.eval_smul, (q.toSesq ψ₀).map_smul (t : ℂ) w, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hN_add : ‖((ψ₀ + (t : ℂ) • w : q.domain) : H)‖ ^ 2 =
          ‖(ψ₀ : H)‖ ^ 2 + 2 * t * (⟪(ψ₀ : H), (w : H)⟫_ℂ).re + t ^ 2 * ‖(w : H)‖ ^ 2 := by
        change ‖(ψ₀ : H) + (t : ℂ) • (w : H)‖ ^ 2 = _
        rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hE_add, hN_add, heq, hnorm] at h
      have hsub : (q.toSesq ψ₀ w).re - E * (⟪(ψ₀ : H), (w : H)⟫_ℂ).re = ‖z‖ ^ 2 := by
        rw [← hlin_re, Complex.sub_re, Complex.re_ofReal_mul]
      have h2t : 2 * t * (q.toSesq ψ₀ w).re - 2 * t * E * (⟪(ψ₀ : H), (w : H)⟫_ℂ).re =
          2 * t * ‖z‖ ^ 2 := by
        rw [← hsub]; ring
      linarith
    set A : ℝ := q.eval w - E * ‖(w : H)‖ ^ 2
    have hA_nn : 0 ≤ A := sub_nonneg.mpr (hge w)
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hbad := hquad (-(‖z‖ ^ 2 / (A + 1)))
    have hA1 : 0 < A + 1 := by linarith
    have hcalc : 2 * -(‖z‖ ^ 2 / (A + 1)) * ‖z‖ ^ 2 + (-(‖z‖ ^ 2 / (A + 1))) ^ 2 * A =
        -(‖z‖ ^ 4 * (A + 2)) / (A + 1) ^ 2 := by
      field_simp [hA1.ne']; ring
    rw [hcalc] at hbad
    have hneg : -(‖z‖ ^ 4 * (A + 2)) / (A + 1) ^ 2 < 0 := by
      have h4 : 0 < ‖z‖ ^ 4 := by positivity
      have h2 : 0 < A + 2 := by linarith
      have hd : 0 < (A + 1) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by nlinarith) hd
    linarith
  have hmem_assoc : (ψ₀ : H) ∈ q.associatedDomain :=
    ⟨ψ₀.2, (E : ℂ) • (ψ₀ : H), fun φ => by rw [hvar φ, inner_smul_right]⟩
  have hval_assoc :
      q.associatedPMap (T.form_dense_domain hB) ⟨(ψ₀ : H), hmem_assoc⟩ = (E : ℂ) • (ψ₀ : H) :=
    SemiboundedForm.associatedPMap_eq_of_inner (T.form_dense_domain hB)
      ⟨(ψ₀ : H), hmem_assoc⟩ (fun φ => by rw [hvar φ, inner_smul_right])
  have htransfer : ∀ {S₁ S₂ : SelfAdjointOperator H}, S₁ = S₂ →
      ∀ {x y : H} (hx : x ∈ S₁.toPMap.domain), S₁.toPMap ⟨x, hx⟩ = y →
      ∃ hx' : x ∈ S₂.toPMap.domain, S₂.toPMap ⟨x, hx'⟩ = y := by
    rintro S₁ S₂ rfl _ _ hx hy; exact ⟨hx, hy⟩
  exact htransfer (T.form_toSelfAdjointOperator hB) hmem_assoc hval_assoc

/-- **Finite-rank approximation precompactness**: if a bounded sequence `u : ℕ → H` in a Hilbert
space can be uniformly approximated eventually within any `ε > 0` by a finite-rank continuous
linear operator `P : H →L[ℂ] H`, then `u` has a norm-convergent subsequence. -/
theorem exists_strong_subseq_of_finRank_approx
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℕ → H) {B : ℝ} (_hB : 0 ≤ B) (hu : ∀ n, ‖u n‖ ≤ B)
    (happrox : ∀ ε > 0, ∃ (P : H →L[ℂ] H) (N₀ : ℕ),
      FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      ∀ n ≥ N₀, ‖u n - P (u n)‖ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (x : H), StrictMono φ ∧ Tendsto (fun j => u (φ j)) atTop (𝓝 x) := by
  have hex : ∀ k : ℕ, ∃ (P : H →L[ℂ] H) (N₀ : ℕ),
      FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      ∀ n ≥ N₀, ‖u n - P (u n)‖ ≤ 1 / ((k : ℝ) + 1) := fun k =>
    happrox (1 / ((k : ℝ) + 1)) (by positivity)
  let P : ℕ → (H →L[ℂ] H) := fun k => Classical.choose (hex k)
  let N₀ : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (hex k))
  have hfin : ∀ k, FiniteDimensional ℂ (LinearMap.range (P k).toLinearMap) := fun k =>
    (Classical.choose_spec (Classical.choose_spec (hex k))).1
  have herr : ∀ k n, n ≥ N₀ k → ‖u n - P k (u n)‖ ≤ 1 / ((k : ℝ) + 1) := fun k =>
    (Classical.choose_spec (Classical.choose_spec (hex k))).2
  let V : ℕ → Type _ := fun k => LinearMap.range (P k).toLinearMap
  have : ∀ k, FiniteDimensional ℂ (V k) := hfin
  have : ∀ k, ProperSpace (V k) := fun k => FiniteDimensional.proper ℂ (V k)
  let f : ∀ k : ℕ, ℕ → V k := fun k n => ⟨P k (u n), ⟨u n, rfl⟩⟩
  have hf_bd : ∀ k n, dist (f k n) (0 : V k) ≤ ‖P k‖ * B := fun k n => by
    rw [dist_zero_right]
    change ‖P k (u n)‖ ≤ ‖P k‖ * B
    exact ((P k).le_opNorm (u n)).trans
      (mul_le_mul_of_nonneg_left (hu n) (ContinuousLinearMap.opNorm_nonneg _))
  obtain ⟨φ, hφ_mono, hconv_V⟩ :=
    exists_subseq_tendsto_of_proper f (fun _ => 0) (fun k => ‖P k‖ * B) hf_bd
  have hcauchy : CauchySeq (fun j => u (φ j)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    have hk_lt : 1 / ((k : ℝ) + 1) < ε / 3 := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hk1 (by norm_num : (0 : ℝ) < 3)]
      have h2 := (div_lt_iff₀ hε).mp hk
      linarith
    obtain ⟨y, hy⟩ := hconv_V k
    obtain ⟨J₁, hJ₁⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    refine ⟨max J₁ (N₀ k), fun m hm n hn => ?_⟩
    have hm1 : J₁ ≤ m := le_trans (le_max_left _ _) hm
    have hn1 : J₁ ≤ n := le_trans (le_max_left _ _) hn
    have hm2 : N₀ k ≤ φ m := le_trans (le_trans (le_max_right _ _) hm) (hφ_mono.id_le m)
    have hn2 : N₀ k ≤ φ n := le_trans (le_trans (le_max_right _ _) hn) (hφ_mono.id_le n)
    have hmid : ‖P k (u (φ m)) - P k (u (φ n))‖ < ε / 3 := by
      have h1 : dist (f k (φ m)) (f k (φ n)) < ε / 3 := hJ₁ m hm1 n hn1
      rw [Subtype.dist_eq, dist_eq_norm] at h1
      exact h1
    have hsplit : u (φ m) - u (φ n) =
        (u (φ m) - P k (u (φ m))) + (P k (u (φ m)) - P k (u (φ n))) - (u (φ n) - P k (u (φ n))) := by
      abel
    rw [dist_eq_norm, hsplit]
    calc ‖(u (φ m) - P k (u (φ m))) + (P k (u (φ m)) - P k (u (φ n))) - (u (φ n) - P k (u (φ n)))‖
        ≤ ‖(u (φ m) - P k (u (φ m))) + (P k (u (φ m)) - P k (u (φ n)))‖ +
          ‖u (φ n) - P k (u (φ n))‖ := norm_sub_le _ _
      _ ≤ ‖u (φ m) - P k (u (φ m))‖ + ‖P k (u (φ m)) - P k (u (φ n))‖ +
          ‖u (φ n) - P k (u (φ n))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + ‖P k (u (φ m)) - P k (u (φ n))‖ + 1 / ((k : ℝ) + 1) := by
          gcongr
          · exact herr k (φ m) hm2
          · exact herr k (φ n) hn2
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨φ, x, hφ_mono, hx⟩

/-! #### Finite-Dimensionality of `SymHilbert n ℌ` and Sector Cutoff Projections -/

/-- If `ℌ` is finite-dimensional over `ℂ`, then `TensorPowerPre n ℌ` is finite-dimensional. -/
theorem finiteDimensional_tensorPowerPre {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [FiniteDimensional ℂ ℌ] :
    ∀ n : ℕ, FiniteDimensional ℂ (TensorPowerPre n ℌ)
  | 0 => Module.Finite.equiv (TensorPowerPre.equivZeroₗᵢ ℌ).toLinearEquiv.symm
  | n + 1 => by
    have : FiniteDimensional ℂ (TensorPowerPre n ℌ) := finiteDimensional_tensorPowerPre n
    exact Module.Finite.equiv (TensorPowerPre.splitHeadPre n ℌ).toLinearEquiv.symm

/-- If `ℌ` is finite-dimensional over `ℂ`, then `TensorPowerHilbert n ℌ` is finite-dimensional. -/
theorem finiteDimensional_tensorPowerHilbert {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [FiniteDimensional ℂ ℌ] (n : ℕ) :
    FiniteDimensional ℂ (TensorPowerHilbert n ℌ) := by
  have : FiniteDimensional ℂ (TensorPowerPre n ℌ) := finiteDimensional_tensorPowerPre n
  let R : Submodule ℂ (TensorPowerHilbert n ℌ) :=
    LinearMap.range (TensorPowerHilbert.ofPre n (ℌ := ℌ)).toLinearMap
  have : FiniteDimensional ℂ R := Module.Finite.range _
  have hclosed : IsClosed (R : Set (TensorPowerHilbert n ℌ)) :=
    Submodule.closed_of_finiteDimensional R
  have hdense : Dense (R : Set (TensorPowerHilbert n ℌ)) :=
    TensorPowerHilbert.denseRange_ofPre n
  have htop : R = ⊤ := by
    ext z
    simp only [Submodule.mem_top, iff_true]
    change z ∈ (R : Set (TensorPowerHilbert n ℌ))
    rw [← hclosed.closure_eq]
    exact hdense z
  exact Module.Finite.equiv (LinearEquiv.ofTop R htop)

/-- If `ℌ` is finite-dimensional over `ℂ`, then `SymHilbert n ℌ` is finite-dimensional. -/
theorem finiteDimensional_symHilbert {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [FiniteDimensional ℂ ℌ] (n : ℕ) :
    FiniteDimensional ℂ (SymHilbert n ℌ) := by
  have : FiniteDimensional ℂ (TensorPowerHilbert n ℌ) :=
    finiteDimensional_tensorPowerHilbert n
  exact show FiniteDimensional ℂ (LinearMap.range (symProj n ℌ).toLinearMap) from inferInstance

/-- Orthogonal projection `sectorCutoffCLM M` onto the sectors `n ≤ M` of `FockSpace ℌ`. -/
def sectorCutoffCLM {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] (M : ℕ) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  ∑ n ∈ Finset.range (M + 1), (sectorIncl n).toContinuousLinearMap.comp (sectorProj n)

lemma sectorCutoffCLM_apply_sector {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (M : ℕ) (ψ : FockSpace ℌ) (k : ℕ) :
    sectorCutoffCLM M ψ k = if k ≤ M then ψ k else 0 := by
  dsimp only [sectorCutoffCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, sectorProj_apply]
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hk : k ≤ M
  · simp only [hk, ↓reduceIte]
    have hmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k]
    · exact sectorIncl_apply_same k (ψ k)
    · intro n _ hne; exact sectorIncl_apply_ne hne.symm (ψ n)
    · intro hnot; exact (hnot hmem).elim
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hne : k ≠ n := fun heq => hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp (heq ▸ hn)))
    exact sectorIncl_apply_ne hne (ψ n)

lemma sectorCutoffCLM_mem_finiteParticle {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (M : ℕ) (ψ : FockSpace ℌ) :
    sectorCutoffCLM M ψ ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff_exists_bound]
  refine ⟨M + 1, fun n hn => ?_⟩
  rw [sectorCutoffCLM_apply_sector]
  have hnot : ¬ n ≤ M := by omega
  simp [hnot]

lemma norm_sub_sectorCutoffCLM_sq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (M : ℕ) (ψ : FockSpace ℌ) :
    ‖ψ - sectorCutoffCLM M ψ‖ ^ 2 = ∑' n : ℕ, if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2 := by
  have hsum : HasSum (fun n : ℕ => ‖(ψ - sectorCutoffCLM M ψ) n‖ ^ 2)
      (‖ψ - sectorCutoffCLM M ψ‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (ψ - sectorCutoffCLM M ψ)
    simpa [Real.rpow_two] using h
  rw [← hsum.tsum_eq]
  congr 1; ext n
  rw [lp.coeFn_sub, Pi.sub_apply, sectorCutoffCLM_apply_sector]
  split_ifs <;> simp

lemma finiteDimensional_range_sectorCutoffCLM {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [FiniteDimensional ℂ ℌ] (M : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (sectorCutoffCLM (ℌ := ℌ) M).toLinearMap) := by
  let S : Submodule ℂ (FockSpace ℌ) :=
    Finset.sup (Finset.range (M + 1))
      (fun n : ℕ => (LinearMap.range (sectorIncl n (ℌ := ℌ)).toLinearMap : Submodule ℂ (FockSpace ℌ)))
  have hle : LinearMap.range (sectorCutoffCLM (ℌ := ℌ) M).toLinearMap ≤ S := by
    rintro _ ⟨ψ, rfl⟩
    change sectorCutoffCLM M ψ ∈ S
    dsimp only [sectorCutoffCLM]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem S fun n hn => ?_
    exact (Finset.le_sup
      (f := fun k : ℕ => (LinearMap.range (sectorIncl k (ℌ := ℌ)).toLinearMap : Submodule ℂ (FockSpace ℌ))) hn)
      ⟨ψ n, rfl⟩
  have hS_fin : FiniteDimensional ℂ S := by
    suffices ∀ s : Finset ℕ,
        FiniteDimensional ℂ
          ↥(s.sup fun n : ℕ => (LinearMap.range (sectorIncl n (ℌ := ℌ)).toLinearMap : Submodule ℂ (FockSpace ℌ))) from
      this (Finset.range (M + 1))
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      have : FiniteDimensional ℂ (SymHilbert a ℌ) := finiteDimensional_symHilbert a
      have : FiniteDimensional ℂ
          (LinearMap.range (sectorIncl a (ℌ := ℌ)).toLinearMap : Submodule ℂ (FockSpace ℌ)) :=
        Module.Finite.range _
      exact Submodule.finiteDimensional_sup _ _
  exact Submodule.finiteDimensional_of_le hle

/-- **Existence of a finite `J`-real orthonormal Hilbert basis** on any finite-dimensional complex
Hilbert space `(ℌ, J)`. -/
theorem exists_real_hilbertBasis {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [FiniteDimensional ℂ ℌ] (J : Conjugation ℌ) :
    ∃ (r : ℕ) (b : HilbertBasis (Fin r) ℂ ℌ), ∀ i : Fin r, J.toEquiv (b i) = b i := by
  let _ : InnerProductSpace ℝ ℌ := InnerProductSpace.complexToReal
  let V : Submodule ℝ ℌ :=
    { carrier := { x : ℌ | J.toEquiv x = x }
      add_mem' := fun {x y} hx hy => by
        change J.toEquiv (x + y) = x + y
        rw [map_add, hx, hy]
      zero_mem' := by change J.toEquiv 0 = 0; exact map_zero _
      smul_mem' := fun c {x} hx => by
        change J.toEquiv (c • x) = c • x
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hx] }
  have : FiniteDimensional ℝ ℌ := Module.Finite.trans ℂ ℌ
  have : FiniteDimensional ℝ V := inferInstance
  let r : ℕ := Module.finrank ℝ V
  let bR : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let v : Fin r → ℌ := fun i => (bR i : ℌ)
  have hv_real : ∀ i, J.IsReal (v i) := fun i => (bR i).2
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have him : (⟪v i, v j⟫_ℂ).im = 0 := J.inner_real_of_isReal (hv_real i) (hv_real j)
    have hre : (⟪v i, v j⟫_ℂ).re = if i = j then 1 else 0 := by
      have h := orthonormal_iff_ite.mp bR.orthonormal i j
      exact h
    apply Complex.ext
    · rw [hre]; split_ifs <;> simp
    · rw [him]; split_ifs <;> simp
  have hv_top : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    let x_re : ℌ := (2⁻¹ : ℂ) • (x + J.toEquiv x)
    let x_im : ℌ := (-(2⁻¹ : ℂ) * Complex.I) • (x - J.toEquiv x)
    have hhalf : starRingEnd ℂ (2⁻¹ : ℂ) = 2⁻¹ := by
      rw [map_inv₀, map_ofNat]
    have hx_re_V : x_re ∈ V := by
      change J.toEquiv x_re = x_re
      dsimp only [x_re]
      rw [map_smulₛₗ, hhalf, map_add, J.involutive, add_comm]
    have hx_im_V : x_im ∈ V := by
      change J.toEquiv x_im = x_im
      dsimp only [x_im]
      rw [map_smulₛₗ, map_sub, J.involutive, map_mul, map_neg, hhalf, Complex.conj_I]
      have h1 : (-(2⁻¹ : ℂ) * -Complex.I) • (J.toEquiv x - x) =
          (-(2⁻¹ : ℂ) * Complex.I) • (x - J.toEquiv x) := by
        rw [← neg_sub x, smul_neg, ← neg_smul]; congr 1; ring
      exact h1
    have hx_split : x = x_re + Complex.I • x_im := by
      dsimp only [x_re, x_im]
      rw [smul_smul]
      have h1 : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
        linear_combination -(2⁻¹ : ℂ) * Complex.I_mul_I
      rw [h1, smul_add, smul_sub]
      have h2 : (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x = x := by
        rw [← add_smul]; norm_num
      calc x = (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x := h2.symm
        _ = (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • J.toEquiv x +
            ((2⁻¹ : ℂ) • x - (2⁻¹ : ℂ) • J.toEquiv x) := by abel
    have hV_le : ∀ w ∈ V, w ∈ Submodule.span ℂ (Set.range v) := by
      intro w hw
      have hrepr : (⟨w, hw⟩ : V) = ∑ i : Fin r, (bR.repr ⟨w, hw⟩ i) • bR i :=
        (bR.sum_repr ⟨w, hw⟩).symm
      have hw_eq : w = ∑ i : Fin r, ((bR.repr ⟨w, hw⟩ i : ℝ) : ℂ) • v i := by
        have hcoe := congrArg Subtype.val hrepr
        simpa [v, Complex.real_smul] using hcoe
      rw [hw_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hx_mem : x ∈ Submodule.span ℂ (Set.range v) := by
      rw [hx_split]
      exact Submodule.add_mem _ (hV_le x_re hx_re_V)
        (Submodule.smul_mem _ Complex.I (hV_le x_im hx_im_V))
    have h0 : ⟪x, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hx_mem hx
    exact inner_self_eq_zero.mp h0
  let b : HilbertBasis (Fin r) ℂ ℌ := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_top
  refine ⟨r, b, fun i => ?_⟩
  have hbi : b i = v i := by
    dsimp only [b]
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [hbi]
  exact hv_real i

end HilbertCompactness

/-! ### Section 2: Finite-Mode Momentum Lattice 1-Photon Space and Chernoff Data -/

section LatticeOnePhoton

/-- Momentum lattice spacing `δ_L = 2π / L`. -/
def latSpacing (L : ℕ) : ℝ := (2 * Real.pi) / (L : ℝ)

lemma latSpacing_pos {L : ℕ} (hL : 1 ≤ L) : 0 < latSpacing L := by
  unfold latSpacing
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  exact div_pos (by positivity) hL_pos

/-- Lattice momentum vector `κ_L(n) = (2π / L) n ∈ ℝ³`. -/
def latMom (L : ℕ) (n : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 (fun μ => latSpacing L * (n μ : ℝ))

@[simp]
lemma latMom_apply (L : ℕ) (n : Fin 3 → ℤ) (μ : Fin 3) :
    latMom L n μ = latSpacing L * (n μ : ℝ) := rfl

lemma latMom_neg (L : ℕ) (n : Fin 3 → ℤ) : latMom L (-n) = -latMom L n := by
  ext μ
  simp [latMom]

lemma norm_latMom_neg (L : ℕ) (n : Fin 3 → ℤ) : ‖latMom L (-n)‖ = ‖latMom L n‖ := by
  rw [latMom_neg, norm_neg]

lemma latSpacing_le_norm_latMom {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    latSpacing L ≤ ‖latMom L n‖ := by
  have hex : ∃ μ : Fin 3, n μ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hn (funext hall)
  obtain ⟨μ, hμ⟩ := hex
  have hge1 : (1 : ℝ) ≤ |(n μ : ℝ)| := by
    have : (1 : ℤ) ≤ |n μ| := Int.one_le_abs hμ
    exact_mod_cast this
  have hcoord : latSpacing L ≤ ‖latMom L n μ‖ := by
    rw [latMom_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (latSpacing_pos hL)]
    nlinarith [latSpacing_pos hL]
  exact hcoord.trans (PiLp.norm_apply_le (latMom L n) μ)

lemma norm_latMom_pos {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    0 < ‖latMom L n‖ :=
  lt_of_lt_of_le (latSpacing_pos hL) (latSpacing_le_norm_latMom hL hn)

lemma latMom_ne_zero {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    latMom L n ≠ 0 :=
  norm_pos_iff.mp (norm_latMom_pos hL hn)

/-- Finite bounding box `[-B, B]³ ⊂ ℤ³` for enumerating `latModes Λ L`. -/
def latBox (Λ : ℝ) (L : ℕ) : Finset (Fin 3 → ℤ) :=
  let B : ℤ := (Nat.floor (max Λ 0 / latSpacing L) + 1 : ℕ)
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-B) B

/-- Finite set of nonzero lattice modes `n ∈ ℤ³ \ {0}` with `‖κ_L(n)‖ ≤ Λ`. -/
def latModes (Λ : ℝ) (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (latBox Λ L).filter fun n => n ≠ 0 ∧ ‖latMom L n‖ ≤ Λ

lemma mem_latModes_iff {Λ : ℝ} {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} :
    n ∈ latModes Λ L ↔ n ≠ 0 ∧ ‖latMom L n‖ ≤ Λ := by
  unfold latModes
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨hne, hle⟩ => ⟨?_, hne, hle⟩⟩
  unfold latBox
  rw [Fintype.mem_piFinset]
  intro μ
  rw [Finset.mem_Icc]
  have hsp : 0 < latSpacing L := latSpacing_pos hL
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) hle
  have hcoord : latSpacing L * |(n μ : ℝ)| ≤ Λ := by
    have h1 : ‖latMom L n μ‖ ≤ ‖latMom L n‖ := PiLp.norm_apply_le (latMom L n) μ
    rw [latMom_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hsp] at h1
    exact h1.trans hle
  have habs_le : |(n μ : ℝ)| ≤ max Λ 0 / latSpacing L := by
    rw [max_eq_left hΛ0, le_div_iff₀ hsp]
    linarith
  have hlt : |(n μ : ℝ)| < ((Nat.floor (max Λ 0 / latSpacing L) + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt habs_le (Nat.lt_floor_add_one _)
  have habs_int : |n μ| ≤ ((Nat.floor (max Λ 0 / latSpacing L) + 1 : ℕ) : ℤ) := by
    have h1 : ((|n μ| : ℤ) : ℝ) < (((Nat.floor (max Λ 0 / latSpacing L) + 1 : ℕ) : ℤ) : ℝ) := by
      simpa using hlt
    exact le_of_lt (Int.cast_lt.mp h1)
  exact abs_le.mp habs_int

lemma neg_mem_latModes {Λ : ℝ} {L : ℕ} (hL : 1 ≤ L) {n : Fin 3 → ℤ} (hn : n ∈ latModes Λ L) :
    -n ∈ latModes Λ L := by
  rw [mem_latModes_iff hL] at hn ⊢
  exact ⟨neg_ne_zero.mpr hn.1, by rw [norm_latMom_neg]; exact hn.2⟩

/-- Transverse 2D polarization fiber `{v ∈ ℂ³ | ∑_μ κ_L(n)_μ v_μ = 0}` at mode `n`. -/
def latFiberSubmodule (L : ℕ) (n : Fin 3 → ℤ) : Submodule ℂ Vec3C where
  carrier := { v : Vec3C | ∑ μ : Fin 3, (latMom L n μ : ℂ) * v μ = 0 }
  add_mem' {u v} hu hv := by
    change ∑ μ : Fin 3, (latMom L n μ : ℂ) * (u + v) μ = 0
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hu, hv, add_zero]
  zero_mem' := by
    change ∑ μ : Fin 3, (latMom L n μ : ℂ) * (0 : Vec3C) μ = 0
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' c {v} hv := by
    change ∑ μ : Fin 3, (latMom L n μ : ℂ) * (c • v) μ = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hpull : ∀ μ : Fin 3, (latMom L n μ : ℂ) * (c * v μ) = c * ((latMom L n μ : ℂ) * v μ) :=
      fun _ => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right c hv

/-- Transverse polarization fiber at lattice mode `n`, packaged as a standalone Hilbert space. -/
def LatFiber (L : ℕ) (n : Fin 3 → ℤ) : Type := latFiberSubmodule L n

instance (L : ℕ) (n : Fin 3 → ℤ) : NormedAddCommGroup (LatFiber L n) :=
  inferInstanceAs (NormedAddCommGroup (latFiberSubmodule L n))

instance (L : ℕ) (n : Fin 3 → ℤ) : InnerProductSpace ℂ (LatFiber L n) :=
  inferInstanceAs (InnerProductSpace ℂ (latFiberSubmodule L n))

instance (L : ℕ) (n : Fin 3 → ℤ) : FiniteDimensional ℂ (LatFiber L n) :=
  inferInstanceAs (FiniteDimensional ℂ (latFiberSubmodule L n))

instance (L : ℕ) (n : Fin 3 → ℤ) : CompleteSpace (LatFiber L n) :=
  (Submodule.closed_of_finiteDimensional (latFiberSubmodule L n)).completeSpace_coe

/-- Finite-dimensional transverse lattice 1-photon Hilbert space over `latModes Λ L`. -/
def LatSpace (Λ : ℝ) (L : ℕ) : Type :=
  PiLp 2 (fun n : latModes Λ L => LatFiber L n.1)

instance (Λ : ℝ) (L : ℕ) : NormedAddCommGroup (LatSpace Λ L) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 (fun n : latModes Λ L => LatFiber L n.1)))

instance (Λ : ℝ) (L : ℕ) : InnerProductSpace ℂ (LatSpace Λ L) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 (fun n : latModes Λ L => LatFiber L n.1)))

instance (Λ : ℝ) (L : ℕ) : CompleteSpace (LatSpace Λ L) :=
  inferInstanceAs (CompleteSpace (PiLp 2 (fun n : latModes Λ L => LatFiber L n.1)))

instance (Λ : ℝ) (L : ℕ) : FiniteDimensional ℂ (LatSpace Λ L) := by
  let e : LatSpace Λ L ≃ₗ[ℂ] ((n : latModes Λ L) → LatFiber L n.1) :=
    WithLp.linearEquiv 2 ℂ ((n : latModes Λ L) → LatFiber L n.1)
  exact Module.Finite.equiv e.symm

lemma latSpace_ext {Λ : ℝ} {L : ℕ} {ϕ ψ : LatSpace Λ L}
    (h : ∀ (n : latModes Λ L) (μ : Fin 3), ((ϕ.ofLp n).1 : Vec3C) μ = ((ψ.ofLp n).1 : Vec3C) μ) :
    ϕ = ψ := by
  apply WithLp.ofLp_injective 2
  funext n
  exact Subtype.ext (by ext μ; exact h n μ)

lemma latSpace_norm_sq {Λ : ℝ} {L : ℕ} (ϕ : LatSpace Λ L) :
    ‖ϕ‖ ^ 2 = ∑ n : latModes Λ L, ‖ϕ.ofLp n‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (β := fun n : latModes Λ L => LatFiber L n.1) ϕ

lemma latSpace_inner {Λ : ℝ} {L : ℕ} (ϕ ψ : LatSpace Λ L) :
    ⟪ϕ, ψ⟫_ℂ = ∑ n : latModes Λ L, ⟪ϕ.ofLp n, ψ.ofLp n⟫_ℂ :=
  PiLp.inner_apply (f := fun n : latModes Λ L => LatFiber L n.1) ϕ ψ

lemma latSpace_sum_ofLp {Λ : ℝ} {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LatSpace Λ L)
    (n : latModes Λ L) (μ : Fin 3) :
    (((∑ i ∈ s, f i).ofLp n).1 : Vec3C) μ = ∑ i ∈ s, (((f i).ofLp n).1 : Vec3C) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (((f a).ofLp n).1 : Vec3C) μ + (((∑ i ∈ s, f i).ofLp n).1 : Vec3C) μ = _
    rw [ih]

lemma vecCConj_mem_latFiber {L : ℕ} {n : Fin 3 → ℤ} {v : Vec3C}
    (hv : v ∈ latFiberSubmodule L n) :
    vecCConj 3 v ∈ latFiberSubmodule L (-n) := by
  change ∑ μ : Fin 3, (latMom L (-n) μ : ℂ) * vecCConj 3 v μ = 0
  have h0 : starRingEnd ℂ (∑ μ : Fin 3, (latMom L n μ : ℂ) * v μ) = 0 := by
    rw [hv, map_zero]
  rw [map_sum] at h0
  have hneg : ∑ μ : Fin 3, (latMom L (-n) μ : ℂ) * vecCConj 3 v μ =
      -(∑ μ : Fin 3, starRingEnd ℂ ((latMom L n μ : ℂ) * v μ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [latMom_neg, PiLp.neg_apply, Complex.ofReal_neg, vecCConj_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [hneg, h0, neg_zero]

/-- Reflection conjugation `(J_L ϕ)(n) = conj(ϕ(-n))` on `LatSpace Λ L`. -/
def latConj (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) : Conjugation (LatSpace Λ L) :=
  let mapFn : LatSpace Λ L → LatSpace Λ L := fun ϕ =>
    WithLp.toLp 2 fun n : latModes Λ L =>
      (⟨vecCConj 3 (ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).1,
        by
          have h := vecCConj_mem_latFiber (ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).2
          rwa [neg_neg] at h⟩ : LatFiber L n.1)
  have hinv : ∀ ϕ : LatSpace Λ L, mapFn (mapFn ϕ) = ϕ := fun ϕ => by
    apply latSpace_ext
    intro n μ
    have hidx : (⟨-(-n.1), neg_mem_latModes hL (neg_mem_latModes hL n.2)⟩ : latModes Λ L) = n :=
      Subtype.ext (neg_neg n.1)
    change starRingEnd ℂ (starRingEnd ℂ ((ϕ.ofLp ⟨-(-n.1), _⟩).1 μ)) = (ϕ.ofLp n).1 μ
    rw [hidx]; simp
  have hnorm : ∀ ϕ : LatSpace Λ L, ‖mapFn ϕ‖ = ‖ϕ‖ := fun ϕ => by
    have hsq : ‖mapFn ϕ‖ ^ 2 = ‖ϕ‖ ^ 2 := by
      rw [latSpace_norm_sq, latSpace_norm_sq]
      refine Finset.sum_bij (fun n _ => ⟨-n.1, neg_mem_latModes hL n.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Subtype.ext (neg_inj.mp (congrArg Subtype.val hab)))
        (fun b _ => ⟨⟨-b.1, neg_mem_latModes hL b.2⟩, Finset.mem_univ _,
          Subtype.ext (neg_neg b.1)⟩)
        fun n _ => ?_
      change ‖vecCConj 3 (ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).1‖ ^ 2 =
        ‖(ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).1‖ ^ 2
      rw [(vecCConj 3).norm_map]
    nlinarith [norm_nonneg (mapFn ϕ), norm_nonneg ϕ]
  { toEquiv :=
      { toFun := mapFn
        invFun := mapFn
        left_inv := hinv
        right_inv := hinv
        map_add' := fun ϕ₁ ϕ₂ => by
          apply latSpace_ext; intro n μ
          change vecCConj 3 ((ϕ₁.ofLp ⟨-n.1, _⟩).1 + (ϕ₂.ofLp ⟨-n.1, _⟩).1) μ = _
          rw [map_add]; rfl
        map_smul' := fun c ϕ => by
          apply latSpace_ext; intro n μ
          change vecCConj 3 (c • (ϕ.ofLp ⟨-n.1, _⟩).1) μ =
            (starRingEnd ℂ c) * vecCConj 3 (ϕ.ofLp ⟨-n.1, _⟩).1 μ
          rw [map_smulₛₗ]; rfl
        norm_map' := hnorm }
    involutive := hinv }

/-- Diagonal bounded multiplication operator on `LatSpace Λ L` by a scalar multiplier `m : latModes Λ L → ℂ`. -/
def latDiagCLM (Λ : ℝ) (L : ℕ) (m : latModes Λ L → ℂ) : LatSpace Λ L →L[ℂ] LatSpace Λ L :=
  LinearMap.mkContinuous
    { toFun := fun ϕ => WithLp.toLp 2 fun n => m n • ϕ.ofLp n
      map_add' := fun ϕ₁ ϕ₂ => by
        apply latSpace_ext; intro n μ
        change m n * ((ϕ₁.ofLp n).1 μ + (ϕ₂.ofLp n).1 μ) =
          m n * (ϕ₁.ofLp n).1 μ + m n * (ϕ₂.ofLp n).1 μ
        ring
      map_smul' := fun c ϕ => by
        apply latSpace_ext; intro n μ
        change m n * (c * (ϕ.ofLp n).1 μ) = c * (m n * (ϕ.ofLp n).1 μ)
        ring }
    (((Finset.univ.sup fun n : latModes Λ L => ‖m n‖₊ : ℝ≥0) : ℝ))
    (fun ϕ => by
      set M : ℝ := ((Finset.univ.sup fun n : latModes Λ L => ‖m n‖₊ : ℝ≥0) : ℝ)
      have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
      let ψ : LatSpace Λ L := WithLp.toLp 2 fun n : latModes Λ L => m n • ϕ.ofLp n
      have hsq : ‖ψ‖ ^ 2 ≤ (M * ‖ϕ‖) ^ 2 := by
        rw [latSpace_norm_sq ψ, mul_pow, latSpace_norm_sq ϕ, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        change ‖m n • ϕ.ofLp n‖ ^ 2 ≤ M ^ 2 * ‖ϕ.ofLp n‖ ^ 2
        rw [norm_smul, mul_pow]
        have hle : ‖m n‖ ≤ M := by
          have h := Finset.le_sup (f := fun k : latModes Λ L => ‖m k‖₊) (Finset.mem_univ n)
          exact_mod_cast h
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (m n)]) hle)
          (sq_nonneg _)
      change ‖ψ‖ ≤ M * ‖ϕ‖
      nlinarith [norm_nonneg ψ, mul_nonneg hM_nn (norm_nonneg ϕ)])

@[simp]
lemma latDiagCLM_apply (Λ : ℝ) (L : ℕ) (m : latModes Λ L → ℂ) (ϕ : LatSpace Λ L)
    (n : latModes Λ L) :
    (latDiagCLM Λ L m ϕ).ofLp n = m n • ϕ.ofLp n := rfl

lemma latDiagCLM_isSelfAdjoint_of_real (Λ : ℝ) (L : ℕ) (m : latModes Λ L → ℝ) :
    IsSelfAdjoint (latDiagCLM Λ L fun n => (m n : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ϕ ψ
  rw [latSpace_inner, latSpace_inner]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ContinuousLinearMap.coe_coe, latDiagCLM_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

lemma norm_latDiagCLM_le (Λ : ℝ) (L : ℕ) (m : latModes Λ L → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, ‖m n‖ ≤ C) :
    ‖latDiagCLM Λ L m‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ϕ => ?_
  have hsq : ‖latDiagCLM Λ L m ϕ‖ ^ 2 ≤ (C * ‖ϕ‖) ^ 2 := by
    rw [latSpace_norm_sq, mul_pow, latSpace_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [latDiagCLM_apply, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (m n)]) (hm n))
      (sq_nonneg _)
  nlinarith [norm_nonneg (latDiagCLM Λ L m ϕ), mul_nonneg hC (norm_nonneg ϕ)]

/-- Lattice dispersion operator `ω_L(n) = ‖κ_L(n)‖` as a bounded self-adjoint operator. -/
def latOmegaCLM (Λ : ℝ) (L : ℕ) : LatSpace Λ L →L[ℂ] LatSpace Λ L :=
  latDiagCLM Λ L fun n => (‖latMom L n.1‖ : ℂ)

lemma latOmegaCLM_isSelfAdjoint (Λ : ℝ) (L : ℕ) : IsSelfAdjoint (latOmegaCLM Λ L) :=
  latDiagCLM_isSelfAdjoint_of_real Λ L fun n => ‖latMom L n.1‖

/-- Lattice dispersion `ω_L` packaged as a `SelfAdjointOperator (LatSpace Λ L)`. -/
def latOmegaOp (Λ : ℝ) (L : ℕ) : SelfAdjointOperator (LatSpace Λ L) :=
  SelfAdjointOperator.ofCLM (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L)

lemma latOmegaOp_isSemiboundedBelow_spacing (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (latOmegaOp Λ L).toPMap.IsSemiboundedBelow (latSpacing L) := by
  refine ⟨(latOmegaOp Λ L).isSymmetric, fun ϕ => ?_⟩
  change latSpacing L * ‖ϕ.1‖ ^ 2 ≤ (⟪ϕ.1, latOmegaCLM Λ L ϕ.1⟫_ℂ).re
  rw [latSpace_inner, latSpace_norm_sq, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [latOmegaCLM, latDiagCLM_apply, inner_smul_right, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hn : n.1 ≠ 0 := ((mem_latModes_iff hL).mp n.2).1
  exact mul_le_mul_of_nonneg_right (latSpacing_le_norm_latMom hL hn) (sq_nonneg _)

lemma latOmegaOp_isSemiboundedBelow_zero (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (latOmegaOp Λ L).toPMap.IsSemiboundedBelow 0 :=
  ⟨(latOmegaOp Λ L).isSymmetric, fun ϕ =>
    le_trans (mul_le_mul_of_nonneg_right (latSpacing_pos hL).le (sq_nonneg _))
      ((latOmegaOp_isSemiboundedBelow_spacing Λ hL).2 ϕ)⟩

lemma latOmegaCLM_comm_latConj (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ϕ : LatSpace Λ L) :
    latOmegaCLM Λ L ((latConj Λ hL).toEquiv ϕ) = (latConj Λ hL).toEquiv (latOmegaCLM Λ L ϕ) := by
  apply latSpace_ext; intro n μ
  change (‖latMom L n.1‖ : ℂ) * vecCConj 3 (ϕ.ofLp ⟨-n.1, _⟩).1 μ =
    vecCConj 3 ((‖latMom L (-n.1)‖ : ℂ) • (ϕ.ofLp ⟨-n.1, _⟩).1) μ
  rw [norm_latMom_neg, map_smulₛₗ, Complex.conj_ofReal]; rfl

/-- Lattice momentum component `k_{L,μ}(n) = κ_L(n)_μ` as a bounded self-adjoint operator. -/
def latMomCLM (Λ : ℝ) (L : ℕ) (μ : Fin 3) : LatSpace Λ L →L[ℂ] LatSpace Λ L :=
  latDiagCLM Λ L fun n => (latMom L n.1 μ : ℂ)

lemma latMomCLM_isSelfAdjoint (Λ : ℝ) (L : ℕ) (μ : Fin 3) : IsSelfAdjoint (latMomCLM Λ L μ) :=
  latDiagCLM_isSelfAdjoint_of_real Λ L fun n => latMom L n.1 μ

lemma norm_latMomCLM_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3) :
    ‖latMomCLM Λ L μ‖ ≤ Λ := by
  refine norm_latDiagCLM_le Λ L _ hΛ fun n => ?_
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (latMom L n.1) μ).trans ((mem_latModes_iff hL).mp n.2).2

/-- Lattice momentum operator `k_{L,μ}` packaged as a `SelfAdjointOperator (LatSpace Λ L)`. -/
def latMomOp (Λ : ℝ) (L : ℕ) (μ : Fin 3) : SelfAdjointOperator (LatSpace Λ L) :=
  SelfAdjointOperator.ofCLM (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ)

/-- Lattice shift unitary `(U_L(z) ϕ)(n) = exp(-i z · κ_L(n)) ϕ(n)`. -/
def latShiftU (Λ : ℝ) (L : ℕ) (z : Fin 3 → ℝ) : LatSpace Λ L ≃ₗᵢ[ℂ] LatSpace Λ L :=
  let fwd : LatSpace Λ L → LatSpace Λ L := fun ϕ =>
    WithLp.toLp 2 fun n =>
      Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ)) • ϕ.ofLp n
  let bwd : LatSpace Λ L → LatSpace Λ L := fun ϕ =>
    WithLp.toLp 2 fun n =>
      Complex.exp (Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ)) • ϕ.ofLp n
  { toFun := fwd
    invFun := bwd
    left_inv := fun ϕ => by
      apply latSpace_ext; intro n μ
      change Complex.exp (Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν)) *
          (Complex.exp (-Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν)) * (ϕ.ofLp n).1 μ) =
        (ϕ.ofLp n).1 μ
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν) +
          -Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    right_inv := fun ϕ => by
      apply latSpace_ext; intro n μ
      change Complex.exp (-Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν)) *
          (Complex.exp (Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν)) * (ϕ.ofLp n).1 μ) =
        (ϕ.ofLp n).1 μ
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν) +
          Complex.I * ↑(∑ ν, z ν * latMom L n.1 ν) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    map_add' := fun ϕ₁ ϕ₂ => by
      apply latSpace_ext; intro n μ
      change Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) *
          ((ϕ₁.ofLp n).1 μ + (ϕ₂.ofLp n).1 μ) =
        Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) * (ϕ₁.ofLp n).1 μ +
        Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) * (ϕ₂.ofLp n).1 μ
      ring
    map_smul' := fun c ϕ => by
      apply latSpace_ext; intro n μ
      change Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) *
          (c * (ϕ.ofLp n).1 μ) =
        c * (Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) * (ϕ.ofLp n).1 μ)
      ring
    norm_map' := fun ϕ => by
      have hsq : ‖fwd ϕ‖ ^ 2 = ‖ϕ‖ ^ 2 := by
        rw [latSpace_norm_sq, latSpace_norm_sq]
        refine Finset.sum_congr rfl fun n _ => ?_
        change ‖Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ)) •
            ϕ.ofLp n‖ ^ 2 = ‖ϕ.ofLp n‖ ^ 2
        rw [norm_smul]
        have h1 : ‖Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ) =
              ((-(∑ μ : Fin 3, z μ * latMom L n.1 μ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, one_mul]
      change ‖fwd ϕ‖ = ‖ϕ‖
      nlinarith [norm_nonneg (fwd ϕ), norm_nonneg ϕ] }

@[simp]
lemma latShiftU_apply (Λ : ℝ) (L : ℕ) (z : Fin 3 → ℝ) (ϕ : LatSpace Λ L) (n : latModes Λ L) :
    (latShiftU Λ L z ϕ).ofLp n =
      Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ)) • ϕ.ofLp n := rfl

lemma latShiftU_zero (Λ : ℝ) (L : ℕ) :
    latShiftU Λ L 0 = LinearIsometryEquiv.refl ℂ (LatSpace Λ L) := by
  ext ϕ
  apply latSpace_ext; intro n μ
  change Complex.exp (-Complex.I * ((∑ ν : Fin 3, (0 : Fin 3 → ℝ) ν * latMom L n.1 ν : ℝ) : ℂ)) *
      (ϕ.ofLp n).1 μ = (ϕ.ofLp n).1 μ
  simp

lemma latShiftU_add (Λ : ℝ) (L : ℕ) (z₁ z₂ : Fin 3 → ℝ) (ϕ : LatSpace Λ L) :
    latShiftU Λ L (z₁ + z₂) ϕ = latShiftU Λ L z₁ (latShiftU Λ L z₂ ϕ) := by
  apply latSpace_ext; intro n μ
  change Complex.exp (-Complex.I * ((∑ ν : Fin 3, (z₁ + z₂) ν * latMom L n.1 ν : ℝ) : ℂ)) *
      (ϕ.ofLp n).1 μ =
    Complex.exp (-Complex.I * ((∑ ν : Fin 3, z₁ ν * latMom L n.1 ν : ℝ) : ℂ)) *
      (Complex.exp (-Complex.I * ((∑ ν : Fin 3, z₂ ν * latMom L n.1 ν : ℝ) : ℂ)) *
        (ϕ.ofLp n).1 μ)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

lemma latShiftU_continuous (Λ : ℝ) (L : ℕ) (ϕ : LatSpace Λ L) :
    Continuous (fun z : Fin 3 → ℝ => latShiftU Λ L z ϕ) := by
  change Continuous (fun z : Fin 3 → ℝ =>
    (WithLp.toLp 2 fun n : latModes Λ L =>
      Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ)) • ϕ.ofLp n :
      PiLp 2 fun n : latModes Λ L => LatFiber L n.1))
  refine (PiLp.continuous_toLp 2 (fun n : latModes Λ L => LatFiber L n.1)).comp
    (continuous_pi fun n => ?_)
  have hscalar : Continuous (fun z : Fin 3 → ℝ =>
      Complex.exp (-Complex.I * ((∑ μ : Fin 3, z μ * latMom L n.1 μ : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun μ _ => (continuous_apply μ).mul continuous_const)))
  exact hscalar.smul continuous_const

lemma latShiftU_comm_latConj (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : Fin 3 → ℝ) (ϕ : LatSpace Λ L) :
    latShiftU Λ L z ((latConj Λ hL).toEquiv ϕ) = (latConj Λ hL).toEquiv (latShiftU Λ L z ϕ) := by
  apply latSpace_ext; intro n μ
  change Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) *
      vecCConj 3 (ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).1 μ =
    vecCConj 3 (Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L (-n.1) ν : ℝ) : ℂ)) •
      (ϕ.ofLp ⟨-n.1, neg_mem_latModes hL n.2⟩).1) μ
  rw [map_smulₛₗ, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  congr 1
  have hsum : (∑ ν : Fin 3, z ν * latMom L (-n.1) ν) = -(∑ ν : Fin 3, z ν * latMom L n.1 ν) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [latMom_neg, PiLp.neg_apply, mul_neg]
  rw [hsum, Complex.ofReal_neg]; ring

/-- Lattice transverse coupling vector `u_{L,μ}(n) = (2 ‖κ_L(n)‖ L³)^{-1/2} P_⊥(κ_L(n)) e_μ`. -/
def latCouplingVec (Λ : ℝ) (L : ℕ) (μ : Fin 3) : LatSpace Λ L :=
  WithLp.toLp 2 fun n : latModes Λ L =>
    (⟨(((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ)),
      by
        change ∑ ν : Fin 3, (latMom L n.1 ν : ℂ) * _ = 0
        have hproj : vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ)) =
            transverseProjC (latMom L n.1) (vecToComplex 3 (stdBasis μ)) :=
          vecToComplex_transverseProj (latMom L n.1) (stdBasis μ)
        rw [hproj]
        have hortho := transverseProjC_ortho (latMom L n.1) (vecToComplex 3 (stdBasis μ))
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hpull : ∀ ν : Fin 3,
            (latMom L n.1 ν : ℂ) *
              ((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                transverseProjC (latMom L n.1) (vecToComplex 3 (stdBasis μ)) ν) =
            (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((latMom L n.1 ν : ℂ) *
                transverseProjC (latMom L n.1) (vecToComplex 3 (stdBasis μ)) ν) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, hortho, mul_zero]⟩ : LatFiber L n.1)

lemma latCouplingVec_isReal (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3) :
    (latConj Λ hL).IsReal (latCouplingVec Λ L μ) := by
  change (latConj Λ hL).toEquiv (latCouplingVec Λ L μ) = latCouplingVec Λ L μ
  apply latSpace_ext; intro n ν
  change vecCConj 3 ((((2 * ‖latMom L (-n.1)‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      vecToComplex 3 (transverseProj (latMom L (-n.1)) (stdBasis μ))) ν =
    ((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      vecToComplex 3 (transverseProj (latMom L n.1) (stdBasis μ))) ν
  have htp : transverseProj (latMom L (-n.1)) (stdBasis μ) =
      transverseProj (latMom L n.1) (stdBasis μ) := by
    rw [latMom_neg]
    simpa using transverseProj_scale (by norm_num : (-1 : ℝ) ≠ 0) (latMom L n.1) (stdBasis μ)
  rw [norm_latMom_neg, htp, map_smulₛₗ, Complex.conj_ofReal]
  change (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      starRingEnd ℂ ((transverseProj (latMom L n.1) (stdBasis μ) ν : ℝ) : ℂ) =
    (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((transverseProj (latMom L n.1) (stdBasis μ) ν : ℝ) : ℂ)
  rw [Complex.conj_ofReal]

/-- Exact lattice Coulomb gauge: `∑_μ k_{L,μ} u_{L,μ} = 0`. -/
lemma latCouplingVec_coulomb (Λ : ℝ) (L : ℕ) :
    ∑ μ : Fin 3, latMomCLM Λ L μ (latCouplingVec Λ L μ) = 0 := by
  apply latSpace_ext; intro n ν
  rw [latSpace_sum_ofLp]
  change ∑ μ : Fin 3, (latMom L n.1 μ : ℂ) *
      ((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (transverseProj (latMom L n.1) (stdBasis μ) ν : ℂ)) = 0
  have hpull : ∀ μ : Fin 3,
      (latMom L n.1 μ : ℂ) *
        ((((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (transverseProj (latMom L n.1) (stdBasis μ) ν : ℂ)) =
      (((2 * ‖latMom L n.1‖ * (L : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((latMom L n.1 μ * transverseProj (latMom L n.1) (stdBasis μ) ν : ℝ) : ℂ) := fun _ => by
    push_cast; ring
  simp_rw [hpull, ← Finset.mul_sum, ← Complex.ofReal_sum]
  suffices hreal : ∑ μ : Fin 3, latMom L n.1 μ * transverseProj (latMom L n.1) (stdBasis μ) ν = 0 by
    rw [hreal, Complex.ofReal_zero, mul_zero]
  have hsym : ∀ μ : Fin 3,
      transverseProj (latMom L n.1) (stdBasis μ) ν =
        transverseProj (latMom L n.1) (stdBasis ν) μ := fun μ => by
    have h1 := inner_transverseProj_symm (latMom L n.1) (stdBasis ν) (stdBasis μ)
    simpa [PiLp.inner_apply, stdBasis] using h1
  simp_rw [hsym]
  have hortho := inner_left_transverseProj (latMom L n.1) (stdBasis ν)
  simpa [PiLp.inner_apply, mul_comm] using hortho

/-- `ChernoffFiberData` for the finite-mode lattice Pauli–Fierz model (`c = 1 / m`). -/
def latChernoffData (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ChernoffFiberData 3 (LatSpace Λ L) where
  c := 1 / m
  hc := by positivity
  e := e
  ω := latOmegaOp Λ L
  hω_nonneg := latOmegaOp_isSemiboundedBelow_zero Λ hL
  shiftU := latShiftU Λ L
  shiftU_zero := latShiftU_zero Λ L
  shiftU_add := latShiftU_add Λ L
  shiftU_continuous := latShiftU_continuous Λ L
  u := latCouplingVec Λ L

/-- `RealChernoffData` for `latChernoffData` with respect to `latConj`. -/
theorem latRealChernoffData (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    RealChernoffData (latChernoffData Λ hm e hL) (latConj Λ hL) where
  ω_dom_conj := fun _ _ => trivial
  ω_comm_conj := fun x => latOmegaCLM_comm_latConj Λ hL x.1
  shiftU_comm_conj := fun z x => latShiftU_comm_latConj Λ hL z x
  u_real := fun μ => latCouplingVec_isReal Λ hL μ

private lemma norm_cexp_neg_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have h1 : Complex.exp (-Complex.I * (t : ℂ)) - 1 =
      ∫ s in (0 : ℝ)..t, (-Complex.I) * Complex.exp (-Complex.I * (s : ℂ)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ)))
          ((-Complex.I) * Complex.exp (-Complex.I * (s : ℂ))) s := fun s _ => by
      have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ)) (-Complex.I) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
      simpa [mul_comm] using hlin.cexp
    have hint : IntervalIntegrable
        (fun s : ℝ => (-Complex.I) * Complex.exp (-Complex.I * (s : ℂ))) volume 0 t :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hftc.symm
  rw [h1]
  have hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖(-Complex.I) * Complex.exp (-Complex.I * (s : ℂ))‖ ≤ 1 := fun s _ => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have heq : -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm

private lemma norm_cexp_neg_I_lin_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - 1 - (-Complex.I * (t : ℂ))‖ ≤ t ^ 2 := by
  have hftc : Complex.exp (-Complex.I * (t : ℂ)) - 1 - (-Complex.I * (t : ℂ)) =
      ∫ s in (0 : ℝ)..t, (-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) - 1 - (-Complex.I * (x : ℂ)))
          ((-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1)) s := fun s _ => by
      have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (x : ℂ)) (-Complex.I) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
      have h1 := ((hlin.cexp.sub (hasDerivAt_const s (1 : ℂ))).sub hlin)
      convert h1 using 1; ring
    have hint : IntervalIntegrable
        (fun s : ℝ => (-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1)) volume 0 t :=
      (continuous_const.mul ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const)).intervalIntegrable 0 t
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖(-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1)‖ ≤ |t| := fun s hs => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_cexp_neg_I_sub_one_le s).trans ?_
    rw [Set.uIoc] at hs
    rcases le_total 0 t with ht | ht
    · rw [min_eq_left ht, max_eq_right ht] at hs
      rw [abs_of_pos hs.1, abs_of_nonneg ht]; exact hs.2
    · rw [min_eq_right ht, max_eq_left ht] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [sq, sq_abs] using hle

private lemma norm_cexp_neg_I_quad_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - 1 - (-Complex.I * (t : ℂ)) -
      (-(t : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 := by
  have hftc2 : Complex.exp (-Complex.I * (t : ℂ)) - 1 - (-Complex.I * (t : ℂ)) - (-(t : ℂ) ^ 2 / 2) =
      ∫ s in (0 : ℝ)..t, (-Complex.I) *
        (Complex.exp (-Complex.I * (s : ℂ)) - 1 - (-Complex.I * (s : ℂ))) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt
          (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) - 1 - (-Complex.I * (x : ℂ)) -
            (-(x : ℂ) ^ 2 / 2))
          ((-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1 - (-Complex.I * (s : ℂ)))) s :=
      fun s _ => by
        have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (x : ℂ)) (-Complex.I) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
        have hsq_raw : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ 2) / 2) (-(2 * (s : ℂ) * 1) / 2) s := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).neg.div_const (2 : ℂ))
        have hsq : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ 2) / 2) (-(s : ℂ)) s := by
          convert hsq_raw using 1; ring
        have htot := ((hlin.cexp.sub (hasDerivAt_const s (1 : ℂ))).sub hlin).sub hsq
        convert htot using 1
        linear_combination -(s : ℂ) * Complex.I_mul_I
    have hint : IntervalIntegrable
        (fun s : ℝ => (-Complex.I) *
          (Complex.exp (-Complex.I * (s : ℂ)) - 1 - (-Complex.I * (s : ℂ)))) volume 0 t :=
      (continuous_const.mul (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).sub
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [hftc2]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖(-Complex.I) * (Complex.exp (-Complex.I * (s : ℂ)) - 1 - (-Complex.I * (s : ℂ)))‖ ≤ t ^ 2 :=
    fun s hs => by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_cexp_neg_I_lin_le s).trans ?_
      rw [Set.uIoc] at hs
      rw [← sq_abs s, ← sq_abs t]
      refine sq_le_sq' (by linarith [abs_nonneg s, abs_nonneg t]) ?_
      rcases le_total 0 t with ht | ht
      · rw [min_eq_left ht, max_eq_right ht] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg ht]; exact hs.2
      · rw [min_eq_right ht, max_eq_left ht] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [pow_succ, sq_abs, mul_comm] using hle

/-- `HasChernoffCouplingDeriv` for `latChernoffData` (`ku ν μ = k_{L,ν} u_{L,μ}`). -/
def latHasChernoffCouplingDeriv {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) :
    ChernoffFiberData.HasChernoffCouplingDeriv (latChernoffData Λ hm e hL) where
  ku := fun ν μ => latMomCLM Λ L ν (latCouplingVec Λ L μ)
  L_u := 3 * Λ * ((Finset.univ.sup fun μ : Fin 3 => ‖latCouplingVec Λ L μ‖₊ : ℝ≥0) : ℝ)
  hL_u_nonneg := by positivity
  shiftU_u_lip := fun μ z => by
    set Umax : ℝ := ((Finset.univ.sup fun ν : Fin 3 => ‖latCouplingVec Λ L ν‖₊ : ℝ≥0) : ℝ)
    have hU_le : ‖latCouplingVec Λ L μ‖ ≤ Umax := by
      exact_mod_cast (Finset.le_sup (f := fun ν : Fin 3 => ‖latCouplingVec Λ L ν‖₊)
        (Finset.mem_univ μ))
    have hdot_le : ∀ n : latModes Λ L,
        |∑ ν : Fin 3, z ν * latMom L n.1 ν| ≤ 3 * Λ * ‖z‖ := fun n => by
      have hn : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
      calc |∑ ν : Fin 3, z ν * latMom L n.1 ν|
          ≤ ∑ ν : Fin 3, |z ν * latMom L n.1 ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ν : Fin 3, ‖z‖ * Λ := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm z ν)
              ((PiLp.norm_apply_le (latMom L n.1) ν).trans hn) (abs_nonneg _) (norm_nonneg z)
        _ = 3 * Λ * ‖z‖ := by simp; ring
    have hsq : ‖latShiftU Λ L z (latCouplingVec Λ L μ) - latCouplingVec Λ L μ‖ ^ 2 ≤
        (3 * Λ * ‖z‖ * ‖latCouplingVec Λ L μ‖) ^ 2 := by
      rw [latSpace_norm_sq, mul_pow, latSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      change ‖Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) •
          (latCouplingVec Λ L μ).ofLp n - (latCouplingVec Λ L μ).ofLp n‖ ^ 2 ≤ _
      have hsub : Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) •
            (latCouplingVec Λ L μ).ofLp n - (latCouplingVec Λ L μ).ofLp n =
          (Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) - 1) •
            (latCouplingVec Λ L μ).ofLp n := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 := (norm_cexp_neg_I_sub_one_le _).trans (hdot_le n)
      exact sq_le_sq' (by linarith [norm_nonneg (Complex.exp (-Complex.I * ((∑ ν : Fin 3, z ν * latMom L n.1 ν : ℝ) : ℂ)) - 1)]) h1
    have hlin : ‖latShiftU Λ L z (latCouplingVec Λ L μ) - latCouplingVec Λ L μ‖ ≤
        3 * Λ * ‖z‖ * ‖latCouplingVec Λ L μ‖ := by
      nlinarith [norm_nonneg (latShiftU Λ L z (latCouplingVec Λ L μ) - latCouplingVec Λ L μ),
        mul_nonneg (by positivity : 0 ≤ 3 * Λ * ‖z‖) (norm_nonneg (latCouplingVec Λ L μ))]
    change ‖latShiftU Λ L z (latCouplingVec Λ L μ) - latCouplingVec Λ L μ‖ ≤ _
    calc ‖latShiftU Λ L z (latCouplingVec Λ L μ) - latCouplingVec Λ L μ‖
        ≤ 3 * Λ * ‖z‖ * ‖latCouplingVec Λ L μ‖ := hlin
      _ ≤ 3 * Λ * ‖z‖ * Umax := by gcongr
      _ = 3 * Λ * Umax * ‖z‖ := by ring
  shiftU_u_deriv := fun μ w => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun s : ℝ => (3 * Λ * ‖w‖) ^ 2 * ‖latCouplingVec Λ L μ‖ * |s|)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul (continuous_abs.tendsto (0 : ℝ))).mono_left
        nhdsWithin_le_nhds)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ 0 := hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdot_le : ∀ n : latModes Λ L,
        |∑ ν : Fin 3, w ν * latMom L n.1 ν| ≤ 3 * Λ * ‖w‖ := fun n => by
      have hn : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
      calc |∑ ν : Fin 3, w ν * latMom L n.1 ν|
          ≤ ∑ ν : Fin 3, |w ν * latMom L n.1 ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ν : Fin 3, ‖w‖ * Λ := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm w ν)
              ((PiLp.norm_apply_le (latMom L n.1) ν).trans hn) (abs_nonneg _) (norm_nonneg w)
        _ = 3 * Λ * ‖w‖ := by simp; ring
    have hsq : ‖s⁻¹ • (latShiftU Λ L (s • w) (latCouplingVec Λ L μ) - latCouplingVec Λ L μ) -
        (-Complex.I • ∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ))‖ ^ 2 ≤
        ((3 * Λ * ‖w‖) ^ 2 * |s| * ‖latCouplingVec Λ L μ‖) ^ 2 := by
      rw [latSpace_norm_sq, mul_pow, latSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      set θ : ℝ := ∑ ν : Fin 3, w ν * latMom L n.1 ν
      have hcoord :
          (s⁻¹ • (latShiftU Λ L (s • w) (latCouplingVec Λ L μ) - latCouplingVec Λ L μ) -
            (-Complex.I • ∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ))).ofLp n =
          ((s⁻¹ : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
            (-Complex.I * ((s * θ : ℝ) : ℂ)))) • (latCouplingVec Λ L μ).ofLp n := by
        apply Subtype.ext; ext ρ
        have hsum_ofLp : ((∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ)).ofLp n).1 ρ =
            ∑ ν : Fin 3, (w ν : ℂ) * ((latMom L n.1 ν : ℂ) * ((latCouplingVec Λ L μ).ofLp n).1 ρ) := by
          rw [latSpace_sum_ofLp]; rfl
        change ((s⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((∑ ν : Fin 3, (s * w ν) * latMom L n.1 ν : ℝ) : ℂ)) *
            ((latCouplingVec Λ L μ).ofLp n).1 ρ - ((latCouplingVec Λ L μ).ofLp n).1 ρ) -
            (-Complex.I) * ((∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ)).ofLp n).1 ρ =
          ((s⁻¹ : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
            (-Complex.I * ((s * θ : ℝ) : ℂ)))) * ((latCouplingVec Λ L μ).ofLp n).1 ρ
        rw [hsum_ofLp]
        have hsθ : (∑ ν : Fin 3, (s * w ν) * latMom L n.1 ν) = s * θ := by
          dsimp only [θ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hsθ]
        have hsum_c : (∑ ν : Fin 3, (w ν : ℂ) * ((latMom L n.1 ν : ℂ) * ((latCouplingVec Λ L μ).ofLp n).1 ρ)) =
            (θ : ℂ) * ((latCouplingVec Λ L μ).ofLp n).1 ρ := by
          dsimp only [θ]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
        rw [hsum_c]
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
        push_cast; field_simp [hsc]
      rw [hcoord, norm_smul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnorm_sc : ‖(s⁻¹ : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
          (-Complex.I * ((s * θ : ℝ) : ℂ)))‖ ≤ (3 * Λ * ‖w‖) ^ 2 * |s| := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        calc |s|⁻¹ * ‖Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
                (-Complex.I * ((s * θ : ℝ) : ℂ))‖
            ≤ |s|⁻¹ * (s * θ) ^ 2 := mul_le_mul_of_nonneg_left (norm_cexp_neg_I_lin_le _) (by positivity)
          _ = θ ^ 2 * |s| := by
              rw [mul_pow, ← sq_abs s]
              have hs_abs : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
              field_simp [hs_abs]
          _ ≤ (3 * Λ * ‖w‖) ^ 2 * |s| := by
              rw [← sq_abs θ]
              gcongr
              exact hdot_le n
      exact sq_le_sq' (by linarith [norm_nonneg ((s⁻¹ : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 - (-Complex.I * ((s * θ : ℝ) : ℂ))))]) hnorm_sc
    have hlin : ‖s⁻¹ • (latShiftU Λ L (s • w) (latCouplingVec Λ L μ) - latCouplingVec Λ L μ) -
        (-Complex.I • ∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ))‖ ≤
        (3 * Λ * ‖w‖) ^ 2 * |s| * ‖latCouplingVec Λ L μ‖ := by
      nlinarith [norm_nonneg (s⁻¹ • (latShiftU Λ L (s • w) (latCouplingVec Λ L μ) - latCouplingVec Λ L μ) -
        (-Complex.I • ∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ))),
        mul_nonneg (by positivity : 0 ≤ (3 * Λ * ‖w‖) ^ 2 * |s|) (norm_nonneg (latCouplingVec Λ L μ))]
    change ‖s⁻¹ • (latShiftU Λ L (s • w) (latCouplingVec Λ L μ) - latCouplingVec Λ L μ) -
        (-Complex.I • ∑ ν : Fin 3, (w ν : ℂ) • latMomCLM Λ L ν (latCouplingVec Λ L μ))‖ ≤ _
    linarith

/-- Every vector `h : LatSpace Λ L` is a `SmoothChernoffVec` for `latChernoffData`. -/
def latSmoothChernoffVec {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (h : LatSpace Λ L) :
    ChernoffFiberData.SmoothChernoffVec (latChernoffData Λ hm e hL)
      (latHasChernoffCouplingDeriv hΛ hm e hL) h where
  hω := trivial
  kh := fun μ => latMomCLM Λ L μ h
  k2h := fun μ ν => latMomCLM Λ L μ (latMomCLM Λ L ν h)
  C2_h := (3 * Λ) ^ 2 * ‖h‖
  hC2_h_nonneg := by positivity
  shiftU_h_quad := fun z => by
    have hdot_le : ∀ n : latModes Λ L,
        |∑ ν : Fin 3, z ν * latMom L n.1 ν| ≤ 3 * Λ * ‖z‖ := fun n => by
      have hn : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
      calc |∑ ν : Fin 3, z ν * latMom L n.1 ν|
          ≤ ∑ ν : Fin 3, |z ν * latMom L n.1 ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ν : Fin 3, ‖z‖ * Λ := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm z ν)
              ((PiLp.norm_apply_le (latMom L n.1) ν).trans hn) (abs_nonneg _) (norm_nonneg z)
        _ = 3 * Λ * ‖z‖ := by simp; ring
    have hsq : ‖latShiftU Λ L z h - h +
          Complex.I • ∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h‖ ^ 2 ≤
        ((3 * Λ) ^ 2 * ‖h‖ * ‖z‖ ^ 2) ^ 2 := by
      rw [latSpace_norm_sq, show ((3 * Λ) ^ 2 * ‖h‖ * ‖z‖ ^ 2) ^ 2 =
        ((3 * Λ * ‖z‖) ^ 2) ^ 2 * ‖h‖ ^ 2 by ring, latSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      set θ : ℝ := ∑ ν : Fin 3, z ν * latMom L n.1 ν
      have hcoord :
          (latShiftU Λ L z h - h +
            Complex.I • ∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h).ofLp n =
          (Complex.exp (-Complex.I * (θ : ℂ)) - 1 - (-Complex.I * (θ : ℂ))) • h.ofLp n := by
        apply Subtype.ext; ext ρ
        have h1_ofLp : ((∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h).ofLp n).1 ρ =
            ∑ μ : Fin 3, (z μ : ℂ) * ((latMom L n.1 μ : ℂ) * (h.ofLp n).1 ρ) := by
          rw [latSpace_sum_ofLp]; rfl
        change Complex.exp (-Complex.I * (θ : ℂ)) * (h.ofLp n).1 ρ - (h.ofLp n).1 ρ +
            Complex.I * ((∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h).ofLp n).1 ρ =
          (Complex.exp (-Complex.I * (θ : ℂ)) - 1 - (-Complex.I * (θ : ℂ))) * (h.ofLp n).1 ρ
        rw [h1_ofLp]
        have h1 : (∑ μ : Fin 3, (z μ : ℂ) * ((latMom L n.1 μ : ℂ) * (h.ofLp n).1 ρ)) =
            (θ : ℂ) * (h.ofLp n).1 ρ := by
          dsimp only [θ]; rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by push_cast; ring
        rw [h1]; ring
      rw [hcoord, norm_smul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1 - (-Complex.I * (θ : ℂ))‖ ≤
          (3 * Λ * ‖z‖) ^ 2 :=
        (norm_cexp_neg_I_lin_le θ).trans (by
          rw [← sq_abs θ]
          exact sq_le_sq' (by linarith [abs_nonneg θ, hdot_le n]) (hdot_le n))
      exact sq_le_sq' (by linarith [norm_nonneg (Complex.exp (-Complex.I * (θ : ℂ)) - 1 - (-Complex.I * (θ : ℂ)))]) h1
    change ‖latShiftU Λ L z h - h + Complex.I • ∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h‖ ≤ _
    nlinarith [norm_nonneg (latShiftU Λ L z h - h + Complex.I • ∑ μ : Fin 3, (z μ : ℂ) • latMomCLM Λ L μ h),
      show 0 ≤ (3 * Λ) ^ 2 * ‖h‖ * ‖z‖ ^ 2 by positivity]
  shiftU_h_deriv2 := fun w => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun s : ℝ => (3 * Λ * ‖w‖) ^ 3 * ‖h‖ * |s|)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul (continuous_abs.tendsto (0 : ℝ))).mono_left
        nhdsWithin_le_nhds)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ 0 := hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdot_le : ∀ n : latModes Λ L,
        |∑ ν : Fin 3, w ν * latMom L n.1 ν| ≤ 3 * Λ * ‖w‖ := fun n => by
      have hn : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
      calc |∑ ν : Fin 3, w ν * latMom L n.1 ν|
          ≤ ∑ ν : Fin 3, |w ν * latMom L n.1 ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ν : Fin 3, ‖w‖ * Λ := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm w ν)
              ((PiLp.norm_apply_le (latMom L n.1) ν).trans hn) (abs_nonneg _) (norm_nonneg w)
        _ = 3 * Λ * ‖w‖ := by simp; ring
    have hsq : ‖(s ^ 2)⁻¹ • (latShiftU Λ L (s • w) h - h +
            Complex.I • ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h) -
          (-(2⁻¹ : ℂ) • ∑ μ : Fin 3, ∑ ν : Fin 3,
            ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h))‖ ^ 2 ≤
        ((3 * Λ * ‖w‖) ^ 3 * |s| * ‖h‖) ^ 2 := by
      rw [latSpace_norm_sq, mul_pow, latSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      set θ : ℝ := ∑ ν : Fin 3, w ν * latMom L n.1 ν
      have hcoord :
          ((s ^ 2)⁻¹ • (latShiftU Λ L (s • w) h - h +
              Complex.I • ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h) -
            (-(2⁻¹ : ℂ) • ∑ μ : Fin 3, ∑ ν : Fin 3,
              ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h))).ofLp n =
          ((((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
            (-Complex.I * ((s * θ : ℝ) : ℂ)) - (-((s * θ : ℝ) : ℂ) ^ 2 / 2))) • h.ofLp n := by
        apply Subtype.ext; ext ρ
        have h1_ofLp : ((∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h).ofLp n).1 ρ =
            ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) * ((latMom L n.1 μ : ℂ) * (h.ofLp n).1 ρ) := by
          rw [latSpace_sum_ofLp]; rfl
        have h2_ofLp : ((∑ μ : Fin 3, ∑ ν : Fin 3,
              ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h)).ofLp n).1 ρ =
            ∑ μ : Fin 3, ∑ ν : Fin 3,
              ((w μ * w ν : ℝ) : ℂ) * ((latMom L n.1 μ : ℂ) * ((latMom L n.1 ν : ℂ) * (h.ofLp n).1 ρ)) := by
          rw [latSpace_sum_ofLp]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [latSpace_sum_ofLp]; rfl
        have hsθ : (∑ ν : Fin 3, (s * w ν) * latMom L n.1 ν) = s * θ := by
          dsimp only [θ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
        change (((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((∑ ν : Fin 3, (s * w ν) * latMom L n.1 ν : ℝ) : ℂ)) *
            (h.ofLp n).1 ρ - (h.ofLp n).1 ρ +
            Complex.I * ((∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h).ofLp n).1 ρ) -
            (-(2⁻¹ : ℂ)) * ((∑ μ : Fin 3, ∑ ν : Fin 3,
              ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h)).ofLp n).1 ρ =
          ((((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
            (-Complex.I * ((s * θ : ℝ) : ℂ)) - (-((s * θ : ℝ) : ℂ) ^ 2 / 2))) * (h.ofLp n).1 ρ
        rw [hsθ, h1_ofLp, h2_ofLp]
        have h1 : (∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) * ((latMom L n.1 μ : ℂ) * (h.ofLp n).1 ρ)) =
            ((s * θ : ℝ) : ℂ) * (h.ofLp n).1 ρ := by
          dsimp only [θ]; rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by push_cast; ring
        have h2 : (∑ μ : Fin 3, ∑ ν : Fin 3,
            ((w μ * w ν : ℝ) : ℂ) * ((latMom L n.1 μ : ℂ) * ((latMom L n.1 ν : ℂ) * (h.ofLp n).1 ρ))) =
            (θ : ℂ) ^ 2 * (h.ofLp n).1 ρ := by
          dsimp only [θ]
          rw [Complex.ofReal_sum, sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
        rw [h1, h2]
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
        push_cast; field_simp [hsc]; ring
      rw [hcoord, norm_smul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnorm_sc : ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
          (-Complex.I * ((s * θ : ℝ) : ℂ)) - (-((s * θ : ℝ) : ℂ) ^ 2 / 2))‖ ≤
          (3 * Λ * ‖w‖) ^ 3 * |s| := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (s ^ 2)⁻¹)]
        calc (s ^ 2)⁻¹ * ‖Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 -
                (-Complex.I * ((s * θ : ℝ) : ℂ)) - (-((s * θ : ℝ) : ℂ) ^ 2 / 2)‖
            ≤ (s ^ 2)⁻¹ * |s * θ| ^ 3 :=
              mul_le_mul_of_nonneg_left (norm_cexp_neg_I_quad_le _) (by positivity)
          _ = |θ| ^ 3 * |s| := by
              rw [abs_mul, mul_pow, ← sq_abs s]
              have hs_abs : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
              field_simp [hs_abs]
          _ ≤ (3 * Λ * ‖w‖) ^ 3 * |s| := by
              gcongr; exact hdot_le n
      exact sq_le_sq' (by linarith [norm_nonneg ((((s ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) - 1 - (-Complex.I * ((s * θ : ℝ) : ℂ)) - (-((s * θ : ℝ) : ℂ) ^ 2 / 2)))]) hnorm_sc
    have hlin : ‖(s ^ 2)⁻¹ • (latShiftU Λ L (s • w) h - h +
            Complex.I • ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h) -
          (-(2⁻¹ : ℂ) • ∑ μ : Fin 3, ∑ ν : Fin 3,
            ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h))‖ ≤
        (3 * Λ * ‖w‖) ^ 3 * |s| * ‖h‖ := by
      nlinarith [norm_nonneg ((s ^ 2)⁻¹ • (latShiftU Λ L (s • w) h - h +
          Complex.I • ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h) -
        (-(2⁻¹ : ℂ) • ∑ μ : Fin 3, ∑ ν : Fin 3,
          ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h))),
        mul_nonneg (by positivity : 0 ≤ (3 * Λ * ‖w‖) ^ 3 * |s|) (norm_nonneg h)]
    change ‖(s ^ 2)⁻¹ • (latShiftU Λ L (s • w) h - h +
            Complex.I • ∑ μ : Fin 3, ((s * w μ : ℝ) : ℂ) • latMomCLM Λ L μ h) -
          (-(2⁻¹ : ℂ) • ∑ μ : Fin 3, ∑ ν : Fin 3,
            ((w μ * w ν : ℝ) : ℂ) • latMomCLM Λ L μ (latMomCLM Λ L ν h))‖ ≤ _
    linarith
  k_sym := fun μ => by
    change ⟪latMomCLM Λ L μ (latCouplingVec Λ L μ), h⟫_ℂ =
      ⟪latCouplingVec Λ L μ, latMomCLM Λ L μ h⟫_ℂ
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (latMomCLM_isSelfAdjoint Λ L μ) _ _

end LatticeOnePhoton

/-! ### Section 3: Lattice Fiber Hamiltonian, Lattice Diamagnetic Inequality, and Exact Ground State -/

section LatticeHamiltonian

section FiniteDimFockHelpers

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- On a finite-dimensional 1-particle space `ℌ`, `symCore n ⊤ = ⊤` for every `n : ℕ`. -/
lemma symCore_top_eq_top_of_finiteDimensional [FiniteDimensional ℂ ℌ] (n : ℕ) :
    symCore n (⊤ : Submodule ℂ ℌ) = ⊤ := by
  have : FiniteDimensional ℂ (SymHilbert n ℌ) := finiteDimensional_symHilbert n
  have hclosed : IsClosed (symCore n (⊤ : Submodule ℂ ℌ) : Set (SymHilbert n ℌ)) :=
    Submodule.closed_of_finiteDimensional _
  have : CompleteSpace ↥(symCore n (⊤ : Submodule ℂ ℌ)) := hclosed.completeSpace_coe
  have : (symCore n (⊤ : Submodule ℂ ℌ)).HasOrthogonalProjection := inferInstance
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  have hzero : innerSL ℂ v = (0 : SymHilbert n ℌ →L[ℂ] ℂ) := by
    refine SymHilbert.ext_symTprod fun x => ?_
    change ⟪v, SymHilbert.symTprod x⟫_ℂ = 0
    have hx : SymHilbert.symTprod x ∈ symCore n (⊤ : Submodule ℂ ℌ) :=
      Submodule.subset_span ⟨x, fun _ => Submodule.mem_top, rfl⟩
    have h1 := (Submodule.mem_orthogonal (symCore n (⊤ : Submodule ℂ ℌ)) v).mp hv _ hx
    rw [← inner_conj_symm, h1, map_zero]
  have hvv : ⟪v, v⟫_ℂ = 0 := congrArg (fun L : SymHilbert n ℌ →L[ℂ] ℂ => L v) hzero
  exact inner_self_eq_zero.mp hvv

omit [CompleteSpace ℌ] in
/-- On a finite-dimensional 1-particle space `ℌ`, `finiteParticleCore ⊤ = finiteParticle ℌ`. -/
lemma finiteParticleCore_top_eq_finiteParticle [FiniteDimensional ℂ ℌ] :
    finiteParticleCore (⊤ : Submodule ℂ ℌ) = finiteParticle ℌ := by
  refine le_antisymm (finiteParticleCore_le_finiteParticle ⊤) ?_
  intro ψ hψ
  rw [mem_finiteParticleCore_iff]
  refine ⟨hψ, fun n => ?_⟩
  rw [symCore_top_eq_top_of_finiteDimensional n]
  exact Submodule.mem_top

omit [CompleteSpace ℌ] in
/-- Commuting bounded 1-particle operators induce commuting `dGammaSectorBounded` operators. -/
lemma dGammaSectorBounded_comm (n : ℕ) {A B : ℌ →L[ℂ] ℌ} (hAB : A.comp B = B.comp A) :
    (dGammaSectorBounded n A).comp (dGammaSectorBounded n B) =
      (dGammaSectorBounded n B).comp (dGammaSectorBounded n A) := by
  have hAB_pt : ∀ v : ℌ, A (B v) = B (A v) := fun v => congrArg (fun L => L v) hAB
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, dGammaSectorBounded_symTprod, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk
    congr 1; funext i
    by_cases hij : i = j
    · subst hij; simp [hAB_pt]
    · simp [hij]
  · congr 1; funext i
    by_cases hij : i = j
    · subst hij; simp [hjk]
    · by_cases hik : i = k
      · subst hik; simp [Ne.symm hjk]
      · simp [hij, hik]

omit [CompleteSpace ℌ] in
/-- `createSector` operators commute on symmetric tensors: `a*(u) a*(v) = a*(v) a*(u)`. -/
lemma createSector_comm (n : ℕ) (u v : ℌ) (w : SymHilbert n ℌ) :
    createSector (n + 1) u (createSector n v w) = createSector (n + 1) v (createSector n u w) := by
  suffices h : (createSector (n + 1) u).comp (createSector n v) =
      (createSector (n + 1) v).comp (createSector n u) from congrArg (fun L => L w) h
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, createSector_symTprod, map_smul, smul_smul]
  congr 1
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))
  have hperm := SymHilbert.symTprod_perm σ (Fin.cons u (Fin.cons v x))
  rw [← hperm]
  congr 1; funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [σ]
  · simp [σ]
  · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- For a bounded self-adjoint `B`, `dGamma (ofCLM B hB)` acts sector-wise by
`dGammaSectorBounded n B`. -/
lemma dGamma_ofCLM_apply (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B)
    (ψ : (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap.domain) (n : ℕ) :
    ((dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap ψ) n = dGammaSectorBounded n B (ψ.1 n) := by
  rw [dGamma_apply]
  have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ) => S.toPMap)
    (dGammaSector_ofCLM n B hB)
  have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
  exact @hfun (ψ.1 n) (ψ.2.1 n) trivial

lemma finiteParticle_le_dGamma_ofCLM (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) :
    finiteParticle ℌ ≤ (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap.domain := by
  intro ψ hψ
  rw [dGamma_mem_domain_iff]
  have hdom : ∀ n, ψ n ∈ (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).toPMap.domain := fun n => by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ) => S.toPMap.domain)
      (dGammaSector_ofCLM n B hB)
    rw [h]; trivial
  refine ⟨hdom, ?_⟩
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
  have hge : N ≤ n := by simpa [Finset.mem_range] using hn
  have h0 : (⟨ψ n, hdom n⟩ : (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).toPMap.domain) = 0 :=
    Subtype.ext (hN n hge)
  rw [h0, LinearPMap.map_zero, norm_zero, sq, mul_zero]

lemma dGamma_ofCLM_mem_finiteParticle (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap
      ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩ ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff_exists_bound] at hψ ⊢
  obtain ⟨N, hN⟩ := hψ
  refine ⟨N, fun n hn => ?_⟩
  rw [dGamma_ofCLM_apply, hN n hn, map_zero]

omit [CompleteSpace ℌ] in
lemma fieldOp_mem_finiteParticle (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    fieldOp f ⟨ψ, finiteParticle_le_createDomain f hψ⟩ ∈ finiteParticle ℌ := by
  change create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩ +
      annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩ ∈ finiteParticle ℌ
  exact Submodule.add_mem _ (create_mem_finiteParticle f hψ) (annihilate_mem_finiteParticle f hψ)

/-- Commutator `[dΓ(B), Φ(f)] = conjField (B f)` on `finiteParticle ℌ` for finite-dim `ℌ`. -/
lemma dGamma_ofCLM_comm_fieldOp_finiteParticle [FiniteDimensional ℂ ℌ]
    (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) (f : ℌ) {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticle ℌ) :
    (dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap
        ⟨fieldOp f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
          finiteParticle_le_dGamma_ofCLM B hB (fieldOp_mem_finiteParticle f hψ)⟩ -
      fieldOp f ⟨(dGamma (SelfAdjointOperator.ofCLM B hB)).toPMap
        ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩ =
      conjField (B f) ⟨ψ, finiteParticle_le_createDomain (B f) hψ⟩ := by
  let T := SelfAdjointOperator.ofCLM B hB
  have hψ_core : ψ ∈ finiteParticleCore T.toPMap.domain := by
    change ψ ∈ finiteParticleCore (⊤ : Submodule ℂ ℌ)
    rwa [finiteParticleCore_top_eq_finiteParticle]
  have hc := commutator_dGamma_create_finiteParticleCore T ⟨f, trivial⟩ hψ_core
  have ha := commutator_dGamma_annihilate_finiteParticleCore T ⟨f, trivial⟩ hψ_core
  have hadd1 : (⟨fieldOp f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (fieldOp_mem_finiteParticle f hψ)⟩ :
      (dGamma T).toPMap.domain) =
      ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_dGamma_ofCLM B hB (create_mem_finiteParticle f hψ)⟩ +
      ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_dGamma_ofCLM B hB (annihilate_mem_finiteParticle f hψ)⟩ :=
    Subtype.ext (fieldOp_apply f ⟨ψ, finiteParticle_le_createDomain f hψ⟩)
  change (dGamma T).toPMap ⟨fieldOp f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (fieldOp_mem_finiteParticle f hψ)⟩ -
    (create f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
      finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩ +
     annihilate f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
      finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩) =
    create (B f) ⟨ψ, finiteParticle_le_createDomain (B f) hψ⟩ -
      annihilate (B f) ⟨ψ, finiteParticle_le_createDomain (B f) hψ⟩
  rw [hadd1, (dGamma T).toPMap.map_add]
  have hsub : ((dGamma T).toPMap ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (create_mem_finiteParticle f hψ)⟩ +
      (dGamma T).toPMap ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (annihilate_mem_finiteParticle f hψ)⟩) -
      (create f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩ +
       annihilate f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩) =
      ((dGamma T).toPMap ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_dGamma_ofCLM B hB (create_mem_finiteParticle f hψ)⟩ -
       create f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩) +
      ((dGamma T).toPMap ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_dGamma_ofCLM B hB (annihilate_mem_finiteParticle f hψ)⟩ -
       annihilate f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩) := by abel
  rw [hsub]
  have h1 : (dGamma T).toPMap ⟨create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (create_mem_finiteParticle f hψ)⟩ -
      create f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩ =
      create (B f) ⟨ψ, finiteParticle_le_createDomain (B f) hψ⟩ := hc
  have h2 : (dGamma T).toPMap ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
      finiteParticle_le_dGamma_ofCLM B hB (annihilate_mem_finiteParticle f hψ)⟩ -
      annihilate f ⟨(dGamma T).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM B hB hψ⟩,
        finiteParticle_le_createDomain f (dGamma_ofCLM_mem_finiteParticle B hB hψ)⟩ =
      -annihilate (B f) ⟨ψ, finiteParticle_le_createDomain (B f) hψ⟩ := ha
  rw [h1, h2, sub_eq_add_neg]

/-- Sector-diagonal direct sum `⨁_n S n` of bounded self-adjoint sector operators as a
`SelfAdjointOperator (FockSpace ℌ)`. -/
def sectorDiagDomain (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ) :
    Submodule ℂ (FockSpace ℌ) where
  carrier := { ψ | Summable fun n : ℕ => ‖S n (ψ n)‖ ^ 2 }
  add_mem' {ψ φ} hψ hφ := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hψ.mul_left 2).add (hφ.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply, map_add]
    have htri := norm_add_le (S n (ψ n)) (S n (φ n))
    nlinarith [norm_nonneg (S n (ψ n) + S n (φ n)), norm_nonneg (S n (ψ n)),
      norm_nonneg (S n (φ n)), sq_nonneg (‖S n (ψ n)‖ - ‖S n (φ n)‖)]
  zero_mem' := by
    change Summable fun n : ℕ => ‖S n ((0 : FockSpace ℌ) n)‖ ^ 2
    simp
  smul_mem' c {ψ} hψ := by
    change Summable fun n : ℕ => ‖S n ((c • ψ) n)‖ ^ 2
    refine (hψ.mul_left (‖c‖ ^ 2)).congr fun n => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, norm_smul, mul_pow]

def sectorDiagPMap (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ) :
    FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ where
  domain := sectorDiagDomain S
  toFun :=
    { toFun := fun ψ =>
        ⟨fun n => S n (ψ.1 n), by
          refine memℓp_gen ?_
          exact ψ.2.congr fun n => by simp⟩
      map_add' := fun ψ φ => by
        apply lp.ext; funext n
        change S n ((ψ.1 + φ.1) n) = S n (ψ.1 n) + S n (φ.1 n)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c ψ => by
        apply lp.ext; funext n
        change S n ((c • ψ.1) n) = c • S n (ψ.1 n)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }

omit [CompleteSpace ℌ] in
@[simp]
lemma sectorDiagPMap_apply (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (ψ : (sectorDiagPMap S).domain) (n : ℕ) :
    sectorDiagPMap S ψ n = S n (ψ.1 n) := rfl

omit [CompleteSpace ℌ] in
lemma finiteParticle_le_sectorDiagDomain (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ) :
    finiteParticle ℌ ≤ (sectorDiagPMap S).domain := by
  intro ψ hψ
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
  have hge : N ≤ n := by simpa [Finset.mem_range] using hn
  rw [hN n hge, map_zero, norm_zero, sq, mul_zero]

omit [CompleteSpace ℌ] in
lemma sectorDiagPMap_isSelfAdjoint (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (hS : ∀ n, IsSelfAdjoint (S n)) :
    IsSelfAdjoint (sectorDiagPMap S) := by
  have hsym : (sectorDiagPMap S).IsSymmetric := fun ψ φ => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hS n) (ψ.1 n) (φ.1 n)
  have hrange : ∀ z : ℂ, z.im ≠ 0 →
      LinearMap.range ((sectorDiagPMap S).subScalar z).toFun = ⊤ := fun z hz => by
    rw [Submodule.eq_top_iff']
    intro φ
    let Op : (n : ℕ) → SelfAdjointOperator (SymHilbert n ℌ) := fun n =>
      SelfAdjointOperator.ofCLM (S n) (hS n)
    have hres : ∀ n, z ∈ operatorResolventSet (Op n).toPMap := fun n =>
      (mem_operatorResolventSet_of_im_ne_zero (Op n).isSelfAdjoint hz).1
    have hRnorm : ∀ n, ‖resolvent (Op n).toPMap z‖ ≤ |z.im|⁻¹ := fun n =>
      (mem_operatorResolventSet_of_im_ne_zero (Op n).isSelfAdjoint hz).2
    let u : (n : ℕ) → SymHilbert n ℌ := fun n => resolvent (Op n).toPMap z (φ n)
    have hu_eq : ∀ n, S n (u n) - z • u n = φ n := fun n =>
      subScalar_resolvent_apply (hres n) (φ n)
    have hφ_sum : Summable fun n : ℕ => ‖φ n‖ ^ 2 :=
      ((lp.memℓp φ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    have hu_mem : Memℓp u 2 := by
      refine memℓp_gen ?_
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (hφ_sum.mul_left ((|z.im|⁻¹) ^ 2))
      have h1 : ‖u n‖ ≤ |z.im|⁻¹ * ‖φ n‖ :=
        ((resolvent (Op n).toPMap z).le_opNorm (φ n)).trans
          (mul_le_mul_of_nonneg_right (hRnorm n) (norm_nonneg _))
      have h2 : ‖u n‖ ^ 2 ≤ (|z.im|⁻¹) ^ 2 * ‖φ n‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      simpa using h2
    let ψ : FockSpace ℌ := ⟨u, hu_mem⟩
    have hψ_dom : ψ ∈ (sectorDiagPMap S).domain := by
      have hu_sum : Summable fun n : ℕ => ‖u n‖ ^ 2 :=
        (hu_mem.summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((hφ_sum.mul_left 2).add (hu_sum.mul_left (2 * ‖z‖ ^ 2)))
      have hSn : S n (u n) = φ n + z • u n := eq_add_of_sub_eq (hu_eq n)
      change ‖S n (u n)‖ ^ 2 ≤ _
      rw [hSn]
      have htri := norm_add_le (φ n) (z • u n)
      rw [norm_smul] at htri
      nlinarith [norm_nonneg (φ n + z • u n), norm_nonneg (φ n), norm_nonneg (u n),
        norm_nonneg z, sq_nonneg (‖φ n‖ - ‖z‖ * ‖u n‖)]
    refine ⟨⟨ψ, hψ_dom⟩, ?_⟩
    apply lp.ext; funext n
    change S n (u n) - z • u n = φ n
    exact hu_eq n
  refine isSelfAdjoint_of_range_subScalar_pm_I hsym (μ := 1) one_ne_zero ?_ ?_
  · exact hrange (1 * Complex.I) (by simp)
  · exact hrange (-(1 * Complex.I)) (by simp)

def sectorDiagOp (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (hS : ∀ n, IsSelfAdjoint (S n)) : SelfAdjointOperator (FockSpace ℌ) where
  toPMap := sectorDiagPMap S
  isSelfAdjoint := sectorDiagPMap_isSelfAdjoint S hS

omit [CompleteSpace ℌ] in
lemma sectorDiagOp_isSemiboundedBelow (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (hS : ∀ n, IsSelfAdjoint (S n)) {c : ℝ}
    (hc : ∀ n (u : SymHilbert n ℌ), c * ‖u‖ ^ 2 ≤ (⟪u, S n u⟫_ℂ).re) :
    (sectorDiagOp S hS).toPMap.IsSemiboundedBelow c := by
  refine ⟨(sectorDiagOp S hS).isSymmetric, fun ψ => ?_⟩
  rw [norm_sq_eq_tsum, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 ((sectorDiagOp S hS).toPMap ψ)),
    ← tsum_mul_left]
  have h1 : Summable fun n : ℕ => c * ‖ψ.1 n‖ ^ 2 :=
    (((lp.memℓp ψ.1).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp).mul_left c
  have h2 : Summable fun n : ℕ => (⟪ψ.1 n, ((sectorDiagOp S hS).toPMap ψ) n⟫_ℂ).re :=
    (lp.summable_inner (𝕜 := ℂ) ψ.1 ((sectorDiagOp S hS).toPMap ψ)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
  exact Summable.tsum_le_tsum (fun n => hc n (ψ.1 n)) h1 h2

omit [CompleteSpace ℌ] in
lemma sectorCutoffCLM_tendsto_self (ψ : FockSpace ℌ) :
    Tendsto (fun M : ℕ => sectorCutoffCLM M ψ) atTop (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Summable fun n : ℕ => ‖ψ n‖ ^ 2 :=
    ((lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
  have htail : Tendsto (fun M : ℕ => ∑' n : ℕ, if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 := hsum.tendsto_sum_tsum_nat
    have h2 : Tendsto (fun M : ℕ => (∑' n : ℕ, ‖ψ n‖ ^ 2) - ∑ n ∈ Finset.range (M + 1), ‖ψ n‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖ψ n‖ ^ 2)).sub
        (h1.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hsub
      exact hsub
    refine h2.congr fun M => ?_
    have hsplit := hsum.sum_add_tsum_nat_add (M + 1)
    have htsum : (∑' n : ℕ, if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2) =
        ∑' k : ℕ, ‖ψ (k + (M + 1))‖ ^ 2 := by
      have hsumm_if : Summable fun n : ℕ => if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> simp) hsum
      rw [← hsumm_if.sum_add_tsum_nat_add (M + 1)]
      have hfin0 : ∑ n ∈ Finset.range (M + 1), (if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        exact ite_eq_left (Nat.lt_succ_iff.mp hn)
      rw [hfin0, zero_add]
      refine tsum_congr fun k => ?_
      exact ite_eq_right (by omega)
    rw [htsum]; linarith
  have hsqrt : Tendsto (fun M : ℕ => Real.sqrt (∑' n : ℕ, if n ≤ M then (0 : ℝ) else ‖ψ n‖ ^ 2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htail
  refine hsqrt.congr fun M => ?_
  rw [norm_sub_rev]
  have hsq := norm_sub_sectorCutoffCLM_sq M ψ
  rw [← Real.sqrt_sq (norm_nonneg (ψ - sectorCutoffCLM M ψ)), hsq]

omit [CompleteSpace ℌ] in
lemma sectorDiagOp_apply_sectorCutoffCLM (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (hS : ∀ n, IsSelfAdjoint (S n)) (M : ℕ) (ψ : (sectorDiagOp S hS).toPMap.domain) :
    (sectorDiagOp S hS).toPMap
        ⟨sectorCutoffCLM M ψ.1, finiteParticle_le_sectorDiagDomain S (sectorCutoffCLM_mem_finiteParticle M ψ.1)⟩ =
      sectorCutoffCLM M ((sectorDiagOp S hS).toPMap ψ) := by
  apply lp.ext; funext n
  change S n (sectorCutoffCLM M ψ.1 n) = sectorCutoffCLM M ((sectorDiagOp S hS).toPMap ψ) n
  rw [sectorCutoffCLM_apply_sector, sectorCutoffCLM_apply_sector]
  split_ifs
  · rfl
  · exact map_zero (S n)

omit [CompleteSpace ℌ] in
lemma sectorDiagOp_hasCore_finiteParticle (S : (n : ℕ) → SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ)
    (hS : ∀ n, IsSelfAdjoint (S n)) :
    (sectorDiagOp S hS).toPMap.HasCore (finiteParticle ℌ) := by
  let T := (sectorDiagOp S hS).toPMap
  have hdom : finiteParticle ℌ ≤ T.domain := finiteParticle_le_sectorDiagDomain S
  refine ⟨hdom, ?_⟩
  have hclT : T.IsClosed := (sectorDiagOp S hS).isClosed
  have hcl_res : (T.domRestrict (finiteParticle ℌ)).IsClosable :=
    hclT.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine le_antisymm ?_ ?_
  · have h1 := hclT.isClosable.closure_mono (LinearPMap.domRestrict_le : T.domRestrict (finiteParticle ℌ) ≤ T)
    have hT_cl : T.closure = T := LinearPMap.eq_of_eq_graph
      (hclT.isClosable.graph_closure_eq_closure_graph.symm.trans hclT.submodule_topologicalClosure_eq)
    rwa [hT_cl] at h1
  · apply LinearPMap.le_of_le_graph
    rw [← hcl_res.graph_closure_eq_closure_graph]
    rintro ⟨a, b⟩ hab
    rw [LinearPMap.mem_graph_iff] at hab
    obtain ⟨ψ, rfl, rfl⟩ := hab
    change (ψ.1, T ψ) ∈ _root_.closure ((T.domRestrict (finiteParticle ℌ)).graph : Set _)
    refine mem_closure_of_tendsto (f := fun M : ℕ =>
        (sectorCutoffCLM M ψ.1, sectorCutoffCLM M (T ψ)))
      ((sectorCutoffCLM_tendsto_self ψ.1).prodMk_nhds (sectorCutoffCLM_tendsto_self (T ψ))) ?_
    refine Eventually.of_forall fun M => ?_
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨⟨sectorCutoffCLM M ψ.1,
      ⟨sectorCutoffCLM_mem_finiteParticle M ψ.1, hdom (sectorCutoffCLM_mem_finiteParticle M ψ.1)⟩⟩,
      rfl, ?_⟩
    exact sectorDiagOp_apply_sectorCutoffCLM S hS M ψ

end FiniteDimFockHelpers

section LatticeFreeAndInteraction

/-- Lattice free field energy operator `H_f^{(L)} = dΓ(ω_L)`. -/
def latHf (Λ : ℝ) (L : ℕ) : SelfAdjointOperator (FockSpace (LatSpace Λ L)) :=
  dGamma (latOmegaOp Λ L)

/-- Lattice field momentum operator `P_{f,μ}^{(L)} = dΓ(k_{L,μ})`. -/
def latPf (Λ : ℝ) (L : ℕ) (μ : Fin 3) : SelfAdjointOperator (FockSpace (LatSpace Λ L)) :=
  dGamma (latMomOp Λ L μ)

/-- Sector kinetic velocity operator `P_μ - dΓ_n(k_{L,μ})` on `SymHilbert n (LatSpace Λ L)`. -/
def latPi0Sector (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3) (n : ℕ) :
    SymHilbert n (LatSpace Λ L) →L[ℂ] SymHilbert n (LatSpace Λ L) :=
  (P μ : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n (LatSpace Λ L)) -
    dGammaSectorBounded n (latMomCLM Λ L μ)

lemma latPi0Sector_isSelfAdjoint (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3) (n : ℕ) :
    IsSelfAdjoint (latPi0Sector Λ L P μ n) := by
  change ContinuousLinearMap.adjoint _ = _
  dsimp only [latPi0Sector]
  rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, Complex.conj_ofReal]
  have h1 : ContinuousLinearMap.adjoint (dGammaSectorBounded n (latMomCLM Λ L μ)) =
      dGammaSectorBounded n (latMomCLM Λ L μ) :=
    dGammaSectorBounded_isSelfAdjoint n (latMomCLM_isSelfAdjoint Λ L μ)
  rw [h1]

lemma latDiagCLM_comm (Λ : ℝ) (L : ℕ) (m₁ m₂ : latModes Λ L → ℂ) :
    (latDiagCLM Λ L m₁).comp (latDiagCLM Λ L m₂) =
      (latDiagCLM Λ L m₂).comp (latDiagCLM Λ L m₁) := by
  ext1 ϕ; apply latSpace_ext; intro n μ
  change m₁ n * (m₂ n * (ϕ.ofLp n).1 μ) = m₂ n * (m₁ n * (ϕ.ofLp n).1 μ)
  ring

lemma latPi0Sector_comm_latOmegaSector (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3) (n : ℕ) :
    (latPi0Sector Λ L P μ n).comp (dGammaSectorBounded n (latOmegaCLM Λ L)) =
      (dGammaSectorBounded n (latOmegaCLM Λ L)).comp (latPi0Sector Λ L P μ n) := by
  have hcomm := dGammaSectorBounded_comm n (latDiagCLM_comm Λ L
    (fun k => (latMom L k.1 μ : ℂ)) (fun k => (‖latMom L k.1‖ : ℂ)))
  ext1 u
  simp only [latPi0Sector, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
  have h1 : dGammaSectorBounded n (latMomCLM Λ L μ) (dGammaSectorBounded n (latOmegaCLM Λ L) u) =
      dGammaSectorBounded n (latOmegaCLM Λ L) (dGammaSectorBounded n (latMomCLM Λ L μ) u) :=
    congrArg (fun T => T u) hcomm
  rw [h1]

/-- Sector free lattice Hamiltonian `K_{0,n}(P) + H_{f,n}`. -/
def latFreeSector (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (n : ℕ) :
    SymHilbert n (LatSpace Λ L) →L[ℂ] SymHilbert n (LatSpace Λ L) :=
  ((1 / (2 * m) : ℝ) : ℂ) •
      (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) +
    dGammaSectorBounded n (latOmegaCLM Λ L)

lemma latFreeSector_isSelfAdjoint (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (n : ℕ) :
    IsSelfAdjoint (latFreeSector Λ m L P n) := by
  change ContinuousLinearMap.adjoint _ = _
  dsimp only [latFreeSector]
  rw [map_add, map_smulₛₗ, Complex.conj_ofReal, map_sum]
  have hω : ContinuousLinearMap.adjoint (dGammaSectorBounded n (latOmegaCLM Λ L)) =
      dGammaSectorBounded n (latOmegaCLM Λ L) :=
    dGammaSectorBounded_isSelfAdjoint n (latOmegaCLM_isSelfAdjoint Λ L)
  rw [hω]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ContinuousLinearMap.adjoint_comp]
  have hπ : ContinuousLinearMap.adjoint (latPi0Sector Λ L P μ n) = latPi0Sector Λ L P μ n :=
    latPi0Sector_isSelfAdjoint Λ L P μ n
  rw [hπ]

lemma latOmegaSector_re_inner_ge (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (u : SymHilbert n (LatSpace Λ L)) :
    (n : ℝ) * latSpacing L * ‖u‖ ^ 2 ≤
      (⟪u, dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re := by
  have hsb := (dGammaSector_isSemiboundedBelow n (latOmegaOp Λ L)
    (latOmegaOp_isSemiboundedBelow_spacing Λ hL)).2
  have hdom : u ∈ (dGammaSector n (latOmegaOp Λ L)).toPMap.domain := by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap.domain)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    dsimp only [latOmegaOp]; rw [h]; trivial
  have hval : (dGammaSector n (latOmegaOp Λ L)).toPMap ⟨u, hdom⟩ =
      dGammaSectorBounded n (latOmegaCLM Λ L) u := by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    have hfun := (LinearPMap.ext_iff.mp h).2
    exact @hfun u hdom trivial
  have h1 := hsb ⟨u, hdom⟩
  rwa [hval] at h1

lemma latFreeSector_norm_sq_ge (Λ : ℝ) {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) (n : ℕ) (u : SymHilbert n (LatSpace Λ L)) :
    ‖((1 / (2 * m) : ℝ) : ℂ) •
        (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖ ^ 2 +
      ‖dGammaSectorBounded n (latOmegaCLM Λ L) u‖ ^ 2 ≤
    ‖latFreeSector Λ m L P n u‖ ^ 2 := by
  set K0u := ((1 / (2 * m) : ℝ) : ℂ) •
    (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u
  set Hfu := dGammaSectorBounded n (latOmegaCLM Λ L) u
  have hsplit : latFreeSector Λ m L P n u = K0u + Hfu := rfl
  rw [hsplit, norm_add_sq (𝕜 := ℂ)]
  have hcross : 0 ≤ (⟪K0u, Hfu⟫_ℂ).re := by
    dsimp only [K0u, Hfu]
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    refine mul_nonneg (by positivity) ?_
    rw [sum_apply, sum_inner, Complex.re_sum]
    refine Finset.sum_nonneg fun μ _ => ?_
    simp only [ContinuousLinearMap.comp_apply]
    have hsym : ∀ v w, ⟪latPi0Sector Λ L P μ n v, w⟫_ℂ = ⟪v, latPi0Sector Λ L P μ n w⟫_ℂ :=
      fun v w => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (latPi0Sector_isSelfAdjoint Λ L P μ n) v w
    rw [hsym (latPi0Sector Λ L P μ n u) (dGammaSectorBounded n (latOmegaCLM Λ L) u)]
    have hcomm := congrArg (fun T => T u) (latPi0Sector_comm_latOmegaSector Λ L P μ n)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm]
    have hge := latOmegaSector_re_inner_ge Λ hL n (latPi0Sector Λ L P μ n u)
    have hnn : 0 ≤ (n : ℝ) * latSpacing L * ‖latPi0Sector Λ L P μ n u‖ ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (latSpacing_pos hL).le) (sq_nonneg _)
    linarith
  change ‖K0u‖ ^ 2 + ‖Hfu‖ ^ 2 ≤ ‖K0u‖ ^ 2 + 2 * (⟪K0u, Hfu⟫_ℂ).re + ‖Hfu‖ ^ 2
  linarith

/-- Free lattice Pauli–Fierz fiber Hamiltonian `H_{0,L}(P) = (1/(2m)) ∑ (P_μ - P_{f,μ}^{(L)})² + H_f^{(L)}`. -/
def latFreeHam (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) :
    SelfAdjointOperator (FockSpace (LatSpace Λ L)) :=
  sectorDiagOp (latFreeSector Λ m L P) (latFreeSector_isSelfAdjoint Λ m L P)

lemma latFreeHam_hasCore_finiteParticle (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) :
    (latFreeHam Λ m L P).toPMap.HasCore (finiteParticle (LatSpace Λ L)) :=
  sectorDiagOp_hasCore_finiteParticle (latFreeSector Λ m L P) (latFreeSector_isSelfAdjoint Λ m L P)

lemma latFreeHam_isSemiboundedBelow_zero (Λ : ℝ) {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) :
    (latFreeHam Λ m L P).toPMap.IsSemiboundedBelow 0 := by
  refine sectorDiagOp_isSemiboundedBelow (latFreeSector Λ m L P) (latFreeSector_isSelfAdjoint Λ m L P)
    fun n u => ?_
  rw [zero_mul]
  change 0 ≤ (⟪u, ((1 / (2 * m) : ℝ) : ℂ) •
      (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u +
      dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re
  rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul]
  have hK : 0 ≤ (1 / (2 * m)) *
      (⟪u, (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u⟫_ℂ).re := by
    refine mul_nonneg (by positivity) ?_
    rw [sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun μ _ => ?_
    simp only [ContinuousLinearMap.comp_apply]
    have hsym : ∀ v w, ⟪latPi0Sector Λ L P μ n v, w⟫_ℂ = ⟪v, latPi0Sector Λ L P μ n w⟫_ℂ :=
      fun v w => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (latPi0Sector_isSelfAdjoint Λ L P μ n) v w
    rw [← hsym u (latPi0Sector Λ L P μ n u), ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _
  have hH : 0 ≤ (⟪u, dGammaSectorBounded n (latOmegaCLM Λ L) u⟫_ℂ).re :=
    le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (latSpacing_pos hL).le) (sq_nonneg _))
      (latOmegaSector_re_inner_ge Λ hL n u)
  linarith

lemma latFreeHam_domain_le_latHf (Λ : ℝ) {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFreeHam Λ m L P).toPMap.domain ≤ (latHf Λ L).toPMap.domain := by
  intro ψ hψ
  rw [latHf, dGamma_mem_domain_iff]
  have hdom : ∀ n, ψ n ∈ (dGammaSector n (latOmegaOp Λ L)).toPMap.domain := fun n => by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap.domain)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    dsimp only [latOmegaOp]; rw [h]; trivial
  refine ⟨hdom, Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hψ⟩
  have hval : (dGammaSector n (latOmegaOp Λ L)).toPMap ⟨ψ n, hdom n⟩ =
      dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n) := by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap)
      (dGammaSector_ofCLM n (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L))
    have hfun := (LinearPMap.ext_iff.mp h).2
    exact @hfun (ψ n) (hdom n) trivial
  rw [hval]
  have hge := latFreeSector_norm_sq_ge Λ hm hL P n (ψ n)
  linarith [sq_nonneg ‖((1 / (2 * m) : ℝ) : ℂ) •
    (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) (ψ n)‖]

lemma norm_latHf_le_latFreeHam (Λ : ℝ) {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ)
    (ψ : (latFreeHam Λ m L P).toPMap.domain) :
    ‖(latHf Λ L).toPMap ⟨ψ.1, latFreeHam_domain_le_latHf Λ hm hL P ψ.2⟩‖ ≤
      ‖(latFreeHam Λ m L P).toPMap ψ‖ := by
  have hsq : ‖(latHf Λ L).toPMap ⟨ψ.1, latFreeHam_domain_le_latHf Λ hm hL P ψ.2⟩‖ ^ 2 ≤
      ‖(latFreeHam Λ m L P).toPMap ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    have hs1 : Summable fun n : ℕ =>
        ‖((latHf Λ L).toPMap ⟨ψ.1, latFreeHam_domain_le_latHf Λ hm hL P ψ.2⟩) n‖ ^ 2 :=
      ((lp.memℓp ((latHf Λ L).toPMap ⟨ψ.1, latFreeHam_domain_le_latHf Λ hm hL P ψ.2⟩)).summable
        (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    have hs2 : Summable fun n : ℕ => ‖((latFreeHam Λ m L P).toPMap ψ) n‖ ^ 2 :=
      ((lp.memℓp ((latFreeHam Λ m L P).toPMap ψ)).summable
        (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    refine Summable.tsum_le_tsum (fun n => ?_) hs1 hs2
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply]
    change ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ.1 n)‖ ^ 2 ≤ ‖latFreeSector Λ m L P n (ψ.1 n)‖ ^ 2
    have hge := latFreeSector_norm_sq_ge Λ hm hL P n (ψ.1 n)
    linarith [sq_nonneg ‖((1 / (2 * m) : ℝ) : ℂ) •
      (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) (ψ.1 n)‖]
  nlinarith [norm_nonneg ((latHf Λ L).toPMap ⟨ψ.1, latFreeHam_domain_le_latHf Λ hm hL P ψ.2⟩),
    norm_nonneg ((latFreeHam Λ m L P).toPMap ψ)]

lemma latHf_domain_le_latPf {Λ : ℝ} (hΛ : 0 < Λ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3) :
    (latHf Λ L).toPMap.domain ≤ (latPf Λ L μ).toPMap.domain := by
  intro ψ hψ
  have hψ_sum : Summable fun n : ℕ => ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ ^ 2 := by
    have h1 : Summable fun n : ℕ => ‖((latHf Λ L).toPMap ⟨ψ, hψ⟩) n‖ ^ 2 :=
      ((lp.memℓp ((latHf Λ L).toPMap ⟨ψ, hψ⟩)).summable
        (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    refine h1.congr fun n => ?_
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply]
  have hnorm_mom : ‖latMomCLM Λ L μ‖ ≤ Λ := by
    refine norm_latDiagCLM_le Λ L _ hΛ.le fun n => ?_
    rw [Complex.norm_real]
    have hn : ‖latMom L n.1‖ ≤ Λ := ((mem_latModes_iff hL).mp n.2).2
    exact (PiLp.norm_apply_le (latMom L n.1) μ).trans hn
  have hsec_le : ∀ n, ‖dGammaSectorBounded n (latMomCLM Λ L μ) (ψ n)‖ ≤
      (Λ / latSpacing L) * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ := fun n => by
    have h1 : ‖dGammaSectorBounded n (latMomCLM Λ L μ) (ψ n)‖ ≤ ((n : ℝ) * Λ) * ‖ψ n‖ := by
      calc ‖dGammaSectorBounded n (latMomCLM Λ L μ) (ψ n)‖
          ≤ ‖dGammaSectorBounded n (latMomCLM Λ L μ)‖ * ‖ψ n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((n : ℝ) * ‖latMomCLM Λ L μ‖) * ‖ψ n‖ :=
            mul_le_mul_of_nonneg_right (norm_dGammaSectorBounded_le n _) (norm_nonneg _)
        _ ≤ ((n : ℝ) * Λ) * ‖ψ n‖ := by gcongr
    have h2 : (n : ℝ) * latSpacing L * ‖ψ n‖ ≤ ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ := by
      by_cases h0 : ψ n = 0
      · simp [h0]
      · have hpos : 0 < ‖ψ n‖ := norm_pos_iff.mpr h0
        have hge := latOmegaSector_re_inner_ge Λ hL n (ψ n)
        have hcs : (⟪ψ n, dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)⟫_ℂ).re ≤
            ‖ψ n‖ * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        nlinarith
    have hδ : 0 < latSpacing L := latSpacing_pos hL
    have hrew : (Λ / latSpacing L) * ((n : ℝ) * latSpacing L * ‖ψ n‖) = ((n : ℝ) * Λ) * ‖ψ n‖ := by
      field_simp [hδ.ne']
    calc ‖dGammaSectorBounded n (latMomCLM Λ L μ) (ψ n)‖
        ≤ ((n : ℝ) * Λ) * ‖ψ n‖ := h1
      _ = (Λ / latSpacing L) * ((n : ℝ) * latSpacing L * ‖ψ n‖) := hrew.symm
      _ ≤ (Λ / latSpacing L) * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [latPf, dGamma_mem_domain_iff]
  have hdom : ∀ n, ψ n ∈ (dGammaSector n (latMomOp Λ L μ)).toPMap.domain := fun n => by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap.domain)
      (dGammaSector_ofCLM n (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ))
    dsimp only [latMomOp]; rw [h]; trivial
  refine ⟨hdom, Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (hψ_sum.mul_left ((Λ / latSpacing L) ^ 2))⟩
  have hval : (dGammaSector n (latMomOp Λ L μ)).toPMap ⟨ψ n, hdom n⟩ =
      dGammaSectorBounded n (latMomCLM Λ L μ) (ψ n) := by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n (LatSpace Λ L)) => S.toPMap)
      (dGammaSector_ofCLM n (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ))
    have hfun := (LinearPMap.ext_iff.mp h).2
    exact @hfun (ψ n) (hdom n) trivial
  rw [hval, ← mul_pow]
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hsec_le n)

lemma latHf_domain_le_createDomain (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (f : LatSpace Λ L) :
    (latHf Λ L).toPMap.domain ≤ createDomain f := by
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  refine dGamma_domain_le_createDomain (latOmegaOp Λ L) (latOmegaOp_isSemiboundedBelow_zero Λ hL) f
    (C := ‖f‖ / Real.sqrt (latSpacing L)) fun x => ?_
  have hcs : ‖⟪f, (x : LatSpace Λ L)⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖(x : LatSpace Λ L)‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)
  have hω := (latOmegaOp_isSemiboundedBelow_spacing Λ hL).2 x
  rw [div_pow, Real.sq_sqrt hδ.le, div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith [sq_nonneg ‖f‖]

lemma norm_fieldOp_sq_le_latHf (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (f : LatSpace Λ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    ‖fieldOp f ⟨ψ.1, latHf_domain_le_createDomain Λ hL f ψ.2⟩‖ ^ 2 ≤
      (4 * ‖f‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
        2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  have h := norm_fieldOp_sq_le_dGamma (latOmegaOp Λ L) (latOmegaOp_isSemiboundedBelow_zero Λ hL) f
    (C := ‖f‖ / Real.sqrt (latSpacing L)) (fun x => by
      have hcs : ‖⟪f, (x : LatSpace Λ L)⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖(x : LatSpace Λ L)‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)
      have hω := (latOmegaOp_isSemiboundedBelow_spacing Λ hL).2 x
      rw [div_pow, Real.sq_sqrt hδ.le, div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [sq_nonneg ‖f‖]) ψ
  have hrew : 4 * (‖f‖ / Real.sqrt (latSpacing L)) ^ 2 = 4 * ‖f‖ ^ 2 / latSpacing L := by
    rw [div_pow, Real.sq_sqrt hδ.le]; ring
  calc ‖fieldOp f ⟨ψ.1, latHf_domain_le_createDomain Λ hL f ψ.2⟩‖ ^ 2
      ≤ 4 * (‖f‖ / Real.sqrt (latSpacing L)) ^ 2 * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
          2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := h
    _ = (4 * ‖f‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
          2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by rw [hrew]

lemma norm_conjField_sq_le_latHf (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (f : LatSpace Λ L)
    (ψ : (latHf Λ L).toPMap.domain) :
    ‖conjField f ⟨ψ.1, latHf_domain_le_createDomain Λ hL f ψ.2⟩‖ ^ 2 ≤
      (4 * ‖f‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re +
        2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  have hdom := latHf_domain_le_createDomain Λ hL f ψ.2
  have htr : ‖conjField f ⟨ψ.1, hdom⟩‖ ≤
      ‖create f ⟨ψ.1, hdom⟩‖ + ‖annihilate f ⟨ψ.1, hdom⟩‖ := by
    change ‖create f ⟨ψ.1, hdom⟩ - annihilate f ⟨ψ.1, hdom⟩‖ ≤ _
    exact norm_sub_le _ _
  have h2 : ‖conjField f ⟨ψ.1, hdom⟩‖ ^ 2 ≤
      2 * ‖create f ⟨ψ.1, hdom⟩‖ ^ 2 + 2 * ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2 := by
    nlinarith [norm_nonneg (conjField f ⟨ψ.1, hdom⟩), norm_nonneg (create f ⟨ψ.1, hdom⟩),
      norm_nonneg (annihilate f ⟨ψ.1, hdom⟩),
      sq_nonneg (‖create f ⟨ψ.1, hdom⟩‖ - ‖annihilate f ⟨ψ.1, hdom⟩‖)]
  have hcr : ‖create f ⟨ψ.1, hdom⟩‖ ^ 2 =
      ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 :=
    norm_create_sq_eq f ⟨ψ.1, hdom⟩
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  have hann := norm_annihilate_sq_le_dGamma (latOmegaOp Λ L) (latOmegaOp_isSemiboundedBelow_zero Λ hL) f
    (C := ‖f‖ / Real.sqrt (latSpacing L)) (fun x => by
      have hcs : ‖⟪f, (x : LatSpace Λ L)⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖(x : LatSpace Λ L)‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)
      have hω := (latOmegaOp_isSemiboundedBelow_spacing Λ hL).2 x
      rw [div_pow, Real.sq_sqrt hδ.le, div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [sq_nonneg ‖f‖]) ψ
  have hrew : 4 * (‖f‖ / Real.sqrt (latSpacing L)) ^ 2 = 4 * ‖f‖ ^ 2 / latSpacing L := by
    rw [div_pow, Real.sq_sqrt hδ.le]; ring
  have h4 : 4 * ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2 ≤
      (4 * ‖f‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re := by
    calc 4 * ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2
        ≤ 4 * ((‖f‖ / Real.sqrt (latSpacing L)) ^ 2 * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re) :=
          mul_le_mul_of_nonneg_left hann (by norm_num)
      _ = (4 * (‖f‖ / Real.sqrt (latSpacing L)) ^ 2) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re := by ring
      _ = (4 * ‖f‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHf Λ L).toPMap ψ⟫_ℂ).re := by rw [hrew]
  linarith

/-- Quadratic `Φ(f)²` bound on `finiteParticle`: `‖Φ(f) (Φ(f) ψ)‖² ≤ 48 ‖f‖⁴ (δ_L⁻² ‖H_f ψ‖² + ‖ψ‖²)`. -/
lemma norm_fieldOp_fieldOp_sq_le_latHf (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (f : LatSpace Λ L)
    {ψ : FockSpace (LatSpace Λ L)} (hψ : ψ ∈ finiteParticle (LatSpace Λ L)) :
    let φ := fieldOp f ⟨ψ, finiteParticle_le_createDomain f hψ⟩
    ‖fieldOp f ⟨φ, finiteParticle_le_createDomain f (fieldOp_mem_finiteParticle f hψ)⟩‖ ^ 2 ≤
      48 * ‖f‖ ^ 4 *
        ((latSpacing L)⁻¹ ^ 2 *
          ‖(latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩‖ ^ 2 + ‖ψ‖ ^ 2) := by
  intro φ
  have hφ_fin : φ ∈ finiteParticle (LatSpace Λ L) := fieldOp_mem_finiteParticle f hψ
  have hφ_num : φ ∈ numFormDomain (LatSpace Λ L) := finiteParticle_le_numFormDomain hφ_fin
  have h1 : ‖fieldOp f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩‖ ^ 2 ≤
      4 * ‖f‖ ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ k‖ ^ 2 := by
    have ha1 : ‖fieldOp f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩‖ ^ 2 ≤
        4 * ‖annihilate f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩‖ ^ 2 + 2 * ‖f‖ ^ 2 * ‖φ‖ ^ 2 :=
      norm_fieldOp_sq_le_annihilate f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩
    have ha2 := norm_annihilate_le_totalAnnihilate f ⟨φ, hφ_num⟩
    have ha2_sq : ‖annihilate f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩‖ ^ 2 ≤
        ‖f‖ ^ 2 * ∑' k : ℕ, (k : ℝ) * ‖φ k‖ ^ 2 := by
      have hta : ‖totalAnnihilate ⟨φ, hφ_num⟩‖ ^ 2 = ∑' k : ℕ, (k : ℝ) * ‖φ k‖ ^ 2 :=
        norm_totalAnnihilate_sq ⟨φ, hφ_num⟩
      rw [← hta, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ha2
    have hnormφ : ‖φ‖ ^ 2 = ∑' k : ℕ, ‖φ k‖ ^ 2 := norm_sq_eq_tsum φ
    have hs_num : Summable fun k : ℕ => (k : ℝ) * ‖φ k‖ ^ 2 := hφ_num
    have hs_nrm : Summable fun k : ℕ => ‖φ k‖ ^ 2 :=
      ((lp.memℓp φ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun k => by simp
    have hsum_add : (∑' k : ℕ, (k : ℝ) * ‖φ k‖ ^ 2) + (∑' k : ℕ, ‖φ k‖ ^ 2) =
        ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ k‖ ^ 2 := by
      rw [← hs_num.tsum_add hs_nrm]
      exact tsum_congr fun k => by ring
    have hnonneg : 0 ≤ ∑' k : ℕ, ‖φ k‖ ^ 2 := tsum_nonneg fun k => sq_nonneg _
    nlinarith [sq_nonneg ‖f‖]
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
  have hφ_zero : ∀ k, N + 1 ≤ k → φ k = 0 := fun k hk => by
    cases k with
    | zero => omega
    | succ m =>
      change createSector m f (ψ m) + annihilateSector (m + 1) f (ψ (m + 2)) = 0
      rw [hN m (by omega), hN (m + 2) (by omega), map_zero, map_zero, add_zero]
  have hsum_φ : (∑' k : ℕ, ((k : ℝ) + 1) * ‖φ k‖ ^ 2) ≤
      6 * ‖f‖ ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (N + 2)) (fun k hk => by
      have hge : N + 2 ≤ k := by simpa [Finset.mem_range] using hk
      simp [hφ_zero k (by omega)])]
    rw [tsum_eq_sum (s := Finset.range (N + 3)) (fun n hn => by
      have hge : N + 3 ≤ n := by simpa [Finset.mem_range] using hn
      simp [hN n (by omega)])]
    have hterm : ∀ k ∈ Finset.range (N + 2),
        ((k : ℝ) + 1) * ‖φ k‖ ^ 2 ≤
          (match k with
            | 0 => 0
            | m + 1 => 4 * ‖f‖ ^ 2 * ((m : ℝ) + 1) ^ 2 * ‖ψ m‖ ^ 2) +
          2 * ‖f‖ ^ 2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖ψ (k + 1)‖ ^ 2 := fun k _ => by
      cases k with
      | zero =>
        change ((0 : ℕ) + 1 : ℝ) * ‖(0 : SymHilbert 0 (LatSpace Λ L)) + annihilateSector 0 f (ψ 1)‖ ^ 2 ≤ _
        rw [zero_add]
        have ha := ((annihilateSector 0 f).le_opNorm (ψ 1)).trans
          (mul_le_mul_of_nonneg_right (norm_annihilateSector_le 0 f) (norm_nonneg _))
        have ha_sq : ‖annihilateSector 0 f (ψ 1)‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖ψ 1‖ ^ 2 := by
          have : ‖annihilateSector 0 f (ψ 1)‖ ≤ ‖f‖ * ‖ψ 1‖ := by simpa using ha
          rw [← mul_pow]
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr this
        dsimp only
        push_cast
        nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖ψ 1‖]
      | succ m =>
        change (((m + 1 : ℕ) : ℝ) + 1) *
            ‖createSector m f (ψ m) + annihilateSector (m + 1) f (ψ (m + 2))‖ ^ 2 ≤ _
        have htri := norm_add_le (createSector m f (ψ m)) (annihilateSector (m + 1) f (ψ (m + 2)))
        have h2sq : ‖createSector m f (ψ m) + annihilateSector (m + 1) f (ψ (m + 2))‖ ^ 2 ≤
            2 * ‖createSector m f (ψ m)‖ ^ 2 + 2 * ‖annihilateSector (m + 1) f (ψ (m + 2))‖ ^ 2 := by
          nlinarith [norm_nonneg (createSector m f (ψ m) + annihilateSector (m + 1) f (ψ (m + 2))),
            norm_nonneg (createSector m f (ψ m)), norm_nonneg (annihilateSector (m + 1) f (ψ (m + 2))),
            sq_nonneg (‖createSector m f (ψ m)‖ - ‖annihilateSector (m + 1) f (ψ (m + 2))‖)]
        have hc := ((createSector m f).le_opNorm (ψ m)).trans
          (mul_le_mul_of_nonneg_right (norm_createSector_le m f) (norm_nonneg _))
        have hc_sq : ‖createSector m f (ψ m)‖ ^ 2 ≤ ((m : ℝ) + 1) * ‖f‖ ^ 2 * ‖ψ m‖ ^ 2 := by
          have hsq' : ‖createSector m f (ψ m)‖ ^ 2 ≤ (Real.sqrt ((m : ℝ) + 1) * ‖f‖ * ‖ψ m‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hc
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq'
          exact hsq'
        have ha := ((annihilateSector (m + 1) f).le_opNorm (ψ (m + 2))).trans
          (mul_le_mul_of_nonneg_right (norm_annihilateSector_le (m + 1) f) (norm_nonneg _))
        have ha_sq : ‖annihilateSector (m + 1) f (ψ (m + 2))‖ ^ 2 ≤
            ((m : ℝ) + 2) * ‖f‖ ^ 2 * ‖ψ (m + 2)‖ ^ 2 := by
          have hsq' : ‖annihilateSector (m + 1) f (ψ (m + 2))‖ ^ 2 ≤
              (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) * ‖f‖ * ‖ψ (m + 2)‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ha
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq'
          push_cast at hsq'; linarith
        dsimp only
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hcmp1 : ((m : ℝ) + 1 + 1) * (2 * (((m : ℝ) + 1) * ‖f‖ ^ 2 * ‖ψ m‖ ^ 2)) ≤
            4 * ‖f‖ ^ 2 * ((m : ℝ) + 1) ^ 2 * ‖ψ m‖ ^ 2 := by
          have : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖ψ m‖]
        have hcmp2 : ((m : ℝ) + 1 + 1) * (2 * (((m : ℝ) + 2) * ‖f‖ ^ 2 * ‖ψ (m + 2)‖ ^ 2)) ≤
            2 * ‖f‖ ^ 2 * ((m : ℝ) + 1 + 1 + 1) ^ 2 * ‖ψ (m + 2)‖ ^ 2 := by
          have : ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖ψ (m + 2)‖]
        nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖ψ m‖, sq_nonneg ‖ψ (m + 2)‖]
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hA : ∑ k ∈ Finset.range (N + 2),
        (match k with
          | 0 => (0 : ℝ)
          | m + 1 => 4 * ‖f‖ ^ 2 * ((m : ℝ) + 1) ^ 2 * ‖ψ m‖ ^ 2) ≤
        ∑ n ∈ Finset.range (N + 3), 4 * ‖f‖ ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => by positivity
    have hB : ∑ k ∈ Finset.range (N + 2),
        2 * ‖f‖ ^ 2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖ψ (k + 1)‖ ^ 2 ≤
        ∑ n ∈ Finset.range (N + 3), 2 * ‖f‖ ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 := by
      have hshift : ∑ n ∈ Finset.range (N + 3), 2 * ‖f‖ ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 =
          2 * ‖f‖ ^ 2 * (((0 : ℕ) : ℝ) + 1) ^ 2 * ‖ψ 0‖ ^ 2 +
            ∑ k ∈ Finset.range (N + 2), 2 * ‖f‖ ^ 2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖ψ (k + 1)‖ ^ 2 := by
        rw [Finset.sum_range_succ']
        ring
      rw [hshift]; linarith [show (0 : ℝ) ≤ 2 * ‖f‖ ^ 2 * (((0 : ℕ) : ℝ) + 1) ^ 2 * ‖ψ 0‖ ^ 2 by positivity]
    have hcomb : (∑ n ∈ Finset.range (N + 3), 4 * ‖f‖ ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2) +
        (∑ n ∈ Finset.range (N + 3), 2 * ‖f‖ ^ 2 * ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2) =
        6 * ‖f‖ ^ 2 * ∑ n ∈ Finset.range (N + 3), ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  have hsum_ψ : ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 ≤
      2 * ((latSpacing L)⁻¹ ^ 2 *
        ‖(latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩‖ ^ 2 + ‖ψ‖ ^ 2) := by
    have hδ : 0 < latSpacing L := latSpacing_pos hL
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
    have hs1 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2 :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
        simp [hN n (by simpa [Finset.mem_range] using hn)]
    have hs2 : Summable fun n : ℕ =>
        (latSpacing L)⁻¹ ^ 2 *
          ‖((latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩) n‖ ^ 2 :=
      (((lp.memℓp ((latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩)).summable
        (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp).mul_left _
    have hs3 : Summable fun n : ℕ => ‖ψ n‖ ^ 2 :=
      ((lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
    rw [← hs2.tsum_add hs3, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hs1 ((hs2.add hs3).mul_left 2)
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply]
    have hsec : (n : ℝ) * latSpacing L * ‖ψ n‖ ≤ ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ := by
      by_cases h0 : ψ n = 0
      · simp [h0]
      · have hpos : 0 < ‖ψ n‖ := norm_pos_iff.mpr h0
        have hge := latOmegaSector_re_inner_ge Λ hL n (ψ n)
        have hcs : (⟪ψ n, dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)⟫_ℂ).re ≤
            ‖ψ n‖ * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        nlinarith
    have hnsq : (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2 ≤
        (latSpacing L)⁻¹ ^ 2 * ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ ^ 2 := by
      have hsq : ((n : ℝ) * latSpacing L * ‖ψ n‖) ^ 2 ≤
          ‖dGammaSectorBounded n (latOmegaCLM Λ L) (ψ n)‖ ^ 2 :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hsec
      have hpos_δ2 : 0 < (latSpacing L) ^ 2 := sq_pos_of_pos hδ
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hpos_δ2]
      convert hsq using 1; ring
    have hadd_sq : ((n : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith [sq_nonneg ‖ψ n‖]
  calc ‖fieldOp f ⟨φ, finiteParticle_le_createDomain f hφ_fin⟩‖ ^ 2
      ≤ 4 * ‖f‖ ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ k‖ ^ 2 := h1
    _ ≤ 4 * ‖f‖ ^ 2 * (6 * ‖f‖ ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_φ (by positivity)
    _ ≤ 4 * ‖f‖ ^ 2 * (6 * ‖f‖ ^ 2 *
          (2 * ((latSpacing L)⁻¹ ^ 2 *
            ‖(latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩‖ ^ 2 + ‖ψ‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ψ (by positivity)) (by positivity)
    _ = 48 * ‖f‖ ^ 4 * ((latSpacing L)⁻¹ ^ 2 *
          ‖(latHf Λ L).toPMap ⟨ψ, finiteParticle_le_dGamma_ofCLM _ _ hψ⟩‖ ^ 2 + ‖ψ‖ ^ 2) := by ring

/-! #### Finite-particle velocity, kinetic, and perturbation linear maps -/

def latFieldFin (Λ : ℝ) (L : ℕ) (μ : Fin 3) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) where
  toFun ψ := ⟨fieldOp (latCouplingVec Λ L μ) ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩,
    fieldOp_mem_finiteParticle _ ψ.2⟩
  map_add' ψ φ := Subtype.ext ((fieldOp (latCouplingVec Λ L μ)).map_add
    ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ ⟨φ.1, finiteParticle_le_createDomain _ φ.2⟩)
  map_smul' c ψ := Subtype.ext ((fieldOp (latCouplingVec Λ L μ)).map_smul c
    ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩)

def latHfFin (Λ : ℝ) (L : ℕ) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) where
  toFun ψ := ⟨(latHf Λ L).toPMap ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩,
    dGamma_ofCLM_mem_finiteParticle _ _ ψ.2⟩
  map_add' ψ φ := Subtype.ext ((latHf Λ L).toPMap.map_add
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩ ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩)
  map_smul' c ψ := Subtype.ext ((latHf Λ L).toPMap.map_smul c
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩)

def latPfFin (Λ : ℝ) (L : ℕ) (μ : Fin 3) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) where
  toFun ψ := ⟨(latPf Λ L μ).toPMap ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩,
    dGamma_ofCLM_mem_finiteParticle _ _ ψ.2⟩
  map_add' ψ φ := Subtype.ext ((latPf Λ L μ).toPMap.map_add
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩ ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩)
  map_smul' c ψ := Subtype.ext ((latPf Λ L μ).toPMap.map_smul c
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩)

def latPi0Fin (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) :=
  (P μ : ℂ) • LinearMap.id - latPfFin Λ L μ

def latPi1Fin (Λ : ℝ) (e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) :=
  latPi0Fin Λ L P μ - (e : ℂ) • latFieldFin Λ L μ

def latK0Fin (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) :=
  ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi0Fin Λ L P μ).comp (latPi0Fin Λ L P μ)

def latK1Fin (Λ m e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) :=
  ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi1Fin Λ e L P μ).comp (latPi1Fin Λ e L P μ)

def latVFin (Λ m e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) :
    finiteParticle (LatSpace Λ L) →ₗ[ℂ] finiteParticle (LatSpace Λ L) :=
  latK1Fin Λ m e L P - latK0Fin Λ m L P

lemma latFreeHam_apply_finiteParticle (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ)
    (ψ : finiteParticle (LatSpace Λ L)) :
    (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩ =
      (latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1 := by
  apply lp.ext; funext n
  have hpi : ∀ μ : Fin 3, ∀ φ : finiteParticle (LatSpace Λ L),
      (latPi0Fin Λ L P μ φ).1 n = latPi0Sector Λ L P μ n (φ.1 n) := fun μ φ => by
    change ((P μ : ℂ) • φ.1 - (dGamma (SelfAdjointOperator.ofCLM (latMomCLM Λ L μ)
      (latMomCLM_isSelfAdjoint Λ L μ))).toPMap ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩) n = _
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, dGamma_ofCLM_apply]
    rfl
  change latFreeSector Λ m L P n (ψ.1 n) = ((latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1) n
  rw [lp.coeFn_add, Pi.add_apply]
  have hHf : (latHfFin Λ L ψ).1 n = dGammaSectorBounded n (latOmegaCLM Λ L) (ψ.1 n) := by
    change ((dGamma (SelfAdjointOperator.ofCLM (latOmegaCLM Λ L)
      (latOmegaCLM_isSelfAdjoint Λ L))).toPMap ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩) n = _
    rw [dGamma_ofCLM_apply]
  have hK0 : (latK0Fin Λ m L P ψ).1 n =
      ((1 / (2 * m) : ℝ) : ℂ) •
        (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) (ψ.1 n) := by
    change (((1 / (2 * m) : ℝ) : ℂ) •
      ∑ μ : Fin 3, (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1) n = _
    rw [lp.coeFn_smul, Pi.smul_apply, sum_apply]
    congr 1
    have hsum_eval : ∀ (s : Finset (Fin 3)) (f : Fin 3 → FockSpace (LatSpace Λ L)),
        (∑ μ ∈ s, f μ) n = ∑ μ ∈ s, (f μ) n := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
    rw [hsum_eval]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hpi μ (latPi0Fin Λ L P μ ψ), hpi μ ψ]; rfl
  rw [hK0, hHf]; rfl

lemma latFieldFin_sym (Λ : ℝ) (L : ℕ) (μ : Fin 3) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latFieldFin Λ L μ φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latFieldFin Λ L μ ψ).1⟫_ℂ :=
  fieldOp_isFormalAdjoint (latCouplingVec Λ L μ)
    ⟨φ.1, finiteParticle_le_createDomain _ φ.2⟩ ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩

lemma latHfFin_sym (Λ : ℝ) (L : ℕ) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latHfFin Λ L φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latHfFin Λ L ψ).1⟫_ℂ :=
  (latHf Λ L).isSymmetric
    ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩ ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩

lemma latPfFin_sym (Λ : ℝ) (L : ℕ) (μ : Fin 3) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latPfFin Λ L μ φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latPfFin Λ L μ ψ).1⟫_ℂ :=
  (latPf Λ L μ).isSymmetric
    ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩ ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩

lemma latPi0Fin_sym (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3)
    (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latPi0Fin Λ L P μ φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latPi0Fin Λ L P μ ψ).1⟫_ℂ := by
  change ⟪(P μ : ℂ) • φ.1 - (latPfFin Λ L μ φ).1, ψ.1⟫_ℂ =
    ⟪φ.1, (P μ : ℂ) • ψ.1 - (latPfFin Λ L μ ψ).1⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    latPfFin_sym]

lemma latPi1Fin_sym (Λ e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3)
    (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latPi1Fin Λ e L P μ φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latPi1Fin Λ e L P μ ψ).1⟫_ℂ := by
  change ⟪(latPi0Fin Λ L P μ φ).1 - (e : ℂ) • (latFieldFin Λ L μ φ).1, ψ.1⟫_ℂ =
    ⟪φ.1, (latPi0Fin Λ L P μ ψ).1 - (e : ℂ) • (latFieldFin Λ L μ ψ).1⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    latPi0Fin_sym, latFieldFin_sym]

lemma latK0Fin_sym (Λ m : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latK0Fin Λ m L P φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ := by
  change ⟪((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ φ)).1, ψ.1⟫_ℂ =
    ⟪φ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [latPi0Fin_sym, latPi0Fin_sym]

lemma latK1Fin_sym (Λ m e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latK1Fin Λ m e L P φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latK1Fin Λ m e L P ψ).1⟫_ℂ := by
  change ⟪((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ φ)).1, ψ.1⟫_ℂ =
    ⟪φ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [latPi1Fin_sym, latPi1Fin_sym]

lemma latVFin_sym (Λ m e : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (φ ψ : finiteParticle (LatSpace Λ L)) :
    ⟪(latVFin Λ m e L P φ).1, ψ.1⟫_ℂ = ⟪φ.1, (latVFin Λ m e L P ψ).1⟫_ℂ := by
  change ⟪(latK1Fin Λ m e L P φ).1 - (latK0Fin Λ m L P φ).1, ψ.1⟫_ℂ =
    ⟪φ.1, (latK1Fin Λ m e L P ψ).1 - (latK0Fin Λ m L P ψ).1⟫_ℂ
  rw [inner_sub_left, inner_sub_right, latK1Fin_sym, latK0Fin_sym]

lemma latHfFin_apply (Λ : ℝ) (L : ℕ) (ψ : finiteParticle (LatSpace Λ L)) (n : ℕ) :
    (latHfFin Λ L ψ).1 n = dGammaSectorBounded n (latOmegaCLM Λ L) (ψ.1 n) :=
  dGamma_ofCLM_apply (latOmegaCLM Λ L) (latOmegaCLM_isSelfAdjoint Λ L)
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩ n

lemma latPfFin_apply (Λ : ℝ) (L : ℕ) (μ : Fin 3) (ψ : finiteParticle (LatSpace Λ L)) (n : ℕ) :
    (latPfFin Λ L μ ψ).1 n = dGammaSectorBounded n (latMomCLM Λ L μ) (ψ.1 n) :=
  dGamma_ofCLM_apply (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ)
    ⟨ψ.1, finiteParticle_le_dGamma_ofCLM _ _ ψ.2⟩ n

lemma latPi0Fin_comm_latHfFin (Λ : ℝ) (L : ℕ) (P : Fin 3 → ℝ) (μ : Fin 3)
    (ψ : finiteParticle (LatSpace Λ L)) :
    latPi0Fin Λ L P μ (latHfFin Λ L ψ) = latHfFin Λ L (latPi0Fin Λ L P μ ψ) := by
  apply Subtype.ext; apply lp.ext; funext n
  have hL : (latPi0Fin Λ L P μ (latHfFin Λ L ψ)).1 n =
      latPi0Sector Λ L P μ n (dGammaSectorBounded n (latOmegaCLM Λ L) (ψ.1 n)) := by
    change ((P μ : ℂ) • (latHfFin Λ L ψ).1 - (latPfFin Λ L μ (latHfFin Λ L ψ)).1) n = _
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, latPfFin_apply, latHfFin_apply]
    rfl
  have hR : (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1 n =
      dGammaSectorBounded n (latOmegaCLM Λ L) (latPi0Sector Λ L P μ n (ψ.1 n)) := by
    rw [latHfFin_apply]
    congr 1
    change ((P μ : ℂ) • ψ.1 - (latPfFin Λ L μ ψ).1) n = _
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, latPfFin_apply]
    rfl
  rw [hL, hR]
  exact congrArg (fun T => T (ψ.1 n)) (latPi0Sector_comm_latOmegaSector Λ L P μ n)

/-- Exact Coulomb gauge commutator on `finiteParticle`: `∑_μ [P_{f,μ}^{(L)}, A_{L,μ}] ψ = 0`. -/
lemma latPfFin_comm_latFieldFin_sum (Λ : ℝ) (L : ℕ) (ψ : finiteParticle (LatSpace Λ L)) :
    ∑ μ : Fin 3, ((latPfFin Λ L μ (latFieldFin Λ L μ ψ)).1 -
      (latFieldFin Λ L μ (latPfFin Λ L μ ψ)).1) = 0 := by
  have hterm : ∀ μ : Fin 3,
      (latPfFin Λ L μ (latFieldFin Λ L μ ψ)).1 - (latFieldFin Λ L μ (latPfFin Λ L μ ψ)).1 =
        conjField (latMomCLM Λ L μ (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ := fun μ =>
    dGamma_ofCLM_comm_fieldOp_finiteParticle (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ)
      (latCouplingVec Λ L μ) ψ.2
  simp_rw [hterm]
  apply lp.ext; funext n
  have hsum_eval : ∀ (s : Finset (Fin 3)) (f : Fin 3 → FockSpace (LatSpace Λ L)),
      (∑ μ ∈ s, f μ) n = ∑ μ ∈ s, (f μ) n := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_eval]
  change ∑ μ : Fin 3, ((create (latMomCLM Λ L μ (latCouplingVec Λ L μ))
        ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ n) -
      (annihilate (latMomCLM Λ L μ (latCouplingVec Λ L μ))
        ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ n)) = 0
  rw [Finset.sum_sub_distrib]
  have hcr : (∑ μ : Fin 3, create (latMomCLM Λ L μ (latCouplingVec Λ L μ))
      ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ n) = 0 := by
    cases n with
    | zero =>
      refine Finset.sum_eq_zero fun μ _ => ?_
      exact create_apply_zero _ _
    | succ m =>
      have hcr0 : createSector m (0 : LatSpace Λ L) = 0 := by
        have := createSector_smul m (0 : ℂ) (0 : LatSpace Λ L); simpa using this
      have hlin : ∀ (s : Finset (Fin 3)) (g : Fin 3 → LatSpace Λ L),
          ∑ μ ∈ s, createSector m (g μ) (ψ.1 m) = createSector m (∑ μ ∈ s, g μ) (ψ.1 m) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [hcr0]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, createSector_add]; rfl
      change ∑ μ : Fin 3, createSector m (latMomCLM Λ L μ (latCouplingVec Λ L μ)) (ψ.1 m) = 0
      rw [hlin, latCouplingVec_coulomb, hcr0]; simp
  have hann : (∑ μ : Fin 3, annihilate (latMomCLM Λ L μ (latCouplingVec Λ L μ))
      ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ n) = 0 := by
    have hann0 : annihilateSector n (0 : LatSpace Λ L) = 0 := by
      have := annihilateSector_smul n (0 : ℂ) (0 : LatSpace Λ L); simpa using this
    have hlin : ∀ (s : Finset (Fin 3)) (g : Fin 3 → LatSpace Λ L),
        ∑ μ ∈ s, annihilateSector n (g μ) (ψ.1 (n + 1)) =
          annihilateSector n (∑ μ ∈ s, g μ) (ψ.1 (n + 1)) := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp [hann0]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, annihilateSector_add]; rfl
    change ∑ μ : Fin 3, annihilateSector n (latMomCLM Λ L μ (latCouplingVec Λ L μ)) (ψ.1 (n + 1)) = 0
    rw [hlin, latCouplingVec_coulomb, hann0]; simp
  rw [hcr, hann, sub_self]

/-- Exact expansion `V ψ = -(e/m) ∑ A_μ π_{0,μ} ψ + (e²/(2m)) ∑ A_μ² ψ`. -/
lemma latVFin_eq_pi0 (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) (L : ℕ) (P : Fin 3 → ℝ)
    (ψ : finiteParticle (LatSpace Λ L)) :
    (latVFin Λ m e L P ψ).1 =
      -((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 +
      ((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1 := by
  have hcoul := latPfFin_comm_latFieldFin_sum Λ L ψ
  have hpi_comm : ∑ μ : Fin 3, ((latPi0Fin Λ L P μ (latFieldFin Λ L μ ψ)).1 -
      (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1) = 0 := by
    have hpt : ∀ μ : Fin 3,
        (latPi0Fin Λ L P μ (latFieldFin Λ L μ ψ)).1 - (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 =
        -((latPfFin Λ L μ (latFieldFin Λ L μ ψ)).1 - (latFieldFin Λ L μ (latPfFin Λ L μ ψ)).1) := fun μ => by
      change ((P μ : ℂ) • (latFieldFin Λ L μ ψ).1 - (latPfFin Λ L μ (latFieldFin Λ L μ ψ)).1) -
          (latFieldFin Λ L μ ((P μ : ℂ) • ψ - latPfFin Λ L μ ψ)).1 = _
      rw [map_sub, map_smul]; change _ - ((P μ : ℂ) • (latFieldFin Λ L μ ψ).1 - _) = _; abel
    simp_rw [hpt, Finset.sum_neg_distrib, hcoul, neg_zero]
  have hsum_diff : ∑ μ : Fin 3, ((latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1 -
      (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1) =
      -(2 * (e : ℂ)) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 +
      ((e : ℂ) ^ 2) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1 := by
    have hexp : ∀ μ : Fin 3,
        (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1 -
          (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1 =
        -(2 * (e : ℂ)) • (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 +
        ((e : ℂ) ^ 2) • (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1 -
        (e : ℂ) • ((latPi0Fin Λ L P μ (latFieldFin Λ L μ ψ)).1 -
          (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1) := fun μ => by
      have h1 : latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ) =
          latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ) -
          (e : ℂ) • latPi0Fin Λ L P μ (latFieldFin Λ L μ ψ) -
          (e : ℂ) • latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ) +
          ((e : ℂ) ^ 2) • latFieldFin Λ L μ (latFieldFin Λ L μ ψ) := by
        simp only [latPi1Fin, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
          smul_sub, smul_smul, sq]
        abel
      have h1' := congrArg Subtype.val h1
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower] at h1'
      rw [h1']; module
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      hpi_comm, smul_zero, sub_zero]
  have hV : (latVFin Λ m e L P ψ).1 =
      ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, ((latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1 -
        (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1) := by
    change ((1 / (2 * m) : ℝ) : ℂ) • (∑ μ : Fin 3, (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1) -
        ((1 / (2 * m) : ℝ) : ℂ) • (∑ μ : Fin 3, (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1) = _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hV, hsum_diff, smul_add, smul_smul, smul_smul]
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  congr 1
  · congr 1; push_cast; field_simp [hm_ne]
  · congr 1; push_cast; field_simp [hm_ne]

/-- Exact expansion `-V ψ = (e/m) ∑ A_μ π_{1,μ} ψ + (e²/(2m)) ∑ A_μ² ψ`. -/
lemma neg_latVFin_eq_pi1 (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) (L : ℕ) (P : Fin 3 → ℝ)
    (ψ : finiteParticle (LatSpace Λ L)) :
    -(latVFin Λ m e L P ψ).1 =
      ((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1 +
      ((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1 := by
  rw [latVFin_eq_pi0 Λ hm e L P ψ]
  have hpi1 : ∀ μ : Fin 3, (latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1 =
      (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 -
        (e : ℂ) • (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1 := fun μ => by
    change (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ - (e : ℂ) • latFieldFin Λ L μ ψ)).1 = _
    rw [map_sub, map_smul]; rfl
  simp_rw [hpi1, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_smul]
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hc1 : ((e / m : ℝ) : ℂ) * (e : ℂ) - ((e ^ 2 / (2 * m) : ℝ) : ℂ) =
      ((e ^ 2 / (2 * m) : ℝ) : ℂ) := by push_cast; field_simp [hm_ne]; ring
  rw [neg_add, neg_smul, neg_neg]
  module

/-- Exact commutator identity for `K_1` and `H_f` on `finiteParticle`:
`2 Re ⟪K_1 ψ, H_f ψ⟫ = (1/m) ∑ Re ⟪π_{1,μ} ψ, H_f (π_{1,μ} ψ)⟫ + (e/m) ∑ Re ⟪π_{1,μ} ψ, conjField (ω_L u_μ) ψ⟫`. -/
lemma two_re_inner_latK1Fin_latHfFin (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) (L : ℕ) (P : Fin 3 → ℝ)
    (ψ : finiteParticle (LatSpace Λ L)) :
    2 * (⟪(latK1Fin Λ m e L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re =
      (1 / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re +
      (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re := by
  have hcomm : ∀ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latHfFin Λ L ψ)).1 =
        (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1 +
        (e : ℂ) • conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ := fun μ => by
    have h0 := congrArg Subtype.val (latPi0Fin_comm_latHfFin Λ L P μ ψ)
    have hA : (latHfFin Λ L (latFieldFin Λ L μ ψ)).1 - (latFieldFin Λ L μ (latHfFin Λ L ψ)).1 =
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩ :=
      dGamma_ofCLM_comm_fieldOp_finiteParticle (latOmegaCLM Λ L)
        (latOmegaCLM_isSelfAdjoint Λ L) (latCouplingVec Λ L μ) ψ.2
    have hL : (latPi1Fin Λ e L P μ (latHfFin Λ L ψ)).1 =
        (latPi0Fin Λ L P μ (latHfFin Λ L ψ)).1 - (e : ℂ) • (latFieldFin Λ L μ (latHfFin Λ L ψ)).1 := rfl
    have hR : (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1 =
        (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1 - (e : ℂ) • (latHfFin Λ L (latFieldFin Λ L μ ψ)).1 := by
      change (latHfFin Λ L (latPi0Fin Λ L P μ ψ - (e : ℂ) • latFieldFin Λ L μ ψ)).1 = _
      rw [map_sub, map_smul]; rfl
    rw [hL, hR, h0, ← hA, smul_sub]; abel
  change 2 * (⟪((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1, (latHfFin Λ L ψ).1⟫_ℂ).re = _
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, sum_inner, Complex.re_sum]
  have hterm : ∀ μ : Fin 3,
      (⟪(latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1, (latHfFin Λ L ψ).1⟫_ℂ).re =
        (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re +
        e * (⟪(latPi1Fin Λ e L P μ ψ).1,
          conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
            ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re := fun μ => by
    rw [latPi1Fin_sym, hcomm μ, inner_add_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hm.ne']

/-- Wrapper of `norm_fieldOp_sq_le_latHf` in `latFieldFin`/`latHfFin` normal form. -/
lemma norm_latFieldFin_sq_le_latHfFin (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3)
    (φ : finiteParticle (LatSpace Λ L)) :
    ‖(latFieldFin Λ L μ φ).1‖ ^ 2 ≤
      (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) * (⟪φ.1, (latHfFin Λ L φ).1⟫_ℂ).re +
        2 * ‖latCouplingVec Λ L μ‖ ^ 2 * ‖φ.1‖ ^ 2 :=
  norm_fieldOp_sq_le_latHf Λ hL (latCouplingVec Λ L μ)
    ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩

/-- Wrapper of `norm_conjField_sq_le_latHf` in `latHfFin` normal form. -/
lemma norm_conjField_sq_le_latHfFin (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (g : LatSpace Λ L)
    (φ : finiteParticle (LatSpace Λ L)) :
    ‖conjField g ⟨φ.1, finiteParticle_le_createDomain g φ.2⟩‖ ^ 2 ≤
      (4 * ‖g‖ ^ 2 / latSpacing L) * (⟪φ.1, (latHfFin Λ L φ).1⟫_ℂ).re +
        2 * ‖g‖ ^ 2 * ‖φ.1‖ ^ 2 :=
  norm_conjField_sq_le_latHf Λ hL g ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩

/-- Wrapper of `norm_fieldOp_fieldOp_sq_le_latHf` in `latFieldFin`/`latHfFin` normal form. -/
lemma norm_latFieldFin_sq_sq_le_latHfFin (Λ : ℝ) {L : ℕ} (hL : 1 ≤ L) (μ : Fin 3)
    (ψ : finiteParticle (LatSpace Λ L)) :
    ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ^ 2 ≤
      48 * ‖latCouplingVec Λ L μ‖ ^ 4 *
        ((latSpacing L)⁻¹ ^ 2 * ‖(latHfFin Λ L ψ).1‖ ^ 2 + ‖ψ.1‖ ^ 2) :=
  norm_fieldOp_fieldOp_sq_le_latHf Λ hL (latCouplingVec Λ L μ) ψ.2

/-- Relative `H_0`-boundedness of `latVFin` on `finiteParticle`. -/
lemma exists_rel_bound_latVFin (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) :
    ∃ M M₀ : ℝ, 0 ≤ M ∧ 0 ≤ M₀ ∧
      ∀ ψ : finiteParticle (LatSpace Λ L),
        ‖(latVFin Λ m e L P ψ).1‖ ≤
          M * ‖(latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩‖ +
          M₀ * ‖ψ.1‖ := by
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  set U : ℝ := ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set U2 : ℝ := ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set C_A1 : ℝ := (|e| / m) * (2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) * U
  set C_A2 : ℝ := (e ^ 2 / (2 * m)) * Real.sqrt 48 * U2
  refine ⟨C_A1 + C_A2 * (latSpacing L)⁻¹, C_A1 + C_A2, by positivity, by positivity, fun ψ => ?_⟩
  set H0ψ := (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
  have hH0_split : H0ψ = (latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1 :=
    latFreeHam_apply_finiteParticle Λ m L P ψ
  have hH0_pyth : ‖(latK0Fin Λ m L P ψ).1‖ ^ 2 + ‖(latHfFin Λ L ψ).1‖ ^ 2 +
      2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re = ‖H0ψ‖ ^ 2 := by
    rw [hH0_split, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
  have hK0_Hf_eq : 2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re =
      (1 / m) * ∑ μ : Fin 3, (⟪(latPi0Fin Λ L P μ ψ).1, (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re := by
    change 2 * (⟪((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
        (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1, (latHfFin Λ L ψ).1⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, sum_inner, Complex.re_sum]
    have ht : ∀ μ : Fin 3,
        (⟪(latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1, (latHfFin Λ L ψ).1⟫_ℂ).re =
          (⟪(latPi0Fin Λ L P μ ψ).1, (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re := fun μ => by
      rw [latPi0Fin_sym, latPi0Fin_comm_latHfFin]
    simp_rw [ht]; field_simp [hm.ne']
  have hHf_nn : ∀ φ : finiteParticle (LatSpace Λ L), 0 ≤ (⟪φ.1, (latHfFin Λ L φ).1⟫_ℂ).re := fun φ => by
    have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_zero Λ hL)).2 ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩
    rw [zero_mul] at h
    exact h
  have hK0_nn : 0 ≤ (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re := by
    change 0 ≤ (⟪ψ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => ?_)
    rw [← latPi0Fin_sym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _
  have hK0_le_H0 : ‖(latK0Fin Λ m L P ψ).1‖ ≤ ‖H0ψ‖ := by
    have hcross_nn : 0 ≤ 2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re := by
      rw [hK0_Hf_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => hHf_nn _)
    have hsq : ‖(latK0Fin Λ m L P ψ).1‖ ^ 2 ≤ ‖H0ψ‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(latHfFin Λ L ψ).1‖]
    nlinarith [norm_nonneg (latK0Fin Λ m L P ψ).1, norm_nonneg H0ψ]
  have hHf_le_H0 : ‖(latHfFin Λ L ψ).1‖ ≤ ‖H0ψ‖ :=
    norm_latHf_le_latFreeHam Λ hm hL P ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
  have hpi0_norm_le : ∀ μ : Fin 3, ‖(latPi0Fin Λ L P μ ψ).1‖ ^ 2 ≤ 2 * m * ‖ψ.1‖ * ‖H0ψ‖ := fun μ => by
    have h1 : (1 / (2 * m)) * ‖(latPi0Fin Λ L P μ ψ).1‖ ^ 2 ≤ (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re := by
      change _ ≤ (⟪ψ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ ν : Fin 3,
        (latPi0Fin Λ L P ν (latPi0Fin Λ L P ν ψ)).1⟫_ℂ).re
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm_eq : ∀ ν : Fin 3,
          (⟪ψ.1, (latPi0Fin Λ L P ν (latPi0Fin Λ L P ν ψ)).1⟫_ℂ).re =
            ‖(latPi0Fin Λ L P ν ψ).1‖ ^ 2 := fun ν => by
        rw [← latPi0Fin_sym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp_rw [hterm_eq]
      exact Finset.single_le_sum (f := fun ν : Fin 3 => ‖(latPi0Fin Λ L P ν ψ).1‖ ^ 2)
        (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
    have h2 : (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re ≤ ‖ψ.1‖ * ‖H0ψ‖ :=
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left hK0_le_H0 (norm_nonneg _))
    have h3 : (1 / (2 * m)) * ‖(latPi0Fin Λ L P μ ψ).1‖ ^ 2 ≤ ‖ψ.1‖ * ‖H0ψ‖ := h1.trans h2
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h3
    linarith
  have hpi0_Hf_le : ∀ μ : Fin 3,
      (⟪(latPi0Fin Λ L P μ ψ).1, (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re ≤ m * ‖H0ψ‖ ^ 2 := fun μ => by
    have h1 : (⟪(latPi0Fin Λ L P μ ψ).1, (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re ≤
        ∑ ν : Fin 3, (⟪(latPi0Fin Λ L P ν ψ).1, (latHfFin Λ L (latPi0Fin Λ L P ν ψ)).1⟫_ℂ).re :=
      Finset.single_le_sum
        (f := fun ν : Fin 3 => (⟪(latPi0Fin Λ L P ν ψ).1, (latHfFin Λ L (latPi0Fin Λ L P ν ψ)).1⟫_ℂ).re)
        (fun ν _ => hHf_nn _) (Finset.mem_univ μ)
    have h2 : (1 / m) * ∑ ν : Fin 3, (⟪(latPi0Fin Λ L P ν ψ).1, (latHfFin Λ L (latPi0Fin Λ L P ν ψ)).1⟫_ℂ).re ≤
        ‖H0ψ‖ ^ 2 := by
      rw [← hK0_Hf_eq]; nlinarith [sq_nonneg ‖(latK0Fin Λ m L P ψ).1‖, sq_nonneg ‖(latHfFin Λ L ψ).1‖]
    have h3 : (1 / m) * (⟪(latPi0Fin Λ L P μ ψ).1, (latHfFin Λ L (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re ≤ ‖H0ψ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    rw [one_div, inv_mul_le_iff₀ hm] at h3
    linarith
  have hA1_le : ∀ μ : Fin 3,
      ‖(latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ ≤
        (2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) * ‖latCouplingVec Λ L μ‖ *
          (‖H0ψ‖ + ‖ψ.1‖) := fun μ => by
    have hbd := norm_latFieldFin_sq_le_latHfFin Λ hL μ (latPi0Fin Λ L P μ ψ)
    have hA_sq : ‖(latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ ^ 2 ≤
        (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) * (m * ‖H0ψ‖ ^ 2) +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (2 * m * ‖ψ.1‖ * ‖H0ψ‖) := by
      refine hbd.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (hpi0_Hf_le μ) (by positivity)
      · exact mul_le_mul_of_nonneg_left (hpi0_norm_le μ) (by positivity)
    have hH0_le_sum : ‖H0ψ‖ ^ 2 ≤ (‖H0ψ‖ + ‖ψ.1‖) ^ 2 := by
      nlinarith [norm_nonneg H0ψ, norm_nonneg ψ.1]
    have hsq_rhs : ‖(latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ ^ 2 ≤
        ((2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) *
          ‖latCouplingVec Λ L μ‖ * (‖H0ψ‖ + ‖ψ.1‖)) ^ 2 := by
      have hc1 : (2 * Real.sqrt (m / latSpacing L)) ^ 2 = 4 * m / latSpacing L := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hc2 : (Real.sqrt (2 * m)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
      have hc_le : 4 * m / latSpacing L + 2 * m ≤
          (2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) ^ 2 := by
        have hcross_nn : 0 ≤ 2 * (2 * Real.sqrt (m / latSpacing L)) * Real.sqrt (2 * m) := by positivity
        nlinarith
      calc ‖(latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ ^ 2
          ≤ (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) * (m * (‖H0ψ‖ + ‖ψ.1‖) ^ 2) +
              2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (m * (‖H0ψ‖ + ‖ψ.1‖) ^ 2) := by
            have ha := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hH0_le_sum hm.le)
              (show 0 ≤ 4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L by positivity)
            have hb : 2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (2 * m * ‖ψ.1‖ * ‖H0ψ‖) ≤
                2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (m * (‖H0ψ‖ + ‖ψ.1‖) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [sq_nonneg ‖H0ψ‖, sq_nonneg ‖ψ.1‖]
            linarith
        _ = (4 * m / latSpacing L + 2 * m) * ‖latCouplingVec Λ L μ‖ ^ 2 * (‖H0ψ‖ + ‖ψ.1‖) ^ 2 := by ring
        _ ≤ (2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) ^ 2 *
              ‖latCouplingVec Λ L μ‖ ^ 2 * (‖H0ψ‖ + ‖ψ.1‖) ^ 2 := by gcongr
        _ = ((2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) *
              ‖latCouplingVec Λ L μ‖ * (‖H0ψ‖ + ‖ψ.1‖)) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_rhs
  have hA2_le : ∀ μ : Fin 3,
      ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ≤
        Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 * ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖) := fun μ => by
    have hbd := norm_latFieldFin_sq_sq_le_latHfFin Λ hL μ ψ
    have hsq : ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ^ 2 ≤
        (Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 * ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖)) ^ 2 := by
      have hHf_sq : ‖(latHfFin Λ L ψ).1‖ ^ 2 ≤ ‖H0ψ‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hHf_le_H0
      have hsum_sq : (latSpacing L)⁻¹ ^ 2 * ‖H0ψ‖ ^ 2 + ‖ψ.1‖ ^ 2 ≤
          ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖) ^ 2 := by
        nlinarith [mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg H0ψ), norm_nonneg ψ.1]
      calc ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ^ 2
          ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 * ((latSpacing L)⁻¹ ^ 2 * ‖(latHfFin Λ L ψ).1‖ ^ 2 + ‖ψ.1‖ ^ 2) := hbd
        _ ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 * ((latSpacing L)⁻¹ ^ 2 * ‖H0ψ‖ ^ 2 + ‖ψ.1‖ ^ 2) := by gcongr
        _ ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 * ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖) ^ 2 := by gcongr
        _ = (Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 * ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [latVFin_eq_pi0 Λ hm e L P ψ]
  calc ‖-((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1 +
          ((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖
      ≤ ‖-((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ +
        ‖((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ :=
        norm_add_le _ _
    _ = (|e| / m) * ‖∑ μ : Fin 3, (latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖ +
        (e ^ 2 / (2 * m)) * ‖∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ := by
        rw [norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hm, Real.norm_of_nonneg (by positivity)]
    _ ≤ (|e| / m) * (∑ μ : Fin 3, ‖(latFieldFin Λ L μ (latPi0Fin Λ L P μ ψ)).1‖) +
        (e ^ 2 / (2 * m)) * (∑ μ : Fin 3, ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖) := by
        gcongr
        · exact norm_sum_le _ _
        · exact norm_sum_le _ _
    _ ≤ (|e| / m) * (∑ μ : Fin 3, (2 * Real.sqrt (m / latSpacing L) + Real.sqrt (2 * m)) *
          ‖latCouplingVec Λ L μ‖ * (‖H0ψ‖ + ‖ψ.1‖)) +
        (e ^ 2 / (2 * m)) * (∑ μ : Fin 3, Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 *
          ((latSpacing L)⁻¹ * ‖H0ψ‖ + ‖ψ.1‖)) := by
        gcongr with μ
        · exact hA1_le μ
        · exact hA2_le μ
    _ = (C_A1 + C_A2 * (latSpacing L)⁻¹) * ‖H0ψ‖ + (C_A1 + C_A2) * ‖ψ.1‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        dsimp only [C_A1, C_A2, U, U2]; ring

/-- Core energy estimate along the convex path `H_t = (1 - t) K_0 + t K_1 + H_f` (`t ∈ [0, 1]`). -/
private lemma latConvex_core_energy_bound (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : finiteParticle (LatSpace Λ L),
        let H0ψ := (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
        let Htψ := H0ψ + (t : ℂ) • (latVFin Λ m e L P ψ).1
        let Ktψ := (((1 - t : ℝ) : ℂ) • (latK0Fin Λ m L P ψ).1) + ((t : ℂ) • (latK1Fin Λ m e L P ψ).1)
        (∀ μ : Fin 3, t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2 ≤ 2 * m * ‖ψ.1‖ * ‖Htψ‖) ∧
        ‖Ktψ‖ ^ 2 + ‖(latHfFin Λ L ψ).1‖ ^ 2 +
          (t / m) * ∑ μ : Fin 3,
            (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re ≤
          2 * ‖Htψ‖ ^ 2 + D₀ * ‖ψ.1‖ ^ 2 := by
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  set W : ℝ := ∑ μ : Fin 3, ‖latOmegaCLM Λ L (latCouplingVec Λ L μ)‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set α_c : ℝ := 2 * (|e| / m) * Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * W
  have hα_c : 0 ≤ α_c := by positivity
  set D₀ : ℝ := α_c ^ 2 + α_c
  refine ⟨D₀, by positivity, fun t ht ψ => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  set H0ψ := (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
  set Htψ := H0ψ + (t : ℂ) • (latVFin Λ m e L P ψ).1
  set Ktψ := (((1 - t : ℝ) : ℂ) • (latK0Fin Λ m L P ψ).1) + ((t : ℂ) • (latK1Fin Λ m e L P ψ).1)
  have hHt_eq : Htψ = Ktψ + (latHfFin Λ L ψ).1 := by
    dsimp only [Htψ, Ktψ, H0ψ]
    rw [latFreeHam_apply_finiteParticle]
    change ((latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1) +
        (t : ℂ) • ((latK1Fin Λ m e L P ψ).1 - (latK0Fin Λ m L P ψ).1) = _
    push_cast; module
  have hHf_nn : ∀ φ : finiteParticle (LatSpace Λ L), 0 ≤ (⟪φ.1, (latHfFin Λ L φ).1⟫_ℂ).re := fun φ => by
    have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_zero Λ hL)).2 ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩
    rw [zero_mul] at h
    exact h
  have hK0_val : (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re =
      (1 / (2 * m)) * ∑ μ : Fin 3, ‖(latPi0Fin Λ L P μ ψ).1‖ ^ 2 := by
    change (⟪ψ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← latPi0Fin_sym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hK1_val : (⟪ψ.1, (latK1Fin Λ m e L P ψ).1⟫_ℂ).re =
      (1 / (2 * m)) * ∑ μ : Fin 3, ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2 := by
    change (⟪ψ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← latPi1Fin_sym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hHt_inner : (⟪ψ.1, Htψ⟫_ℂ).re =
      (1 - t) * (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re +
      t * (⟪ψ.1, (latK1Fin Λ m e L P ψ).1⟫_ℂ).re +
      (⟪ψ.1, (latHfFin Λ L ψ).1⟫_ℂ).re := by
    rw [hHt_eq]; dsimp only [Ktψ]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hHt_cs : (⟪ψ.1, Htψ⟫_ℂ).re ≤ ‖ψ.1‖ * ‖Htψ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hK0_nn : 0 ≤ (⟪ψ.1, (latK0Fin Λ m L P ψ).1⟫_ℂ).re := by
    rw [hK0_val]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK1_nn : 0 ≤ (⟪ψ.1, (latK1Fin Λ m e L P ψ).1⟫_ℂ).re := by
    rw [hK1_val]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hHf_le_Ht : (⟪ψ.1, (latHfFin Λ L ψ).1⟫_ℂ).re ≤ ‖ψ.1‖ * ‖Htψ‖ := by
    linarith [mul_nonneg (sub_nonneg.mpr ht1) hK0_nn, mul_nonneg ht0 hK1_nn]
  have ht_pi1_le : ∀ μ : Fin 3, t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2 ≤ 2 * m * ‖ψ.1‖ * ‖Htψ‖ := fun μ => by
    have h1 : ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2 ≤ ∑ ν : Fin 3, ‖(latPi1Fin Λ e L P ν ψ).1‖ ^ 2 :=
      Finset.single_le_sum (f := fun ν : Fin 3 => ‖(latPi1Fin Λ e L P ν ψ).1‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have h2 : t * (⟪ψ.1, (latK1Fin Λ m e L P ψ).1⟫_ℂ).re ≤ ‖ψ.1‖ * ‖Htψ‖ := by
      linarith [mul_nonneg (sub_nonneg.mpr ht1) hK0_nn, hHf_nn ψ]
    rw [hK1_val] at h2
    have h3 : t * ((1 / (2 * m)) * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2) ≤ ‖ψ.1‖ * ‖Htψ‖ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) ht0).trans h2
    have h4 : (1 / (2 * m)) * (t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2) ≤ ‖ψ.1‖ * ‖Htψ‖ := by linarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h4
    linarith
  refine ⟨ht_pi1_le, ?_⟩
  have hK0_Hf_nn : 0 ≤ 2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re := by
    change 0 ≤ 2 * (⟪((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi0Fin Λ L P μ (latPi0Fin Λ L P μ ψ)).1, (latHfFin Λ L ψ).1⟫_ℂ).re
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, sum_inner, Complex.re_sum]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => ?_))
    rw [latPi0Fin_sym, latPi0Fin_comm_latHfFin]
    exact hHf_nn _
  have hcross_bd : |t * (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re| ≤
      ‖Htψ‖ ^ 2 + D₀ * ‖ψ.1‖ ^ 2 := by
    have hterm_bd : ∀ μ : Fin 3,
        |t * (⟪(latPi1Fin Λ e L P μ ψ).1,
            conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
              ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re| ≤
          2 * Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) *
            ‖latOmegaCLM Λ L (latCouplingVec Λ L μ)‖ * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) := fun μ => by
      set g := latOmegaCLM Λ L (latCouplingVec Λ L μ)
      have hcf := norm_conjField_sq_le_latHfFin Λ hL g ψ
      have hcf_lin : ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖ ≤
          (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
            (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖) := by
        have hsq : ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖ ^ 2 ≤
            ((2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
              (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖)) ^ 2 := by
          have ha : (4 * ‖g‖ ^ 2 / latSpacing L) * (⟪ψ.1, (latHfFin Λ L ψ).1⟫_ℂ).re ≤
              (2 / Real.sqrt (latSpacing L) * ‖g‖ * Real.sqrt (‖ψ.1‖ * ‖Htψ‖)) ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hδ.le,
              Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            have hle := mul_le_mul_of_nonneg_left hHf_le_Ht (show 0 ≤ 4 * ‖g‖ ^ 2 / latSpacing L by positivity)
            convert hle using 1; ring
          have hb : 2 * ‖g‖ ^ 2 * ‖ψ.1‖ ^ 2 = (Real.sqrt 2 * ‖g‖ * ‖ψ.1‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          have hc : (2 / Real.sqrt (latSpacing L) * ‖g‖ * Real.sqrt (‖ψ.1‖ * ‖Htψ‖)) ^ 2 +
              (Real.sqrt 2 * ‖g‖ * ‖ψ.1‖) ^ 2 ≤
              ((2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
                (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖)) ^ 2 := by
            set x1 : ℝ := 2 / Real.sqrt (latSpacing L) * ‖g‖ * Real.sqrt (‖ψ.1‖ * ‖Htψ‖)
            set x2 : ℝ := Real.sqrt 2 * ‖g‖ * ‖ψ.1‖
            have hx1 : 0 ≤ x1 := by positivity
            have hx2 : 0 ≤ x2 := by positivity
            have hsum_le : x1 + x2 ≤ (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
                (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖) := by
              have hdiff : (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
                  (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖) - (x1 + x2) =
                  (2 / Real.sqrt (latSpacing L)) * ‖g‖ * ‖ψ.1‖ +
                  Real.sqrt 2 * ‖g‖ * Real.sqrt (‖ψ.1‖ * ‖Htψ‖) := by dsimp [x1, x2]; ring
              linarith [show 0 ≤ (2 / Real.sqrt (latSpacing L)) * ‖g‖ * ‖ψ.1‖ +
                Real.sqrt 2 * ‖g‖ * Real.sqrt (‖ψ.1‖ * ‖Htψ‖) by positivity]
            have hsq_le : (x1 + x2) ^ 2 ≤ ((2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
                (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖)) ^ 2 :=
              (sq_le_sq₀ (add_nonneg hx1 hx2) (by positivity)).mpr hsum_le
            have hx_add : x1 ^ 2 + x2 ^ 2 ≤ (x1 + x2) ^ 2 := by
              have : (x1 + x2) ^ 2 - (x1 ^ 2 + x2 ^ 2) = 2 * x1 * x2 := by ring
              linarith [mul_nonneg (mul_nonneg zero_le_two hx1) hx2]
            exact hx_add.trans hsq_le
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hst_pi : Real.sqrt t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ≤
          Real.sqrt (2 * m) * Real.sqrt (‖ψ.1‖ * ‖Htψ‖) := by
        have hsq : (Real.sqrt t * ‖(latPi1Fin Λ e L P μ ψ).1‖) ^ 2 ≤
            (Real.sqrt (2 * m) * Real.sqrt (‖ψ.1‖ * ‖Htψ‖)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          linarith [ht_pi1_le μ]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have hst_le1 : Real.sqrt t ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
      have hcs : |t * (⟪(latPi1Fin Λ e L P μ ψ).1,
            conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩⟫_ℂ).re| ≤
          (Real.sqrt t * ‖(latPi1Fin Λ e L P μ ψ).1‖) *
            (Real.sqrt t * ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖) := by
        rw [abs_mul, abs_of_nonneg ht0]
        have hre : |(⟪(latPi1Fin Λ e L P μ ψ).1,
            conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩⟫_ℂ).re| ≤
            ‖(latPi1Fin Λ e L P μ ψ).1‖ * ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        calc t * |(⟪(latPi1Fin Λ e L P μ ψ).1,
                conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩⟫_ℂ).re|
            ≤ t * (‖(latPi1Fin Λ e L P μ ψ).1‖ *
                ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖) :=
              mul_le_mul_of_nonneg_left hre ht0
          _ = (Real.sqrt t * ‖(latPi1Fin Λ e L P μ ψ).1‖) *
                (Real.sqrt t * ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖) := by
              conv_lhs => rw [← Real.mul_self_sqrt ht0]
              ring
      have hprod : Real.sqrt (‖ψ.1‖ * ‖Htψ‖) * (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖) ≤
          2 * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) := by
        have h0 : 0 ≤ (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) - ‖ψ.1‖) ^ 2 := sq_nonneg _
        have hsq : Real.sqrt (‖ψ.1‖ * ‖Htψ‖) ^ 2 = ‖ψ.1‖ * ‖Htψ‖ :=
          Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hexp : 2 * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) -
            Real.sqrt (‖ψ.1‖ * ‖Htψ‖) * (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖) =
            (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) - ‖ψ.1‖) ^ 2 +
              (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) * ‖ψ.1‖ + ‖ψ.1‖ ^ 2) := by
          linear_combination -2 * hsq
        linarith [h0, show 0 ≤ Real.sqrt (‖ψ.1‖ * ‖Htψ‖) * ‖ψ.1‖ + ‖ψ.1‖ ^ 2 by positivity]
      calc |t * (⟪(latPi1Fin Λ e L P μ ψ).1,
              conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩⟫_ℂ).re|
          ≤ (Real.sqrt t * ‖(latPi1Fin Λ e L P μ ψ).1‖) *
              (Real.sqrt t * ‖conjField g ⟨ψ.1, finiteParticle_le_createDomain g ψ.2⟩‖) := hcs
        _ ≤ (Real.sqrt (2 * m) * Real.sqrt (‖ψ.1‖ * ‖Htψ‖)) *
              (1 * ((2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
                (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖))) := by gcongr
        _ = Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
              (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) * (Real.sqrt (‖ψ.1‖ * ‖Htψ‖) + ‖ψ.1‖)) := by ring
        _ ≤ Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
              (2 * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2)) := by gcongr
        _ = 2 * Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) * ‖g‖ *
              (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) := by ring
    have hsum_le : |t * (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
          conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
            ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re| ≤
        α_c * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) := by
      have hrew : t * (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
            conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
              ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re =
          (e / m) * ∑ μ : Fin 3, t * (⟪(latPi1Fin Λ e L P μ ψ).1,
            conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
              ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re := by
        rw [← Finset.mul_sum]; ring
      rw [hrew, abs_mul, abs_div, abs_of_pos hm]
      calc (|e| / m) * |∑ μ : Fin 3, t * (⟪(latPi1Fin Λ e L P μ ψ).1,
              conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
                ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re|
          ≤ (|e| / m) * ∑ μ : Fin 3, |t * (⟪(latPi1Fin Λ e L P μ ψ).1,
              conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
                ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (|e| / m) * ∑ μ : Fin 3,
              2 * Real.sqrt (2 * m) * (2 / Real.sqrt (latSpacing L) + Real.sqrt 2) *
                ‖latOmegaCLM Λ L (latCouplingVec Λ L μ)‖ * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hterm_bd μ) (by positivity)
        _ = α_c * (‖ψ.1‖ * ‖Htψ‖ + ‖ψ.1‖ ^ 2) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            dsimp only [α_c, W]; ring
    have hamgm : α_c * (‖ψ.1‖ * ‖Htψ‖) ≤ ‖Htψ‖ ^ 2 + α_c ^ 2 * ‖ψ.1‖ ^ 2 := by
      have h0 : 0 ≤ (‖Htψ‖ - α_c * ‖ψ.1‖) ^ 2 := sq_nonneg _
      have hdiff : ‖Htψ‖ ^ 2 + α_c ^ 2 * ‖ψ.1‖ ^ 2 - α_c * (‖ψ.1‖ * ‖Htψ‖) =
          (‖Htψ‖ - α_c * ‖ψ.1‖) ^ 2 + α_c * ‖ψ.1‖ * ‖Htψ‖ := by ring
      linarith [h0, show 0 ≤ α_c * ‖ψ.1‖ * ‖Htψ‖ by positivity]
    have hD0_eq : D₀ = α_c ^ 2 + α_c := rfl
    linarith [hsum_le, hamgm, hD0_eq]
  have hexp : ‖Htψ‖ ^ 2 = ‖Ktψ‖ ^ 2 + ‖(latHfFin Λ L ψ).1‖ ^ 2 +
      2 * (⟪Ktψ, (latHfFin Λ L ψ).1⟫_ℂ).re := by
    rw [hHt_eq, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
  have hinner_Kt : 2 * (⟪Ktψ, (latHfFin Λ L ψ).1⟫_ℂ).re =
      (1 - t) * (2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re) +
      t * (2 * (⟪(latK1Fin Λ m e L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re) := by
    dsimp only [Ktψ]
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hinner_Kt, two_re_inner_latK1Fin_latHfFin Λ hm e L P ψ] at hexp
  have h1 : -(‖Htψ‖ ^ 2 + D₀ * ‖ψ.1‖ ^ 2) ≤ t * (e / m) * ∑ μ : Fin 3,
      (⟪(latPi1Fin Λ e L P μ ψ).1,
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re :=
    (abs_le.mp hcross_bd).1
  have hnn0 : 0 ≤ (1 - t) * (2 * (⟪(latK0Fin Λ m L P ψ).1, (latHfFin Λ L ψ).1⟫_ℂ).re) :=
    mul_nonneg (sub_nonneg.mpr ht1) hK0_Hf_nn
  have hmul_rew : t * ((1 / m) * ∑ μ : Fin 3,
        (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re +
      (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re) =
      (t / m) * ∑ μ : Fin 3,
        (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re +
      t * (e / m) * ∑ μ : Fin 3, (⟪(latPi1Fin Λ e L P μ ψ).1,
        conjField (latOmegaCLM Λ L (latCouplingVec Λ L μ))
          ⟨ψ.1, finiteParticle_le_createDomain _ ψ.2⟩⟫_ℂ).re := by ring
  rw [hmul_rew] at hexp
  linarith

/-- Uniform a priori bound along the convex path `H_t = H_0 + t V = (1 - t) K_0 + t K_1 + H_f`
for all `t ∈ [0, 1]` and all `ψ ∈ finiteParticle (LatSpace Λ L)`. -/
lemma exists_apriori_bound_latConvex (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : finiteParticle (LatSpace Λ L),
        ‖(latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩‖ ≤
          C * (‖(latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩ +
              (t : ℂ) • (latVFin Λ m e L P ψ).1‖ + ‖ψ.1‖) := by
  have hδ : 0 < latSpacing L := latSpacing_pos hL
  obtain ⟨D₀, hD₀, hcore⟩ := latConvex_core_energy_bound Λ hm e hL P
  set U : ℝ := ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set U2 : ℝ := ∑ μ : Fin 3, ‖latCouplingVec Λ L μ‖ ^ 2
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set B_en : ℝ := Real.sqrt (2 + D₀)
  have hB_en : 0 ≤ B_en := Real.sqrt_nonneg _
  set C1 : ℝ := (|e| / m) * (2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) * U
  set C2 : ℝ := (e ^ 2 / (2 * m)) * Real.sqrt 48 * U2 * ((latSpacing L)⁻¹ * B_en + 1)
  refine ⟨2 * B_en + C1 + C2, by positivity, fun t ht ψ => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  set H0ψ := (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
  set Htψ := H0ψ + (t : ℂ) • (latVFin Λ m e L P ψ).1
  set Ktψ := (((1 - t : ℝ) : ℂ) • (latK0Fin Λ m L P ψ).1) + ((t : ℂ) • (latK1Fin Λ m e L P ψ).1)
  have hHt_eq : Htψ = Ktψ + (latHfFin Λ L ψ).1 := by
    dsimp only [Htψ, Ktψ, H0ψ]
    rw [latFreeHam_apply_finiteParticle]
    change ((latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1) +
        (t : ℂ) • ((latK1Fin Λ m e L P ψ).1 - (latK0Fin Λ m L P ψ).1) = _
    push_cast; module
  have hHf_nn : ∀ φ : finiteParticle (LatSpace Λ L), 0 ≤ (⟪φ.1, (latHfFin Λ L φ).1⟫_ℂ).re := fun φ => by
    have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_zero Λ hL)).2 ⟨φ.1, finiteParticle_le_dGamma_ofCLM _ _ φ.2⟩
    rw [zero_mul] at h
    exact h
  obtain ⟨ht_pi1_le, hcore_en⟩ := hcore t ht ψ
  have h2D_le : 2 * ‖Htψ‖ ^ 2 + D₀ * ‖ψ.1‖ ^ 2 ≤ (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 + D₀)]
    have hdiff : (2 + D₀) * (‖Htψ‖ + ‖ψ.1‖) ^ 2 - (2 * ‖Htψ‖ ^ 2 + D₀ * ‖ψ.1‖ ^ 2) =
        D₀ * ‖Htψ‖ ^ 2 + 2 * ‖ψ.1‖ ^ 2 + 2 * (2 + D₀) * ‖Htψ‖ * ‖ψ.1‖ := by ring
    linarith [show 0 ≤ D₀ * ‖Htψ‖ ^ 2 + 2 * ‖ψ.1‖ ^ 2 + 2 * (2 + D₀) * ‖Htψ‖ * ‖ψ.1‖ by positivity]
  have hpi1_Hf_sum_nn : 0 ≤ (t / m) * ∑ μ : Fin 3,
      (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => hHf_nn _)
  have hKt_le : ‖Ktψ‖ ≤ B_en * (‖Htψ‖ + ‖ψ.1‖) := by
    have hsq : ‖Ktψ‖ ^ 2 ≤ (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
      linarith [hcore_en, h2D_le, sq_nonneg ‖(latHfFin Λ L ψ).1‖, hpi1_Hf_sum_nn]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hHf_le : ‖(latHfFin Λ L ψ).1‖ ≤ B_en * (‖Htψ‖ + ‖ψ.1‖) := by
    have hsq : ‖(latHfFin Λ L ψ).1‖ ^ 2 ≤ (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
      linarith [hcore_en, h2D_le, sq_nonneg ‖Ktψ‖, hpi1_Hf_sum_nn]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have ht_pi1_Hf_le : ∀ μ : Fin 3,
      t * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re ≤
        m * (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := fun μ => by
    have h1 : (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re ≤
        ∑ ν : Fin 3, (⟪(latPi1Fin Λ e L P ν ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P ν ψ)).1⟫_ℂ).re :=
      Finset.single_le_sum
        (f := fun ν : Fin 3 => (⟪(latPi1Fin Λ e L P ν ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P ν ψ)).1⟫_ℂ).re)
        (fun _ _ => hHf_nn _) (Finset.mem_univ μ)
    have h2 : (t / m) * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re ≤
        (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / m by positivity)
      linarith [hcore_en, h2D_le, sq_nonneg ‖Ktψ‖, sq_nonneg ‖(latHfFin Λ L ψ).1‖, hmul]
    have h3 : (1 / m) * (t * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re) ≤
        (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
      have heq : (1 / m) * (t * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re) =
          (t / m) * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re := by ring
      rwa [heq]
    rw [one_div, inv_mul_le_iff₀ hm] at h3
    linarith
  have htA1_le : ∀ μ : Fin 3,
      t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖ ≤
        (2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) *
          ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖) := fun μ => by
    have hbd := norm_latFieldFin_sq_le_latHfFin Λ hL μ (latPi1Fin Λ e L P μ ψ)
    have ht2 : t ^ 2 ≤ t := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_left ht1 ht0
    have hsq : (t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖) ^ 2 ≤
        ((2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) *
          ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
      have h1 : (t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖) ^ 2 ≤
          t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
      have h2 : t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖ ^ 2 ≤
          (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
            (t * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re) +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hbd ht0
        linarith
      have h3 : (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
            (t * (⟪(latPi1Fin Λ e L P μ ψ).1, (latHfFin Λ L (latPi1Fin Λ e L P μ ψ)).1⟫_ℂ).re) ≤
          (2 * Real.sqrt (m / latSpacing L) * B_en * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
        have hle := mul_le_mul_of_nonneg_left (ht_pi1_Hf_le μ)
          (show 0 ≤ 4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L by positivity)
        refine hle.trans (le_of_eq ?_)
        simp only [mul_pow]
        rw [Real.sq_sqrt (show 0 ≤ m / latSpacing L by positivity)]
        ring
      have h4 : 2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (t * ‖(latPi1Fin Λ e L P μ ψ).1‖ ^ 2) ≤
          (Real.sqrt (4 * m) * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
        have hle := mul_le_mul_of_nonneg_left (ht_pi1_le μ) (show 0 ≤ 2 * ‖latCouplingVec Λ L μ‖ ^ 2 by positivity)
        have h2ab : ‖ψ.1‖ * ‖Htψ‖ ≤ (‖Htψ‖ + ‖ψ.1‖) ^ 2 := by
          have hdiff : (‖Htψ‖ + ‖ψ.1‖) ^ 2 - ‖ψ.1‖ * ‖Htψ‖ =
              ‖Htψ‖ ^ 2 + ‖ψ.1‖ ^ 2 + ‖Htψ‖ * ‖ψ.1‖ := by ring
          linarith [show 0 ≤ ‖Htψ‖ ^ 2 + ‖ψ.1‖ ^ 2 + ‖Htψ‖ * ‖ψ.1‖ by positivity]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hle2 : 2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (2 * m * ‖ψ.1‖ * ‖Htψ‖) ≤
            2 * ‖latCouplingVec Λ L μ‖ ^ 2 * (2 * m * (‖Htψ‖ + ‖ψ.1‖) ^ 2) := by
          have : 2 * m * ‖ψ.1‖ * ‖Htψ‖ ≤ 2 * m * (‖Htψ‖ + ‖ψ.1‖) ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2ab (show 0 ≤ 2 * m by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      have h5 : (2 * Real.sqrt (m / latSpacing L) * B_en * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 +
            (Real.sqrt (4 * m) * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 ≤
          ((2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) *
            ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
        set y1 : ℝ := 2 * Real.sqrt (m / latSpacing L) * B_en * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)
        set y2 : ℝ := Real.sqrt (4 * m) * ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)
        have hsum_eq : (2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) *
            ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖) = y1 + y2 := by dsimp [y1, y2]; ring
        rw [hsum_eq]
        have hdiff : (y1 + y2) ^ 2 - (y1 ^ 2 + y2 ^ 2) = 2 * y1 * y2 := by ring
        linarith [show 0 ≤ 2 * y1 * y2 by positivity]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have htA2_le : ∀ μ : Fin 3,
      t * ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ≤
        Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 * ((latSpacing L)⁻¹ * B_en + 1) *
          (‖Htψ‖ + ‖ψ.1‖) := fun μ => by
    have hbd := norm_latFieldFin_sq_sq_le_latHfFin Λ hL μ ψ
    have hA2_lin : ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ≤
        Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 *
          ((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖) := by
      have hsq : ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ^ 2 ≤
          (Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 *
            ((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
        have hHf_sq : ‖(latHfFin Λ L ψ).1‖ ^ 2 ≤ (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hHf_le
        have hψ_sq : ‖ψ.1‖ ^ 2 ≤ (‖Htψ‖ + ‖ψ.1‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (norm_nonneg Htψ))
        have hcomb : (latSpacing L)⁻¹ ^ 2 * (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 + (‖Htψ‖ + ‖ψ.1‖) ^ 2 ≤
            (((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
          have hdiff : (((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 -
              ((latSpacing L)⁻¹ ^ 2 * (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 + (‖Htψ‖ + ‖ψ.1‖) ^ 2) =
              2 * ((latSpacing L)⁻¹ * B_en) * (‖Htψ‖ + ‖ψ.1‖) ^ 2 := by ring
          linarith [show 0 ≤ 2 * ((latSpacing L)⁻¹ * B_en) * (‖Htψ‖ + ‖ψ.1‖) ^ 2 by positivity]
        calc ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ ^ 2
            ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 *
                ((latSpacing L)⁻¹ ^ 2 * ‖(latHfFin Λ L ψ).1‖ ^ 2 + ‖ψ.1‖ ^ 2) := hbd
          _ ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 *
                ((latSpacing L)⁻¹ ^ 2 * (B_en * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 + (‖Htψ‖ + ‖ψ.1‖) ^ 2) := by
              gcongr
          _ ≤ 48 * ‖latCouplingVec Λ L μ‖ ^ 4 *
                (((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by gcongr
          _ = (Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 *
                ((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) ^ 2 := by
              simp only [mul_pow]; rw [Real.sq_sqrt (by norm_num)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc t * ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖
        ≤ 1 * ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ :=
          mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ = ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖ := one_mul _
      _ ≤ _ := hA2_lin
  have htV_le : ‖(t : ℂ) • (-(latVFin Λ m e L P ψ).1)‖ ≤ (C1 + C2) * (‖Htψ‖ + ‖ψ.1‖) := by
    rw [neg_latVFin_eq_pi1 Λ hm e L P ψ, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    calc t * ‖((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1 +
            ((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖
        ≤ t * (‖((e / m : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖ +
            ‖((e ^ 2 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0
      _ = (|e| / m) * (t * ‖∑ μ : Fin 3, (latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖) +
          (e ^ 2 / (2 * m)) * (t * ‖∑ μ : Fin 3, (latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖) := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos hm, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ (|e| / m) * (∑ μ : Fin 3, t * ‖(latFieldFin Λ L μ (latPi1Fin Λ e L P μ ψ)).1‖) +
          (e ^ 2 / (2 * m)) * (∑ μ : Fin 3, t * ‖(latFieldFin Λ L μ (latFieldFin Λ L μ ψ)).1‖) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          · exact norm_sum_le _ _
          · exact norm_sum_le _ _
      _ ≤ (|e| / m) * (∑ μ : Fin 3, (2 * Real.sqrt (m / latSpacing L) * B_en + Real.sqrt (4 * m)) *
            ‖latCouplingVec Λ L μ‖ * (‖Htψ‖ + ‖ψ.1‖)) +
          (e ^ 2 / (2 * m)) * (∑ μ : Fin 3, Real.sqrt 48 * ‖latCouplingVec Λ L μ‖ ^ 2 *
            ((latSpacing L)⁻¹ * B_en + 1) * (‖Htψ‖ + ‖ψ.1‖)) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => htA1_le μ) (by positivity))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => htA2_le μ) (by positivity))
      _ = (C1 + C2) * (‖Htψ‖ + ‖ψ.1‖) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [C1, C2, U, U2]; ring
  have hH0_decomp : H0ψ = Ktψ + (t : ℂ) • (-(latVFin Λ m e L P ψ).1) + (latHfFin Λ L ψ).1 := by
    have h1 : H0ψ = Htψ + (t : ℂ) • (-(latVFin Λ m e L P ψ).1) := by
      dsimp only [Htψ]; rw [smul_neg]; abel
    rw [h1, hHt_eq]; abel
  calc ‖H0ψ‖ = ‖Ktψ + (t : ℂ) • (-(latVFin Λ m e L P ψ).1) + (latHfFin Λ L ψ).1‖ := by rw [hH0_decomp]
    _ ≤ ‖Ktψ + (t : ℂ) • (-(latVFin Λ m e L P ψ).1)‖ + ‖(latHfFin Λ L ψ).1‖ := norm_add_le _ _
    _ ≤ ‖Ktψ‖ + ‖(t : ℂ) • (-(latVFin Λ m e L P ψ).1)‖ + ‖(latHfFin Λ L ψ).1‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ B_en * (‖Htψ‖ + ‖ψ.1‖) + (C1 + C2) * (‖Htψ‖ + ‖ψ.1‖) + B_en * (‖Htψ‖ + ‖ψ.1‖) := by
        linarith
    _ = (2 * B_en + C1 + C2) * (‖Htψ‖ + ‖ψ.1‖) := by ring

/-! #### Extension of `latVFin` to `D(latFreeHam)` and construction of `latFiberHam` -/

private lemma latVFin_sectorCutoff_cauchy (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFreeHam Λ m L P).toPMap.domain) :
    CauchySeq fun N : ℕ =>
      (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1 := by
  obtain ⟨M, M₀, hM, hM₀, hrel⟩ := exists_rel_bound_latVFin Λ hm e hL P
  have hc1 : CauchySeq fun N : ℕ => sectorCutoffCLM N ψ.1 :=
    (sectorCutoffCLM_tendsto_self ψ.1).cauchySeq
  have hc2 : CauchySeq fun N : ℕ => sectorCutoffCLM N ((latFreeHam Λ m L P).toPMap ψ) :=
    (sectorCutoffCLM_tendsto_self ((latFreeHam Λ m L P).toPMap ψ)).cauchySeq
  rw [Metric.cauchySeq_iff] at hc1 hc2 ⊢
  intro ε hε
  set δ : ℝ := ε / (M + M₀ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := hc1 δ hδ
  obtain ⟨N₂, hN₂⟩ := hc2 δ hδ
  refine ⟨max N₁ N₂, fun j hj k hk => ?_⟩
  rw [dist_eq_norm]
  let φ : finiteParticle (LatSpace Λ L) :=
    ⟨sectorCutoffCLM j ψ.1, sectorCutoffCLM_mem_finiteParticle j ψ.1⟩ -
    ⟨sectorCutoffCLM k ψ.1, sectorCutoffCLM_mem_finiteParticle k ψ.1⟩
  have hdiff : (latVFin Λ m e L P ⟨sectorCutoffCLM j ψ.1, sectorCutoffCLM_mem_finiteParticle j ψ.1⟩).1 -
      (latVFin Λ m e L P ⟨sectorCutoffCLM k ψ.1, sectorCutoffCLM_mem_finiteParticle k ψ.1⟩).1 =
      (latVFin Λ m e L P φ).1 := by
    rw [map_sub]; rfl
  rw [hdiff]
  have hH0φ : (latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩ =
      sectorCutoffCLM j ((latFreeHam Λ m L P).toPMap ψ) -
      sectorCutoffCLM k ((latFreeHam Λ m L P).toPMap ψ) := by
    have hsub : (⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩ : (latFreeHam Λ m L P).toPMap.domain) =
        ⟨sectorCutoffCLM j ψ.1, finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle j ψ.1)⟩ -
        ⟨sectorCutoffCLM k ψ.1, finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle k ψ.1)⟩ :=
      Subtype.ext rfl
    rw [hsub, (latFreeHam Λ m L P).toPMap.map_sub]
    have hj_eq := sectorDiagOp_apply_sectorCutoffCLM (latFreeSector Λ m L P)
      (latFreeSector_isSelfAdjoint Λ m L P) j ψ
    have hk_eq := sectorDiagOp_apply_sectorCutoffCLM (latFreeSector Λ m L P)
      (latFreeSector_isSelfAdjoint Λ m L P) k ψ
    exact congrArg₂ (· - ·) hj_eq hk_eq
  have hd1 : ‖φ.1‖ < δ := by
    have := hN₁ j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)
    rwa [dist_eq_norm] at this
  have hd2 : ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ < δ := by
    rw [hH0φ]
    have := hN₂ j (le_trans (le_max_right _ _) hj) k (le_trans (le_max_right _ _) hk)
    rwa [dist_eq_norm] at this
  calc ‖(latVFin Λ m e L P φ).1‖
      ≤ M * ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ + M₀ * ‖φ.1‖ :=
        hrel φ
    _ ≤ M * δ + M₀ * δ := add_le_add (mul_le_mul_of_nonneg_left hd2.le hM)
          (mul_le_mul_of_nonneg_left hd1.le hM₀)
    _ < (M + M₀ + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Symmetric perturbation `V_L(P) = K_1(P) - K_0(P)` extended to `D(latFreeHam Λ m L P)`
via sector cutoff limits. -/
def latVPMap (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    FockSpace (LatSpace Λ L) →ₗ.[ℂ] FockSpace (LatSpace Λ L) where
  domain := (latFreeHam Λ m L P).toPMap.domain
  toFun :=
    { toFun := fun ψ =>
        limUnder atTop fun N : ℕ =>
          (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1
      map_add' := fun ψ φ => by
        obtain ⟨yψ, hyψ⟩ := cauchySeq_tendsto_of_complete (latVFin_sectorCutoff_cauchy Λ hm e hL P ψ)
        obtain ⟨yφ, hyφ⟩ := cauchySeq_tendsto_of_complete (latVFin_sectorCutoff_cauchy Λ hm e hL P φ)
        have hadd_seq : ∀ N : ℕ,
            (latVFin Λ m e L P ⟨sectorCutoffCLM N (ψ + φ).1, sectorCutoffCLM_mem_finiteParticle N (ψ + φ).1⟩).1 =
              (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1 +
              (latVFin Λ m e L P ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩).1 := fun N => by
          have hsub : (⟨sectorCutoffCLM N (ψ + φ).1, sectorCutoffCLM_mem_finiteParticle N (ψ + φ).1⟩ :
              finiteParticle (LatSpace Λ L)) =
              ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩ +
              ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩ := by
            ext : 1; exact map_add (sectorCutoffCLM N) ψ.1 φ.1
          rw [hsub, map_add]; rfl
        have hy_sum : Tendsto (fun N : ℕ =>
            (latVFin Λ m e L P ⟨sectorCutoffCLM N (ψ + φ).1, sectorCutoffCLM_mem_finiteParticle N (ψ + φ).1⟩).1)
            atTop (𝓝 (yψ + yφ)) := by
          simpa only [hadd_seq] using hyψ.add hyφ
        rw [hy_sum.limUnder_eq, hyψ.limUnder_eq, hyφ.limUnder_eq]
      map_smul' := fun c ψ => by
        obtain ⟨yψ, hyψ⟩ := cauchySeq_tendsto_of_complete (latVFin_sectorCutoff_cauchy Λ hm e hL P ψ)
        have hsmul_seq : ∀ N : ℕ,
            (latVFin Λ m e L P ⟨sectorCutoffCLM N (c • ψ).1, sectorCutoffCLM_mem_finiteParticle N (c • ψ).1⟩).1 =
              c • (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1 := fun N => by
          have hsub : (⟨sectorCutoffCLM N (c • ψ).1, sectorCutoffCLM_mem_finiteParticle N (c • ψ).1⟩ :
              finiteParticle (LatSpace Λ L)) =
              c • ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩ := by
            ext : 1; exact map_smul (sectorCutoffCLM N) c ψ.1
          rw [hsub, map_smul]; rfl
        have hy_smul : Tendsto (fun N : ℕ =>
            (latVFin Λ m e L P ⟨sectorCutoffCLM N (c • ψ).1, sectorCutoffCLM_mem_finiteParticle N (c • ψ).1⟩).1)
            atTop (𝓝 (c • yψ)) := by
          simpa only [hsmul_seq] using hyψ.const_smul c
        rw [hy_smul.limUnder_eq, hyψ.limUnder_eq, RingHom.id_apply] }

lemma latVPMap_tendsto (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) (ψ : (latFreeHam Λ m L P).toPMap.domain) :
    Tendsto (fun N : ℕ =>
        (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1)
      atTop (𝓝 (latVPMap Λ hm e hL P ψ)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (latVFin_sectorCutoff_cauchy Λ hm e hL P ψ)
  have heq : latVPMap Λ hm e hL P ψ = y := hy.limUnder_eq
  rwa [heq]

lemma latVPMap_apply_finiteParticle (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) (ψ : finiteParticle (LatSpace Λ L)) :
    latVPMap Λ hm e hL P ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩ =
      (latVFin Λ m e L P ψ).1 := by
  obtain ⟨N₀, hN₀⟩ := mem_finiteParticle_iff_exists_bound.mp ψ.2
  have hconst : ∀ᶠ N : ℕ in atTop,
      (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1 =
        (latVFin Λ m e L P ψ).1 := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hcut : sectorCutoffCLM N ψ.1 = ψ.1 := by
      apply lp.ext; funext n
      rw [sectorCutoffCLM_apply_sector]
      split_ifs with hle
      · rfl
      · exact (hN₀ n (by omega)).symm
    have hsub : (⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩ :
        finiteParticle (LatSpace Λ L)) = ψ := Subtype.ext hcut
    rw [hsub]
  have ht1 := latVPMap_tendsto Λ hm e hL P ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩
  have ht2 : Tendsto (fun N : ℕ =>
      (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1)
      atTop (𝓝 (latVFin Λ m e L P ψ).1) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  exact tendsto_nhds_unique ht1 ht2

lemma latVPMap_isSymmetric (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (P : Fin 3 → ℝ) :
    (latVPMap Λ hm e hL P).IsSymmetric := fun φ ψ => by
  have htL : Tendsto (fun N : ℕ =>
      ⟪(latVFin Λ m e L P ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩).1,
        sectorCutoffCLM N ψ.1⟫_ℂ) atTop (𝓝 ⟪latVPMap Λ hm e hL P φ, ψ.1⟫_ℂ) :=
    (latVPMap_tendsto Λ hm e hL P φ).inner (sectorCutoffCLM_tendsto_self ψ.1)
  have htR : Tendsto (fun N : ℕ =>
      ⟪sectorCutoffCLM N φ.1,
        (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ)
      atTop (𝓝 ⟪φ.1, latVPMap Λ hm e hL P ψ⟫_ℂ) :=
    (sectorCutoffCLM_tendsto_self φ.1).inner (latVPMap_tendsto Λ hm e hL P ψ)
  have heq : (fun N : ℕ =>
      ⟪(latVFin Λ m e L P ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩).1,
        sectorCutoffCLM N ψ.1⟫_ℂ) =
      fun N : ℕ =>
      ⟪sectorCutoffCLM N φ.1,
        (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1⟫_ℂ :=
    funext fun N => latVFin_sym Λ m e L P
      ⟨sectorCutoffCLM N φ.1, sectorCutoffCLM_mem_finiteParticle N φ.1⟩
      ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
  rw [heq] at htL
  exact tendsto_nhds_unique htL htR

private lemma latFiberHam_katoRellich (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    IsSelfAdjoint ((latFreeHam Λ m L P).toPMap + latVPMap Λ hm e hL P) ∧
    ((latFreeHam Λ m L P).toPMap + latVPMap Λ hm e hL P).domain = (latFreeHam Λ m L P).toPMap.domain ∧
    (∀ D : Submodule ℂ (FockSpace (LatSpace Λ L)),
      (latFreeHam Λ m L P).toPMap.HasCore D →
      ((latFreeHam Λ m L P).toPMap + latVPMap Λ hm e hL P).HasCore D) := by
  obtain ⟨M, M₀, hM, hM₀, hrel⟩ := exists_rel_bound_latVFin Λ hm e hL P
  obtain ⟨C, hC, hap⟩ := exists_apriori_bound_latConvex Λ hm e hL P
  refine katoRellichContinuation (H₀ := latFreeHam Λ m L P) (V := latVPMap Λ hm e hL P)
    (latVPMap_isSymmetric Λ hm e hL P) le_rfl hM hM₀ hC ?_ ?_
  · intro ψ
    have htL : Tendsto (fun N : ℕ =>
        ‖(latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1‖)
        atTop (𝓝 ‖latVPMap Λ hm e hL P ψ‖) :=
      (latVPMap_tendsto Λ hm e hL P ψ).norm
    have htR : Tendsto (fun N : ℕ =>
        M * ‖(latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩‖ +
        M₀ * ‖sectorCutoffCLM N ψ.1‖)
        atTop (𝓝 (M * ‖(latFreeHam Λ m L P).toPMap ψ‖ + M₀ * ‖ψ.1‖)) := by
      have hH0 : Tendsto (fun N : ℕ =>
          (latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
          atTop (𝓝 ((latFreeHam Λ m L P).toPMap ψ)) := by
        refine (sectorCutoffCLM_tendsto_self ((latFreeHam Λ m L P).toPMap ψ)).congr fun N => ?_
        exact (sectorDiagOp_apply_sectorCutoffCLM (latFreeSector Λ m L P)
          (latFreeSector_isSelfAdjoint Λ m L P) N ψ).symm
      exact (tendsto_const_nhds.mul hH0.norm).add
        (tendsto_const_nhds.mul (sectorCutoffCLM_tendsto_self ψ.1).norm)
    exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall fun N =>
      hrel ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩)
  · intro t ht ψ
    have hH0 : Tendsto (fun N : ℕ =>
        (latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
        atTop (𝓝 ((latFreeHam Λ m L P).toPMap ψ)) := by
      refine (sectorCutoffCLM_tendsto_self ((latFreeHam Λ m L P).toPMap ψ)).congr fun N => ?_
      exact (sectorDiagOp_apply_sectorCutoffCLM (latFreeSector Λ m L P)
        (latFreeSector_isSelfAdjoint Λ m L P) N ψ).symm
    have hV := latVPMap_tendsto Λ hm e hL P ψ
    have htL : Tendsto (fun N : ℕ =>
        ‖(latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩‖)
        atTop (𝓝 ‖(latFreeHam Λ m L P).toPMap ψ‖) := hH0.norm
    have htR : Tendsto (fun N : ℕ =>
        C * (‖(latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ +
            (t : ℂ) • (latVFin Λ m e L P ⟨sectorCutoffCLM N ψ.1,
              sectorCutoffCLM_mem_finiteParticle N ψ.1⟩).1‖ + ‖sectorCutoffCLM N ψ.1‖))
        atTop (𝓝 (C * (‖(latFreeHam Λ m L P).toPMap ψ + (t : ℂ) • latVPMap Λ hm e hL P ψ‖ + ‖ψ.1‖))) :=
      tendsto_const_nhds.mul (((hH0.add (hV.const_smul (t : ℂ))).norm).add
        (sectorCutoffCLM_tendsto_self ψ.1).norm)
    exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall fun N =>
      hap t ht ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩)

/-- **Full interacting lattice Pauli–Fierz fiber Hamiltonian**
`H_L(P) = (1/(2m)) ∑_μ (P_μ - P_{f,μ}^{(L)} - e A_{L,μ})² + H_f^{(L)}`
as an unbounded self-adjoint operator on `FockSpace (LatSpace Λ L)` with domain
`D(H_L(P)) = D(H_{0,L}(P))` and operator core `finiteParticle (LatSpace Λ L)`. -/
def latFiberHam (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    SelfAdjointOperator (FockSpace (LatSpace Λ L)) where
  toPMap := (latFreeHam Λ m L P).toPMap + latVPMap Λ hm e hL P
  isSelfAdjoint := (latFiberHam_katoRellich Λ hm e hL P).1

lemma latFiberHam_domain (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.domain = (latFreeHam Λ m L P).toPMap.domain :=
  (latFiberHam_katoRellich Λ hm e hL P).2.1

lemma latFiberHam_hasCore_finiteParticle (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.HasCore (finiteParticle (LatSpace Λ L)) :=
  (latFiberHam_katoRellich Λ hm e hL P).2.2 _ (latFreeHam_hasCore_finiteParticle Λ m L P)

lemma latFiberHam_apply_finiteParticle (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : finiteParticle (LatSpace Λ L)) :
    (latFiberHam Λ hm e hL P).toPMap
        ⟨ψ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1 ψ.2⟩ =
      (latK1Fin Λ m e L P ψ).1 + (latHfFin Λ L ψ).1 := by
  change (latFreeHam Λ m L P).toPMap ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩ +
      latVPMap Λ hm e hL P ⟨ψ.1, finiteParticle_le_sectorDiagDomain _ ψ.2⟩ = _
  rw [latFreeHam_apply_finiteParticle, latVPMap_apply_finiteParticle]
  change ((latK0Fin Λ m L P ψ).1 + (latHfFin Λ L ψ).1) +
      ((latK1Fin Λ m e L P ψ).1 - (latK0Fin Λ m L P ψ).1) = _
  abel

lemma latFiberHam_tendsto_sectorCutoffCLM (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFiberHam Λ hm e hL P).toPMap.domain) :
    Tendsto (fun N : ℕ =>
        (latFiberHam Λ hm e hL P).toPMap
          ⟨sectorCutoffCLM N ψ.1,
            (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
              (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latFiberHam Λ hm e hL P).toPMap ψ)) := by
  have hψ0 : ψ.1 ∈ (latFreeHam Λ m L P).toPMap.domain := ψ.2.1
  have hH0 : Tendsto (fun N : ℕ =>
      (latFreeHam Λ m L P).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_sectorDiagDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latFreeHam Λ m L P).toPMap ⟨ψ.1, hψ0⟩)) := by
    refine (sectorCutoffCLM_tendsto_self ((latFreeHam Λ m L P).toPMap ⟨ψ.1, hψ0⟩)).congr fun N => ?_
    exact (sectorDiagOp_apply_sectorCutoffCLM (latFreeSector Λ m L P)
      (latFreeSector_isSelfAdjoint Λ m L P) N ⟨ψ.1, hψ0⟩).symm
  have hV := latVPMap_tendsto Λ hm e hL P ⟨ψ.1, hψ0⟩
  refine (hH0.add hV).congr fun N => ?_
  let φN : finiteParticle (LatSpace Λ L) :=
    ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
  have hV_eq := latVPMap_apply_finiteParticle Λ hm e hL P φN
  change (latFreeHam Λ m L P).toPMap ⟨φN.1, _⟩ + (latVFin Λ m e L P φN).1 =
    (latFreeHam Λ m L P).toPMap ⟨φN.1, _⟩ + latVPMap Λ hm e hL P ⟨φN.1, _⟩
  exact congrArg ((latFreeHam Λ m L P).toPMap ⟨φN.1, _⟩ + ·) hV_eq.symm

lemma latFiberHam_domain_le_latHf (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.domain ≤ (latHf Λ L).toPMap.domain := by
  rw [latFiberHam_domain]
  exact latFreeHam_domain_le_latHf Λ hm hL P

lemma latFiberHam_domain_le_latPf {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (μ : Fin 3) :
    (latFiberHam Λ hm e hL P).toPMap.domain ≤ (latPf Λ L μ).toPMap.domain :=
  (latFiberHam_domain_le_latHf Λ hm e hL P).trans (latHf_domain_le_latPf hΛ hL μ)

lemma latFiberHam_domain_le_createDomain (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (f : LatSpace Λ L) :
    (latFiberHam Λ hm e hL P).toPMap.domain ≤ createDomain f :=
  (latFiberHam_domain_le_latHf Λ hm e hL P).trans (latHf_domain_le_createDomain Λ hL f)

/-- **Exact quadratic form identity** for `latFiberHam` on its entire operator domain `D(H_L(P))`. -/
theorem latFiberHam_re_inner_eq {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFiberHam Λ hm e hL P).toPMap.domain) :
    (⟪ψ.1, (latFiberHam Λ hm e hL P).toPMap ψ⟫_ℂ).re =
      (1 / (2 * m)) * ∑ μ : Fin 3,
        ‖(P μ : ℂ) • ψ.1 -
          (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩ -
          (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
            ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩‖ ^ 2 +
      (⟪ψ.1, (latHf Λ L).toPMap ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL P ψ.2⟩⟫_ℂ).re := by
  have hψ_Hf : ψ.1 ∈ (latHf Λ L).toPMap.domain := latFiberHam_domain_le_latHf Λ hm e hL P ψ.2
  have hHf_tend : Tendsto (fun N : ℕ =>
      (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)) := by
    refine (sectorCutoffCLM_tendsto_self ((latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩)).congr fun N => ?_
    apply lp.ext; funext n
    rw [sectorCutoffCLM_apply_sector]
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply, dGamma_ofCLM_apply, sectorCutoffCLM_apply_sector]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have hPf_tend : ∀ μ : Fin 3, Tendsto (fun N : ℕ =>
      (latPf Λ L μ).toPMap ⟨sectorCutoffCLM N ψ.1,
        finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 ((latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩)) := fun μ => by
    refine (sectorCutoffCLM_tendsto_self ((latPf Λ L μ).toPMap
      ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩)).congr fun N => ?_
    apply lp.ext; funext n
    rw [sectorCutoffCLM_apply_sector]
    dsimp only [latPf, latMomOp]
    rw [dGamma_ofCLM_apply, dGamma_ofCLM_apply, sectorCutoffCLM_apply_sector]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have hA_tend : ∀ μ : Fin 3, Tendsto (fun N : ℕ =>
      fieldOp (latCouplingVec Λ L μ)
        ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩)
      atTop (𝓝 (fieldOp (latCouplingVec Λ L μ)
        ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩)) := fun μ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom_zero : Tendsto (fun N : ℕ =>
        Real.sqrt ((4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * ‖sectorCutoffCLM N ψ.1 - ψ.1‖ ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => sectorCutoffCLM N ψ.1 - ψ.1) atTop (𝓝 0) := by
        simpa using (sectorCutoffCLM_tendsto_self ψ.1).sub (tendsto_const_nhds (x := ψ.1))
      have h2 : Tendsto (fun N : ℕ =>
          (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩) atTop (𝓝 0) := by
        simpa using hHf_tend.sub (tendsto_const_nhds (x := (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩))
      have hin : Tendsto (fun N : ℕ =>
          (⟪sectorCutoffCLM N ψ.1 - ψ.1,
            (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
            (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re) atTop (𝓝 0) := by
        have hcomp := (Complex.continuous_re.tendsto (⟪(0 : FockSpace (LatSpace Λ L)), 0⟫_ℂ)).comp
          (h1.inner h2)
        simpa [Function.comp_def] using hcomp
      have harg : Tendsto (fun N : ℕ =>
          (4 * ‖latCouplingVec Λ L μ‖ ^ 2 / latSpacing L) *
            (⟪sectorCutoffCLM N ψ.1 - ψ.1,
              (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
                finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
              (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re +
          2 * ‖latCouplingVec Λ L μ‖ ^ 2 * ‖sectorCutoffCLM N ψ.1 - ψ.1‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hin).add (tendsto_const_nhds.mul (h1.norm.pow 2))
      have hsqt := (Real.continuous_sqrt.tendsto 0).comp harg
      simpa [Function.comp_def] using hsqt
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hdom_zero
    let d : (latHf Λ L).toPMap.domain :=
      ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
      ⟨ψ.1, hψ_Hf⟩
    have hbd := norm_fieldOp_sq_le_latHf Λ hL (latCouplingVec Λ L μ) d
    have hd_A : fieldOp (latCouplingVec Λ L μ) ⟨d.1, latHf_domain_le_createDomain Λ hL _ d.2⟩ =
        fieldOp (latCouplingVec Λ L μ)
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        fieldOp (latCouplingVec Λ L μ)
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩ := by
      have hsub : (⟨d.1, latHf_domain_le_createDomain Λ hL _ d.2⟩ :
          (fieldOp (latCouplingVec Λ L μ)).domain) =
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩ := Subtype.ext rfl
      rw [hsub, (fieldOp (latCouplingVec Λ L μ)).map_sub]
    have hd_Hf : (latHf Λ L).toPMap d =
        (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩ := (latHf Λ L).toPMap.map_sub _ _
    rw [hd_A, hd_Hf] at hbd
    exact (Real.le_sqrt (norm_nonneg _) (by
      have h0 : 0 ≤ ‖fieldOp (latCouplingVec Λ L μ)
          ⟨sectorCutoffCLM N ψ.1, finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
        fieldOp (latCouplingVec Λ L μ)
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩‖ ^ 2 := sq_nonneg _
      exact h0.trans hbd)).mpr hbd
  have htL : Tendsto (fun N : ℕ =>
      (⟪sectorCutoffCLM N ψ.1,
        (latFiberHam Λ hm e hL P).toPMap
          ⟨sectorCutoffCLM N ψ.1,
            (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
              (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ).re)
      atTop (𝓝 (⟪ψ.1, (latFiberHam Λ hm e hL P).toPMap ψ⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((sectorCutoffCLM_tendsto_self ψ.1).inner (latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL P ψ))
  have htR : Tendsto (fun N : ℕ =>
      (1 / (2 * m)) * ∑ μ : Fin 3,
        ‖(P μ : ℂ) • sectorCutoffCLM N ψ.1 -
          (latPf Λ L μ).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
            ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩‖ ^ 2 +
      (⟪sectorCutoffCLM N ψ.1,
        (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ).re)
      atTop (𝓝 ((1 / (2 * m)) * ∑ μ : Fin 3,
        ‖(P μ : ℂ) • ψ.1 -
          (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩ -
          (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
            ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩‖ ^ 2 +
      (⟪ψ.1, (latHf Λ L).toPMap ⟨ψ.1, hψ_Hf⟩⟫_ℂ).re)) := by
    refine (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun μ _ => ?_)).add
      ((Complex.continuous_re.tendsto _).comp ((sectorCutoffCLM_tendsto_self ψ.1).inner hHf_tend))
    exact (((((sectorCutoffCLM_tendsto_self ψ.1).const_smul (P μ : ℂ)).sub (hPf_tend μ)).sub
      ((hA_tend μ).const_smul (e : ℂ))).norm).pow 2
  have heq_seq : ∀ N : ℕ,
      (⟪sectorCutoffCLM N ψ.1,
        (latFiberHam Λ hm e hL P).toPMap
          ⟨sectorCutoffCLM N ψ.1,
            (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
              (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ).re =
      (1 / (2 * m)) * ∑ μ : Fin 3,
        ‖(P μ : ℂ) • sectorCutoffCLM N ψ.1 -
          (latPf Λ L μ).toPMap ⟨sectorCutoffCLM N ψ.1,
            finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩ -
          (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
            ⟨sectorCutoffCLM N ψ.1,
              finiteParticle_le_createDomain _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩‖ ^ 2 +
      (⟪sectorCutoffCLM N ψ.1,
        (latHf Λ L).toPMap ⟨sectorCutoffCLM N ψ.1,
          finiteParticle_le_dGamma_ofCLM _ _ (sectorCutoffCLM_mem_finiteParticle N ψ.1)⟩⟫_ℂ).re := fun N => by
    let φ : finiteParticle (LatSpace Λ L) :=
      ⟨sectorCutoffCLM N ψ.1, sectorCutoffCLM_mem_finiteParticle N ψ.1⟩
    rw [latFiberHam_apply_finiteParticle Λ hm e hL P φ, inner_add_right, Complex.add_re]
    congr 1
    change (⟪φ.1, ((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ φ)).1⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sum, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← latPi1Fin_sym, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  rw [funext heq_seq] at htL
  exact tendsto_nhds_unique htL htR

lemma latFiberHam_isSemiboundedBelow_zero {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.IsSemiboundedBelow 0 := by
  refine ⟨(latFiberHam Λ hm e hL P).isSymmetric, fun ψ => ?_⟩
  rw [zero_mul, latFiberHam_re_inner_eq hΛ hm e hL P ψ]
  have h1 : 0 ≤ (1 / (2 * m)) * ∑ μ : Fin 3,
      ‖(P μ : ℂ) • ψ.1 -
        (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩ -
        (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ (⟪ψ.1, (latHf Λ L).toPMap ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL P ψ.2⟩⟫_ℂ).re := by
    have h := (dGamma_isSemiboundedBelow_zero (latOmegaOp Λ L)
      (latOmegaOp_isSemiboundedBelow_zero Λ hL)).2 ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL P ψ.2⟩
    rwa [zero_mul] at h
  linarith

lemma latHf_re_inner_le_latFiberHam {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (ψ : (latFiberHam Λ hm e hL P).toPMap.domain) :
    (⟪ψ.1, (latHf Λ L).toPMap ⟨ψ.1, latFiberHam_domain_le_latHf Λ hm e hL P ψ.2⟩⟫_ℂ).re ≤
      (⟪ψ.1, (latFiberHam Λ hm e hL P).toPMap ψ⟫_ℂ).re := by
  rw [latFiberHam_re_inner_eq hΛ hm e hL P ψ]
  have h1 : 0 ≤ (1 / (2 * m)) * ∑ μ : Fin 3,
      ‖(P μ : ℂ) • ψ.1 -
        (latPf Λ L μ).toPMap ⟨ψ.1, latFiberHam_domain_le_latPf hΛ hm e hL P μ ψ.2⟩ -
        (e : ℂ) • fieldOp (latCouplingVec Λ L μ)
          ⟨ψ.1, latFiberHam_domain_le_createDomain Λ hm e hL P _ ψ.2⟩‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-! #### Action on exponential vectors, Lattice Chernoff Convergence, and Diamagnetic Inequality -/

private lemma create2ExpVec_comm {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (u v h : ℌ) : create2ExpVec u v h = create2ExpVec v u h := by
  apply lp.ext; funext n
  unfold create2ExpVec
  cases n with
  | zero =>
    rw [create_apply_zero, create_apply_zero]
  | succ m =>
    rw [create_apply_succ, create_apply_succ]
    unfold createExpVec
    cases m with
    | zero =>
      rw [create_apply_zero, create_apply_zero, map_zero, map_zero]
    | succ k =>
      rw [create_apply_succ, create_apply_succ]
      exact createSector_comm k u v (expVec h k)

private lemma dGammaSectorBounded_createExpVec {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) (v h : ℌ) (n : ℕ) :
    dGammaSectorBounded n B (createExpVec v h n) =
      (createExpVec (B v) h + create2ExpVec v (B h) h) n := by
  rw [lp.coeFn_add, Pi.add_apply]
  cases n with
  | zero =>
    unfold createExpVec create2ExpVec
    rw [create_apply_zero, create_apply_zero, create_apply_zero, map_zero, add_zero]
  | succ k =>
    let T := SelfAdjointOperator.ofCLM B hB
    let φ : FockSpace ℌ := sectorIncl k (expVec h k)
    have hφ_core : φ ∈ finiteParticleCore T.toPMap.domain :=
      sectorIncl_expVec_mem_finiteParticleCore T.toPMap.domain trivial k
    have hφ_fin : φ ∈ finiteParticle ℌ := finiteParticleCore_le_finiteParticle _ hφ_core
    have hφ_cv : φ ∈ createDomain v := finiteParticle_le_createDomain v hφ_fin
    have hφ_cBv : φ ∈ createDomain (B v) := finiteParticle_le_createDomain (B v) hφ_fin
    have hφ_dG : φ ∈ (dGamma T).toPMap.domain := finiteParticle_le_dGamma_ofCLM B hB hφ_fin
    have hcv_dG : create v ⟨φ, hφ_cv⟩ ∈ (dGamma T).toPMap.domain :=
      finiteParticle_le_dGamma_ofCLM B hB (create_mem_finiteParticle v hφ_fin)
    have hdG_cv : (dGamma T).toPMap ⟨φ, hφ_dG⟩ ∈ createDomain v :=
      finiteParticle_le_createDomain v (dGamma_ofCLM_mem_finiteParticle B hB hφ_fin)
    have hcomm := commutator_dGamma_create_finiteParticleCore T ⟨v, trivial⟩ hφ_core
    have hcoord := congrArg (fun ψ : FockSpace ℌ => ψ (k + 1)) hcomm
    rw [lp.coeFn_sub, Pi.sub_apply] at hcoord
    have h1 : ((dGamma T).toPMap ⟨create v ⟨φ, hφ_cv⟩, hcv_dG⟩) (k + 1) =
        dGammaSectorBounded (k + 1) B (createSector k v (expVec h k)) := by
      dsimp only [T]
      rw [dGamma_ofCLM_apply, create_apply_succ]
      simp [φ, sectorIncl_apply_same]
    have h2 : (create v ⟨(dGamma T).toPMap ⟨φ, hφ_dG⟩, hdG_cv⟩) (k + 1) =
        createSector k v (dGammaSectorBounded k B (expVec h k)) := by
      rw [create_apply_succ]
      dsimp only [T]
      rw [dGamma_ofCLM_apply]
      simp [φ, sectorIncl_apply_same]
    have h3 : (create (T.toPMap ⟨v, trivial⟩) ⟨φ, hφ_cBv⟩) (k + 1) =
        createSector k (B v) (expVec h k) := by
      rw [create_apply_succ]
      change createSector k (B v) (sectorIncl k (expVec h k) k) = _
      rw [sectorIncl_apply_same]
    have hdG_exp : dGammaSectorBounded k B (expVec h k) = createExpVec (B h) h k := by
      have hexp := congrArg (fun ψ : FockSpace ℌ => ψ k) (dGamma_expVec T ⟨h, trivial⟩)
      dsimp only [T] at hexp
      rwa [dGamma_ofCLM_apply] at hexp
    rw [h1, h2, h3, hdG_exp] at hcoord
    unfold createExpVec create2ExpVec
    rw [create_apply_succ, create_apply_succ, create_apply_succ]
    exact eq_add_of_sub_eq hcoord

private lemma latFiberHam_summable_sectorIncl_expVec (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (h : LatSpace Λ L) :
    Summable fun n : ℕ =>
      ‖(latFiberHam Λ hm e hL P).toPMap
        ⟨sectorIncl n (expVec h n),
          (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
            (finiteParticleCore_le_finiteParticle ⊤
              (sectorIncl_expVec_mem_finiteParticleCore ⊤ trivial n))⟩‖ := by
  obtain ⟨M, M₀, hM, hM₀, hrel⟩ := exists_rel_bound_latVFin Λ hm e hL P
  set B_mom : ℝ := ∑ μ : Fin 3, (|P μ| + ‖latMomCLM Λ L μ‖) ^ 2
  set B_free : ℝ := (1 / (2 * m)) * B_mom + ‖latOmegaCLM Λ L‖
  have hB_free : 0 ≤ B_free := by positivity
  have hsec_bd : ∀ (n : ℕ) (u : SymHilbert n (LatSpace Λ L)),
      ‖latFreeSector Λ m L P n u‖ ≤ B_free * ((n : ℝ) + 1) ^ 2 * ‖u‖ := fun n u => by
    have hpi_le : ∀ μ : Fin 3, ‖latPi0Sector Λ L P μ n‖ ≤ (|P μ| + ‖latMomCLM Λ L μ‖) * ((n : ℝ) + 1) := fun μ => by
      dsimp only [latPi0Sector]
      calc ‖(P μ : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n (LatSpace Λ L)) -
              dGammaSectorBounded n (latMomCLM Λ L μ)‖
          ≤ ‖(P μ : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n (LatSpace Λ L))‖ +
            ‖dGammaSectorBounded n (latMomCLM Λ L μ)‖ := norm_sub_le _ _
        _ ≤ |P μ| * 1 + (n : ℝ) * ‖latMomCLM Λ L μ‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _))
              (norm_dGammaSectorBounded_le n _)
        _ ≤ (|P μ| + ‖latMomCLM Λ L μ‖) * ((n : ℝ) + 1) := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [abs_nonneg (P μ), norm_nonneg (latMomCLM Λ L μ)]
    have hK_le : ‖((1 / (2 * m) : ℝ) : ℂ) •
        (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖ ≤
        ((1 / (2 * m)) * B_mom * ((n : ℝ) + 1) ^ 2) * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [sum_apply]
      calc (1 / (2 * m)) * ‖∑ μ : Fin 3, ((latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖
          ≤ (1 / (2 * m)) * ∑ μ : Fin 3, ‖((latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (2 * m)) * ∑ μ : Fin 3, ((|P μ| + ‖latMomCLM Λ L μ‖) * ((n : ℝ) + 1)) ^ 2 * ‖u‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => ?_) (by positivity)
            calc ‖((latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖
                ≤ ‖(latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)‖ * ‖u‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖latPi0Sector Λ L P μ n‖ * ‖latPi0Sector Λ L P μ n‖) * ‖u‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
              _ ≤ (((|P μ| + ‖latMomCLM Λ L μ‖) * ((n : ℝ) + 1)) ^ 2) * ‖u‖ := by
                  rw [sq]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hpi_le μ) (hpi_le μ) (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = ((1 / (2 * m)) * B_mom * ((n : ℝ) + 1) ^ 2) * ‖u‖ := by
            have hfac : ∀ μ : Fin 3, ((|P μ| + ‖latMomCLM Λ L μ‖) * ((n : ℝ) + 1)) ^ 2 * ‖u‖ =
                (|P μ| + ‖latMomCLM Λ L μ‖) ^ 2 * (((n : ℝ) + 1) ^ 2 * ‖u‖) := fun _ => by ring
            simp_rw [hfac, ← Finset.sum_mul]
            dsimp only [B_mom]; ring
    have hHf_le : ‖dGammaSectorBounded n (latOmegaCLM Λ L) u‖ ≤
        (‖latOmegaCLM Λ L‖ * ((n : ℝ) + 1) ^ 2) * ‖u‖ := by
      calc ‖dGammaSectorBounded n (latOmegaCLM Λ L) u‖
          ≤ ‖dGammaSectorBounded n (latOmegaCLM Λ L)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((n : ℝ) * ‖latOmegaCLM Λ L‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (norm_dGammaSectorBounded_le n _) (norm_nonneg _)
        _ ≤ (‖latOmegaCLM Λ L‖ * ((n : ℝ) + 1) ^ 2) * ‖u‖ := by
            have hle : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have : (n : ℝ) * ‖latOmegaCLM Λ L‖ ≤ ‖latOmegaCLM Λ L‖ * ((n : ℝ) + 1) ^ 2 := by
              nlinarith [norm_nonneg (latOmegaCLM Λ L)]
            exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    calc ‖latFreeSector Λ m L P n u‖
        ≤ ‖((1 / (2 * m) : ℝ) : ℂ) •
            (∑ μ : Fin 3, (latPi0Sector Λ L P μ n).comp (latPi0Sector Λ L P μ n)) u‖ +
          ‖dGammaSectorBounded n (latOmegaCLM Λ L) u‖ := norm_add_le _ _
      _ ≤ ((1 / (2 * m)) * B_mom * ((n : ℝ) + 1) ^ 2) * ‖u‖ +
          (‖latOmegaCLM Λ L‖ * ((n : ℝ) + 1) ^ 2) * ‖u‖ := add_le_add hK_le hHf_le
      _ = B_free * ((n : ℝ) + 1) ^ 2 * ‖u‖ := by dsimp only [B_free]; ring
  set C_tot : ℝ := (1 + M) * B_free + M₀
  have hsum_base : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖expVec h n‖ := by
    have hnorm_n : ∀ n : ℕ, ‖expVec h n‖ = ‖h‖ ^ n / Real.sqrt (Nat.factorial n : ℝ) := fun n => by
      rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, inv_mul_eq_div]
    simp_rw [hnorm_n]
    by_cases hh0 : ‖h‖ = 0
    · refine summable_of_ne_finset_zero (s := Finset.range 1) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [hh0, zero_pow (by omega), zero_div, mul_zero]
    · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
      refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((8 * ‖h‖) ^ 2)
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsqrt_big : 8 * ‖h‖ ≤ Real.sqrt ((n : ℝ) + 1) := by
        have hlt : (8 * ‖h‖) ^ 2 ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
          linarith
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr hlt
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hfac_succ : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
          Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        push_cast; rfl
      rw [hfac_succ, pow_succ ‖h‖ n]
      have hsq_ratio : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hrat_eq : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (‖h‖ ^ n * ‖h‖ / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Nat.factorial n : ℝ))) =
          ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) * (‖h‖ / Real.sqrt ((n : ℝ) + 1)) *
            (((n : ℝ) + 1) ^ 2 * (‖h‖ ^ n / Real.sqrt (Nat.factorial n : ℝ))) := by
        have hne1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
        have hne2 : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
        have hne3 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hne1, hne2, hne3]
      rw [hrat_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 4 :=
        (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr hsq_ratio
      have h2 : ‖h‖ / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 8)]
        linarith
      calc ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) * (‖h‖ / Real.sqrt ((n : ℝ) + 1))
          ≤ 4 * (1 / 8) := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum_base.mul_left C_tot)
  let φ : finiteParticle (LatSpace Λ L) :=
    ⟨sectorIncl n (expVec h n),
      finiteParticleCore_le_finiteParticle ⊤ (sectorIncl_expVec_mem_finiteParticleCore ⊤ trivial n)⟩
  have hH0_norm : ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ =
      ‖latFreeSector Λ m L P n (expVec h n)‖ := by
    have hsq : ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ ^ 2 =
        ‖latFreeSector Λ m L P n (expVec h n)‖ ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_single n]
      · change ‖latFreeSector Λ m L P n (sectorIncl n (expVec h n) n)‖ ^ 2 = _
        rw [sectorIncl_apply_same]
      · intro k hk
        change ‖latFreeSector Λ m L P k (sectorIncl n (expVec h n) k)‖ ^ 2 = 0
        rw [sectorIncl_apply_ne hk (expVec h n), map_zero, norm_zero, zero_pow two_ne_zero]
    nlinarith [norm_nonneg ((latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩),
      norm_nonneg (latFreeSector Λ m L P n (expVec h n))]
  have hφ_norm : ‖φ.1‖ = ‖expVec h n‖ := (sectorIncl n).norm_map (expVec h n)
  have htri : ‖(latFiberHam Λ hm e hL P).toPMap
        ⟨φ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1 φ.2⟩‖ ≤
      ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ +
      ‖(latVFin Λ m e L P φ).1‖ := by
    change ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, _⟩ + latVPMap Λ hm e hL P ⟨φ.1, _⟩‖ ≤ _
    rw [latVPMap_apply_finiteParticle Λ hm e hL P φ]
    exact norm_add_le _ _
  have hV_le := hrel φ
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖(latFiberHam Λ hm e hL P).toPMap
          ⟨φ.1, (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1 φ.2⟩‖
      ≤ (1 + M) * ‖(latFreeHam Λ m L P).toPMap ⟨φ.1, finiteParticle_le_sectorDiagDomain _ φ.2⟩‖ +
          M₀ * ‖φ.1‖ := by linarith
    _ = (1 + M) * ‖latFreeSector Λ m L P n (expVec h n)‖ + M₀ * ‖expVec h n‖ := by
        rw [hH0_norm, hφ_norm]
    _ ≤ (1 + M) * (B_free * ((n : ℝ) + 1) ^ 2 * ‖expVec h n‖) +
          M₀ * (((n : ℝ) + 1) ^ 2 * ‖expVec h n‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hsec_bd n (expVec h n)) (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_right hn1 (norm_nonneg (expVec h n))) hM₀
    _ = C_tot * (((n : ℝ) + 1) ^ 2 * ‖expVec h n‖) := by dsimp only [C_tot]; ring

/-- Exponential vectors `span { expVec h | h : LatSpace Λ L }` form a core of `latFiberHam`. -/
theorem latFiberHam_hasCore_expVec (Λ : ℝ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    (latFiberHam Λ hm e hL P).toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace (LatSpace Λ L) |
        ∃ h : (⊤ : Submodule ℂ (LatSpace Λ L)), ψ = expVec (h : LatSpace Λ L)}) := by
  have hcoreF : (latFiberHam Λ hm e hL P).toPMap.HasCore
      (finiteParticleCore (⊤ : Submodule ℂ (LatSpace Λ L))) := by
    rw [finiteParticleCore_top_eq_finiteParticle]
    exact latFiberHam_hasCore_finiteParticle Λ hm e hL P
  exact (hasCore_expVec_of_hasCore_finiteParticleCore (latFiberHam Λ hm e hL P) ⊤ hcoreF
    (fun h => latFiberHam_summable_sectorIncl_expVec Λ hm e hL P h.1)).2

/-- Exact evaluation of `latFiberHam` on exponential vectors `expVec h`, matching
`ChernoffFiberData.fiberGeneratorExpVec`. -/
theorem latFiberHam_expVec_eq_fiberGeneratorExpVec {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m)
    (e : ℝ) {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) (h : LatSpace Λ L)
    (hmem : expVec h ∈ (latFiberHam Λ hm e hL P).toPMap.domain) :
    (latFiberHam Λ hm e hL P).toPMap ⟨expVec h, hmem⟩ =
      (latChernoffData Λ hm e hL).fiberGeneratorExpVec
        (latHasChernoffCouplingDeriv hΛ hm e hL) P
        (latSmoothChernoffVec hΛ hm e hL h) := by
  -- Evaluate coordinate-by-coordinate via the sector-cutoff limit `sectorCutoffCLM N (expVec h)`.
  apply lp.ext; funext k
  have ht_full := latFiberHam_tendsto_sectorCutoffCLM Λ hm e hL P ⟨expVec h, hmem⟩
  have hcoord_cont : Continuous (fun ψ : FockSpace (LatSpace Λ L) => ψ k) :=
    (sectorProj k).continuous
  have ht_k : Tendsto (fun N : ℕ =>
      ((latFiberHam Λ hm e hL P).toPMap
        ⟨sectorCutoffCLM N (expVec h),
          (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
            (sectorCutoffCLM_mem_finiteParticle N (expVec h))⟩) k)
      atTop (𝓝 (((latFiberHam Λ hm e hL P).toPMap ⟨expVec h, hmem⟩) k)) :=
    (hcoord_cont.tendsto _).comp ht_full
  suffices hev : ∀ᶠ N : ℕ in atTop,
      ((latFiberHam Λ hm e hL P).toPMap
        ⟨sectorCutoffCLM N (expVec h),
          (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
            (sectorCutoffCLM_mem_finiteParticle N (expVec h))⟩) k =
      ((latChernoffData Λ hm e hL).fiberGeneratorExpVec
        (latHasChernoffCouplingDeriv hΛ hm e hL) P
        (latSmoothChernoffVec hΛ hm e hL h)) k by
    have ht_const : Tendsto (fun N : ℕ =>
        ((latFiberHam Λ hm e hL P).toPMap
          ⟨sectorCutoffCLM N (expVec h),
            (latFiberHam_hasCore_finiteParticle Λ hm e hL P).1
              (sectorCutoffCLM_mem_finiteParticle N (expVec h))⟩) k)
        atTop (𝓝 (((latChernoffData Λ hm e hL).fiberGeneratorExpVec
          (latHasChernoffCouplingDeriv hΛ hm e hL) P
          (latSmoothChernoffVec hΛ hm e hL h)) k)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique ht_k ht_const
  filter_upwards [eventually_ge_atTop (k + 2)] with N hN
  let ψN : finiteParticle (LatSpace Λ L) :=
    ⟨sectorCutoffCLM N (expVec h), sectorCutoffCLM_mem_finiteParticle N (expVec h)⟩
  have hψN_eq : ∀ r : ℕ, r ≤ N → ψN.1 r = expVec h r := fun r hr => by
    change sectorCutoffCLM N (expVec h) r = expVec h r
    simp [sectorCutoffCLM_apply_sector, hr]
  rw [latFiberHam_apply_finiteParticle Λ hm e hL P ψN, lp.coeFn_add, Pi.add_apply]
  -- Evaluate `latHfFin ψN k = createExpVec (ω_L h) h k`.
  have hHf_k : (latHfFin Λ L ψN).1 k = createExpVec (latOmegaCLM Λ L h) h k := by
    rw [latHfFin_apply, hψN_eq k (by omega)]
    have hexp := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k)
      (dGamma_expVec (latOmegaOp Λ L) ⟨h, trivial⟩)
    dsimp only [latOmegaOp] at hexp
    rwa [dGamma_ofCLM_apply] at hexp
  -- Evaluate `latPi1Fin μ ψN r` for all `r ≤ k + 1`.
  have hPi1_r : ∀ (μ : Fin 3) (r : ℕ), r ≤ k + 1 →
      (latPi1Fin Λ e L P μ ψN).1 r =
        (((P μ : ℂ) - (e : ℂ) * ⟪latCouplingVec Λ L μ, h⟫_ℂ) • expVec h -
          createExpVec (latMomCLM Λ L μ h + (e : ℂ) • latCouplingVec Λ L μ) h) r := fun μ r hr => by
    set uμ := latCouplingVec Λ L μ
    have hPf_r : (latPfFin Λ L μ ψN).1 r = createExpVec (latMomCLM Λ L μ h) h r := by
      rw [latPfFin_apply, hψN_eq r (by omega)]
      have hexp := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ r)
        (dGamma_expVec (latMomOp Λ L μ) ⟨h, trivial⟩)
      dsimp only [latMomOp] at hexp
      rwa [dGamma_ofCLM_apply] at hexp
    have hcr_r : create uμ ⟨ψN.1, finiteParticle_le_createDomain uμ ψN.2⟩ r =
        createExpVec uμ h r := by
      unfold createExpVec
      cases r with
      | zero => rw [create_apply_zero, create_apply_zero]
      | succ m =>
        rw [create_apply_succ, create_apply_succ, hψN_eq m (by omega)]
    have hann_r : annihilate uμ ⟨ψN.1, finiteParticle_le_createDomain uμ ψN.2⟩ r =
        (⟪uμ, h⟫_ℂ • expVec h) r := by
      rw [annihilate_apply, hψN_eq (r + 1) (by omega)]
      have ha := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ r) (annihilate_expVec uμ h)
      rwa [annihilate_apply] at ha
    have hA_r : (latFieldFin Λ L μ ψN).1 r = (createExpVec uμ h + ⟪uμ, h⟫_ℂ • expVec h) r := by
      change (create uμ ⟨ψN.1, finiteParticle_le_createDomain uμ ψN.2⟩ +
        annihilate uμ ⟨ψN.1, finiteParticle_le_createDomain uμ ψN.2⟩) r = _
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, hcr_r, hann_r]
    change (((P μ : ℂ) • ψN.1 - (latPfFin Λ L μ ψN).1) - (e : ℂ) • (latFieldFin Λ L μ ψN).1) r = _
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, hψN_eq r (by omega), hPf_r, hA_r,
      createExpVec_add_left, createExpVec_smul_left]
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  -- Evaluate `latPi1Fin μ (latPi1Fin μ ψN) k` by applying `latPi1Fin` to `α • expVec h - createExpVec v h`!
  have hPi1_sq_k : ∀ μ : Fin 3,
      (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψN)).1 k =
        (let α : ℂ := (P μ : ℂ) - (e : ℂ) * ⟪latCouplingVec Λ L μ, h⟫_ℂ
         let v : LatSpace Λ L := latMomCLM Λ L μ h + (e : ℂ) • latCouplingVec Λ L μ
         let kv : LatSpace Λ L :=
           latMomCLM Λ L μ (latMomCLM Λ L μ h) + (e : ℂ) • latMomCLM Λ L μ (latCouplingVec Λ L μ)
         (α ^ 2 + (e : ℂ) * ⟪latCouplingVec Λ L μ, v⟫_ℂ) • expVec h +
         (-2 * α) • createExpVec v h +
         createExpVec kv h +
         create2ExpVec v v h) k := fun μ => by
    set uμ := latCouplingVec Λ L μ
    set α : ℂ := (P μ : ℂ) - (e : ℂ) * ⟪uμ, h⟫_ℂ
    set v : LatSpace Λ L := latMomCLM Λ L μ h + (e : ℂ) • uμ
    set kv : LatSpace Λ L := latMomCLM Λ L μ (latMomCLM Λ L μ h) + (e : ℂ) • latMomCLM Λ L μ uμ
    have hkv : latMomCLM Λ L μ v = kv := by
      dsimp only [v, kv]; rw [map_add, map_smul]
    set φ₁ : finiteParticle (LatSpace Λ L) := latPi1Fin Λ e L P μ ψN
    set target₁ : FockSpace (LatSpace Λ L) := α • expVec h - createExpVec v h
    have hφ₁_r : ∀ r ≤ k + 1, φ₁.1 r = target₁ r := fun r hr => hPi1_r μ r hr
    have hPf_φ : (latPfFin Λ L μ φ₁).1 k =
        (α • createExpVec (latMomCLM Λ L μ h) h -
          (createExpVec kv h + create2ExpVec v (latMomCLM Λ L μ h) h)) k := by
      rw [latPfFin_apply, hφ₁_r k (by omega)]
      dsimp only [target₁]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, map_sub, map_smul]
      have hd1 : dGammaSectorBounded k (latMomCLM Λ L μ) (expVec h k) =
          createExpVec (latMomCLM Λ L μ h) h k := by
        have hexp := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k)
          (dGamma_expVec (latMomOp Λ L μ) ⟨h, trivial⟩)
        dsimp only [latMomOp] at hexp
        rwa [dGamma_ofCLM_apply] at hexp
      have hd2 := dGammaSectorBounded_createExpVec (latMomCLM Λ L μ) (latMomCLM_isSelfAdjoint Λ L μ) v h k
      rw [hd1, hd2, hkv]
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    have hcr_φ : create uμ ⟨φ₁.1, finiteParticle_le_createDomain uμ φ₁.2⟩ k =
        (α • createExpVec uμ h - create2ExpVec uμ v h) k := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
      unfold createExpVec create2ExpVec
      cases k with
      | zero =>
        rw [create_apply_zero, create_apply_zero, create_apply_zero, smul_zero, sub_zero]
      | succ m =>
        rw [create_apply_succ, create_apply_succ, create_apply_succ, hφ₁_r m (by omega)]
        dsimp only [target₁]
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, map_sub, map_smul]
    have hann_φ : annihilate uμ ⟨φ₁.1, finiteParticle_le_createDomain uμ φ₁.2⟩ k =
        (α • (⟪uμ, h⟫_ℂ • expVec h) - (⟪uμ, v⟫_ℂ • expVec h + ⟪uμ, h⟫_ℂ • createExpVec v h)) k := by
      rw [annihilate_apply, hφ₁_r (k + 1) le_rfl]
      dsimp only [target₁]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, map_sub, map_smul]
      have ha1 := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k) (annihilate_expVec uμ h)
      have ha2 := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k) (annihilate_createExpVec uμ v h)
      rw [annihilate_apply] at ha1 ha2
      rw [ha1, ha2]
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    have hA_φ : (latFieldFin Λ L μ φ₁).1 k =
        (α • createExpVec uμ h - create2ExpVec uμ v h +
          α • (⟪uμ, h⟫_ℂ • expVec h) - (⟪uμ, v⟫_ℂ • expVec h + ⟪uμ, h⟫_ℂ • createExpVec v h)) k := by
      change (create uμ ⟨φ₁.1, finiteParticle_le_createDomain uμ φ₁.2⟩ +
        annihilate uμ ⟨φ₁.1, finiteParticle_le_createDomain uμ φ₁.2⟩) k = _
      rw [lp.coeFn_add, Pi.add_apply, hcr_φ, hann_φ]
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      abel
    have hcr2_v : create2ExpVec v v h =
        create2ExpVec v (latMomCLM Λ L μ h) h + (e : ℂ) • create2ExpVec uμ v h := by
      have h1 : create2ExpVec v v h =
          create2ExpVec v (latMomCLM Λ L μ h) h + (e : ℂ) • create2ExpVec v uμ h := by
        conv_lhs => rw [show v = latMomCLM Λ L μ h + (e : ℂ) • uμ from rfl]
        rw [create2ExpVec_add_right, create2ExpVec_smul_right]
      rw [h1, create2ExpVec_comm v uμ h]
    change (((P μ : ℂ) • φ₁.1 - (latPfFin Λ L μ φ₁).1) - (e : ℂ) • (latFieldFin Λ L μ φ₁).1) k = _
    dsimp only
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, hφ₁_r k (by omega), hPf_φ, hA_φ]
    have hcr_vk := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k)
      (show createExpVec v h = createExpVec (latMomCLM Λ L μ h) h + (e : ℂ) • createExpVec uμ h by
        dsimp only [v]; rw [createExpVec_add_left, createExpVec_smul_left])
    have hcr2_vk := congrArg (fun ψ : FockSpace (LatSpace Λ L) => ψ k) hcr2_v
    simp only [target₁, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hcr_vk hcr2_vk ⊢
    rw [hcr_vk, hcr2_vk]
    dsimp only [α]
    module
  -- Assemble `latHfFin ψN k + latK1Fin ψN k = fiberGeneratorExpVec ... k`.
  have hsum_eval : ∀ (s : Finset (Fin 3)) (f : Fin 3 → FockSpace (LatSpace Λ L)),
      (∑ μ ∈ s, f μ) k = ∑ μ ∈ s, (f μ) k := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  have hK1_k : (latK1Fin Λ m e L P ψN).1 k =
      ((latChernoffData Λ hm e hL).kineticGeneratorExpVec
        (latHasChernoffCouplingDeriv hΛ hm e hL) P
        (latSmoothChernoffVec hΛ hm e hL h)) k := by
    change (((1 / (2 * m) : ℝ) : ℂ) • ∑ μ : Fin 3, (latPi1Fin Λ e L P μ (latPi1Fin Λ e L P μ ψN)).1) k = _
    dsimp only [ChernoffFiberData.kineticGeneratorExpVec, latChernoffData,
      latHasChernoffCouplingDeriv, latSmoothChernoffVec]
    rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, hsum_eval, hsum_eval]
    have hcoeff : ((1 / (2 * m) : ℝ) : ℂ) = ((1 / m / 2 : ℝ) : ℂ) := by congr 1; ring
    rw [hcoeff]
    congr 1; refine Finset.sum_congr rfl fun μ _ => hPi1_sq_k μ
  dsimp only [ChernoffFiberData.fiberGeneratorExpVec]
  rw [lp.coeFn_add, Pi.add_apply, hHf_k, hK1_k, add_comm]
  rfl

/-- **Lattice Chernoff Product Convergence**: the symmetric lattice Chernoff step converges
strongly to `e^{-t H_L(P)}` for every `t ≥ 0`. -/
theorem tendsto_chernoff_latFiberHam {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    ∀ t ≥ 0, ∀ ψ : FockSpace (LatSpace Λ L),
      Tendsto (fun n : ℕ =>
          (((latChernoffData Λ hm e hL).chernoffStep P (t / (n : ℝ))) ^ n) ψ) atTop
        (𝓝 (expNegSemigroup (latFiberHam Λ hm e hL P)
          ⟨0, latFiberHam_isSemiboundedBelow_zero hΛ hm e hL P⟩ t ψ)) :=
  (latChernoffData Λ hm e hL).tendsto_chernoff_fiber
    (latHasChernoffCouplingDeriv hΛ hm e hL) P (latFiberHam Λ hm e hL P)
    (latFiberHam_isSemiboundedBelow_zero hΛ hm e hL P) ⊤
    (latFiberHam_hasCore_expVec Λ hm e hL P)
    (fun h => latSmoothChernoffVec hΛ hm e hL h.1)
    (fun h => latFiberHam_expVec_eq_fiberGeneratorExpVec hΛ hm e hL P h.1 _)

/-- **Lattice Diamagnetic Inequality**: `E_L(0) ≤ E_L(P)` for every fiber momentum `P : Fin 3 → ℝ`. -/
theorem lat_diamagnetic_inequality {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin 3 → ℝ) :
    infSpectrum (latFiberHam Λ hm e hL 0).toPMap ≤
      infSpectrum (latFiberHam Λ hm e hL P).toPMap := by
  obtain ⟨r, b, hb⟩ := exists_real_hilbertBasis (latConj Λ hL)
  exact fiber_diamagnetic_inequality (latRealChernoffData Λ hm e hL)
    (latHasChernoffCouplingDeriv hΛ hm e hL) b hb P
    (latFiberHam Λ hm e hL P) (latFiberHam Λ hm e hL 0)
    (latFiberHam_isSemiboundedBelow_zero hΛ hm e hL P)
    (latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0)
    ⊤ (latFiberHam_hasCore_expVec Λ hm e hL P) (latFiberHam_hasCore_expVec Λ hm e hL 0)
    (fun h => latSmoothChernoffVec hΛ hm e hL h.1)
    (fun h => latFiberHam_expVec_eq_fiberGeneratorExpVec hΛ hm e hL P h.1 _)
    (fun h => latFiberHam_expVec_eq_fiberGeneratorExpVec hΛ hm e hL 0 h.1 _)

/-! #### Exact Ground State Existence for the Finite-Mode Lattice Model `H_L(0)` -/

/-- **Exact Lattice Ground State Existence**: for every `Λ > 0`, `m > 0`, `e : ℝ`, and `1 ≤ L`,
the zero-momentum lattice fiber Hamiltonian `H_L(0)` attains its spectral bottom `E_L(0)` at a
unit eigenvector `ψ_L ∈ D(H_L(0))`. -/
theorem exists_latGroundState {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) (e : ℝ)
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ ψ : (latFiberHam Λ hm e hL 0).toPMap.domain,
      ‖(ψ : FockSpace (LatSpace Λ L))‖ = 1 ∧
      (latFiberHam Λ hm e hL 0).toPMap ψ =
        (infSpectrum (latFiberHam Λ hm e hL 0).toPMap : ℂ) • (ψ : FockSpace (LatSpace Λ L)) := by
  set H := latFiberHam Λ hm e hL 0
  have hH0 : H.toPMap.IsSemiboundedBelow 0 := latFiberHam_isSemiboundedBelow_zero hΛ hm e hL 0
  have hB : H.toPMap.BddBelow := ⟨0, hH0⟩
  have : Nontrivial (FockSpace (LatSpace Λ L)) := nontrivial_fockSpace
  set E : ℝ := infSpectrum H.toPMap
  have hE0 : 0 ≤ E := (le_infSpectrum_iff H.isSelfAdjoint hB 0).mpr hH0
  have hray : E = rayleighInf H.toPMap := infSpectrum_eq_rayleighInf H.isSelfAdjoint hB
  -- Construct a minimizing sequence `u_j ∈ D(H)` with `‖u_j‖ = 1` and `Re ⟪u_j, H u_j⟫ < E + 1 / (j + 1)`.
  have hex_min : ∀ j : ℕ, ∃ u : H.toPMap.domain,
      ‖(u : FockSpace (LatSpace Λ L))‖ = 1 ∧
      (⟪(u : FockSpace (LatSpace Λ L)), H.toPMap u⟫_ℂ).re < E + 1 / ((j : ℝ) + 1) := fun j => by
    have hS_ne : {r : ℝ | ∃ x : H.toPMap.domain,
        ‖(x : FockSpace (LatSpace Λ L))‖ = 1 ∧
        r = (⟪(x : FockSpace (LatSpace Λ L)), H.toPMap x⟫_ℂ).re}.Nonempty := by
      have hvac : vacuum (LatSpace Λ L) ∈ H.toPMap.domain :=
        (latFiberHam_hasCore_finiteParticle Λ hm e hL 0).1 vacuum_mem_finiteParticle
      exact ⟨_, ⟨vacuum (LatSpace Λ L), hvac⟩, norm_vacuum, rfl⟩
    have hlt : rayleighInf H.toPMap < E + 1 / ((j : ℝ) + 1) := by
      rw [← hray]; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨x, hx1, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨x, hx1, hr⟩
  choose u hu_norm hu_en using hex_min
  -- Uniform high-particle-number tail decay via `latOmegaOp ≥ latSpacing L`.
  have htail_bd : ∀ (M j : ℕ),
      ((M : ℝ) + 1) * latSpacing L * ‖(u j : FockSpace (LatSpace Λ L)) - sectorCutoffCLM M (u j).1‖ ^ 2 ≤
        (⟪(u j : FockSpace (LatSpace Λ L)), H.toPMap (u j)⟫_ℂ).re := fun M j => by
    have hHf_le := latHf_re_inner_le_latFiberHam hΛ hm e hL 0 (u j)
    refine le_trans ?_ hHf_le
    rw [norm_sub_sectorCutoffCLM_sq M (u j).1, lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (u j).1 _), ← tsum_mul_left]
    have hsum1 : Summable fun n : ℕ =>
        ((M : ℝ) + 1) * latSpacing L * (if n ≤ M then (0 : ℝ) else ‖(u j).1 n‖ ^ 2) := by
      have h0 : Summable fun n : ℕ => ‖(u j).1 n‖ ^ 2 :=
        ((lp.memℓp (u j).1).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n => by simp
      exact (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> simp) h0).mul_left _
    have hsum2 : Summable fun n : ℕ =>
        (⟪(u j).1 n, ((latHf Λ L).toPMap ⟨(u j).1, latFiberHam_domain_le_latHf Λ hm e hL 0 (u j).2⟩) n⟫_ℂ).re :=
      (lp.summable_inner (𝕜 := ℂ) (u j).1 _).map Complex.reCLM.toAddMonoidHom Complex.continuous_re
    refine Summable.tsum_le_tsum (fun n => ?_) hsum1 hsum2
    dsimp only [latHf, latOmegaOp]
    rw [dGamma_ofCLM_apply]
    have hge := latOmegaSector_re_inner_ge Λ hL n ((u j).1 n)
    split_ifs with hle
    · rw [mul_zero]
      exact le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (latSpacing_pos hL).le) (sq_nonneg _)) hge
    · have hM1 : ((M : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show M + 1 ≤ n by omega)
      have hδ := (latSpacing_pos hL).le
      calc ((M : ℝ) + 1) * latSpacing L * ‖(u j).1 n‖ ^ 2
          ≤ (n : ℝ) * latSpacing L * ‖(u j).1 n‖ ^ 2 := by gcongr
        _ ≤ (⟪(u j).1 n, dGammaSectorBounded n (latOmegaCLM Λ L) ((u j).1 n)⟫_ℂ).re := hge
  -- Apply finite-rank precompactness (`exists_strong_subseq_of_finRank_approx`) to `u`.
  have happrox : ∀ ε > 0, ∃ (P : FockSpace (LatSpace Λ L) →L[ℂ] FockSpace (LatSpace Λ L)) (N₀ : ℕ),
      FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      ∀ j ≥ N₀, ‖(u j : FockSpace (LatSpace Λ L)) - P (u j).1‖ ≤ ε := fun ε hε => by
    have hδ := latSpacing_pos hL
    obtain ⟨M, hM⟩ := exists_nat_gt ((E + 1) / (latSpacing L * ε ^ 2))
    refine ⟨sectorCutoffCLM M, 0, finiteDimensional_range_sectorCutoffCLM M, fun j _ => ?_⟩
    have hE_le : (⟪(u j : FockSpace (LatSpace Λ L)), H.toPMap (u j)⟫_ℂ).re ≤ E + 1 := by
      have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      linarith [hu_en j]
    have hsq : ‖(u j : FockSpace (LatSpace Λ L)) - sectorCutoffCLM M (u j).1‖ ^ 2 ≤ ε ^ 2 := by
      have h1 := (htail_bd M j).trans hE_le
      have hM_pos : 0 < ((M : ℝ) + 1) * latSpacing L := by positivity
      have h2 : (E + 1) / (((M : ℝ) + 1) * latSpacing L) ≤ ε ^ 2 := by
        rw [div_le_iff₀ hM_pos]
        have h3 := (div_lt_iff₀ (mul_pos hδ (sq_pos_of_pos hε))).mp hM
        nlinarith [sq_pos_of_pos hε]
      have h3 : ‖(u j : FockSpace (LatSpace Λ L)) - sectorCutoffCLM M (u j).1‖ ^ 2 ≤
          (E + 1) / (((M : ℝ) + 1) * latSpacing L) :=
        (le_div_iff₀' hM_pos).mpr h1
      exact h3.trans h2
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨φ, x, hφ_mono, hx_tend⟩ :=
    exists_strong_subseq_of_finRank_approx (fun j => (u j : FockSpace (LatSpace Λ L)))
      zero_le_one (fun j => (hu_norm j).le) happrox
  have hx_norm : ‖x‖ = 1 := by
    have ht1 := hx_tend.norm
    have ht2 : Tendsto (fun j : ℕ => ‖(u (φ j) : FockSpace (LatSpace Λ L))‖) atTop (𝓝 1) := by
      simp only [hu_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  -- Weak LSC of `H.form hB` shows `x ∈ (H.form hB).domain` and `(H.form hB).eval ⟨x, _⟩ ≤ E`.
  let q := H.form hB
  let uq : ℕ → q.domain := fun j => ⟨(u (φ j)).1, (H.form_hasFormCore_domain hB).le_domain (u (φ j)).2⟩
  have hq_eval : ∀ j : ℕ, q.eval (uq j) = (⟪(u (φ j)).1, H.toPMap (u (φ j))⟫_ℂ).re := fun j =>
    H.form_eval_domain hB (u (φ j))
  have hx_dom_le : ∀ k : ℕ, ∃ hx : x ∈ q.domain, q.eval ⟨x, hx⟩ ≤ E + 1 / ((k : ℝ) + 1) := fun k => by
    refine form_weak_lsc (H.form_isClosed hB) uq hx_tend ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [hq_eval j]
    have hkj : k ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have hinv : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
    linarith [hu_en (φ j)]
  have hx_qdom : x ∈ q.domain := (hx_dom_le 0).1
  have hx_qle : q.eval ⟨x, hx_qdom⟩ ≤ E := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hle := (hx_dom_le k).2
    linarith
  obtain ⟨hx_dom, hx_eig⟩ := form_minimizer_is_ground_state H hB ⟨x, hx_qdom⟩ hx_norm hx_qle
  exact ⟨⟨x, hx_dom⟩, hx_norm, hx_eig⟩

end LatticeFreeAndInteraction

end LatticeHamiltonian

end PauliFierzUV.Foundations.Gaussian
