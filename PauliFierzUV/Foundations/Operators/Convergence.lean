import PauliFierzUV.Foundations.Operators.FunctionalCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator Convergence, Chernoff Product Formula, and Spectral Escape Exclusion

This file develops convergence theory for unbounded self-adjoint operators and contraction
semigroups:
- `StrongResolventConvergesTo` and `NormResolventConvergesTo` (SRC and NRC).
- `strongResolventConvergesTo_of_one_point`, `strongResolventConvergesTo_of_real_point`,
  `normResolventConvergesTo_of_one_point`, `normResolventConvergesTo_of_real_point`:
  strong or norm convergence at a single point in the common resolvent set implies convergence
  at all non-real spectral parameters.
- `strongResolventConvergesTo_of_core`: strong convergence on a common operator core implies SRC.
- `tendsto_cfc_strong` and `tendsto_cfc_norm`: strong and norm convergence of bounded
  self-adjoint operators pass to continuous functional calculus `cfc g` (via Weierstrass
  approximation), yielding strong and norm convergence of heat semigroups
  (`tendsto_expNegSemigroup_strong_of_src`, `tendsto_expNegSemigroup_norm_of_nrc`) and square-root
  resolvents (`tendsto_sqrtResolvent_strong_of_src`).
- `chernoff_product_formula`: Chernoff's product formula `F(t / n)^n ψ → e^{-t A} ψ` for a
  strongly continuous contraction family with derivative `-A` on a core `D` of a nonnegative
  self-adjoint operator `A`.
- `norm_resolvent_midpoint_le`, `isSemiboundedBelow_of_resolvent_Iio_real`,
  `mem_operatorResolventSet_of_lowerBound_selfAdjoint`,
  `isSemiboundedBelow_of_uniform_resolvent_bound`,
  `isSemiboundedBelow_of_pointwise_resolvent_bound`, `infSpectrum_le_of_src`, and
  `tendsto_infSpectrum_of_nrc`: spectral lower-bound exclusion and spectral-bottom continuity.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearPMap Polynomial
open Filter Topology MeasureTheory

namespace PauliFierzUV.Foundations.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Strong and Norm Resolvent Convergence -/

/-- Strong resolvent convergence (SRC): `(A_n - z)⁻¹ ψ → (A - z)⁻¹ ψ` for all `z ∈ ℂ \ ℝ`
and all `ψ ∈ H`. -/
def StrongResolventConvergesTo (A_seq : ℕ → SelfAdjointOperator H)
    (A : SelfAdjointOperator H) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → ∀ ψ : H,
    Tendsto (fun n => resolvent (A_seq n).toPMap z ψ) atTop (nhds (resolvent A.toPMap z ψ))

/-- Norm resolvent convergence (NRC): `(A_n - z)⁻¹ → (A - z)⁻¹` in operator norm for all
`z ∈ ℂ \ ℝ`. -/
def NormResolventConvergesTo (A_seq : ℕ → SelfAdjointOperator H)
    (A : SelfAdjointOperator H) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 →
    Tendsto (fun n => resolvent (A_seq n).toPMap z) atTop (nhds (resolvent A.toPMap z))

theorem NormResolventConvergesTo.strong {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} (h : NormResolventConvergesTo A_seq A) :
    StrongResolventConvergesTo A_seq A := fun z hz ψ =>
  ((ContinuousLinearMap.apply ℂ H ψ).continuous.tendsto _).comp (h z hz)

omit [CompleteSpace H] in
/-- Strong convergence of uniformly bounded operator sequences is preserved under products. -/
private theorem tendsto_strong_mul {S_seq T_seq : ℕ → H →L[ℂ] H} {S T : H →L[ℂ] H} {M : ℝ}
    (hS_bdd : ∀ n, ‖S_seq n‖ ≤ M)
    (hS : ∀ ψ : H, Tendsto (fun n => S_seq n ψ) atTop (nhds (S ψ)))
    (hT : ∀ ψ : H, Tendsto (fun n => T_seq n ψ) atTop (nhds (T ψ))) :
    ∀ ψ : H, Tendsto (fun n => (S_seq n * T_seq n) ψ) atTop (nhds ((S * T) ψ)) := by
  intro ψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => M * ‖T_seq n ψ - T ψ‖ + ‖S_seq n (T ψ) - S (T ψ)‖) atTop (nhds 0) := by
    have ht1 : Tendsto (fun n => ‖T_seq n ψ - T ψ‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hT ψ)
    have ht2 : Tendsto (fun n => ‖S_seq n (T ψ) - S (T ψ)‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hS (T ψ))
    simpa using (tendsto_const_nhds.mul ht1).add ht2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  change ‖S_seq n (T_seq n ψ) - S (T ψ)‖ ≤ _
  have hsplit : S_seq n (T_seq n ψ) - S (T ψ) =
      S_seq n (T_seq n ψ - T ψ) + (S_seq n (T ψ) - S (T ψ)) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖S_seq n (T_seq n ψ - T ψ) + (S_seq n (T ψ) - S (T ψ))‖
      ≤ ‖S_seq n (T_seq n ψ - T ψ)‖ + ‖S_seq n (T ψ) - S (T ψ)‖ := norm_add_le _ _
    _ ≤ ‖S_seq n‖ * ‖T_seq n ψ - T ψ‖ + ‖S_seq n (T ψ) - S (T ψ)‖ :=
        add_le_add_left ((S_seq n).le_opNorm _) _
    _ ≤ M * ‖T_seq n ψ - T ψ‖ + ‖S_seq n (T ψ) - S (T ψ)‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_right (hS_bdd n) (norm_nonneg _)) _

omit [CompleteSpace H] in
/-- Strong convergence of uniformly bounded operator sequences passes to powers. -/
private theorem tendsto_strong_pow {T_seq : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} {M : ℝ}
    (hT_bdd : ∀ n, ‖T_seq n‖ ≤ M)
    (hT : ∀ ψ : H, Tendsto (fun n => T_seq n ψ) atTop (nhds (T ψ))) (k : ℕ) :
    ∀ ψ : H, Tendsto (fun n => (T_seq n ^ k) ψ) atTop (nhds ((T ^ k) ψ)) := by
  induction k with
  | zero => intro ψ; exact tendsto_const_nhds
  | succ k ih =>
    intro ψ
    simpa [pow_succ'] using tendsto_strong_mul hT_bdd hT ih ψ

omit [CompleteSpace H] in
/-- Extension of strong convergence from a dense subset under uniform operator norm bounds. -/
theorem tendsto_strong_of_dense {T_seq : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} {M : ℝ}
    (hM : 0 ≤ M) (hTn : ∀ n, ‖T_seq n‖ ≤ M) (hT : ‖T‖ ≤ M)
    {S : Set H} (hS : Dense S)
    (hconv : ∀ x ∈ S, Tendsto (fun n => T_seq n x) atTop (nhds (T x))) :
    ∀ ψ : H, Tendsto (fun n => T_seq n ψ) atTop (nhds (T ψ)) := by
  intro ψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx_ball, hx_mem⟩ := Metric.dense_iff.mp hS ψ (ε / (3 * (M + 1))) (by positivity)
  have hdist : ‖x - ψ‖ < ε / (3 * (M + 1)) := by rwa [Metric.mem_ball, dist_eq_norm] at hx_ball
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv x hx_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hfg : ‖ψ - x‖ = ‖x - ψ‖ := norm_sub_rev ψ x
  have h1 : ‖T_seq n (ψ - x)‖ ≤ M * ‖x - ψ‖ := by
    rw [← hfg]
    exact ((T_seq n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hTn n) (norm_nonneg _))
  have h2 : ‖T (x - ψ)‖ ≤ M * ‖x - ψ‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have h3 : ‖T_seq n x - T x‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
  have htri : ‖T_seq n ψ - T ψ‖ ≤ ‖T_seq n (ψ - x)‖ + ‖T_seq n x - T x‖ + ‖T (x - ψ)‖ := by
    have heq : T_seq n ψ - T ψ = T_seq n (ψ - x) + (T_seq n x - T x) + T (x - ψ) := by
      simp only [map_sub]; abel
    rw [heq]
    linarith [norm_add_le (T_seq n (ψ - x) + (T_seq n x - T x)) (T (x - ψ)),
      norm_add_le (T_seq n (ψ - x)) (T_seq n x - T x)]
  have hMlt : M * ‖x - ψ‖ < ε / 3 := by
    have hM1 : 0 < M + 1 := by linarith
    calc M * ‖x - ψ‖ ≤ (M + 1) * ‖x - ψ‖ := by nlinarith [norm_nonneg (x - ψ)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hdist hM1
      _ = ε / 3 := by field_simp
  linarith

omit [CompleteSpace H] in
/-- Telescopic Neumann remainder identity for resolvents. -/
private theorem resolvent_neumann_remainder {T : H →ₗ.[ℂ] H} {z₀ z₁ : ℂ}
    (hz₀ : z₀ ∈ operatorResolventSet T) (hz₁ : z₁ ∈ operatorResolventSet T) (N : ℕ) :
    resolvent T z₁ -
        ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent T z₀) ^ (k + 1) =
      (z₁ - z₀) ^ N • ((resolvent T z₀) ^ N * resolvent T z₁) := by
  set R₀ := resolvent T z₀
  set R₁ := resolvent T z₁
  have hres_id : R₁ - R₀ = (z₁ - z₀) • (R₀ * R₁) := by
    have h := resolvent_sub_resolvent hz₁ hz₀
    rw [resolvent_commute hz₁ hz₀] at h
    exact h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    calc (z₁ - z₀) ^ N • (R₀ ^ N * R₁) - (z₁ - z₀) ^ N • R₀ ^ (N + 1)
        = (z₁ - z₀) ^ N • (R₀ ^ N * (R₁ - R₀)) := by
          rw [pow_succ, mul_sub, smul_sub]
      _ = (z₁ - z₀) ^ N • (R₀ ^ N * ((z₁ - z₀) • (R₀ * R₁))) := by rw [hres_id]
      _ = (z₁ - z₀) ^ (N + 1) • (R₀ ^ (N + 1) * R₁) := by
          rw [mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

omit [CompleteSpace H] in
/-- Operator-norm bound on powers of a bounded linear operator. -/
private theorem opNorm_pow_le {T : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) (hT : ‖T‖ ≤ M) (N : ℕ) :
    ‖T ^ N‖ ≤ M ^ N := by
  induction N with
  | zero =>
    simpa using ContinuousLinearMap.opNorm_le_bound (1 : H →L[ℂ] H) zero_le_one fun v => by simp
  | succ N ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hT (norm_nonneg T) (pow_nonneg hM N))

/-- One-step analytic continuation of strong resolvent convergence inside the common resolvent set. -/
theorem strong_resolvent_step {A_seq : ℕ → SelfAdjointOperator H} {A : SelfAdjointOperator H}
    {z₀ z₁ : ℂ} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hz₀_n : ∀ n, z₀ ∈ operatorResolventSet (A_seq n).toPMap)
    (hz₀ : z₀ ∈ operatorResolventSet A.toPMap)
    (hz₁_n : ∀ n, z₁ ∈ operatorResolventSet (A_seq n).toPMap)
    (hz₁ : z₁ ∈ operatorResolventSet A.toPMap)
    (hb₀_n : ∀ n, ‖resolvent (A_seq n).toPMap z₀‖ ≤ M₀)
    (hb₀ : ‖resolvent A.toPMap z₀‖ ≤ M₀)
    (hb₁_n : ∀ n, ‖resolvent (A_seq n).toPMap z₁‖ ≤ M₁)
    (hb₁ : ‖resolvent A.toPMap z₁‖ ≤ M₁)
    (hlt : ‖z₁ - z₀‖ * M₀ < 1)
    (hconv : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z₀ ψ) atTop
      (nhds (resolvent A.toPMap z₀ ψ))) :
    ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z₁ ψ) atTop
      (nhds (resolvent A.toPMap z₁ ψ)) := by
  intro ψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq : 0 ≤ ‖z₁ - z₀‖ * M₀ := mul_nonneg (norm_nonneg _) hM₀
  have hgeom : Tendsto (fun N : ℕ => 2 * (‖z₁ - z₀‖ * M₀) ^ N * M₁ * ‖ψ‖) atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).const_mul 2).mul_const M₁
      |>.mul_const ‖ψ‖
    simpa using h1
  obtain ⟨N, hN_rem⟩ := (Metric.tendsto_atTop.mp hgeom (ε / 2) (by positivity))
  have hrem_small : 2 * (‖z₁ - z₀‖ * M₀) ^ N * M₁ * ‖ψ‖ < ε / 2 := by
    have h1 := hN_rem N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  -- Convergence of the `N`-th partial Neumann sum
  have hsum_conv : Tendsto (fun n =>
      (∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent (A_seq n).toPMap z₀) ^ (k + 1)) ψ)
      atTop (nhds ((∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent A.toPMap z₀) ^ (k + 1)) ψ)) := by
    have heq : ∀ n, (∑ k ∈ Finset.range N,
        (z₁ - z₀) ^ k • (resolvent (A_seq n).toPMap z₀) ^ (k + 1)) ψ =
        ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (((resolvent (A_seq n).toPMap z₀) ^ (k + 1)) ψ) := by
      intro n; simp
    have heqA : (∑ k ∈ Finset.range N,
        (z₁ - z₀) ^ k • (resolvent A.toPMap z₀) ^ (k + 1)) ψ =
        ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (((resolvent A.toPMap z₀) ^ (k + 1)) ψ) := by simp
    simp_rw [heq]
    rw [heqA]
    exact tendsto_finsetSum _ fun k _ =>
      tendsto_const_nhds.smul (tendsto_strong_pow hb₀_n hconv (k + 1) ψ)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hsum_conv (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_eq_norm]
  set Sn := ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent (A_seq n).toPMap z₀) ^ (k + 1)
  set SA := ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent A.toPMap z₀) ^ (k + 1)
  have hrem_n : ‖(resolvent (A_seq n).toPMap z₁ - Sn) ψ‖ ≤
      (‖z₁ - z₀‖ * M₀) ^ N * M₁ * ‖ψ‖ := by
    rw [resolvent_neumann_remainder (hz₀_n n) (hz₁_n n) N]
    calc ‖((z₁ - z₀) ^ N • ((resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁)) ψ‖
        ≤ ‖(z₁ - z₀) ^ N • ((resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁)‖ * ‖ψ‖ :=
          ContinuousLinearMap.le_opNorm _ ψ
      _ ≤ ((‖z₁ - z₀‖ * M₀) ^ N * M₁) * ‖ψ‖ := by
          gcongr
          rw [norm_smul, norm_pow, mul_pow]
          have hpow : ‖(resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁‖ ≤ M₀ ^ N * M₁ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (opNorm_pow_le hM₀ (hb₀_n n) N) (hb₁_n n) (norm_nonneg _) (pow_nonneg hM₀ N))
          calc ‖z₁ - z₀‖ ^ N * ‖(resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁‖
              ≤ ‖z₁ - z₀‖ ^ N * (M₀ ^ N * M₁) :=
                mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg _) N)
            _ = ‖z₁ - z₀‖ ^ N * M₀ ^ N * M₁ := by ring
  have hrem_A : ‖(SA - resolvent A.toPMap z₁) ψ‖ ≤
      (‖z₁ - z₀‖ * M₀) ^ N * M₁ * ‖ψ‖ := by
    rw [sub_apply, norm_sub_rev, ← sub_apply, resolvent_neumann_remainder hz₀ hz₁ N]
    calc ‖((z₁ - z₀) ^ N • ((resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁)) ψ‖
        ≤ ‖(z₁ - z₀) ^ N • ((resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁)‖ * ‖ψ‖ :=
          ContinuousLinearMap.le_opNorm _ ψ
      _ ≤ ((‖z₁ - z₀‖ * M₀) ^ N * M₁) * ‖ψ‖ := by
          gcongr
          rw [norm_smul, norm_pow, mul_pow]
          have hpow : ‖(resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁‖ ≤ M₀ ^ N * M₁ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (opNorm_pow_le hM₀ hb₀ N) hb₁ (norm_nonneg _) (pow_nonneg hM₀ N))
          calc ‖z₁ - z₀‖ ^ N * ‖(resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁‖
              ≤ ‖z₁ - z₀‖ ^ N * (M₀ ^ N * M₁) :=
                mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg _) N)
            _ = ‖z₁ - z₀‖ ^ N * M₀ ^ N * M₁ := by ring
  have hmid : ‖Sn ψ - SA ψ‖ < ε / 2 := by
    have h1 := hn₀ n hn
    rw [dist_eq_norm] at h1
    exact h1
  have htri : ‖resolvent (A_seq n).toPMap z₁ ψ - resolvent A.toPMap z₁ ψ‖ ≤
      ‖(resolvent (A_seq n).toPMap z₁ - Sn) ψ‖ + ‖Sn ψ - SA ψ‖ +
        ‖(SA - resolvent A.toPMap z₁) ψ‖ := by
    have heq : resolvent (A_seq n).toPMap z₁ ψ - resolvent A.toPMap z₁ ψ =
        (resolvent (A_seq n).toPMap z₁ - Sn) ψ + (Sn ψ - SA ψ) +
          (SA - resolvent A.toPMap z₁) ψ := by
      simp only [sub_apply]; abel
    rw [heq]
    linarith [norm_add_le ((resolvent (A_seq n).toPMap z₁ - Sn) ψ + (Sn ψ - SA ψ))
        ((SA - resolvent A.toPMap z₁) ψ),
      norm_add_le ((resolvent (A_seq n).toPMap z₁ - Sn) ψ) (Sn ψ - SA ψ)]
  linarith

/-- One-step analytic continuation of norm resolvent convergence inside the common resolvent set. -/
theorem norm_resolvent_step {A_seq : ℕ → SelfAdjointOperator H} {A : SelfAdjointOperator H}
    {z₀ z₁ : ℂ} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hz₀_n : ∀ n, z₀ ∈ operatorResolventSet (A_seq n).toPMap)
    (hz₀ : z₀ ∈ operatorResolventSet A.toPMap)
    (hz₁_n : ∀ n, z₁ ∈ operatorResolventSet (A_seq n).toPMap)
    (hz₁ : z₁ ∈ operatorResolventSet A.toPMap)
    (hb₀_n : ∀ n, ‖resolvent (A_seq n).toPMap z₀‖ ≤ M₀)
    (hb₀ : ‖resolvent A.toPMap z₀‖ ≤ M₀)
    (hb₁_n : ∀ n, ‖resolvent (A_seq n).toPMap z₁‖ ≤ M₁)
    (hb₁ : ‖resolvent A.toPMap z₁‖ ≤ M₁)
    (hlt : ‖z₁ - z₀‖ * M₀ < 1)
    (hconv : Tendsto (fun n => resolvent (A_seq n).toPMap z₀) atTop
      (nhds (resolvent A.toPMap z₀))) :
    Tendsto (fun n => resolvent (A_seq n).toPMap z₁) atTop
      (nhds (resolvent A.toPMap z₁)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq : 0 ≤ ‖z₁ - z₀‖ * M₀ := mul_nonneg (norm_nonneg _) hM₀
  have hgeom : Tendsto (fun N : ℕ => 2 * (‖z₁ - z₀‖ * M₀) ^ N * M₁) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).const_mul 2).mul_const M₁
  obtain ⟨N, hN_rem⟩ := Metric.tendsto_atTop.mp hgeom (ε / 2) (by positivity)
  have hrem_small : 2 * (‖z₁ - z₀‖ * M₀) ^ N * M₁ < ε / 2 := by
    have h1 := hN_rem N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hsum_conv : Tendsto (fun n =>
      ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent (A_seq n).toPMap z₀) ^ (k + 1))
      atTop (nhds (∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent A.toPMap z₀) ^ (k + 1))) :=
    tendsto_finsetSum _ fun k _ => tendsto_const_nhds.smul (hconv.pow (k + 1))
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hsum_conv (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_eq_norm]
  set Sn := ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent (A_seq n).toPMap z₀) ^ (k + 1)
  set SA := ∑ k ∈ Finset.range N, (z₁ - z₀) ^ k • (resolvent A.toPMap z₀) ^ (k + 1)
  have hrem_n : ‖resolvent (A_seq n).toPMap z₁ - Sn‖ ≤ (‖z₁ - z₀‖ * M₀) ^ N * M₁ := by
    rw [resolvent_neumann_remainder (hz₀_n n) (hz₁_n n) N, norm_smul, norm_pow, mul_pow]
    have hpow : ‖(resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁‖ ≤ M₀ ^ N * M₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (opNorm_pow_le hM₀ (hb₀_n n) N) (hb₁_n n) (norm_nonneg _) (pow_nonneg hM₀ N))
    calc ‖z₁ - z₀‖ ^ N * ‖(resolvent (A_seq n).toPMap z₀) ^ N * resolvent (A_seq n).toPMap z₁‖
        ≤ ‖z₁ - z₀‖ ^ N * (M₀ ^ N * M₁) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg _) N)
      _ = ‖z₁ - z₀‖ ^ N * M₀ ^ N * M₁ := by ring
  have hrem_A : ‖SA - resolvent A.toPMap z₁‖ ≤ (‖z₁ - z₀‖ * M₀) ^ N * M₁ := by
    rw [norm_sub_rev, resolvent_neumann_remainder hz₀ hz₁ N, norm_smul, norm_pow, mul_pow]
    have hpow : ‖(resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁‖ ≤ M₀ ^ N * M₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (opNorm_pow_le hM₀ hb₀ N) hb₁ (norm_nonneg _) (pow_nonneg hM₀ N))
    calc ‖z₁ - z₀‖ ^ N * ‖(resolvent A.toPMap z₀) ^ N * resolvent A.toPMap z₁‖
        ≤ ‖z₁ - z₀‖ ^ N * (M₀ ^ N * M₁) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg _) N)
      _ = ‖z₁ - z₀‖ ^ N * M₀ ^ N * M₁ := by ring
  have hmid : ‖Sn - SA‖ < ε / 2 := by simpa [dist_eq_norm] using hn₀ n hn
  have htri : ‖resolvent (A_seq n).toPMap z₁ - resolvent A.toPMap z₁‖ ≤
      ‖resolvent (A_seq n).toPMap z₁ - Sn‖ + ‖Sn - SA‖ + ‖SA - resolvent A.toPMap z₁‖ := by
    have heq : resolvent (A_seq n).toPMap z₁ - resolvent A.toPMap z₁ =
        (resolvent (A_seq n).toPMap z₁ - Sn) + (Sn - SA) + (SA - resolvent A.toPMap z₁) := by abel
    rw [heq]
    linarith [norm_add_le ((resolvent (A_seq n).toPMap z₁ - Sn) + (Sn - SA))
        (SA - resolvent A.toPMap z₁),
      norm_add_le (resolvent (A_seq n).toPMap z₁ - Sn) (Sn - SA)]
  linarith

/-- Strong resolvent convergence at `z₀` (`z₀.im ≠ 0`) implies strong resolvent convergence at
the conjugate point `starRingEnd ℂ z₀` (with exact factor `3`!). -/
theorem strong_resolvent_conj {A_seq : ℕ → SelfAdjointOperator H} {A : SelfAdjointOperator H}
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hconv : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z₀ ψ) atTop
      (nhds (resolvent A.toPMap z₀ ψ))) :
    ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ψ) atTop
      (nhds (resolvent A.toPMap (starRingEnd ℂ z₀) ψ)) := by
  intro v
  have hcz₀ : (starRingEnd ℂ z₀).im ≠ 0 := by simp [hz₀]
  have hres_z₀ : z₀ ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint hz₀).1
  have hres_cz₀ : starRingEnd ℂ z₀ ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint hcz₀).1
  set w : A.toPMap.domain := ⟨resolvent A.toPMap (starRingEnd ℂ z₀) v, resolvent_mem_domain hres_cz₀ v⟩
  have hAw_cz : A.toPMap w - (starRingEnd ℂ z₀) • (w : H) = v := subScalar_resolvent_apply hres_cz₀ v
  set u : H := A.toPMap w - z₀ • (w : H)
  have hRu : resolvent A.toPMap z₀ u = (w : H) := resolvent_subScalar_apply hres_z₀ w
  have hv_eq : v = u + (z₀ - starRingEnd ℂ z₀) • (w : H) := by
    rw [← hAw_cz]; dsimp [u]; rw [sub_smul]; abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hconv_u : Tendsto (fun n => 3 * ‖resolvent (A_seq n).toPMap z₀ u - (w : H)‖) atTop (nhds 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hconv u)
    rw [hRu] at h1
    simpa using tendsto_const_nhds.mul h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hconv_u
  have hres_n_z₀ := (mem_operatorResolventSet_of_im_ne_zero (A_seq n).isSelfAdjoint hz₀).1
  have hres_n_cz₀ := mem_operatorResolventSet_of_im_ne_zero (A_seq n).isSelfAdjoint hcz₀
  set wn : (A_seq n).toPMap.domain :=
    ⟨resolvent (A_seq n).toPMap z₀ u, resolvent_mem_domain hres_n_z₀ u⟩
  have hAn_z : (A_seq n).toPMap wn - z₀ • (wn : H) = u := subScalar_resolvent_apply hres_n_z₀ u
  have hAn_cz : (A_seq n).toPMap wn - (starRingEnd ℂ z₀) • (wn : H) =
      v + (z₀ - starRingEnd ℂ z₀) • ((wn : H) - (w : H)) := by
    rw [hv_eq, ← hAn_z]
    module
  have hwn_eq : (wn : H) = resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) v +
      (z₀ - starRingEnd ℂ z₀) • resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H)) := by
    have h1 := resolvent_subScalar_apply hres_n_cz₀.1 wn
    rw [hAn_cz, map_add, map_smul] at h1
    exact h1.symm
  have hdiff : resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) v - (w : H) =
      ((wn : H) - (w : H)) -
        (z₀ - starRingEnd ℂ z₀) • resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H)) := by
    have h1 : resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) v =
        (wn : H) - (z₀ - starRingEnd ℂ z₀) •
          resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H)) :=
      eq_sub_of_add_eq hwn_eq.symm
    rw [h1]; abel
  have hnorm_sub : ‖z₀ - starRingEnd ℂ z₀‖ = 2 * |z₀.im| := by
    have heq : z₀ - starRingEnd ℂ z₀ = ((2 * z₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul]
    rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    simp
  have hRcz_norm : ‖resolvent (A_seq n).toPMap (starRingEnd ℂ z₀)‖ ≤ |z₀.im|⁻¹ := by
    simpa using hres_n_cz₀.2
  change ‖resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) v - (w : H)‖ ≤ 3 * ‖(wn : H) - (w : H)‖
  rw [hdiff]
  calc ‖((wn : H) - (w : H)) -
        (z₀ - starRingEnd ℂ z₀) • resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H))‖
      ≤ ‖(wn : H) - (w : H)‖ +
        ‖(z₀ - starRingEnd ℂ z₀) • resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H))‖ :=
        norm_sub_le _ _
    _ = ‖(wn : H) - (w : H)‖ +
        (2 * |z₀.im|) * ‖resolvent (A_seq n).toPMap (starRingEnd ℂ z₀) ((wn : H) - (w : H))‖ := by
        rw [norm_smul, hnorm_sub]
    _ ≤ ‖(wn : H) - (w : H)‖ + (2 * |z₀.im|) * (|z₀.im|⁻¹ * ‖(wn : H) - (w : H)‖) := by
        gcongr
        exact ((resolvent (A_seq n).toPMap (starRingEnd ℂ z₀)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hRcz_norm (norm_nonneg _))
    _ = 3 * ‖(wn : H) - (w : H)‖ := by
        have hpos : |z₀.im| ≠ 0 := abs_ne_zero.mpr hz₀
        field_simp [hpos]
        ring

/-- Helper: propagate strong resolvent convergence throughout the same open half-plane (`y > 0` or `y < 0`). -/
private theorem strong_resolvent_same_halfplane {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {z₀ z : ℂ} (hsign : 0 < z₀.im * z.im)
    (hconv : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z₀ ψ) atTop
      (nhds (resolvent A.toPMap z₀ ψ))) :
    ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z ψ) atTop
      (nhds (resolvent A.toPMap z ψ)) := by
  have hz₀_ne : z₀.im ≠ 0 := fun h => by simp [h] at hsign
  have hz_ne : z.im ≠ 0 := fun h => by simp [h] at hsign
  -- Step 1: move horizontally from `z₀` to `z.re + i z₀.im` in steps of size `≤ |z₀.im| / 2`.
  have hhoriz : ∀ (n : ℕ) (t : ℝ), |t - z₀.re| ≤ (n : ℝ) * (|z₀.im| / 2) →
      ∀ ψ : H, Tendsto (fun k => resolvent (A_seq k).toPMap ((t : ℂ) + (z₀.im : ℂ) * Complex.I) ψ)
        atTop (nhds (resolvent A.toPMap ((t : ℂ) + (z₀.im : ℂ) * Complex.I) ψ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = z₀.re := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using ht) (abs_nonneg _)))
      have hz_eq : (t : ℂ) + (z₀.im : ℂ) * Complex.I = z₀ := by
        apply Complex.ext <;> simp [ht0]
      rw [hz_eq]
      exact hconv
    | succ n ih =>
      intro t ht
      set r := (n : ℝ) * (|z₀.im| / 2)
      set s : ℝ := max (z₀.re - r) (min (z₀.re + r) t)
      have hr0 : 0 ≤ r := by positivity
      have hs : |s - z₀.re| ≤ r := by
        rw [abs_le]
        dsimp [s]
        constructor
        · linarith [le_max_left (z₀.re - r) (min (z₀.re + r) t)]
        · linarith [max_le (by linarith : z₀.re - r ≤ z₀.re + r) (min_le_left (z₀.re + r) t)]
      have hts : |t - s| ≤ |z₀.im| / 2 := by
        have ht_le := abs_le.mp ht
        push_cast at ht_le
        rw [abs_le]
        dsimp [s, r]
        rcases le_total t (z₀.re + (n : ℝ) * (|z₀.im| / 2)) with h1 | h1
        · rw [min_eq_right h1]
          rcases le_total (z₀.re - (n : ℝ) * (|z₀.im| / 2)) t with h2 | h2
          · rw [max_eq_right h2]; constructor <;> linarith [abs_nonneg z₀.im]
          · rw [max_eq_left h2]; constructor <;> linarith
        · rw [min_eq_left h1, max_eq_right (by linarith [show 0 ≤ (n : ℝ) * (|z₀.im| / 2) by positivity])]
          constructor <;> linarith
      have him_s : ((s : ℂ) + (z₀.im : ℂ) * Complex.I).im = z₀.im := by simp
      have him_t : ((t : ℂ) + (z₀.im : ℂ) * Complex.I).im = z₀.im := by simp
      have hlt : ‖((t : ℂ) + (z₀.im : ℂ) * Complex.I) - ((s : ℂ) + (z₀.im : ℂ) * Complex.I)‖ *
          |z₀.im|⁻¹ < 1 := by
        have hsub : ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - ((s : ℂ) + (z₀.im : ℂ) * Complex.I) =
            ((t - s : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        have him_pos : 0 < |z₀.im| := abs_pos.mpr hz₀_ne
        calc |t - s| * |z₀.im|⁻¹ ≤ (|z₀.im| / 2) * |z₀.im|⁻¹ :=
              mul_le_mul_of_nonneg_right hts (inv_nonneg.mpr him_pos.le)
          _ = 1 / 2 := by field_simp [him_pos.ne']
          _ < 1 := by norm_num
      refine strong_resolvent_step (M₀ := |z₀.im|⁻¹) (M₁ := |z₀.im|⁻¹)
        (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _))
        (fun k => (mem_operatorResolventSet_of_im_ne_zero (A_seq k).isSelfAdjoint (by rw [him_s]; exact hz₀_ne)).1)
        ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by rw [him_s]; exact hz₀_ne)).1)
        (fun k => (mem_operatorResolventSet_of_im_ne_zero (A_seq k).isSelfAdjoint (by rw [him_t]; exact hz₀_ne)).1)
        ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by rw [him_t]; exact hz₀_ne)).1)
        (fun k => by
          have h := (mem_operatorResolventSet_of_im_ne_zero (z := (s : ℂ) + (z₀.im : ℂ) * Complex.I)
            (A_seq k).isSelfAdjoint (by rw [him_s]; exact hz₀_ne)).2
          rwa [him_s] at h)
        (by
          have h := (mem_operatorResolventSet_of_im_ne_zero (z := (s : ℂ) + (z₀.im : ℂ) * Complex.I)
            A.isSelfAdjoint (by rw [him_s]; exact hz₀_ne)).2
          rwa [him_s] at h)
        (fun k => by
          have h := (mem_operatorResolventSet_of_im_ne_zero (z := (t : ℂ) + (z₀.im : ℂ) * Complex.I)
            (A_seq k).isSelfAdjoint (by rw [him_t]; exact hz₀_ne)).2
          rwa [him_t] at h)
        (by
          have h := (mem_operatorResolventSet_of_im_ne_zero (z := (t : ℂ) + (z₀.im : ℂ) * Complex.I)
            A.isSelfAdjoint (by rw [him_t]; exact hz₀_ne)).2
          rwa [him_t] at h)
        hlt (ih s hs)
  obtain ⟨Nh, hNh⟩ := exists_nat_ge (|z.re - z₀.re| / (|z₀.im| / 2))
  have him_pos : 0 < |z₀.im| / 2 := div_pos (abs_pos.mpr hz₀_ne) two_pos
  have hstart : ∀ ψ : H, Tendsto (fun k => resolvent (A_seq k).toPMap ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) ψ)
      atTop (nhds (resolvent A.toPMap ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) ψ)) :=
    hhoriz Nh z.re ((div_le_iff₀ him_pos).mp hNh)
  -- Step 2: scale the imaginary part geometrically from `z₀.im` to `z.im` (factor `3/2` up or `2/3` down;
  -- each step has `|y₁ - y₀| / |y₀| ≤ 1/2 < 1`!).
  have hstep_y : ∀ {y₀ y₁ : ℝ}, y₀ ≠ 0 → y₁ ≠ 0 → |y₁ - y₀| < |y₀| →
      (∀ ψ : H, Tendsto (fun k => resolvent (A_seq k).toPMap ((z.re : ℂ) + (y₀ : ℂ) * Complex.I) ψ)
        atTop (nhds (resolvent A.toPMap ((z.re : ℂ) + (y₀ : ℂ) * Complex.I) ψ))) →
      ∀ ψ : H, Tendsto (fun k => resolvent (A_seq k).toPMap ((z.re : ℂ) + (y₁ : ℂ) * Complex.I) ψ)
        atTop (nhds (resolvent A.toPMap ((z.re : ℂ) + (y₁ : ℂ) * Complex.I) ψ)) := by
    intro y₀ y₁ hy₀ hy₁ hlt hcv
    have hlt' : ‖((z.re : ℂ) + (y₁ : ℂ) * Complex.I) - ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)‖ *
        |y₀|⁻¹ < 1 := by
      have hsub : ((z.re : ℂ) + (y₁ : ℂ) * Complex.I) - ((z.re : ℂ) + (y₀ : ℂ) * Complex.I) =
          ((y₁ - y₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        ← div_eq_mul_inv, div_lt_one (abs_pos.mpr hy₀)]
      exact hlt
    have him0 : ((z.re : ℂ) + (y₀ : ℂ) * Complex.I).im = y₀ := by simp
    have him1 : ((z.re : ℂ) + (y₁ : ℂ) * Complex.I).im = y₁ := by simp
    refine strong_resolvent_step (M₀ := |y₀|⁻¹) (M₁ := |y₁|⁻¹)
      (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _))
      (fun k => (mem_operatorResolventSet_of_im_ne_zero (A_seq k).isSelfAdjoint (by rw [him0]; exact hy₀)).1)
      ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by rw [him0]; exact hy₀)).1)
      (fun k => (mem_operatorResolventSet_of_im_ne_zero (A_seq k).isSelfAdjoint (by rw [him1]; exact hy₁)).1)
      ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by rw [him1]; exact hy₁)).1)
      (fun k => by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (z.re : ℂ) + (y₀ : ℂ) * Complex.I)
          (A_seq k).isSelfAdjoint (by rw [him0]; exact hy₀)).2
        rwa [him0] at h)
      (by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (z.re : ℂ) + (y₀ : ℂ) * Complex.I)
          A.isSelfAdjoint (by rw [him0]; exact hy₀)).2
        rwa [him0] at h)
      (fun k => by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (z.re : ℂ) + (y₁ : ℂ) * Complex.I)
          (A_seq k).isSelfAdjoint (by rw [him1]; exact hy₁)).2
        rwa [him1] at h)
      (by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (z.re : ℂ) + (y₁ : ℂ) * Complex.I)
          A.isSelfAdjoint (by rw [him1]; exact hy₁)).2
        rwa [him1] at h)
      hlt' hcv
  have hscale : ∀ (n : ℕ) (r : ℝ), ((2 / 3 : ℝ) ^ n ≤ r ∧ r ≤ (3 / 2 : ℝ) ^ n) →
      ∀ ψ : H, Tendsto (fun k => resolvent (A_seq k).toPMap ((z.re : ℂ) + ((r * z₀.im : ℝ) : ℂ) * Complex.I) ψ)
        atTop (nhds (resolvent A.toPMap ((z.re : ℂ) + ((r * z₀.im : ℝ) : ℂ) * Complex.I) ψ)) := by
    intro n
    induction n with
    | zero =>
      intro r ⟨h1, h2⟩
      have hr : r = 1 := le_antisymm (by simpa using h2) (by simpa using h1)
      simpa [hr] using hstart
    | succ n ih =>
      intro r ⟨h1, h2⟩
      set s : ℝ := max ((2 / 3 : ℝ) ^ n) (min ((3 / 2 : ℝ) ^ n) r)
      have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hs_range : (2 / 3 : ℝ) ^ n ≤ s ∧ s ≤ (3 / 2 : ℝ) ^ n := by
        refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
        calc (2 / 3 : ℝ) ^ n ≤ (1 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
          _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_left₀ zero_le_one (by norm_num) n
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) h1
      have hdist_rs : |r - s| < s := by
        rw [abs_lt]
        dsimp [s]
        rcases le_total r ((3 / 2 : ℝ) ^ n) with hr_hi | hr_hi
        · rw [min_eq_right hr_hi]
          rcases le_total ((2 / 3 : ℝ) ^ n) r with hr_lo | hr_lo
          · rw [max_eq_right hr_lo]; constructor <;> linarith
          · rw [max_eq_left hr_lo]
            have hpow : (2 / 3 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := pow_succ' _ n
            rw [hpow] at h1
            have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ n := by positivity
            constructor <;> linarith
        · rw [min_eq_left hr_hi, max_eq_right (by
            calc (2 / 3 : ℝ) ^ n ≤ (1 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
              _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_left₀ zero_le_one (by norm_num) n)]
          have hpow : (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := pow_succ' _ n
          rw [hpow] at h2
          have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ n := by positivity
          constructor <;> linarith
      refine hstep_y (mul_ne_zero hs_pos.ne' hz₀_ne) (mul_ne_zero hr_pos.ne' hz₀_ne) ?_ (ih s hs_range)
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hs_pos]
      exact mul_lt_mul_of_pos_right hdist_rs (abs_pos.mpr hz₀_ne)
  set ratio : ℝ := z.im / z₀.im
  have hratio_pos : 0 < ratio := by
    dsimp [ratio]
    rcases lt_or_gt_of_ne hz₀_ne with h0 | h0
    · have hz_neg : z.im < 0 := by nlinarith
      exact div_pos_of_neg_of_neg hz_neg h0
    · have hz_pos : 0 < z.im := by nlinarith
      exact div_pos hz_pos h0
  have htend_hi : Tendsto (fun n : ℕ => (3 / 2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htend_lo : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htend_hi ratio).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend_lo ratio hratio_pos
  set N := max N₁ N₂
  have hlo : (2 / 3 : ℝ) ^ N ≤ ratio := by
    have h1 := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  have hhi : ratio ≤ (3 / 2 : ℝ) ^ N := hN₁ N (le_max_left _ _)
  have hz_eq : (z.re : ℂ) + ((ratio * z₀.im : ℝ) : ℂ) * Complex.I = z := by
    apply Complex.ext
    · simp
    · simp [ratio, div_mul_cancel₀ _ hz₀_ne]
  have hres := hscale N ratio ⟨hlo, hhi⟩
  rwa [hz_eq] at hres

/-- **Single-point criterion for Strong Resolvent Convergence**: strong convergence of
`(A_n - z₀)⁻¹ → (A - z₀)⁻¹` at ONE non-real point `z₀` (`z₀.im ≠ 0`) implies
`StrongResolventConvergesTo A_seq A` at ALL `z ∈ ℂ \ ℝ`. -/
theorem strongResolventConvergesTo_of_one_point {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hconv : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap z₀ ψ) atTop
      (nhds (resolvent A.toPMap z₀ ψ))) :
    StrongResolventConvergesTo A_seq A := by
  intro z hz
  rcases lt_or_gt_of_ne (mul_ne_zero hz₀ hz) with hneg | hpos
  · have hpos' : 0 < (starRingEnd ℂ z₀).im * z.im := by simp; linarith
    exact strong_resolvent_same_halfplane hpos' (strong_resolvent_conj hz₀ hconv)
  · exact strong_resolvent_same_halfplane hpos hconv

/-- **Real-point criterion for Strong Resolvent Convergence**: for uniformly semibounded operators
`A_n, A ≥ m`, strong convergence of `(A_n - a)⁻¹ → (A - a)⁻¹` at ONE real point `a < m` implies
`StrongResolventConvergesTo A_seq A` (and convergence at EVERY real point `b < m`). -/
theorem strongResolventConvergesTo_of_real_point {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m a : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hconv : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap (a : ℂ) ψ) atTop
      (nhds (resolvent A.toPMap (a : ℂ) ψ))) :
    StrongResolventConvergesTo A_seq A := by
  -- Step a tiny distance vertically to `a + i * ((m - a) / 2)` where `‖z₁ - z₀‖ * (m - a)⁻¹ = 1/2 < 1`!
  set y : ℝ := (m - a) / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hma : 0 < m - a := by linarith
  have hlt : ‖((a : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ * (m - a)⁻¹ < 1 := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy]
    dsimp [y]
    have : (m - a) / 2 * (m - a)⁻¹ = 1 / 2 := by field_simp [hma.ne']
    linarith
  have hconv_y : ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap ((a : ℂ) + (y : ℂ) * Complex.I) ψ)
      atTop (nhds (resolvent A.toPMap ((a : ℂ) + (y : ℂ) * Complex.I) ψ)) :=
    strong_resolvent_step (M₀ := (m - a)⁻¹) (M₁ := y⁻¹)
      (inv_nonneg.mpr hma.le) (inv_nonneg.mpr hy.le)
      (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
      ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
      (fun n => (mem_operatorResolventSet_of_im_ne_zero (A_seq n).isSelfAdjoint (by simp [hy.ne'])).1)
      ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [hy.ne'])).1)
      (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
      ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
      (fun n => by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (a : ℂ) + (y : ℂ) * Complex.I)
          (A_seq n).isSelfAdjoint (by simp [hy.ne'])).2
        simpa [abs_of_pos hy] using h)
      (by
        have h := (mem_operatorResolventSet_of_im_ne_zero (z := (a : ℂ) + (y : ℂ) * Complex.I)
          A.isSelfAdjoint (by simp [hy.ne'])).2
        simpa [abs_of_pos hy] using h)
      hlt hconv
  exact strongResolventConvergesTo_of_one_point (z₀ := (a : ℂ) + (y : ℂ) * Complex.I)
    (by simp [hy.ne']) hconv_y

/-- Under SRC + uniform semiboundedness `A_n, A ≥ m`, resolvents converge strongly at EVERY real
point `a < m`. -/
theorem tendsto_resolvent_real_of_src {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m a : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hsrc : StrongResolventConvergesTo A_seq A) :
    ∀ ψ : H, Tendsto (fun n => resolvent (A_seq n).toPMap (a : ℂ) ψ) atTop
      (nhds (resolvent A.toPMap (a : ℂ) ψ)) := by
  -- For `z₀ = a + i y` with `y = (m - a) / 2`, we have `‖R(a + i y)‖ ≤ (m - a)⁻¹` (by Pythagoras!)
  -- and `‖a - (a + i y)‖ * (m - a)⁻¹ = 1/2 < 1`!
  set y : ℝ := (m - a) / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hma : 0 < m - a := by linarith
  have hbound : ∀ (T : SelfAdjointOperator H), T.toPMap.IsSemiboundedBelow m →
      ‖resolvent T.toPMap ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (m - a)⁻¹ := fun T hTm => by
    have hres := (mem_operatorResolventSet_of_im_ne_zero (z := (a : ℂ) + (y : ℂ) * Complex.I)
      T.isSelfAdjoint (by simp [hy.ne'])).1
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hma.le) fun v => ?_
    set u : T.toPMap.domain := ⟨resolvent T.toPMap ((a : ℂ) + (y : ℂ) * Complex.I) v,
      resolvent_mem_domain hres v⟩
    have hsub : T.toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : H) = v :=
      subScalar_resolvent_apply hres v
    have hpyth := T.isSymmetric.norm_subScalar_sq ((a : ℂ) + (y : ℂ) * Complex.I) u
    change ‖T.toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : H)‖ ^ 2 =
      ‖T.toPMap u - ((((a : ℂ) + (y : ℂ) * Complex.I).re : ℝ) : ℂ) • (u : H)‖ ^ 2 +
        ((a : ℂ) + (y : ℂ) * Complex.I).im ^ 2 * ‖(u : H)‖ ^ 2 at hpyth
    rw [hsub] at hpyth
    have hre_ge : (m - a) * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), T.toPMap u - (a : ℂ) • (u : H)⟫_ℂ).re := by
      have hu_sq : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u : H)
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hu_sq]
      linarith [hTm.2 u]
    have hcs : (⟪(u : H), T.toPMap u - (a : ℂ) • (u : H)⟫_ℂ).re ≤
        ‖(u : H)‖ * ‖T.toPMap u - (a : ℂ) • (u : H)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hlower : (m - a) * ‖(u : H)‖ ≤ ‖T.toPMap u - (a : ℂ) • (u : H)‖ := by
      by_cases hu0 : ‖(u : H)‖ = 0
      · rw [hu0, mul_zero]; exact norm_nonneg _
      · have hupos : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
        nlinarith
    have hnorm_a : ‖T.toPMap u - (a : ℂ) • (u : H)‖ ≤ ‖v‖ := by
      have hv2 : ‖T.toPMap u - (a : ℂ) • (u : H)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : (((a : ℂ) + (y : ℂ) * Complex.I).re : ℂ) = (a : ℂ) := by simp
        rw [h1] at hpyth
        nlinarith [sq_nonneg (((a : ℂ) + (y : ℂ) * Complex.I).im * ‖(u : H)‖)]
      nlinarith [norm_nonneg v, norm_nonneg (T.toPMap u - (a : ℂ) • (u : H))]
    change ‖(u : H)‖ ≤ (m - a)⁻¹ * ‖v‖
    rw [inv_mul_eq_div, le_div_iff₀ hma]
    nlinarith
  have hlt : ‖(a : ℂ) - ((a : ℂ) + (y : ℂ) * Complex.I)‖ * (m - a)⁻¹ < 1 := by
    rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy]
    dsimp [y]
    have : (m - a) / 2 * (m - a)⁻¹ = 1 / 2 := by field_simp [hma.ne']
    linarith
  exact strong_resolvent_step (M₀ := (m - a)⁻¹) (M₁ := (m - a)⁻¹)
    (inv_nonneg.mpr hma.le) (inv_nonneg.mpr hma.le)
    (fun n => (mem_operatorResolventSet_of_im_ne_zero (A_seq n).isSelfAdjoint (by simp [hy.ne'])).1)
    ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [hy.ne'])).1)
    (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
    ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
    (fun n => hbound (A_seq n) (hm_n n)) (hbound A hm)
    (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
    ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
    hlt (hsrc ((a : ℂ) + (y : ℂ) * Complex.I) (by simp [hy.ne']))

/-- Under NRC + uniform semiboundedness `A_n, A ≥ m`, resolvents converge in operator norm at
EVERY real point `a < m`. -/
theorem tendsto_resolvent_real_of_nrc {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m a : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hnrc : NormResolventConvergesTo A_seq A) :
    Tendsto (fun n => resolvent (A_seq n).toPMap (a : ℂ)) atTop
      (nhds (resolvent A.toPMap (a : ℂ))) := by
  set y : ℝ := (m - a) / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hma : 0 < m - a := by linarith
  have hbound : ∀ (T : SelfAdjointOperator H), T.toPMap.IsSemiboundedBelow m →
      ‖resolvent T.toPMap ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (m - a)⁻¹ := fun T hTm => by
    have hres := (mem_operatorResolventSet_of_im_ne_zero (z := (a : ℂ) + (y : ℂ) * Complex.I)
      T.isSelfAdjoint (by simp [hy.ne'])).1
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hma.le) fun v => ?_
    set u : T.toPMap.domain := ⟨resolvent T.toPMap ((a : ℂ) + (y : ℂ) * Complex.I) v,
      resolvent_mem_domain hres v⟩
    have hsub : T.toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : H) = v :=
      subScalar_resolvent_apply hres v
    have hpyth := T.isSymmetric.norm_subScalar_sq ((a : ℂ) + (y : ℂ) * Complex.I) u
    change ‖T.toPMap u - ((a : ℂ) + (y : ℂ) * Complex.I) • (u : H)‖ ^ 2 =
      ‖T.toPMap u - ((((a : ℂ) + (y : ℂ) * Complex.I).re : ℝ) : ℂ) • (u : H)‖ ^ 2 +
        ((a : ℂ) + (y : ℂ) * Complex.I).im ^ 2 * ‖(u : H)‖ ^ 2 at hpyth
    rw [hsub] at hpyth
    have hre_ge : (m - a) * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), T.toPMap u - (a : ℂ) • (u : H)⟫_ℂ).re := by
      have hu_sq : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u : H)
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hu_sq]
      linarith [hTm.2 u]
    have hcs : (⟪(u : H), T.toPMap u - (a : ℂ) • (u : H)⟫_ℂ).re ≤
        ‖(u : H)‖ * ‖T.toPMap u - (a : ℂ) • (u : H)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hlower : (m - a) * ‖(u : H)‖ ≤ ‖T.toPMap u - (a : ℂ) • (u : H)‖ := by
      by_cases hu0 : ‖(u : H)‖ = 0
      · rw [hu0, mul_zero]; exact norm_nonneg _
      · have hupos : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
        nlinarith
    have hnorm_a : ‖T.toPMap u - (a : ℂ) • (u : H)‖ ≤ ‖v‖ := by
      have hv2 : ‖T.toPMap u - (a : ℂ) • (u : H)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : (((a : ℂ) + (y : ℂ) * Complex.I).re : ℂ) = (a : ℂ) := by simp
        rw [h1] at hpyth
        nlinarith [sq_nonneg (((a : ℂ) + (y : ℂ) * Complex.I).im * ‖(u : H)‖)]
      nlinarith [norm_nonneg v, norm_nonneg (T.toPMap u - (a : ℂ) • (u : H))]
    change ‖(u : H)‖ ≤ (m - a)⁻¹ * ‖v‖
    rw [inv_mul_eq_div, le_div_iff₀ hma]
    nlinarith
  have hlt : ‖(a : ℂ) - ((a : ℂ) + (y : ℂ) * Complex.I)‖ * (m - a)⁻¹ < 1 := by
    rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy]
    dsimp [y]
    have : (m - a) / 2 * (m - a)⁻¹ = 1 / 2 := by field_simp [hma.ne']
    linarith
  exact norm_resolvent_step (M₀ := (m - a)⁻¹) (M₁ := (m - a)⁻¹)
    (inv_nonneg.mpr hma.le) (inv_nonneg.mpr hma.le)
    (fun n => (mem_operatorResolventSet_of_im_ne_zero (A_seq n).isSelfAdjoint (by simp [hy.ne'])).1)
    ((mem_operatorResolventSet_of_im_ne_zero A.isSelfAdjoint (by simp [hy.ne'])).1)
    (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
    ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
    (fun n => hbound (A_seq n) (hm_n n)) (hbound A hm)
    (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
    ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
    hlt (hnrc ((a : ℂ) + (y : ℂ) * Complex.I) (by simp [hy.ne']))

/-- If `D` is a core of a self-adjoint operator `A` and `z ∈ operatorResolventSet A`, then
`(A - z)(D)` is dense in `H`. -/
theorem dense_image_core_subScalar {A : SelfAdjointOperator H} {D : Submodule ℂ H}
    (hcore : A.toPMap.HasCore D) {z : ℂ} (hz : z ∈ operatorResolventSet A.toPMap) :
    Dense {v : H | ∃ x : D, A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - z • (x : H) = v} := by
  rw [Metric.dense_iff]
  intro v ε hε
  set x : A.toPMap.domain := ⟨resolvent A.toPMap z v, resolvent_mem_domain hz v⟩
  have hAx : A.toPMap x - z • (x : H) = v := subScalar_resolvent_apply hz v
  have hclA : (A.toPMap.domRestrict D).IsClosable :=
    A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem : ((x : H), A.toPMap x) ∈ _root_.closure ((A.toPMap.domRestrict D).graph : Set (H × H)) := by
    have h1 : ((x : H), A.toPMap x) ∈ (A.toPMap.domRestrict D).closure.graph := by
      rw [hcore.closure_eq]
      exact A.toPMap.mem_graph x
    rwa [← hclA.graph_closure_eq_closure_graph] at h1
  set δ : ℝ := ε / (1 + ‖z‖)
  have hδ : 0 < δ := by positivity
  obtain ⟨⟨u, y⟩, huy_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huy_mem
  obtain ⟨u', rfl, rfl⟩ := huy_mem
  have hdu : ‖(u' : H) - (x : H)‖ < δ := by
    have h1 : dist ((x : H), A.toPMap x) ((u' : H), (A.toPMap.domRestrict D) u') < δ := hdist
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, norm_sub_rev] at h1
    exact h1.1
  have hdy : ‖A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - A.toPMap x‖ < δ := by
    have h1 : dist ((x : H), A.toPMap x) ((u' : H), (A.toPMap.domRestrict D) u') < δ := hdist
    rw [Prod.dist_eq, max_lt_iff] at h1
    have h2 : ‖(A.toPMap.domRestrict D) u' - A.toPMap x‖ < δ := by
      simpa [dist_eq_norm, norm_sub_rev] using h1.2
    exact h2
  refine ⟨A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - z • (u' : H), ?_, ⟨⟨u'.1, u'.2.1⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, ← hAx]
  have hsplit : (A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - z • (u' : H)) - (A.toPMap x - z • (x : H)) =
      (A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - A.toPMap x) - z • ((u' : H) - (x : H)) := by
    rw [smul_sub]; abel
  rw [hsplit]
  calc ‖(A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - A.toPMap x) - z • ((u' : H) - (x : H))‖
      ≤ ‖A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - A.toPMap x‖ + ‖z‖ * ‖(u' : H) - (x : H)‖ := by
        calc _ ≤ ‖A.toPMap ⟨u'.1, hcore.le_domain u'.2.1⟩ - A.toPMap x‖ +
              ‖z • ((u' : H) - (x : H))‖ := norm_sub_le _ _
          _ = _ := by rw [norm_smul]
    _ < δ + ‖z‖ * δ := by
        have h1 : ‖z‖ * ‖(u' : H) - (x : H)‖ ≤ ‖z‖ * δ :=
          mul_le_mul_of_nonneg_left hdu.le (norm_nonneg z)
        linarith
    _ = (1 + ‖z‖) * δ := by ring
    _ = ε := by dsimp [δ]; field_simp [show (1 + ‖z‖) ≠ 0 by positivity]

/-- **Core Criterion for Strong Resolvent Convergence**: if `D` is a core of `A`,
`D ≤ D(A_n)` for all `n`, and `A_n x → A x` for every `x ∈ D`, then `A_n → A` in the strong
resolvent sense. -/
theorem strongResolventConvergesTo_of_core {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {D : Submodule ℂ H} (hcore : A.toPMap.HasCore D)
    (hdom : ∀ n, D ≤ (A_seq n).toPMap.domain)
    (hconv : ∀ x : D, Tendsto (fun n => (A_seq n).toPMap ⟨x.1, hdom n x.2⟩) atTop
      (nhds (A.toPMap ⟨x.1, hcore.le_domain x.2⟩))) :
    StrongResolventConvergesTo A_seq A := by
  refine strongResolventConvergesTo_of_one_point (z₀ := Complex.I) (by simp) ?_
  have hresA := (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) A.isSelfAdjoint (by simp))
  have hdense := dense_image_core_subScalar hcore hresA.1
  refine tendsto_strong_of_dense zero_le_one
    (fun n => by simpa using (mem_operatorResolventSet_of_im_ne_zero (z := Complex.I)
      (A_seq n).isSelfAdjoint (by simp)).2)
    (by simpa using hresA.2) hdense ?_
  rintro v ⟨x, rfl⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ -
      (A_seq n).toPMap ⟨x.1, hdom n x.2⟩‖) atTop (nhds 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hconv x)
    simpa [norm_sub_rev] using h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hres_n := mem_operatorResolventSet_of_im_ne_zero (z := Complex.I) (A_seq n).isSelfAdjoint (by simp)
  have hRx : resolvent A.toPMap Complex.I (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - Complex.I • (x : H)) =
      (x : H) := resolvent_subScalar_apply hresA.1 ⟨x.1, hcore.le_domain x.2⟩
  have hRnx : resolvent (A_seq n).toPMap Complex.I
      ((A_seq n).toPMap ⟨x.1, hdom n x.2⟩ - Complex.I • (x : H)) = (x : H) :=
    resolvent_subScalar_apply hres_n.1 ⟨x.1, hdom n x.2⟩
  have hdiff : resolvent (A_seq n).toPMap Complex.I
      (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - Complex.I • (x : H)) - (x : H) =
      resolvent (A_seq n).toPMap Complex.I
        (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - (A_seq n).toPMap ⟨x.1, hdom n x.2⟩) := by
    calc _ = resolvent (A_seq n).toPMap Complex.I
              (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - Complex.I • (x : H)) -
            resolvent (A_seq n).toPMap Complex.I
              ((A_seq n).toPMap ⟨x.1, hdom n x.2⟩ - Complex.I • (x : H)) := by rw [hRnx]
      _ = resolvent (A_seq n).toPMap Complex.I
            ((A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - Complex.I • (x : H)) -
              ((A_seq n).toPMap ⟨x.1, hdom n x.2⟩ - Complex.I • (x : H))) := (map_sub _ _ _).symm
      _ = _ := by congr 1; abel
  rw [hRx, hdiff]
  calc ‖resolvent (A_seq n).toPMap Complex.I
        (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - (A_seq n).toPMap ⟨x.1, hdom n x.2⟩)‖
      ≤ ‖resolvent (A_seq n).toPMap Complex.I‖ *
        ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - (A_seq n).toPMap ⟨x.1, hdom n x.2⟩‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - (A_seq n).toPMap ⟨x.1, hdom n x.2⟩‖ :=
        mul_le_mul_of_nonneg_right (by simpa using hres_n.2) (norm_nonneg _)
    _ = _ := one_mul _

/-! ### Continuous Functional Calculus and Semigroup Convergence -/

private theorem cfc_poly_eval {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (p : ℝ[X]) :
    cfc (fun r : ℝ => p.eval r) T = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    calc cfc (fun r : ℝ => (p + q).eval r) T
        = cfc (fun r : ℝ => p.eval r + q.eval r) T := cfc_congr fun r _ => Polynomial.eval_add
      _ = cfc (fun r : ℝ => p.eval r) T + cfc (fun r : ℝ => q.eval r) T :=
          cfc_add T _ _ p.continuous.continuousOn q.continuous.continuousOn
      _ = Polynomial.aeval T p + Polynomial.aeval T q := by rw [hp, hq]
      _ = Polynomial.aeval T (p + q) := (map_add _ p q).symm
  | monomial n a =>
    calc cfc (fun r : ℝ => (Polynomial.monomial n a).eval r) T
        = cfc (fun r : ℝ => a * r ^ n) T := cfc_congr fun r _ => Polynomial.eval_monomial
      _ = a • cfc (fun r : ℝ => r ^ n) T := cfc_const_mul a (fun r : ℝ => r ^ n) T (by fun_prop)
      _ = a • T ^ n := by rw [cfc_pow_id (R := ℝ) T n hT]
      _ = Polynomial.aeval T (Polynomial.monomial n a) := by
          rw [Polynomial.aeval_monomial, Algebra.smul_def]

private theorem spectrum_subset_Icc_of_norm {T : H →L[ℂ] H} {M : ℝ} (hT : ‖T‖ ≤ M) :
    spectrum ℝ T ⊆ Set.Icc (-M) M := fun r hr => by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hmem := spectrum.norm_le_norm_mul_of_mem hr
  rw [Real.norm_eq_abs] at hmem
  exact abs_le.mp (hmem.trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg T)).trans
    (by rwa [mul_one])))

/-- Strong convergence of uniformly bounded self-adjoint operators passes to `cfc g` for any
continuous `g : ℝ → ℝ` on `[-M, M]`. -/
theorem tendsto_cfc_strong {T_seq : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} {M : ℝ}
    (_hM : 0 ≤ M) (hsa_n : ∀ n, IsSelfAdjoint (T_seq n)) (hsa : IsSelfAdjoint T)
    (hbdd_n : ∀ n, ‖T_seq n‖ ≤ M) (hbdd : ‖T‖ ≤ M)
    (hconv : ∀ ψ : H, Tendsto (fun n => T_seq n ψ) atTop (nhds (T ψ)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-M) M)) :
    ∀ ψ : H, Tendsto (fun n => cfc g (T_seq n) ψ) atTop (nhds (cfc g T ψ)) := by
  have hpoly_conv : ∀ (p : ℝ[X]) (ψ : H),
      Tendsto (fun n => Polynomial.aeval (T_seq n) p ψ) atTop (nhds (Polynomial.aeval T p ψ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro ψ
      simpa [map_add] using (hp ψ).add (hq ψ)
    | monomial k a =>
      intro ψ
      have haeval : ∀ S : H →L[ℂ] H, Polynomial.aeval S (Polynomial.monomial k a) = a • S ^ k :=
        fun S => by rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      simp_rw [haeval]
      exact tendsto_const_nhds.smul (tendsto_strong_pow hbdd_n hconv k ψ)
  intro ψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * (‖ψ‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpoly_conv p ψ) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hspec_n : spectrum ℝ (T_seq n) ⊆ Set.Icc (-M) M := spectrum_subset_Icc_of_norm (hbdd_n n)
  have hspec : spectrum ℝ T ⊆ Set.Icc (-M) M := spectrum_subset_Icc_of_norm hbdd
  have h1 : ‖(cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) ψ‖ ≤ δ * ‖ψ‖ := by
    have hop : ‖cfc g (T_seq n) - Polynomial.aeval (T_seq n) p‖ ≤ δ := by
      rw [← cfc_poly_eval (hsa_n n) p,
        ← cfc_sub g (fun r => p.eval r) (T_seq n) (hg.mono hspec_n) p.continuous.continuousOn]
      exact norm_cfc_le hδ.le fun r hr => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp r (hspec_n hr)).le
    exact (ContinuousLinearMap.le_opNorm _ ψ).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg ψ))
  have h2 : ‖(Polynomial.aeval T p - cfc g T) ψ‖ ≤ δ * ‖ψ‖ := by
    have hop : ‖Polynomial.aeval T p - cfc g T‖ ≤ δ := by
      rw [← cfc_poly_eval hsa p,
        ← cfc_sub (fun r => p.eval r) g T p.continuous.continuousOn (hg.mono hspec)]
      exact norm_cfc_le hδ.le fun r hr => by
        rw [Real.norm_eq_abs]; exact (hp r (hspec hr)).le
    exact (ContinuousLinearMap.le_opNorm _ ψ).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg ψ))
  have h3 : ‖Polynomial.aeval (T_seq n) p ψ - Polynomial.aeval T p ψ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  have hδψ : δ * ‖ψ‖ < ε / 3 := by
    have hpos : 0 < ‖ψ‖ + 1 := by positivity
    calc δ * ‖ψ‖ < δ * (‖ψ‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε / 3 := by dsimp [δ]; field_simp [hpos.ne']
  have htri : ‖cfc g (T_seq n) ψ - cfc g T ψ‖ ≤
      ‖(cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) ψ‖ +
        ‖Polynomial.aeval (T_seq n) p ψ - Polynomial.aeval T p ψ‖ +
        ‖(Polynomial.aeval T p - cfc g T) ψ‖ := by
    have heq : cfc g (T_seq n) ψ - cfc g T ψ =
        (cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) ψ +
          (Polynomial.aeval (T_seq n) p ψ - Polynomial.aeval T p ψ) +
          (Polynomial.aeval T p - cfc g T) ψ := by
      simp only [sub_apply]; abel
    rw [heq]
    linarith [norm_add_le ((cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) ψ +
        (Polynomial.aeval (T_seq n) p ψ - Polynomial.aeval T p ψ))
        ((Polynomial.aeval T p - cfc g T) ψ),
      norm_add_le ((cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) ψ)
        (Polynomial.aeval (T_seq n) p ψ - Polynomial.aeval T p ψ)]
  linarith

/-- Norm convergence of uniformly bounded self-adjoint operators passes to `cfc g`. -/
theorem tendsto_cfc_norm {T_seq : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} {M : ℝ}
    (hsa_n : ∀ n, IsSelfAdjoint (T_seq n)) (hsa : IsSelfAdjoint T)
    (hbdd_n : ∀ n, ‖T_seq n‖ ≤ M) (hbdd : ‖T‖ ≤ M)
    (hconv : Tendsto T_seq atTop (nhds T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-M) M)) :
    Tendsto (fun n => cfc g (T_seq n)) atTop (nhds (cfc g T)) := by
  have hpoly_conv : ∀ p : ℝ[X],
      Tendsto (fun n => Polynomial.aeval (T_seq n) p) atTop (nhds (Polynomial.aeval T p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa [map_add] using hp.add hq
    | monomial k a =>
      have haeval : ∀ S : H →L[ℂ] H, Polynomial.aeval S (Polynomial.monomial k a) = a • S ^ k :=
        fun S => by rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      simp_rw [haeval]
      exact tendsto_const_nhds.smul (hconv.pow k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpoly_conv p) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hspec_n : spectrum ℝ (T_seq n) ⊆ Set.Icc (-M) M := spectrum_subset_Icc_of_norm (hbdd_n n)
  have hspec : spectrum ℝ T ⊆ Set.Icc (-M) M := spectrum_subset_Icc_of_norm hbdd
  have h1 : ‖cfc g (T_seq n) - Polynomial.aeval (T_seq n) p‖ ≤ ε / 3 := by
    rw [← cfc_poly_eval (hsa_n n) p,
      ← cfc_sub g (fun r => p.eval r) (T_seq n) (hg.mono hspec_n) p.continuous.continuousOn]
    exact norm_cfc_le (by positivity) fun r hr => by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp r (hspec_n hr)).le
  have h2 : ‖Polynomial.aeval T p - cfc g T‖ ≤ ε / 3 := by
    rw [← cfc_poly_eval hsa p,
      ← cfc_sub (fun r => p.eval r) g T p.continuous.continuousOn (hg.mono hspec)]
    exact norm_cfc_le (by positivity) fun r hr => by
      rw [Real.norm_eq_abs]; exact (hp r (hspec hr)).le
  have h3 : ‖Polynomial.aeval (T_seq n) p - Polynomial.aeval T p‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  have heq : cfc g (T_seq n) - cfc g T =
      (cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) +
        (Polynomial.aeval (T_seq n) p - Polynomial.aeval T p) +
        (Polynomial.aeval T p - cfc g T) := by abel
  rw [heq]
  linarith [norm_add_le ((cfc g (T_seq n) - Polynomial.aeval (T_seq n) p) +
      (Polynomial.aeval (T_seq n) p - Polynomial.aeval T p))
      (Polynomial.aeval T p - cfc g T),
    norm_add_le (cfc g (T_seq n) - Polynomial.aeval (T_seq n) p)
      (Polynomial.aeval (T_seq n) p - Polynomial.aeval T p)]

/-- Continuity of `expNegFun a t` on `ℝ` for `t > 0`. -/
private theorem continuous_expNegFun_all {a t : ℝ} (ht : 0 < t) : Continuous (expNegFun a t) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : 0 < r
  · have hev : expNegFun a t =ᶠ[nhds r] fun s => Real.exp (-t * (a + s⁻¹)) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      simp [expNegFun, not_le.mpr hs]
    exact (continuousAt_congr hev).mpr (by fun_prop (disch := exact hr.ne'))
  · by_cases hr0 : r < 0
    · have hev : expNegFun a t =ᶠ[nhds r] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hr0] with s hs
        simp [expNegFun, hs.le]
      exact (continuousAt_congr hev).mpr continuousAt_const
    · have hr_eq : r = 0 := le_antisymm (not_lt.mp hr) (not_lt.mp hr0)
      subst hr_eq
      rw [ContinuousAt, show expNegFun a t 0 = 0 by simp [expNegFun], Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.eventually_nhds_iff]
      set δ : ℝ := (max (|a| + 1) (|Real.log ε| / t + |a| + 1))⁻¹
      refine ⟨δ, by positivity, fun s hs => ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases hs0 : s ≤ 0
      · simpa [expNegFun, hs0] using hε
      · push Not at hs0
        have hexp_s : expNegFun a t s = Real.exp (-t * (a + s⁻¹)) := by
          simp [expNegFun, not_le.mpr hs0]
        rw [hexp_s, abs_of_pos (Real.exp_pos _)]
        have hs_lt : s < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hs; exact hs
        have hinv : max (|a| + 1) (|Real.log ε| / t + |a| + 1) < s⁻¹ := by
          have := (inv_lt_inv₀ (by positivity : 0 < δ) hs0).mpr hs_lt
          rwa [inv_inv] at this
        have h2 : |Real.log ε| / t + |a| + 1 < s⁻¹ := (le_max_right _ _).trans_lt hinv
        have hle3 : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
        have hdiv3 : -Real.log ε / t ≤ |Real.log ε| / t := div_le_div_of_nonneg_right hle3 ht.le
        have hle2 : -|a| ≤ a := neg_abs_le a
        have h5 : -Real.log ε / t < a + s⁻¹ := by linarith
        have h6 : -Real.log ε < (a + s⁻¹) * t := (div_lt_iff₀ ht).mp h5
        calc Real.exp (-t * (a + s⁻¹)) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
          _ = ε := Real.exp_log hε

/-- Strong resolvent convergence of uniformly semibounded operators implies strong convergence
of the heat semigroups `e^{-t A_n} ψ → e^{-t A} ψ` for all `t ≥ 0`. -/
theorem tendsto_expNegSemigroup_strong_of_src {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m)
    (hsrc : StrongResolventConvergesTo A_seq A) (t : ℝ) (ψ : H) :
    Tendsto (fun n => expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t ψ)
      atTop (nhds (expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t ψ)) := by
  by_cases ht : t ≤ 0
  · have h1 : ∀ n, expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t = 1 :=
      fun n => by simp [expNegSemigroup, expNegSemigroupAt, ht]
    have h2 : expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t = 1 := by
      simp [expNegSemigroup, expNegSemigroupAt, ht]
    simp_rw [h1, h2]
    exact tendsto_const_nhds
  · push Not at ht
    set a : ℝ := m - 1
    have ha : a < m := by dsimp [a]; linarith
    have hma : (m - a)⁻¹ = 1 := by dsimp [a]; norm_num
    have hconv_a := tendsto_resolvent_real_of_src hm_n hm ha hsrc
    have hAn : ∀ n, expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t =
        cfc (expNegFun a t) (resolvent (A_seq n).toPMap (a : ℂ)) := fun n => by
      rw [expNegSemigroup_eq_at (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) (hm_n n) ha t]
      simp [expNegSemigroupAt, not_le.mpr ht]
    have hA : expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t =
        cfc (expNegFun a t) (resolvent A.toPMap (a : ℂ)) := by
      rw [expNegSemigroup_eq_at (⟨m, hm⟩ : A.toPMap.BddBelow) hm ha t]
      simp [expNegSemigroupAt, not_le.mpr ht]
    simp_rw [hAn]
    rw [hA]
    exact tendsto_cfc_strong zero_le_one
      (fun n => resolvent_real_isSelfAdjoint (A_seq n).isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
      (resolvent_real_isSelfAdjoint A.isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
      (fun n => hma ▸ (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
      (hma ▸ (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
      hconv_a (continuous_expNegFun_all ht).continuousOn ψ

/-- Norm resolvent convergence of uniformly semibounded operators implies norm convergence
of the heat semigroups `e^{-t A_n} → e^{-t A}` for all `t ≥ 0`. -/
theorem tendsto_expNegSemigroup_norm_of_nrc {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m)
    (hnrc : NormResolventConvergesTo A_seq A) (t : ℝ) :
    Tendsto (fun n => expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t)
      atTop (nhds (expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t)) := by
  by_cases ht : t ≤ 0
  · have h1 : ∀ n, expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t = 1 :=
      fun n => by simp [expNegSemigroup, expNegSemigroupAt, ht]
    have h2 : expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t = 1 := by
      simp [expNegSemigroup, expNegSemigroupAt, ht]
    simp_rw [h1, h2]
    exact tendsto_const_nhds
  · push Not at ht
    set a : ℝ := m - 1
    have ha : a < m := by dsimp [a]; linarith
    have hma : (m - a)⁻¹ = 1 := by dsimp [a]; norm_num
    have hconv_a := tendsto_resolvent_real_of_nrc hm_n hm ha hnrc
    have hAn : ∀ n, expNegSemigroup (A_seq n) (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) t =
        cfc (expNegFun a t) (resolvent (A_seq n).toPMap (a : ℂ)) := fun n => by
      rw [expNegSemigroup_eq_at (⟨m, hm_n n⟩ : (A_seq n).toPMap.BddBelow) (hm_n n) ha t]
      simp [expNegSemigroupAt, not_le.mpr ht]
    have hA : expNegSemigroup A (⟨m, hm⟩ : A.toPMap.BddBelow) t =
        cfc (expNegFun a t) (resolvent A.toPMap (a : ℂ)) := by
      rw [expNegSemigroup_eq_at (⟨m, hm⟩ : A.toPMap.BddBelow) hm ha t]
      simp [expNegSemigroupAt, not_le.mpr ht]
    simp_rw [hAn]
    rw [hA]
    exact tendsto_cfc_norm
      (fun n => resolvent_real_isSelfAdjoint (A_seq n).isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
      (resolvent_real_isSelfAdjoint A.isSelfAdjoint
        (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
      (fun n => hma ▸ (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
      (hma ▸ (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
      hconv_a (continuous_expNegFun_all ht).continuousOn

/-- Strong resolvent convergence of uniformly semibounded operators implies strong convergence
of the square-root resolvents `CFC.sqrt ((A_n - a)⁻¹) ψ → CFC.sqrt ((A - a)⁻¹) ψ`. -/
theorem tendsto_sqrtResolvent_strong_of_src {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m a : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m) (ha : a < m)
    (hsrc : StrongResolventConvergesTo A_seq A) (ψ : H) :
    Tendsto (fun n => CFC.sqrt (resolvent (A_seq n).toPMap (a : ℂ)) ψ) atTop
      (nhds (CFC.sqrt (resolvent A.toPMap (a : ℂ)) ψ)) := by
  have hma : 0 < m - a := by linarith
  have hsqrt_eq : ∀ (T : SelfAdjointOperator H), T.toPMap.IsSemiboundedBelow m →
      CFC.sqrt (resolvent T.toPMap (a : ℂ)) = cfc Real.sqrt (resolvent T.toPMap (a : ℂ)) := fun T hTm => by
    have hRnn := resolvent_real_nonneg T.isSelfAdjoint hTm ha
    have hRsa := resolvent_real_isSelfAdjoint T.isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hTm ha).1
    apply CFC.sqrt_unique (hb := cfc_nonneg fun _ _ => Real.sqrt_nonneg _)
    rw [← cfc_mul Real.sqrt Real.sqrt _ Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
    calc cfc (fun r => Real.sqrt r * Real.sqrt r) _
        = cfc id _ := cfc_congr fun r hr => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hRnn hr)
      _ = _ := cfc_id ℝ _
  simp_rw [hsqrt_eq (A_seq _) (hm_n _)]
  rw [hsqrt_eq A hm]
  exact tendsto_cfc_strong (inv_nonneg.mpr hma.le)
    (fun n => resolvent_real_isSelfAdjoint (A_seq n).isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1)
    (resolvent_real_isSelfAdjoint A.isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1)
    (fun n => (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).2)
    ((mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).2)
    (tendsto_resolvent_real_of_src hm_n hm ha hsrc) Real.continuous_sqrt.continuousOn ψ

/-! ### Chernoff Product Formula (`chernoff_product_formula`) -/

/-- Poisson moment identities for `n : ℕ` (`n ≥ 1`): `∑' k, e^{-n} n^k / k! * |k - n| ≤ √n`. -/
private theorem poisson_abs_dev_le_sqrt (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
        |(k : ℝ) - (n : ℝ)|) ∧
    (∑' k : ℕ, Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
        |(k : ℝ) - (n : ℝ)|) ≤ Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, one_mul, sub_zero]
    have h0 : (fun k : ℕ => ((0 : ℝ) ^ k / (k.factorial : ℝ)) * |(k : ℝ)|) = fun _ => 0 := by
      ext k
      cases k <;> simp
    rw [h0]
    exact ⟨summable_zero, by simp⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set s : ℝ := Real.sqrt (n : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
    -- Basic exponential series `∑' k, n^k / k! = exp n`
    have hsum0 : HasSum (fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (n : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (n : ℝ)
    -- First moment `∑' k, k * (n^k / k!) = n * exp n`
    have hsum1 : HasSum (fun k : ℕ => (k : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)))
        ((n : ℝ) * Real.exp (n : ℝ)) := by
      have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)))
          ((n : ℝ) * Real.exp (n : ℝ)) := by
        have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
            fun k => (n : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
          ext k
          rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hne]
        rw [heq]
        exact hsum0.mul_left (n : ℝ)
      have hsub : (n : ℝ) * Real.exp (n : ℝ) -
          ∑ i ∈ Finset.range 1, (i : ℝ) * ((n : ℝ) ^ i / (i.factorial : ℝ)) =
          (n : ℝ) * Real.exp (n : ℝ) := by simp
      exact (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)))
        (g := (n : ℝ) * Real.exp (n : ℝ)) 1).mp (by rwa [hsub])
    -- Second factorial moment `∑' k, k * (k - 1) * (n^k / k!) = n^2 * exp n`
    have hsum2 : HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) ^ k / (k.factorial : ℝ)))
        ((n : ℝ) ^ 2 * Real.exp (n : ℝ)) := by
      have hshift : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          ((n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ)))
          ((n : ℝ) ^ 2 * Real.exp (n : ℝ)) := by
        have heq : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            ((n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ))) =
            fun k => (n : ℝ) ^ 2 * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
          ext k
          have hpow : (n : ℝ) ^ (k + 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ k := by ring
          have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hsub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          have hne1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hpow, hfac, hsub]
          field_simp [hne1, hne2]
        rw [heq]
        exact hsum0.mul_left ((n : ℝ) ^ 2)
      have hfin : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) *
          ((n : ℝ) ^ i / (i.factorial : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      have hsub : (n : ℝ) ^ 2 * Real.exp (n : ℝ) -
          ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * ((n : ℝ) ^ i / (i.factorial : ℝ)) =
          (n : ℝ) ^ 2 * Real.exp (n : ℝ) := by rw [hfin, sub_zero]
      exact (hasSum_nat_add_iff'
        (f := fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) ^ k / (k.factorial : ℝ)))
        (g := (n : ℝ) ^ 2 * Real.exp (n : ℝ)) 2).mp (by rwa [hsub])
    -- Variance identity: `∑' k, (k - n)^2 * (n^k / k!) = n * exp n`
    have hvar : HasSum (fun k : ℕ => ((k : ℝ) - (n : ℝ)) ^ 2 * ((n : ℝ) ^ k / (k.factorial : ℝ)))
        ((n : ℝ) * Real.exp (n : ℝ)) := by
      have hcomb := ((hsum2.add hsum1).sub (hsum1.mul_left (2 * (n : ℝ)))).add
        (hsum0.mul_left ((n : ℝ) ^ 2))
      have heq_fn : (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) ^ k / (k.factorial : ℝ)) +
          (k : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) -
          2 * (n : ℝ) * ((k : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ))) +
          (n : ℝ) ^ 2 * ((n : ℝ) ^ k / (k.factorial : ℝ))) =
          fun k : ℕ => ((k : ℝ) - (n : ℝ)) ^ 2 * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
        ext k; ring
      have heq_val : (n : ℝ) ^ 2 * Real.exp (n : ℝ) + (n : ℝ) * Real.exp (n : ℝ) -
          2 * (n : ℝ) * ((n : ℝ) * Real.exp (n : ℝ)) + (n : ℝ) ^ 2 * Real.exp (n : ℝ) =
          (n : ℝ) * Real.exp (n : ℝ) := by ring
      rwa [heq_fn, heq_val] at hcomb
    -- Pointwise AM-GM bound: `|k - n| ≤ (2 s)⁻¹ * (k - n)^2 + s / 2`
    set p : ℕ → ℝ := fun k => Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))
    have hp_nn : ∀ k, 0 ≤ p k := fun k => by positivity
    have hp_sum1 : HasSum p 1 := by
      have h1 := hsum0.mul_left (Real.exp (-(n : ℝ)))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have hp_var : HasSum (fun k : ℕ => p k * ((k : ℝ) - (n : ℝ)) ^ 2) (n : ℝ) := by
      have h1 := hvar.mul_left (Real.exp (-(n : ℝ)))
      have hfn : (fun k : ℕ => Real.exp (-(n : ℝ)) * (((k : ℝ) - (n : ℝ)) ^ 2 *
          ((n : ℝ) ^ k / (k.factorial : ℝ)))) = fun k : ℕ => p k * ((k : ℝ) - (n : ℝ)) ^ 2 := by
        ext k; dsimp [p]; ring
      have hval : Real.exp (-(n : ℝ)) * ((n : ℝ) * Real.exp (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, mul_comm (Real.exp (-(n : ℝ))) (n : ℝ), mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rwa [hfn, hval] at h1
    have hmaj : HasSum (fun k => (2 * s)⁻¹ * (p k * ((k : ℝ) - (n : ℝ)) ^ 2) + (s / 2) * p k) s := by
      have h1 := (hp_var.mul_left (2 * s)⁻¹).add (hp_sum1.mul_left (s / 2))
      have hval : (2 * s)⁻¹ * (n : ℝ) + s / 2 * 1 = s := by
        have hsq : s * s = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        rw [mul_one, ← hsq]
        field_simp [hs_pos.ne']
        ring
      rwa [hval] at h1
    have hpt : ∀ k, p k * |(k : ℝ) - (n : ℝ)| ≤
        (2 * s)⁻¹ * (p k * ((k : ℝ) - (n : ℝ)) ^ 2) + (s / 2) * p k := fun k => by
      have hamgm : |(k : ℝ) - (n : ℝ)| ≤ (2 * s)⁻¹ * ((k : ℝ) - (n : ℝ)) ^ 2 + s / 2 := by
        have hsq_nn : 0 ≤ (|(k : ℝ) - (n : ℝ)| - s) ^ 2 := sq_nonneg _
        have hsq_eq : |(k : ℝ) - (n : ℝ)| ^ 2 = ((k : ℝ) - (n : ℝ)) ^ 2 := sq_abs _
        have h2s : 0 < 2 * s := by positivity
        rw [inv_mul_eq_div, div_add_div _ _ h2s.ne' two_ne_zero]
        rw [le_div_iff₀ (by positivity : 0 < 2 * s * 2)]
        nlinarith [Real.sq_sqrt hn_pos.le]
      calc p k * |(k : ℝ) - (n : ℝ)|
          ≤ p k * ((2 * s)⁻¹ * ((k : ℝ) - (n : ℝ)) ^ 2 + s / 2) :=
            mul_le_mul_of_nonneg_left hamgm (hp_nn k)
        _ = (2 * s)⁻¹ * (p k * ((k : ℝ) - (n : ℝ)) ^ 2) + (s / 2) * p k := by ring
    have hsumm : Summable (fun k => p k * |(k : ℝ) - (n : ℝ)|) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hp_nn k) (abs_nonneg _)) hpt hmaj.summable
    refine ⟨hsumm, ?_⟩
    calc ∑' k, p k * |(k : ℝ) - (n : ℝ)|
        ≤ ∑' k, ((2 * s)⁻¹ * (p k * ((k : ℝ) - (n : ℝ)) ^ 2) + (s / 2) * p k) :=
          hsumm.tsum_le_tsum hpt hmaj.summable
      _ = s := hmaj.tsum_eq

/-- For a contraction `C` (`‖C‖ ≤ 1`), `‖exp (t • (C - 1))‖ ≤ 1` for all `t ≥ 0`. -/
private theorem norm_exp_sub_one_le_one {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (C - 1))‖ ≤ 1 := by
  have hcomm : Commute (t • C) ((-t) • (1 : H →L[ℂ] H)) := by
    simp only [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul,
      mul_comm]
  have hsplit : NormedSpace.exp (t • (C - 1)) =
      Real.exp (-t) • NormedSpace.exp (t • C) := by
    have h1 : t • (C - 1) = t • C + (-t) • (1 : H →L[ℂ] H) := by
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    rw [h1, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)]
    have hexp1 : NormedSpace.exp ((-t) • (1 : H →L[ℂ] H)) = Real.exp (-t) • (1 : H →L[ℂ] H) := by
      have hts := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • (1 : H →L[ℂ] H))
      have hr : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (-t) ^ k) (Real.exp (-t)) := by
        rw [Real.exp_eq_exp_ℝ]
        have h := NormedSpace.expSeries_div_hasSum_exp (-t)
        simpa [div_eq_inv_mul] using h
      have h2 := hr.smul_const (1 : H →L[ℂ] H)
      have hfn : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • ((-t) • (1 : H →L[ℂ] H)) ^ k) =
          fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (-t) ^ k) • (1 : H →L[ℂ] H) := by
        ext k; rw [smul_pow, one_pow, smul_smul]
      rw [hfn] at hts
      exact hts.unique h2
    rw [hexp1, mul_smul_comm, mul_one]
  rw [hsplit, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm_C : ‖NormedSpace.exp (t • C)‖ ≤ Real.exp t := by
    have hts := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • C)
    have hr : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp t
    have hbound : ∀ k : ℕ, ‖((k.factorial : ℝ)⁻¹ : ℝ) • (t • C) ^ k‖ ≤ t ^ k / (k.factorial : ℝ) := by
      intro k
      rw [smul_pow, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hCk : ‖C ^ k‖ ≤ 1 := by simpa using opNorm_pow_le zero_le_one hC k
      calc (k.factorial : ℝ)⁻¹ * t ^ k * ‖C ^ k‖
          ≤ (k.factorial : ℝ)⁻¹ * t ^ k * 1 := mul_le_mul_of_nonneg_left hCk (by positivity)
        _ = t ^ k / (k.factorial : ℝ) := by ring
    have hnorm_sum := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • C)
    calc ‖NormedSpace.exp (t • C)‖
        = ‖∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℝ) • (t • C) ^ k‖ := by rw [hts.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖((k.factorial : ℝ)⁻¹ : ℝ) • (t • C) ^ k‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, t ^ k / (k.factorial : ℝ) :=
          hnorm_sum.tsum_le_tsum hbound hr.summable
      _ = Real.exp t := hr.tsum_eq
  calc Real.exp (-t) * ‖NormedSpace.exp (t • C)‖
      ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_left hnorm_C (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Chernoff–Poisson Contraction Lemma**: for any contraction `C : H →L[ℂ] H` (`‖C‖ ≤ 1`),
`n : ℕ`, and `x : H`, `‖exp (n • (C - 1)) x - C ^ n x‖ ≤ √n * ‖(C - 1) x‖`. -/
theorem norm_exp_sub_pow_le {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) (n : ℕ) (x : H) :
    ‖NormedSpace.exp ((n : ℝ) • (C - 1)) x - (C ^ n) x‖ ≤ Real.sqrt (n : ℝ) * ‖(C - 1) x‖ := by
  have hcomm : Commute ((n : ℝ) • C) ((-(n : ℝ)) • (1 : H →L[ℂ] H)) := by
    simp only [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul,
      mul_comm]
  have hsplit : NormedSpace.exp ((n : ℝ) • (C - 1)) =
      Real.exp (-(n : ℝ)) • NormedSpace.exp ((n : ℝ) • C) := by
    have h1 : (n : ℝ) • (C - 1) = (n : ℝ) • C + (-(n : ℝ)) • (1 : H →L[ℂ] H) := by
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    rw [h1, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)]
    have hexp1 : NormedSpace.exp ((-(n : ℝ)) • (1 : H →L[ℂ] H)) =
        Real.exp (-(n : ℝ)) • (1 : H →L[ℂ] H) := by
      have hts := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-(n : ℝ)) • (1 : H →L[ℂ] H))
      have hr : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (-(n : ℝ)) ^ k) (Real.exp (-(n : ℝ))) := by
        rw [Real.exp_eq_exp_ℝ]
        simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (-(n : ℝ))
      have h2 := hr.smul_const (1 : H →L[ℂ] H)
      have hfn : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • ((-(n : ℝ)) • (1 : H →L[ℂ] H)) ^ k) =
          fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (-(n : ℝ)) ^ k) • (1 : H →L[ℂ] H) := by
        ext k; rw [smul_pow, one_pow, smul_smul]
      rw [hfn] at hts
      exact hts.unique h2
    rw [hexp1, mul_smul_comm, mul_one]
  set p : ℕ → ℝ := fun k => Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))
  have hp_nn : ∀ k, 0 ≤ p k := fun k => by positivity
  have hp_sum1 : HasSum p 1 := by
    have h0 : HasSum (fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (n : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (n : ℝ)
    have h1 := h0.mul_left (Real.exp (-(n : ℝ)))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  have hts_exp : HasSum (fun k : ℕ => p k • ((C ^ k) x))
      (NormedSpace.exp ((n : ℝ) • (C - 1)) x) := by
    have h1 := HasSum.const_smul (Real.exp (-(n : ℝ)))
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((n : ℝ) • C))
    have h2 := h1.map (ContinuousLinearMap.apply ℂ H x).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ H x).continuous
    rw [← hsplit] at h2
    refine h2.congr_fun fun k => ?_
    change _ = (Real.exp (-(n : ℝ)) • (((k.factorial : ℝ)⁻¹ : ℝ) • ((n : ℝ) • C) ^ k)) x
    rw [smul_pow, smul_smul, smul_smul]
    simp only [smul_apply, p]
    congr 1; ring
  have hts_pow : HasSum (fun k : ℕ => p k • ((C ^ n) x)) ((C ^ n) x) := by
    simpa using hp_sum1.smul_const ((C ^ n) x)
  have hts_diff : HasSum (fun k : ℕ => p k • ((C ^ k) x - (C ^ n) x))
      (NormedSpace.exp ((n : ℝ) • (C - 1)) x - (C ^ n) x) := by
    have h := hts_exp.sub hts_pow
    refine h.congr_fun fun k => by rw [smul_sub]
  -- Telescopic bound `‖C^k x - C^n x‖ ≤ |k - n| * ‖(C - 1) x‖`
  have hpow_diff : ∀ a b : ℕ, a ≤ b →
      ‖(C ^ b) x - (C ^ a) x‖ ≤ ((b : ℝ) - (a : ℝ)) * ‖(C - 1) x‖ := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (C ^ (a + (d + 1))) x - (C ^ (a + d)) x = (C ^ (a + d)) ((C - 1) x) := by
        rw [← add_assoc, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          sub_apply, one_apply_eq_self, map_sub]
      have h1 : ‖(C ^ (a + (d + 1))) x - (C ^ (a + d)) x‖ ≤ ‖(C - 1) x‖ := by
        rw [hstep]
        calc ‖(C ^ (a + d)) ((C - 1) x)‖ ≤ ‖C ^ (a + d)‖ * ‖(C - 1) x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖(C - 1) x‖ :=
              mul_le_mul_of_nonneg_right (by simpa using opNorm_pow_le zero_le_one hC (a + d))
                (norm_nonneg _)
          _ = ‖(C - 1) x‖ := one_mul _
      have htri : ‖(C ^ (a + (d + 1))) x - (C ^ a) x‖ ≤
          ‖(C ^ (a + (d + 1))) x - (C ^ (a + d)) x‖ + ‖(C ^ (a + d)) x - (C ^ a) x‖ := by
        have : (C ^ (a + (d + 1))) x - (C ^ a) x =
            ((C ^ (a + (d + 1))) x - (C ^ (a + d)) x) + ((C ^ (a + d)) x - (C ^ a) x) := by abel
        rw [this]; exact norm_add_le _ _
      have hcast : ((a + (d + 1) : ℕ) : ℝ) - (a : ℝ) =
          (((a + d : ℕ) : ℝ) - (a : ℝ)) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hterm_le : ∀ k : ℕ, ‖p k • ((C ^ k) x - (C ^ n) x)‖ ≤
      (p k * |(k : ℝ) - (n : ℝ)|) * ‖(C - 1) x‖ := fun k => by
    rw [norm_smul, Real.norm_of_nonneg (hp_nn k)]
    have hdiff : ‖(C ^ k) x - (C ^ n) x‖ ≤ |(k : ℝ) - (n : ℝ)| * ‖(C - 1) x‖ := by
      rcases le_total k n with hkn | hnk
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hkn)), neg_sub]
        exact hpow_diff k n hkn
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk))]
        exact hpow_diff n k hnk
    calc p k * ‖(C ^ k) x - (C ^ n) x‖
        ≤ p k * (|(k : ℝ) - (n : ℝ)| * ‖(C - 1) x‖) := mul_le_mul_of_nonneg_left hdiff (hp_nn k)
      _ = (p k * |(k : ℝ) - (n : ℝ)|) * ‖(C - 1) x‖ := by ring
  obtain ⟨hpoiss_summ, hpoiss_le⟩ := poisson_abs_dev_le_sqrt n
  have hnorm_summ : Summable (fun k : ℕ => ‖p k • ((C ^ k) x - (C ^ n) x)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hpoiss_summ.mul_right ‖(C - 1) x‖)
  calc ‖NormedSpace.exp ((n : ℝ) • (C - 1)) x - (C ^ n) x‖
      = ‖∑' k : ℕ, p k • ((C ^ k) x - (C ^ n) x)‖ := by rw [hts_diff.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖p k • ((C ^ k) x - (C ^ n) x)‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℕ, (p k * |(k : ℝ) - (n : ℝ)|) * ‖(C - 1) x‖ :=
        hnorm_summ.tsum_le_tsum hterm_le (hpoiss_summ.mul_right ‖(C - 1) x‖)
    _ = (∑' k : ℕ, p k * |(k : ℝ) - (n : ℝ)|) * ‖(C - 1) x‖ := tsum_mul_right
    _ ≤ Real.sqrt (n : ℝ) * ‖(C - 1) x‖ :=
        mul_le_mul_of_nonneg_right hpoiss_le (norm_nonneg _)

/-- **Chernoff Product Formula (`chernoff_product_formula`)**: if `A ≥ 0` is self-adjoint with core
`D`, `F : ℝ → (H →L[ℂ] H)` satisfies `F 0 = 1`, `‖F t‖ ≤ 1` for `t ≥ 0`, and right derivative
`t⁻¹ • (F t x - x) → -A x` as `t → 0⁺` for every `x ∈ D`, then for all `t ≥ 0` and `ψ ∈ H`,
`((F (t / n)) ^ n) ψ → expNegSemigroup A ⟨0, h0⟩ t ψ`. -/
theorem chernoff_product_formula {A : SelfAdjointOperator H} (h0 : A.toPMap.IsSemiboundedBelow 0)
    {D : Submodule ℂ H} (hcore : A.toPMap.HasCore D)
    (F : ℝ → (H →L[ℂ] H)) (hF0 : F 0 = 1) (hFn : ∀ t ≥ 0, ‖F t‖ ≤ 1)
    (hderiv : ∀ x : D, Filter.Tendsto (fun t : ℝ => t⁻¹ • (F t x - x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-A.toPMap ⟨x, hcore.1 x.2⟩))) :
    ∀ t ≥ 0, ∀ ψ : H,
      Filter.Tendsto (fun n : ℕ => ((F (t / (n : ℝ))) ^ n) ψ) Filter.atTop
        (nhds (expNegSemigroup A ⟨0, h0⟩ t ψ)) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · intro ψ
    have h1 : ∀ n : ℕ, ((F (0 / (n : ℝ))) ^ n) ψ = ψ := fun n => by
      simp [zero_div, hF0, one_pow]
    have h0_eq : expNegSemigroup A ⟨0, h0⟩ 0 ψ = ψ := by
      have h := expNegSemigroup_zero A (⟨0, h0⟩ : A.toPMap.BddBelow)
      rw [h]; rfl
    simp_rw [h1, h0_eq]
    exact tendsto_const_nhds
  -- `t > 0`: define `h_n = t / n`, `B_n = h_n⁻¹ • (1 - F h_n)`, `S_n(s) = exp (-s • B_n)`.
  let hB0 : A.toPMap.BddBelow := ⟨0, h0⟩
  have hres1 : ((-1 : ℝ) : ℂ) ∈ operatorResolventSet A.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint h0 (a := -1) (by norm_num)).1
  set R₁ : H →L[ℂ] H := resolvent A.toPMap ((-1 : ℝ) : ℂ)
  have hR₁_norm : ‖R₁‖ ≤ 1 := by
    have h := (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint h0 (a := -1) (by norm_num)).2
    simpa [R₁] using h
  let B : ℕ → H →L[ℂ] H := fun n =>
    if n = 0 then 0 else ((n : ℝ) / t) • ((1 : H →L[ℂ] H) - F (t / (n : ℝ)))
  let S : ℕ → ℝ → H →L[ℂ] H := fun n s => NormedSpace.exp ((-s) • B n)
  have hS_norm : ∀ n, ∀ s ≥ 0, ‖S n s‖ ≤ 1 := by
    intro n s hs
    by_cases hn : n = 0
    · subst hn
      have hzero : S 0 s = 1 := by simp [S, B, NormedSpace.exp_zero]
      rw [hzero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    · have hBn : (-s) • B n = (s * ((n : ℝ) / t)) • (F (t / (n : ℝ)) - 1) := by
        simp only [B, hn, ↓reduceIte, smul_smul]
        rw [show -s * ((n : ℝ) / t) = -(s * ((n : ℝ) / t)) by ring, neg_smul, ← smul_neg, neg_sub]
      change ‖NormedSpace.exp ((-s) • B n)‖ ≤ 1
      rw [hBn]
      exact norm_exp_sub_one_le_one (hFn (t / (n : ℝ)) (by positivity)) (by positivity)
  -- Step 1: `S n t ψ - (F (t / n) ^ n) ψ → 0` for all `ψ ∈ H`!
  have hdiff_SF : ∀ ψ : H, Tendsto (fun n => S n t ψ - ((F (t / (n : ℝ))) ^ n) ψ) atTop (nhds 0) := by
    have hcore_dense : Dense (D : Set H) := by
      rw [Metric.dense_iff]
      intro v ε hε
      obtain ⟨u, hu_ball, hu_mem⟩ :=
        Metric.dense_iff.mp A.isSelfAdjoint.dense_domain v (ε / 2) (by positivity)
      have hclA : (A.toPMap.domRestrict D).IsClosable :=
        A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
      have hmem_g : (u, A.toPMap ⟨u, hu_mem⟩) ∈
          _root_.closure ((A.toPMap.domRestrict D).graph : Set (H × H)) := by
        have h1 : (u, A.toPMap ⟨u, hu_mem⟩) ∈ (A.toPMap.domRestrict D).closure.graph := by
          rw [hcore.closure_eq]; exact A.toPMap.mem_graph ⟨u, hu_mem⟩
        rwa [← hclA.graph_closure_eq_closure_graph] at h1
      obtain ⟨⟨w, y⟩, hwy_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem_g (ε / 2) (by positivity)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hwy_mem
      obtain ⟨w', rfl, rfl⟩ := hwy_mem
      refine ⟨(w' : H), ?_, w'.2.1⟩
      rw [Metric.mem_ball, dist_comm]
      have hd1 : dist v u < ε / 2 := by simpa [Metric.mem_ball, dist_comm] using hu_ball
      have hd2 : dist u (w' : H) < ε / 2 := by
        rw [Prod.dist_eq, max_lt_iff] at hdist; exact hdist.1
      exact (dist_triangle v u (w' : H)).trans_lt (by linarith)
    have hdiff_core : ∀ x ∈ (D : Set H),
        Tendsto (fun n => (S n t - (F (t / (n : ℝ))) ^ n) x) atTop (nhds 0) := by
      intro x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have ht_seq : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          exact div_pos ht_pos this
      have hder_n : Tendsto (fun n : ℕ => (t / (n : ℝ))⁻¹ • (F (t / (n : ℝ)) x - x)) atTop
          (nhds (-A.toPMap ⟨x, hcore.1 hx⟩)) := (hderiv ⟨x, hx⟩).comp ht_seq
      have hinv_sqrt : Tendsto (fun n : ℕ => t / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
            |>.congr (fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm)
        exact tendsto_const_nhds.div_atTop h1
      have hmaj : Tendsto (fun n : ℕ => (t / Real.sqrt (n : ℝ)) *
          ‖(t / (n : ℝ))⁻¹ • (F (t / (n : ℝ)) x - x)‖) atTop (nhds 0) := by
        simpa using hinv_sqrt.mul hder_n.norm
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hSt : S n t = NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ)) - 1)) := by
        change NormedSpace.exp ((-t) • B n) = _
        congr 1
        simp only [B, hn0, ↓reduceIte, smul_smul]
        rw [show -t * ((n : ℝ) / t) = -(n : ℝ) by field_simp [ht_pos.ne'], neg_smul, ← smul_neg,
          neg_sub]
      rw [sub_zero, sub_apply, hSt]
      calc ‖NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ)) - 1)) x - ((F (t / (n : ℝ))) ^ n) x‖
          ≤ Real.sqrt (n : ℝ) * ‖(F (t / (n : ℝ)) - 1) x‖ :=
            norm_exp_sub_pow_le (hFn (t / (n : ℝ)) (by positivity)) n x
        _ = (t / Real.sqrt (n : ℝ)) * ‖(t / (n : ℝ))⁻¹ • (F (t / (n : ℝ)) x - x)‖ := by
            rw [sub_apply, one_apply_eq_self, norm_smul, Real.norm_of_nonneg (by positivity)]
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            rw [← mul_assoc]
            congr 1
            rw [inv_div]
            field_simp [ht_pos.ne', hs_ne]
            linarith [hsq]
    have hconv0 := tendsto_strong_of_dense (T_seq := fun n => S n t - (F (t / (n : ℝ))) ^ n)
      (T := 0) (M := 2) (by norm_num)
      (fun n => ((norm_sub_le _ _).trans (add_le_add (hS_norm n t ht_pos.le)
        (by simpa using opNorm_pow_le zero_le_one (hFn (t / (n : ℝ)) (by positivity)) n))).trans_eq
        (by norm_num))
      (by simp) hcore_dense (fun x hx => by simpa using hdiff_core x hx)
    intro ψ
    simpa [sub_apply] using hconv0 ψ
  -- Step 2: Construct `R_n := (1 + B n)⁻¹` with `‖R_n‖ ≤ 1` and prove `R_n v → R₁ v` for all `v ∈ H`.
  have hRn_ex : ∀ n : ℕ, ∃ Rn : H →L[ℂ] H,
      (1 + B n) * Rn = 1 ∧ Rn * (1 + B n) = 1 ∧ ‖Rn‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, by simp [B], by simp [B],
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩
    · set h : ℝ := t / (n : ℝ)
      have hh : 0 < h := div_pos ht_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      set α : ℝ := (1 + h)⁻¹
      have hα_pos : 0 < α := inv_pos.mpr (by linarith)
      have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hnorm_αF : ‖α • F h‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        calc α * ‖F h‖ ≤ α * 1 := mul_le_mul_of_nonneg_left (hFn h hh.le) hα_pos.le
          _ = α := mul_one α
          _ < 1 := hα_lt
      let U := Units.oneSub (α • F h) hnorm_αF
      have hU_val : (U : H →L[ℂ] H) = 1 - α • F h := rfl
      have hUinv_norm : ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ (1 - α)⁻¹ := by
        have h1 : ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ (1 - ‖α • F h‖)⁻¹ := by
          have hmul : (1 - α • F h) * (↑U⁻¹ : H →L[ℂ] H) = 1 := U.mul_inv
          have heq : (↑U⁻¹ : H →L[ℂ] H) = 1 + (α • F h) * (↑U⁻¹ : H →L[ℂ] H) := by
            rw [sub_mul, one_mul] at hmul
            exact eq_add_of_sub_eq hmul
          have hle1 : ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ 1 + ‖α • F h‖ * ‖(↑U⁻¹ : H →L[ℂ] H)‖ := by
            conv_lhs => rw [heq]
            exact (norm_add_le _ _).trans (add_le_add
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
              (ContinuousLinearMap.opNorm_comp_le _ _))
          have hpos : 0 < 1 - ‖α • F h‖ := sub_pos.mpr hnorm_αF
          rw [← one_div (1 - ‖α • F h‖), le_div_iff₀ hpos]
          linarith
        have hle : ‖α • F h‖ ≤ α := by
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact (mul_le_mul_of_nonneg_left (hFn h hh.le) hα_pos.le).trans_eq (mul_one α)
        exact h1.trans (inv_anti₀ (by linarith) (by linarith))
      set β : ℝ := (1 + h⁻¹)⁻¹
      have hβ_pos : 0 < β := by positivity
      have h1B : 1 + B n = (1 + h⁻¹) • (U : H →L[ℂ] H) := by
        have hBn : B n = h⁻¹ • ((1 : H →L[ℂ] H) - F h) := by
          simp only [B, hn, ↓reduceIte, h, inv_div]
        rw [hBn, hU_val, smul_sub, smul_sub, smul_smul, add_smul, one_smul]
        have hcoef : (1 + h⁻¹) * α = h⁻¹ := by
          dsimp [α]; field_simp [hh.ne', show (1 + h) ≠ 0 by linarith]; ring
        rw [hcoef]
        abel
      refine ⟨β • (↑U⁻¹ : H →L[ℂ] H), ?_, ?_, ?_⟩
      · rw [h1B, smul_mul_smul_comm, U.mul_inv]
        have hcoef : (1 + h⁻¹) * β = 1 := mul_inv_cancel₀ (by positivity)
        rw [hcoef, one_smul]
      · rw [h1B, smul_mul_smul_comm, U.inv_mul]
        have hcoef : β * (1 + h⁻¹) = 1 := inv_mul_cancel₀ (by positivity)
        rw [hcoef, one_smul]
      · rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
        have hprod : β * (1 - α)⁻¹ = 1 := by
          dsimp [β, α]
          have h1h : (1 + h) ≠ 0 := by linarith
          field_simp [hh.ne', h1h]
          ring
        calc β * ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ β * (1 - α)⁻¹ := mul_le_mul_of_nonneg_left hUinv_norm hβ_pos.le
          _ = 1 := hprod
  choose Rn hRn_right hRn_left hRn_norm using hRn_ex
  have hRn_conv : ∀ v : H, Tendsto (fun n => Rn n v) atTop (nhds (R₁ v)) := by
    have hdense := dense_image_core_subScalar hcore hres1
    refine tendsto_strong_of_dense zero_le_one hRn_norm hR₁_norm hdense ?_
    rintro v ⟨x, rfl⟩
    have hv_eq : A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - ((-1 : ℝ) : ℂ) • (x : H) =
        A.toPMap ⟨x.1, hcore.le_domain x.2⟩ + (x : H) := by simp [sub_neg_eq_add]
    have hR₁v : R₁ (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - ((-1 : ℝ) : ℂ) • (x : H)) = (x : H) :=
      resolvent_subScalar_apply hres1 ⟨x.1, hcore.le_domain x.2⟩
    rw [hR₁v, tendsto_iff_norm_sub_tendsto_zero]
    have ht_seq : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos ht_pos (Nat.cast_pos.mpr (by omega))
    have hBn_x : Tendsto (fun n => B n (x : H)) atTop (nhds (A.toPMap ⟨x.1, hcore.le_domain x.2⟩)) := by
      have h1 := ((hderiv x).comp ht_seq).neg
      rw [neg_neg] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simp only [Function.comp_def, B, hn0, ↓reduceIte, smul_apply, sub_apply, one_apply_eq_self,
        inv_div]
      rw [← smul_neg, neg_sub]
    have hlim : Tendsto (fun n => ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - B n (x : H)‖) atTop (nhds 0) := by
      have := tendsto_iff_norm_sub_tendsto_zero.mp hBn_x
      simpa [norm_sub_rev] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have h1 : Rn n ((1 + B n) (x : H)) = (x : H) := by
      have := congrArg (fun L : H →L[ℂ] H => L (x : H)) (hRn_left n)
      simpa using this
    have hdiff : Rn n (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ + (x : H)) - (x : H) =
        Rn n (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - B n (x : H)) := by
      calc _ = Rn n (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ + (x : H)) -
              Rn n ((1 + B n) (x : H)) := by rw [h1]
        _ = Rn n ((A.toPMap ⟨x.1, hcore.le_domain x.2⟩ + (x : H)) - (1 + B n) (x : H)) :=
              (map_sub _ _ _).symm
        _ = _ := by congr 1; simp only [add_apply, one_apply_eq_self]; abel
    rw [hv_eq, hdiff]
    calc ‖Rn n (A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - B n (x : H))‖
        ≤ ‖Rn n‖ * ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - B n (x : H)‖ := (Rn n).le_opNorm _
      _ ≤ 1 * ‖A.toPMap ⟨x.1, hcore.le_domain x.2⟩ - B n (x : H)‖ :=
          mul_le_mul_of_nonneg_right (hRn_norm n) (norm_nonneg _)
      _ = _ := one_mul _
  -- Step 3: Resolvent-Duhamel identity proves `S n t (R₁ (R₁ y)) → e^{-t A} (R₁ (R₁ y))` for all `y ∈ H`!
  have hS_on_R1sq : ∀ y : H,
      Tendsto (fun n => S n t (R₁ (R₁ y))) atTop (nhds (expNegSemigroup A hB0 t (R₁ (R₁ y)))) := by
    intro y
    -- First show `expNegSemigroup A hB0 s` commutes with `R₁` for all `s ≥ 0`.
    have hcomm_R1 : ∀ s : ℝ, 0 ≤ s →
        expNegSemigroup A hB0 s * R₁ = R₁ * expNegSemigroup A hB0 s := fun s hs => by
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp
      · have heq : expNegSemigroup A hB0 s = cfc (expNegFun (-1) s) R₁ := by
          rw [expNegSemigroup_eq_at hB0 h0 (by norm_num : (-1 : ℝ) < 0) s]
          simp only [expNegSemigroupAt, not_le.mpr hs_pos, ↓reduceIte]
          rfl
        have hR1sa : IsSelfAdjoint R₁ := resolvent_real_isSelfAdjoint A.isSelfAdjoint hres1
        have hcont : ContinuousOn (expNegFun (-1) s) (spectrum ℝ R₁) :=
          (continuous_expNegFun_all hs_pos).continuousOn
        rw [heq]
        calc cfc (expNegFun (-1) s) R₁ * R₁
            = cfc (expNegFun (-1) s) R₁ * cfc id R₁ := by rw [cfc_id ℝ R₁]
          _ = cfc (fun r => expNegFun (-1) s r * id r) R₁ :=
              (cfc_mul _ id R₁ hcont continuousOn_id).symm
          _ = cfc (fun r => id r * expNegFun (-1) s r) R₁ := cfc_congr fun _ _ => mul_comm _ _
          _ = cfc id R₁ * cfc (expNegFun (-1) s) R₁ := cfc_mul id _ R₁ continuousOn_id hcont
          _ = R₁ * cfc (expNegFun (-1) s) R₁ := by rw [cfc_id ℝ R₁]
    -- Also for `s > 0`, `A (e^{-s A} (R₁ y)) = e^{-s A} (y - R₁ y)`!
    have hA_semig : ∀ (s : ℝ) (hs : 0 < s),
        A.toPMap ⟨expNegSemigroup A hB0 s (R₁ y), expNegSemigroup_maps_into_domain A hB0 hs (R₁ y)⟩ =
          expNegSemigroup A hB0 s (y - R₁ y) := fun s hs => by
      have hcomm := congrArg (fun L : H →L[ℂ] H => L y) (hcomm_R1 s hs.le)
      change expNegSemigroup A hB0 s (R₁ y) = R₁ (expNegSemigroup A hB0 s y) at hcomm
      have hmk : (⟨expNegSemigroup A hB0 s (R₁ y), expNegSemigroup_maps_into_domain A hB0 hs (R₁ y)⟩ :
          A.toPMap.domain) = ⟨R₁ (expNegSemigroup A hB0 s y), resolvent_mem_domain hres1 _⟩ :=
        Subtype.ext hcomm
      rw [hmk]
      have hsub := subScalar_resolvent_apply hres1 (expNegSemigroup A hB0 s y)
      change A.toPMap ⟨R₁ (expNegSemigroup A hB0 s y), resolvent_mem_domain hres1 _⟩ -
        ((-1 : ℝ) : ℂ) • R₁ (expNegSemigroup A hB0 s y) = expNegSemigroup A hB0 s y at hsub
      have hneg : ((-1 : ℝ) : ℂ) • R₁ (expNegSemigroup A hB0 s y) =
          -R₁ (expNegSemigroup A hB0 s y) := by simp
      rw [hneg, sub_neg_eq_add] at hsub
      rw [map_sub, hcomm]
      exact eq_sub_of_add_eq hsub
    -- Duhamel integral bound for every `n`:
    -- `‖Rn n (e^{-t A} (R₁ y)) - S n t (Rn n (R₁ y))‖ ≤ ∫ s in 0..t, ‖(R₁ - Rn n) (e^{-s A} y)‖`
    have hduhamel : ∀ n : ℕ,
        ‖Rn n (expNegSemigroup A hB0 t (R₁ y)) - S n t (Rn n (R₁ y))‖ ≤
          ∫ s in (0 : ℝ)..t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖ := by
      intro n
      let g : ℝ → H := fun s => S n (t - s) (Rn n (expNegSemigroup A hB0 s (R₁ y)))
      let g' : ℝ → H := fun s => S n (t - s) ((R₁ - Rn n) (expNegSemigroup A hB0 s y))
      -- Continuity of `s ↦ e^{-s A} v` on `[0, t]` for any `v : H`
      have hcont_semi : ∀ v : H, ContinuousOn (fun s : ℝ => expNegSemigroup A hB0 s v) (Set.Icc 0 t) := by
        intro v s hs
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · rw [ContinuousWithinAt, expNegSemigroup_zero, one_apply_eq_self]
          exact (expNegSemigroup_tendsto_self A hB0 v).mono_left
            (nhdsWithin_mono 0 fun u (hu : u ∈ Set.Icc 0 t) => hu.1)
        · exact (expNegSemigroup_hasDerivAt_of_pos A hB0 hs_pos v).continuousAt.continuousWithinAt
      have hcont_S : Continuous (fun s : ℝ => S n (t - s)) := by
        have h1 : Continuous (fun u : ℝ => NormedSpace.exp (u • B n)) :=
          (differentiable_exp_smul_const ℝ (B n)).continuous
        have h2 : Continuous (fun s : ℝ => -(t - s)) := by fun_prop
        exact h1.comp h2
      have hcont_g : ContinuousOn g (Set.Icc 0 t) := by
        intro s hs
        have h1 : ContinuousWithinAt (fun u : ℝ => S n (t - u)) (Set.Icc 0 t) s :=
          hcont_S.continuousAt.continuousWithinAt
        have h2 : ContinuousWithinAt (fun u : ℝ => Rn n (expNegSemigroup A hB0 u (R₁ y))) (Set.Icc 0 t) s :=
          ((Rn n).continuous.tendsto _).comp (hcont_semi (R₁ y) s hs)
        exact h1.clm_apply h2
      have hcont_g' : ContinuousOn g' (Set.Icc 0 t) := by
        intro s hs
        have h1 : ContinuousWithinAt (fun u : ℝ => S n (t - u)) (Set.Icc 0 t) s :=
          hcont_S.continuousAt.continuousWithinAt
        have h2 : ContinuousWithinAt (fun u : ℝ => (R₁ - Rn n) (expNegSemigroup A hB0 u y)) (Set.Icc 0 t) s :=
          ((R₁ - Rn n).continuous.tendsto _).comp (hcont_semi y s hs)
        exact h1.clm_apply h2
      have hderiv_g : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := by
        intro s hs
        have hS_deriv : HasDerivAt (fun u : ℝ => S n (t - u)) (S n (t - s) * B n) s := by
          have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • B n))
              (NormedSpace.exp ((s - t) • B n) * B n) (s - t) :=
            hasDerivAt_exp_smul_const (B n) (s - t)
          have h2 : HasDerivAt (fun u : ℝ => u - t) 1 s := (hasDerivAt_id s).sub_const t
          have h3 := h1.scomp s h2
          simp only [one_smul, Function.comp_def] at h3
          have harg : ∀ u : ℝ, (u - t) • B n = (-(t - u)) • B n := fun u => by rw [neg_sub]
          have heq : (fun u : ℝ => NormedSpace.exp ((u - t) • B n)) = fun u => S n (t - u) :=
            funext fun u => congrArg NormedSpace.exp (harg u)
          have heqv : NormedSpace.exp ((s - t) • B n) * B n = S n (t - s) * B n :=
            congrArg (· * B n) (congrArg NormedSpace.exp (harg s))
          rwa [heq, heqv] at h3
        have hresL : HasDerivAt (fun u : ℝ => (S n (t - u)).restrictScalars ℝ)
            ((S n (t - s) * B n).restrictScalars ℝ) s :=
          (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hS_deriv
        have hv_deriv : HasDerivAt (fun u : ℝ => Rn n (expNegSemigroup A hB0 u (R₁ y)))
            (Rn n (-expNegSemigroup A hB0 s (y - R₁ y))) s := by
          have h1 := expNegSemigroup_hasDerivAt_of_pos A hB0 hs.1 (R₁ y)
          rw [hA_semig s hs.1] at h1
          exact ((Rn n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
        have hprod : HasDerivAt g
            ((S n (t - s) * B n) (Rn n (expNegSemigroup A hB0 s (R₁ y))) +
              S n (t - s) (Rn n (-expNegSemigroup A hB0 s (y - R₁ y)))) s :=
          hresL.clm_apply hv_deriv
        convert hprod using 1
        have hBnRn : B n * Rn n + Rn n = 1 := by
          have := hRn_right n
          rwa [add_mul, one_mul, add_comm] at this
        have hcomm_y := congrArg (fun L : H →L[ℂ] H => L y) (hcomm_R1 s hs.1.le)
        change expNegSemigroup A hB0 s (R₁ y) = R₁ (expNegSemigroup A hB0 s y) at hcomm_y
        have hinner : (B n * Rn n) (expNegSemigroup A hB0 s (R₁ y)) +
            Rn n (-expNegSemigroup A hB0 s (y - R₁ y)) =
            (R₁ - Rn n) (expNegSemigroup A hB0 s y) := by
          rw [map_neg, map_sub, map_sub, neg_sub, sub_apply]
          have h1 := congrArg (fun L : H →L[ℂ] H => L (expNegSemigroup A hB0 s (R₁ y))) hBnRn
          simp only [add_apply, one_apply_eq_self] at h1
          have : (B n * Rn n) (expNegSemigroup A hB0 s (R₁ y)) +
              (Rn n (expNegSemigroup A hB0 s (R₁ y)) - Rn n (expNegSemigroup A hB0 s y)) =
              ((B n * Rn n) (expNegSemigroup A hB0 s (R₁ y)) +
                Rn n (expNegSemigroup A hB0 s (R₁ y))) - Rn n (expNegSemigroup A hB0 s y) := by abel
          rw [this, h1, hcomm_y]
        change S n (t - s) ((R₁ - Rn n) (expNegSemigroup A hB0 s y)) = _
        rw [← hinner, map_add]
        rfl
      have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hcont_g hderiv_g
          (hcont_g'.intervalIntegrable_of_Icc ht_pos.le)
      have hgt : g t = Rn n (expNegSemigroup A hB0 t (R₁ y)) := by
        simp [g, S, NormedSpace.exp_zero]
      have hg0 : g 0 = S n t (Rn n (R₁ y)) := by
        simp [g]
      rw [← hgt, ← hg0, ← hftc]
      have hcont_norm : ContinuousOn (fun s : ℝ => ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖)
          (Set.Icc 0 t) := fun s hs =>
        continuous_norm.continuousAt.continuousWithinAt.comp
          (((R₁ - Rn n).continuous.tendsto _).comp (hcont_semi y s hs)) (Set.mapsTo_univ _ _)
      refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le ?_
        (hcont_norm.intervalIntegrable_of_Icc ht_pos.le)
      refine Eventually.of_forall fun s hs => ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      calc ‖g' s‖ ≤ ‖S n (t - s)‖ * ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖ :=
            (S n (t - s)).le_opNorm _
        _ ≤ 1 * ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖ :=
            mul_le_mul_of_nonneg_right (hS_norm n (t - s) hts) (norm_nonneg _)
        _ = _ := one_mul _
    -- Dominated convergence shows the Duhamel integral `→ 0`!
    have hint_zero : Tendsto (fun n : ℕ =>
        ∫ s in (0 : ℝ)..t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖) atTop (nhds 0) := by
      have hrew : ∀ n : ℕ, (∫ s in (0 : ℝ)..t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖) =
          ∫ s in Set.Ioc (0 : ℝ) t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖ :=
        fun n => intervalIntegral.integral_of_le ht_pos.le
      simp_rw [hrew]
      have hzero : nhds (0 : ℝ) = nhds (∫ _ in Set.Ioc (0 : ℝ) t, (0 : ℝ)) := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖y‖)
        (fun n => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n => ?_) ?_
      · have hcont_semi_y : ContinuousOn (fun s : ℝ => expNegSemigroup A hB0 s y) (Set.Ioc 0 t) :=
          fun s hs => (expNegSemigroup_hasDerivAt_of_pos A hB0 hs.1 y).continuousAt.continuousWithinAt
        have hcont_f : ContinuousOn (fun s : ℝ => ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖)
            (Set.Ioc 0 t) := fun s hs =>
          continuous_norm.continuousAt.continuousWithinAt.comp
            (((R₁ - Rn n).continuous.tendsto _).comp (hcont_semi_y s hs)) (Set.mapsTo_univ _ _)
        exact hcont_f.aestronglyMeasurable measurableSet_Ioc
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsemi_norm : ‖expNegSemigroup A hB0 s y‖ ≤ ‖y‖ := by
          have h1 := norm_expNegSemigroup_le A hB0 h0 hs.1.le
          simp only [mul_zero, Real.exp_zero] at h1
          exact ((expNegSemigroup A hB0 s).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg y)) |>.trans_eq (one_mul _)
        calc ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖
            ≤ ‖R₁ - Rn n‖ * ‖expNegSemigroup A hB0 s y‖ := (R₁ - Rn n).le_opNorm _
          _ ≤ (‖R₁‖ + ‖Rn n‖) * ‖y‖ :=
              mul_le_mul (norm_sub_le R₁ (Rn n)) hsemi_norm (norm_nonneg _) (by positivity)
          _ ≤ (1 + 1) * ‖y‖ := mul_le_mul_of_nonneg_right (add_le_add hR₁_norm (hRn_norm n)) (norm_nonneg y)
          _ = 2 * ‖y‖ := by ring
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ => ?_
        have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hRn_conv (expNegSemigroup A hB0 s y))
        simpa [sub_apply, norm_sub_rev] using h1
    -- Combine the 3 terms:
    -- `S n t (R₁ (R₁ y)) - e^{-t A} (R₁ (R₁ y))`
    --   `= S n t ((R₁ - Rn n) (R₁ y)) + (S n t (Rn n (R₁ y)) - Rn n (e^{-t A} (R₁ y)))
    --     + (Rn n (e^{-t A} (R₁ y)) - R₁ (e^{-t A} (R₁ y)))`!
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht1 : Tendsto (fun n => ‖(R₁ - Rn n) (R₁ y)‖) atTop (nhds 0) := by
      have := tendsto_iff_norm_sub_tendsto_zero.mp (hRn_conv (R₁ y))
      simpa [sub_apply, norm_sub_rev] using this
    have ht3 : Tendsto (fun n => ‖Rn n (expNegSemigroup A hB0 t (R₁ y)) -
        R₁ (expNegSemigroup A hB0 t (R₁ y))‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hRn_conv (expNegSemigroup A hB0 t (R₁ y)))
    have hsum_zero : Tendsto (fun n => ‖(R₁ - Rn n) (R₁ y)‖ +
        (∫ s in (0 : ℝ)..t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖) +
        ‖Rn n (expNegSemigroup A hB0 t (R₁ y)) - R₁ (expNegSemigroup A hB0 t (R₁ y))‖)
        atTop (nhds 0) := by
      simpa using (ht1.add hint_zero).add ht3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum_zero
    have hcomm_t := congrArg (fun L : H →L[ℂ] H => L (R₁ y)) (hcomm_R1 t ht_pos.le)
    change expNegSemigroup A hB0 t (R₁ (R₁ y)) = R₁ (expNegSemigroup A hB0 t (R₁ y)) at hcomm_t
    rw [hcomm_t]
    have hsplit : S n t (R₁ (R₁ y)) - R₁ (expNegSemigroup A hB0 t (R₁ y)) =
        S n t ((R₁ - Rn n) (R₁ y)) +
          (S n t (Rn n (R₁ y)) - Rn n (expNegSemigroup A hB0 t (R₁ y))) +
          (Rn n (expNegSemigroup A hB0 t (R₁ y)) - R₁ (expNegSemigroup A hB0 t (R₁ y))) := by
      rw [sub_apply, map_sub]; abel
    rw [hsplit]
    have hS1 : ‖S n t ((R₁ - Rn n) (R₁ y))‖ ≤ ‖(R₁ - Rn n) (R₁ y)‖ :=
      ((S n t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hS_norm n t ht_pos.le) (norm_nonneg _))
        |>.trans_eq (one_mul _)
    have hS2 : ‖S n t (Rn n (R₁ y)) - Rn n (expNegSemigroup A hB0 t (R₁ y))‖ ≤
        ∫ s in (0 : ℝ)..t, ‖(R₁ - Rn n) (expNegSemigroup A hB0 s y)‖ := by
      rw [norm_sub_rev]; exact hduhamel n
    linarith [norm_add_le (S n t ((R₁ - Rn n) (R₁ y)) +
        (S n t (Rn n (R₁ y)) - Rn n (expNegSemigroup A hB0 t (R₁ y))))
        (Rn n (expNegSemigroup A hB0 t (R₁ y)) - R₁ (expNegSemigroup A hB0 t (R₁ y))),
      norm_add_le (S n t ((R₁ - Rn n) (R₁ y)))
        (S n t (Rn n (R₁ y)) - Rn n (expNegSemigroup A hB0 t (R₁ y)))]
  -- Step 4: Extend `S n t ψ → e^{-t A} ψ` from dense `range (R₁^2)` to all `ψ ∈ H`!
  have hdense_R1sq : Dense (Set.range (fun y : H => R₁ (R₁ y))) := by
    have hdense_R1 : Dense (Set.range R₁) := by
      have hrange : Set.range R₁ = (A.toPMap.domain : Set H) :=
        congrArg SetLike.coe (range_resolvent_eq_domain hres1)
      rw [hrange]; exact A.isSelfAdjoint.dense_domain
    rw [Metric.dense_iff] at hdense_R1 ⊢
    intro v ε hε
    obtain ⟨u₁, hu₁_ball, ⟨w₁, rfl⟩⟩ := hdense_R1 v (ε / 2) (by positivity)
    obtain ⟨u₂, hu₂_ball, ⟨w₂, rfl⟩⟩ := hdense_R1 w₁ (ε / 2) (by positivity)
    refine ⟨R₁ (R₁ w₂), ?_, ⟨w₂, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu₁_ball hu₂_ball ⊢
    have h1 : ‖R₁ (R₁ w₂) - R₁ w₁‖ ≤ ‖R₁ w₂ - w₁‖ := by
      rw [← map_sub]
      exact (R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR₁_norm (norm_nonneg _))
        |>.trans_eq (one_mul _)
    have htri : ‖R₁ (R₁ w₂) - v‖ ≤ ‖R₁ (R₁ w₂) - R₁ w₁‖ + ‖R₁ w₁ - v‖ := by
      have : R₁ (R₁ w₂) - v = (R₁ (R₁ w₂) - R₁ w₁) + (R₁ w₁ - v) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hS_conv : ∀ ψ : H, Tendsto (fun n => S n t ψ) atTop (nhds (expNegSemigroup A hB0 t ψ)) :=
    tendsto_strong_of_dense zero_le_one (fun n => hS_norm n t ht_pos.le)
      (by simpa using norm_expNegSemigroup_le A hB0 h0 ht_pos.le) hdense_R1sq
      (by rintro _ ⟨y, rfl⟩; exact hS_on_R1sq y)
  -- Step 5: Combine `S n t ψ → e^{-t A} ψ` and `S n t ψ - F(t/n)^n ψ → 0`!
  intro ψ
  have hcomb := (hS_conv ψ).sub (hdiff_SF ψ)
  simpa [sub_sub_cancel] using hcomb

/-! ### Spectral Gap, Midpoint Exclusion, and Spectral-Bottom Continuity -/

/-- **Midpoint Resolvent Bound**: if `A` is self-adjoint and the entire open real interval `(a, b)`
lies in `operatorResolventSet A`, then at the midpoint `m = (a + b) / 2` with radius
`r = (b - a) / 2 > 0`, `‖resolvent A m‖ ≤ r⁻¹`. -/
theorem norm_resolvent_midpoint_le {A : SelfAdjointOperator H} {a b : ℝ} (hab : a < b)
    (hIoo : ∀ t ∈ Set.Ioo a b, (t : ℂ) ∈ operatorResolventSet A.toPMap) :
    ‖resolvent A.toPMap (((a + b) / 2 : ℝ) : ℂ)‖ ≤ ((b - a) / 2)⁻¹ := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hm_mem : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hres_m : (m : ℂ) ∈ operatorResolventSet A.toPMap := hIoo m hm_mem
  set R := resolvent A.toPMap (m : ℂ)
  have hRsa : IsSelfAdjoint R := resolvent_real_isSelfAdjoint A.isSelfAdjoint hres_m
  -- Show `spectrum ℝ R ⊆ [-r⁻¹, r⁻¹]` by constructing an explicit inverse `(s - R)⁻¹` whenever `|s| > r⁻¹`!
  have hspec : ∀ s ∈ spectrum ℝ R, |s| ≤ r⁻¹ := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hs_ne : s ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hgt
      exact not_lt_of_ge (inv_nonneg.mpr hr.le) hgt
    have hsinv_lt : |s⁻¹| < r := by
      rw [abs_inv, inv_lt_comm₀ (abs_pos.mpr hs_ne) hr]
      exact hgt
    set t : ℝ := m + s⁻¹
    have ht_mem : t ∈ Set.Ioo a b := by
      have h1 := abs_lt.mp hsinv_lt
      exact ⟨by dsimp [t, m, r] at *; linarith, by dsimp [t, m, r] at *; linarith⟩
    have hres_t : (t : ℂ) ∈ operatorResolventSet A.toPMap := hIoo t ht_mem
    set Rt := resolvent A.toPMap (t : ℂ)
    have hres_id : Rt - R = s⁻¹ • (R * Rt) := by
      have h1 := resolvent_sub_resolvent hres_t hres_m
      rw [resolvent_commute hres_t hres_m] at h1
      have htm : (t : ℂ) - (m : ℂ) = ((s⁻¹ : ℝ) : ℂ) := by
        dsimp [t]; push_cast; ring
      rw [htm, Complex.coe_smul] at h1
      exact h1
    set Q : H →L[ℂ] H := s⁻¹ • (1 : H →L[ℂ] H) + (s⁻¹ ^ 2) • Rt
    have hleft : (s • (1 : H →L[ℂ] H) - R) * Q = 1 := by
      have hmul : (s • (1 : H →L[ℂ] H) - R) * Q =
          (s * s⁻¹) • (1 : H →L[ℂ] H) + s⁻¹ • (Rt - R - s⁻¹ • (R * Rt)) := by
        dsimp [Q]
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul,
          smul_sub]
        have h1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_ne
        have h2 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
        have h3 : s⁻¹ ^ 2 * s = s⁻¹ := by field_simp [hs_ne]
        rw [h1, h2, h3, sq]
        abel
      rw [hmul, mul_inv_cancel₀ hs_ne, one_smul, hres_id, sub_self, smul_zero, add_zero]
    have hright : Q * (s • (1 : H →L[ℂ] H) - R) = 1 := by
      have hcomm : R * Rt = Rt * R := resolvent_commute hres_m hres_t
      have hmul : Q * (s • (1 : H →L[ℂ] H) - R) =
          (s⁻¹ * s) • (1 : H →L[ℂ] H) + s⁻¹ • (Rt - R - s⁻¹ • (R * Rt)) := by
        dsimp [Q]
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add,
          smul_smul, smul_sub, hcomm]
        have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
        have h2 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_ne
        have h3 : s * s⁻¹ ^ 2 = s⁻¹ := by field_simp [hs_ne]
        rw [h1, h2, h3, sq]
        abel
      rw [hmul, inv_mul_cancel₀ hs_ne, one_smul, hres_id, sub_self, smul_zero, add_zero]
    have hunit : IsUnit (algebraMap ℝ (H →L[ℂ] H) s - R) := by
      have halg : algebraMap ℝ (H →L[ℂ] H) s = s • (1 : H →L[ℂ] H) :=
        Algebra.algebraMap_eq_smul_one s
      rw [halg]
      exact ⟨⟨s • 1 - R, Q, hleft, hright⟩, rfl⟩
    exact hs hunit
  calc ‖R‖ = ‖cfc id R‖ := by rw [cfc_id ℝ R]
    _ ≤ r⁻¹ := norm_cfc_le (inv_nonneg.mpr hr.le) fun s hs => by
        rw [Real.norm_eq_abs]; exact hspec s hs

/-- **Half-line Resolvent Semiboundedness Theorem**: if `A` is self-adjoint and every real `t < E`
lies in `operatorResolventSet A`, then `A` is semibounded below by `E`. -/
theorem isSemiboundedBelow_of_resolvent_Iio_real {A : SelfAdjointOperator H} {E : ℝ}
    (hIio : ∀ t : ℝ, t < E → (t : ℂ) ∈ operatorResolventSet A.toPMap) :
    A.toPMap.IsSemiboundedBelow E := by
  refine ⟨A.isSymmetric, fun x => ?_⟩
  by_contra hlt
  push Not at hlt
  set δ : ℝ := E * ‖(x : H)‖ ^ 2 - (⟪(x : H), A.toPMap x⟫_ℂ).re
  have hδ : 0 < δ := sub_pos.mpr hlt
  set L : ℝ := (‖A.toPMap x - (E : ℂ) • (x : H)‖ ^ 2 + 1) / δ
  have hL : 0 < L := by positivity
  have hmid := norm_resolvent_midpoint_le (A := A) (a := E - L) (b := E) (by linarith)
    fun t ht => hIio t ht.2
  set m : ℝ := (E - L + E) / 2
  set r : ℝ := (E - (E - L)) / 2
  have hr_eq : r = L / 2 := by dsimp [r]; ring
  have hm_eq : m = E - L / 2 := by dsimp [m]; ring
  have hres_m : (m : ℂ) ∈ operatorResolventSet A.toPMap := hIio m (by rw [hm_eq]; linarith)
  have hnorm_le : ‖(x : H)‖ ≤ r⁻¹ * ‖A.toPMap x - (m : ℂ) • (x : H)‖ := by
    have h1 := resolvent_subScalar_apply hres_m x
    calc ‖(x : H)‖ = ‖resolvent A.toPMap (m : ℂ) (A.toPMap x - (m : ℂ) • (x : H))‖ := by rw [h1]
      _ ≤ ‖resolvent A.toPMap (m : ℂ)‖ * ‖A.toPMap x - (m : ℂ) • (x : H)‖ :=
          (resolvent A.toPMap (m : ℂ)).le_opNorm _
      _ ≤ r⁻¹ * ‖A.toPMap x - (m : ℂ) • (x : H)‖ :=
          mul_le_mul_of_nonneg_right hmid (norm_nonneg _)
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hmul : r * ‖(x : H)‖ ≤ ‖A.toPMap x - (m : ℂ) • (x : H)‖ := by
    rwa [inv_mul_eq_div, le_div_iff₀ hr_pos, mul_comm] at hnorm_le
  have hsq : r ^ 2 * ‖(x : H)‖ ^ 2 ≤ ‖A.toPMap x - (m : ℂ) • (x : H)‖ ^ 2 := by
    have h1 : (r * ‖(x : H)‖) ^ 2 ≤ ‖A.toPMap x - (m : ℂ) • (x : H)‖ ^ 2 := by gcongr
    rwa [mul_pow] at h1
  -- Expand `‖A x - (E - L/2) x‖² = ‖A x - E x‖² + L * (Re ⟪x, A x⟫ - E ‖x‖²) + (L/2)² ‖x‖²`!
  have hexp : ‖A.toPMap x - (m : ℂ) • (x : H)‖ ^ 2 =
      ‖A.toPMap x - (E : ℂ) • (x : H)‖ ^ 2 - L * δ + (L / 2) ^ 2 * ‖(x : H)‖ ^ 2 := by
    have hsplit : A.toPMap x - (m : ℂ) • (x : H) =
        (A.toPMap x - (E : ℂ) • (x : H)) + ((L / 2 : ℝ) : ℂ) • (x : H) := by
      rw [hm_eq]; push_cast; rw [sub_smul]; abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ)]
    have hre_inner : (⟪A.toPMap x - (E : ℂ) • (x : H), ((L / 2 : ℝ) : ℂ) • (x : H)⟫_ℂ).re =
        -(L / 2) * δ := by
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_left,
        Complex.sub_re, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      have hsym : (⟪A.toPMap x, (x : H)⟫_ℂ).re = (⟪(x : H), A.toPMap x⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hx_sq : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
      rw [hsym, hx_sq]
      dsimp [δ]; ring
    have hnorm_half : ‖((L / 2 : ℝ) : ℂ) • (x : H)‖ ^ 2 = (L / 2) ^ 2 * ‖(x : H)‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    change ‖A.toPMap x - (E : ℂ) • (x : H)‖ ^ 2 +
      2 * (⟪A.toPMap x - (E : ℂ) • (x : H), ((L / 2 : ℝ) : ℂ) • (x : H)⟫_ℂ).re +
      ‖((L / 2 : ℝ) : ℂ) • (x : H)‖ ^ 2 = _
    rw [hre_inner, hnorm_half]
    ring
  rw [hexp, hr_eq] at hsq
  have hLδ : L * δ = ‖A.toPMap x - (E : ℂ) • (x : H)‖ ^ 2 + 1 := div_mul_cancel₀ _ hδ.ne'
  linarith

/-- For a self-adjoint operator `A` and a real point `t : ℝ`, a uniform lower bound
`‖x‖ ≤ C * ‖A x - t • x‖` on `D(A)` implies `(t : ℂ) ∈ operatorResolventSet A`. -/
theorem mem_operatorResolventSet_of_lowerBound_selfAdjoint {A : SelfAdjointOperator H} {t C : ℝ}
    (hC : 0 ≤ C) (hlb : ∀ x : A.toPMap.domain, ‖(x : H)‖ ≤ C * ‖A.toPMap x - (t : ℂ) • (x : H)‖) :
    (t : ℂ) ∈ operatorResolventSet A.toPMap ∧ ‖resolvent A.toPMap (t : ℂ)‖ ≤ C := by
  -- 1. Injectivity of `A - t`
  have hinj : Function.Injective (A.toPMap.subScalar (t : ℂ)).toFun := by
    intro x y hxy
    have hdiff : A.toPMap (x - y) - (t : ℂ) • ((x - y : A.toPMap.domain) : H) = 0 := by
      have : (A.toPMap.subScalar (t : ℂ)).toFun (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      exact this
    have hnorm := hlb (x - y)
    rw [hdiff, norm_zero, mul_zero] at hnorm
    have h0 : ((x - y : A.toPMap.domain) : H) = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    exact sub_eq_zero.mp (Subtype.ext h0)
  -- 2. Closedness of `range(A - t)`
  have hclosed_range : IsClosed (LinearMap.range (A.toPMap.subScalar (t : ℂ)).toFun : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    have hx_cauchy : CauchySeq (fun n => (x n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (C + 1)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      let xm : A.toPMap.domain := ⟨(x m : H), (x m).2⟩
      let xn : A.toPMap.domain := ⟨(x n : H), (x n).2⟩
      have h1 := hlb (xm - xn)
      have hsub : A.toPMap (xm - xn) - (t : ℂ) • ((xm - xn : A.toPMap.domain) : H) = u m - u n := by
        have hmn := congrArg₂ (· - ·) (hx m) (hx n)
        change (A.toPMap xm - (t : ℂ) • (xm : H)) - (A.toPMap xn - (t : ℂ) • (xn : H)) =
          u m - u n at hmn
        rw [A.toPMap.map_sub xm xn, Submodule.coe_sub, smul_sub, ← hmn]
        abel
      rw [hsub] at h1
      have hd : ‖u m - u n‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN m hm n hn
      calc ‖(x m : H) - (x n : H)‖ ≤ C * ‖u m - u n‖ := h1
        _ ≤ (C + 1) * ‖u m - u n‖ := by nlinarith [norm_nonneg (u m - u n)]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd (by linarith)
        _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hAx_lim : Tendsto (fun n => A.toPMap (x n)) atTop (nhds (y + (t : ℂ) • x₀)) := by
      have heq : ∀ n, A.toPMap (x n) = u n + (t : ℂ) • (x n : H) := fun n =>
        eq_add_of_sub_eq (hx n)
      simp_rw [heq]
      exact hlim.add (tendsto_const_nhds.smul hx₀)
    have hmem_graph : (x₀, y + (t : ℂ) • x₀) ∈ (A.toPMap.graph : Set (H × H)) :=
      A.isClosed.mem_of_tendsto (hx₀.prodMk_nhds hAx_lim)
        (Eventually.of_forall fun n => A.toPMap.mem_graph (x n))
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hmem_graph
    obtain ⟨x₀', hx₀_eq, hAx₀⟩ := hmem_graph
    refine ⟨x₀', ?_⟩
    dsimp only at hx₀_eq hAx₀
    change A.toPMap x₀' - (t : ℂ) • (x₀' : H) = y
    rw [hx₀_eq, hAx₀]; abel
  -- 3. `range(A - t)ᗮ = ⊥` (by self-adjointness of `A` + injectivity of `A - t`)
  have hrange_top : LinearMap.range (A.toPMap.subScalar (t : ℂ)).toFun = ⊤ := by
    rw [← hclosed_range.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro w hw
    have hw_dom : w ∈ A.toPMap.domain := by
      rw [← LinearPMap.isSelfAdjoint_def.mp A.isSelfAdjoint]
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨(t : ℂ) • w, fun x => ?_⟩
      have horth : ⟪w, A.toPMap x - (t : ℂ) • (x : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ w).mp hw _ ⟨x, rfl⟩
      simp only [inner_sub_right, inner_smul_right] at horth
      rw [inner_smul_left, Complex.conj_ofReal]
      exact (sub_eq_zero.mp horth).symm
    have hAw : A.toPMap ⟨w, hw_dom⟩ = (t : ℂ) • w := by
      apply sub_eq_zero.mp
      have horth_dom : A.toPMap ⟨w, hw_dom⟩ - (t : ℂ) • w ∈ A.toPMap.domainᗮ := by
        rw [Submodule.mem_orthogonal']
        intro x hx
        have horth : ⟪w, A.toPMap ⟨x, hx⟩ - (t : ℂ) • x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' _ w).mp hw _ ⟨⟨x, hx⟩, rfl⟩
        simp only [inner_sub_right, inner_smul_right] at horth
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
          A.isSymmetric ⟨w, hw_dom⟩ ⟨x, hx⟩]
        exact horth
      have hbot : A.toPMap.domainᗮ = ⊥ :=
        Submodule.topologicalClosure_eq_top_iff.mp
          (by rw [Submodule.eq_top_iff']; intro v; exact A.dense_domain v)
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ horth_dom)
    have hsub0 : (A.toPMap.subScalar (t : ℂ)).toFun ⟨w, hw_dom⟩ =
        (A.toPMap.subScalar (t : ℂ)).toFun 0 := by
      change A.toPMap ⟨w, hw_dom⟩ - (t : ℂ) • w = A.toPMap 0 - (t : ℂ) • (0 : H)
      simp [hAw]
    exact congrArg Subtype.val (hinj hsub0)
  -- 4. Build bounded inverse `R : H →L[ℂ] H` from bijection `A - t : D(A) ≃ H`
  have hsurj : Function.Surjective (A.toPMap.subScalar (t : ℂ)).toFun :=
    LinearMap.range_eq_top.mp hrange_top
  let e : A.toPMap.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  let R : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun v => (e.symm v : H)
      map_add' := fun v₁ v₂ => by simp
      map_smul' := fun c v => by simp }
    C fun v => by
      have hv := hlb (e.symm v)
      have heq : A.toPMap (e.symm v) - (t : ℂ) • (e.symm v : H) = v := e.apply_symm_apply v
      rwa [heq] at hv
  have hright : ∀ v : H, ∃ h : R v ∈ A.toPMap.domain, A.toPMap ⟨R v, h⟩ - (t : ℂ) • R v = v :=
    fun v => ⟨(e.symm v).2, e.apply_symm_apply v⟩
  have hleft : ∀ x : A.toPMap.domain, R (A.toPMap x - (t : ℂ) • (x : H)) = (x : H) :=
    fun x => congrArg Subtype.val (e.symm_apply_apply x)
  have hmem : (t : ℂ) ∈ operatorResolventSet A.toPMap := ⟨R, hright, hleft⟩
  have hReq : resolvent A.toPMap (t : ℂ) = R := resolvent_eq_of_spec hright hleft
  exact ⟨hmem, hReq ▸ LinearMap.mkContinuous_norm_le _ hC _⟩

/-- **Spectral Escape Exclusion (Uniform Resolvent Bound)**: if `A_n → A` in the strong resolvent
sense and for every `t < E` there exists `C ≥ 0` such that eventually `t ∈ ρ(A_n)` and
`‖resolvent (A_n n) t‖ ≤ C`, then `A` is semibounded below by `E`. -/
theorem isSemiboundedBelow_of_uniform_resolvent_bound {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {E : ℝ}
    (hsrc : StrongResolventConvergesTo A_seq A)
    (hbdd : ∀ t : ℝ, t < E → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, (t : ℂ) ∈ operatorResolventSet (A_seq n).toPMap ∧
        ‖resolvent (A_seq n).toPMap (t : ℂ)‖ ≤ C) :
    A.toPMap.IsSemiboundedBelow E := by
  refine isSemiboundedBelow_of_resolvent_Iio_real fun t ht => ?_
  obtain ⟨C, hC, hev⟩ := hbdd t ht
  -- Step 1: For every `η > 0`, `‖R(t + i η)‖ ≤ C` (via Pythagoras on `A_n` + SRC!).
  have hR_eta : ∀ η : ℝ, 0 < η → ‖resolvent A.toPMap ((t : ℂ) + (η : ℂ) * Complex.I)‖ ≤ C := by
    intro η hη
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
    have hconv := (hsrc ((t : ℂ) + (η : ℂ) * Complex.I) (by simp [hη.ne']) v).norm
    refine le_of_tendsto hconv ?_
    filter_upwards [hev] with n ⟨hres_t, hnorm_t⟩
    have hres_z := (mem_operatorResolventSet_of_im_ne_zero (z := (t : ℂ) + (η : ℂ) * Complex.I)
      (A_seq n).isSelfAdjoint (by simp [hη.ne'])).1
    set u : (A_seq n).toPMap.domain :=
      ⟨resolvent (A_seq n).toPMap ((t : ℂ) + (η : ℂ) * Complex.I) v, resolvent_mem_domain hres_z v⟩
    have hsub : (A_seq n).toPMap u - ((t : ℂ) + (η : ℂ) * Complex.I) • (u : H) = v :=
      subScalar_resolvent_apply hres_z v
    have hpyth := (A_seq n).isSymmetric.norm_subScalar_sq ((t : ℂ) + (η : ℂ) * Complex.I) u
    change ‖(A_seq n).toPMap u - ((t : ℂ) + (η : ℂ) * Complex.I) • (u : H)‖ ^ 2 =
      ‖(A_seq n).toPMap u - ((((t : ℂ) + (η : ℂ) * Complex.I).re : ℝ) : ℂ) • (u : H)‖ ^ 2 +
        ((t : ℂ) + (η : ℂ) * Complex.I).im ^ 2 * ‖(u : H)‖ ^ 2 at hpyth
    rw [hsub] at hpyth
    have hnorm_t_u : ‖(A_seq n).toPMap u - (t : ℂ) • (u : H)‖ ≤ ‖v‖ := by
      have h1 : (((t : ℂ) + (η : ℂ) * Complex.I).re : ℂ) = (t : ℂ) := by simp
      rw [h1] at hpyth
      have hsq : ‖(A_seq n).toPMap u - (t : ℂ) • (u : H)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_nonneg (((t : ℂ) + (η : ℂ) * Complex.I).im * ‖(u : H)‖)]
      nlinarith [norm_nonneg v, norm_nonneg ((A_seq n).toPMap u - (t : ℂ) • (u : H))]
    have h2 := resolvent_subScalar_apply hres_t u
    change ‖(u : H)‖ ≤ C * ‖v‖
    rw [← h2]
    calc ‖resolvent (A_seq n).toPMap (t : ℂ) ((A_seq n).toPMap u - (t : ℂ) • (u : H))‖
        ≤ ‖resolvent (A_seq n).toPMap (t : ℂ)‖ * ‖(A_seq n).toPMap u - (t : ℂ) • (u : H)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖v‖ := mul_le_mul hnorm_t hnorm_t_u (norm_nonneg _) hC
  -- Step 2: Letting `η → 0⁺`, `‖x‖ ≤ C * ‖A x - t • x‖` for all `x ∈ D(A)`!
  have hlb : ∀ x : A.toPMap.domain, ‖(x : H)‖ ≤ C * ‖A.toPMap x - (t : ℂ) • (x : H)‖ := by
    intro x
    have hall : ∀ η : ℝ, 0 < η →
        ‖(x : H)‖ ≤ C * (‖A.toPMap x - (t : ℂ) • (x : H)‖ + η * ‖(x : H)‖) := fun η hη => by
      have hres_z := (mem_operatorResolventSet_of_im_ne_zero (z := (t : ℂ) + (η : ℂ) * Complex.I)
        A.isSelfAdjoint (by simp [hη.ne'])).1
      have h1 := resolvent_subScalar_apply hres_z x
      have hsplit : A.toPMap x - ((t : ℂ) + (η : ℂ) * Complex.I) • (x : H) =
          (A.toPMap x - (t : ℂ) • (x : H)) - ((η : ℂ) * Complex.I) • (x : H) := by
        rw [add_smul]; abel
      have htri : ‖(A.toPMap x - (t : ℂ) • (x : H)) - ((η : ℂ) * Complex.I) • (x : H)‖ ≤
          ‖A.toPMap x - (t : ℂ) • (x : H)‖ + η * ‖(x : H)‖ := by
        calc _ ≤ ‖A.toPMap x - (t : ℂ) • (x : H)‖ + ‖((η : ℂ) * Complex.I) • (x : H)‖ := norm_sub_le _ _
          _ = ‖A.toPMap x - (t : ℂ) • (x : H)‖ + η * ‖(x : H)‖ := by
              rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hη]
      calc ‖(x : H)‖
          = ‖resolvent A.toPMap ((t : ℂ) + (η : ℂ) * Complex.I)
              ((A.toPMap x - (t : ℂ) • (x : H)) - ((η : ℂ) * Complex.I) • (x : H))‖ := by
              rw [← hsplit, h1]
        _ ≤ ‖resolvent A.toPMap ((t : ℂ) + (η : ℂ) * Complex.I)‖ *
            ‖(A.toPMap x - (t : ℂ) • (x : H)) - ((η : ℂ) * Complex.I) • (x : H)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * (‖A.toPMap x - (t : ℂ) • (x : H)‖ + η * ‖(x : H)‖) :=
            mul_le_mul (hR_eta η hη) htri (norm_nonneg _) hC
    have hlim : Tendsto (fun n : ℕ =>
        C * (‖A.toPMap x - (t : ℂ) • (x : H)‖ + ((n : ℝ) + 1)⁻¹ * ‖(x : H)‖)) atTop
        (nhds (C * ‖A.toPMap x - (t : ℂ) • (x : H)‖)) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add (hinv.mul_const ‖(x : H)‖))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => hall ((n : ℝ) + 1)⁻¹ (by positivity))
  exact (mem_operatorResolventSet_of_lowerBound_selfAdjoint hC hlb).1

/-- **Spectral Escape Exclusion (Banach–Steinhaus / Pointwise Boundedness)**: if `A_n → A` in the
strong resolvent sense and for every `t < E`, `t ∈ ρ(A_n)` for all `n` and `n ↦ (A_n - t)⁻¹ ψ`
is bounded for every `ψ ∈ H`, then `A` is semibounded below by `E`. -/
theorem isSemiboundedBelow_of_pointwise_resolvent_bound {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {E : ℝ}
    (hsrc : StrongResolventConvergesTo A_seq A)
    (hres : ∀ t : ℝ, t < E → ∀ n, (t : ℂ) ∈ operatorResolventSet (A_seq n).toPMap)
    (hpt : ∀ t : ℝ, t < E → ∀ ψ : H, ∃ C : ℝ, ∀ n, ‖resolvent (A_seq n).toPMap (t : ℂ) ψ‖ ≤ C) :
    A.toPMap.IsSemiboundedBelow E := by
  refine isSemiboundedBelow_of_uniform_resolvent_bound hsrc fun t ht => ?_
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => resolvent (A_seq n).toPMap (t : ℂ)) (hpt t ht)
  exact ⟨max C 0, le_max_right _ _, Eventually.of_forall fun n =>
    ⟨hres t ht n, (hC n).trans (le_max_left _ _)⟩⟩

/-- **Upper Semicontinuity of `infSpectrum` under SRC**: if `A_n, A` are uniformly semibounded
below `m` and `A_n → A` in the strong resolvent sense, then for every `ε > 0`, eventually
`infSpectrum (A_seq n) ≤ infSpectrum A + ε`. -/
theorem eventually_infSpectrum_le_of_src [Nontrivial H] {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m)
    (hsrc : StrongResolventConvergesTo A_seq A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, infSpectrum (A_seq n).toPMap ≤ infSpectrum A.toPMap + ε := by
  set a : ℝ := m - 1
  have ha : a < m := by dsimp [a]; linarith
  have hconv_a := tendsto_resolvent_real_of_src hm_n hm ha hsrc
  set R := resolvent A.toPMap (a : ℂ)
  have hresA := (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1
  have hR_pos : 0 < ‖R‖ := resolvent_real_norm_pos A.isSelfAdjoint hresA
  have hinfA := (infSpectrum_eq_add_inv_norm_resolvent A.isSelfAdjoint hm ha).1
  set target : ℝ := (‖R‖⁻¹ + ε)⁻¹
  have htarget_pos : 0 < target := by positivity
  have htarget_lt : target < ‖R‖ := by
    dsimp [target]
    rw [inv_lt_comm₀ (by positivity) hR_pos]
    linarith
  have hex : ∃ ψ : H, ψ ≠ 0 ∧ target * ‖ψ‖ < ‖R ψ‖ := by
    by_contra hnot
    push Not at hnot
    have hle : ‖R‖ ≤ target := ContinuousLinearMap.opNorm_le_bound _ htarget_pos.le fun ψ => by
      by_cases hψ : ψ = 0
      · subst hψ; simp
      · exact hnot ψ hψ
    linarith
  obtain ⟨ψ, hψ_ne, hψ_lt⟩ := hex
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
  have hev : ∀ᶠ n in atTop, target * ‖ψ‖ < ‖resolvent (A_seq n).toPMap (a : ℂ) ψ‖ :=
    (hconv_a ψ).norm.eventually (eventually_gt_nhds hψ_lt)
  filter_upwards [hev] with n hn
  have hRn_pos : 0 < ‖resolvent (A_seq n).toPMap (a : ℂ)‖ :=
    resolvent_real_norm_pos (A_seq n).isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound (A_seq n).isSelfAdjoint (hm_n n) ha).1
  have hRn_gt : target < ‖resolvent (A_seq n).toPMap (a : ℂ)‖ := by
    have hle : ‖resolvent (A_seq n).toPMap (a : ℂ) ψ‖ ≤
        ‖resolvent (A_seq n).toPMap (a : ℂ)‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ ψ
    nlinarith
  have hinfn := (infSpectrum_eq_add_inv_norm_resolvent (A_seq n).isSelfAdjoint (hm_n n) ha).1
  rw [hinfn, hinfA]
  have hinv_le : ‖resolvent (A_seq n).toPMap (a : ℂ)‖⁻¹ ≤ target⁻¹ :=
    (inv_le_inv₀ hRn_pos htarget_pos).mpr hRn_gt.le
  have htarget_inv : target⁻¹ = ‖R‖⁻¹ + ε := inv_inv _
  linarith

/-- **Exact Continuity of `infSpectrum` under NRC**: if `A_n, A` are uniformly semibounded below
`m` and `A_n → A` in the norm resolvent sense, then `infSpectrum (A_seq n) → infSpectrum A`. -/
theorem tendsto_infSpectrum_of_nrc [Nontrivial H] {A_seq : ℕ → SelfAdjointOperator H}
    {A : SelfAdjointOperator H} {m : ℝ}
    (hm_n : ∀ n, (A_seq n).toPMap.IsSemiboundedBelow m)
    (hm : A.toPMap.IsSemiboundedBelow m)
    (hnrc : NormResolventConvergesTo A_seq A) :
    Tendsto (fun n => infSpectrum (A_seq n).toPMap) atTop (nhds (infSpectrum A.toPMap)) := by
  set a : ℝ := m - 1
  have ha : a < m := by dsimp [a]; linarith
  have hconv_a := tendsto_resolvent_real_of_nrc hm_n hm ha hnrc
  have hR_pos : 0 < ‖resolvent A.toPMap (a : ℂ)‖ :=
    resolvent_real_norm_pos A.isSelfAdjoint
      (mem_operatorResolventSet_of_lt_lowerBound A.isSelfAdjoint hm ha).1
  have hinfn : ∀ n, infSpectrum (A_seq n).toPMap = a + ‖resolvent (A_seq n).toPMap (a : ℂ)‖⁻¹ :=
    fun n => (infSpectrum_eq_add_inv_norm_resolvent (A_seq n).isSelfAdjoint (hm_n n) ha).1
  have hinfA : infSpectrum A.toPMap = a + ‖resolvent A.toPMap (a : ℂ)‖⁻¹ :=
    (infSpectrum_eq_add_inv_norm_resolvent A.isSelfAdjoint hm ha).1
  simp_rw [hinfn]
  rw [hinfA]
  exact tendsto_const_nhds.add (hconv_a.norm.inv₀ hR_pos.ne')

end PauliFierzUV.Foundations.Operators
