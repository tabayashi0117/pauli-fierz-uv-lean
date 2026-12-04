import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Operators.Friedrichs
import PauliFierzUV.PaperII.PartI.Framework
import PauliFierzUV.PaperII.PartI.OctahedralSymmetry
import PauliFierzUV.PaperII.PartI.TrialOptimization
import PauliFierzUV.PaperII.Model.Scaling

/-!
# Paper II, Sections 4–5: Real Operator Fiber Framework, Resolvent Weyl Sequences, and Octahedral Boost

This module instantiates the abstract Section 4 framework (`PartI/Framework.lean`) directly on
unbounded self-adjoint operators (`Foundations.Operators.SelfAdjointOperator`, `SemiboundedForm`,
`ResolventSpectrum`, `Friedrichs`), and provides the operator-level machinery for Paper II Part I
(arXiv:2610.34125, Sections 4–5) without assuming ground-state existence or uniqueness:

1. **Double-smoothed resolvent Weyl sequence** (`exists_double_smoothed_weyl`):
   for every semibounded self-adjoint operator `T` on a nontrivial Hilbert space and every
   `μ > 0`, `0 < ε ≤ μ / 2`, produces a normalized vector `ψ ∈ D(T)` whose residual
   `r = (T - E₀) ψ` lies in `D(T)` with `⟨ψ, (T - E₀) ψ⟩ ≤ 8 ε`, `‖r‖ ≤ 2 ε`, and
   `⟨r, (T - E₀) r⟩ ≤ 4 μ ε²` — proved purely from the algebraic resolvent identity (no PVM).
2. **`RealFiberSystem`**: binds a `SelfAdjointOperator`-valued fiber family `H(P)` to
   `PartI.Framework.FiberFamily` via `infSpectrum_eq_formInf`, immediately giving Lemmas 4.2–4.5
   and real-operator **Corollary 4.6** (`cor_resolvent_exact` & `cor_resolvent_approx`) directly
   for `resolvent (H (-q)) (E₀ - τ)`.
3. **24-element chiral octahedral averaging & unconditional coherent boost**:
   uses `OctahedralSymmetry.sum_octApplyFun` and `avg_octApplyFun_quadratic` to kill both
   `⟨V⟩` and the transverse tensor `⟨A(k_μ f_ε)⟩` identically on approximate ground states, and
   passes to the exact Paper II Lemma 5.4 / Theorem 3.1 quadratic energy bound and `ENNReal`
   `hLsOf` lower bound with zero loss.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.PaperII.PartI

/-! ### 1. Double-smoothed resolvent Weyl sequence (pure resolvent algebra, no PVM) -/

section ResolventWeyl

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

omit [CompleteSpace ℋ] in
/-- Helper: `Re ⟪x, (c : ℂ) • x⟫ = c * ‖x‖²` for real `c`. -/
lemma re_inner_ofReal_smul_self (c : ℝ) (x : ℋ) :
    (⟪x, (c : ℂ) • x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  change c * ((‖x‖ : ℂ) ^ 2).re = c * ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- For a semibounded self-adjoint operator `T` with `E₀ = infSpectrum T`, the shifted
expectation `Re ⟪x, (T - E₀) x⟫` is nonnegative on `T.domain`. -/
lemma shifted_inner_nonneg [Nontrivial ℋ] (T : SelfAdjointOperator ℋ)
    (hB : T.toPMap.BddBelow) (x : T.toPMap.domain) :
    0 ≤ (⟪(x : ℋ), T.toPMap x - (infSpectrum T.toPMap : ℂ) • (x : ℋ)⟫_ℂ).re := by
  have hS := (isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB).2 x
  rw [inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self]
  linarith

/-- One step of resolvent smoothing `v = s (T - E₀ + s)⁻¹ u` for `u ∈ D(T)` and `s > 0`:
satisfies the exact algebraic decomposition
`⟨u, S u⟩ = ⟨v, S v⟩ + ⟨u - v, S(u - v)⟩ + 2 s ‖u - v‖²` where `S = T - E₀`,
together with `S v = s (u - v) ∈ D(T)` and `⟨S v, S (S v)⟩ ≤ s ‖S u‖²`. -/
theorem resolvent_smooth_step [Nontrivial ℋ] (T : SelfAdjointOperator ℋ)
    (hB : T.toPMap.BddBelow) {s : ℝ} (hs : 0 < s) (u : T.toPMap.domain) :
    let E₀ : ℝ := infSpectrum T.toPMap
    let hz : ((E₀ - s : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
      (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint
        (isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB) (by linarith)).1
    let R : ℋ →L[ℂ] ℋ := resolvent T.toPMap ((E₀ - s : ℝ) : ℂ)
    let v : T.toPMap.domain :=
      ⟨(s : ℂ) • R (u : ℋ), T.toPMap.domain.smul_mem _ (resolvent_mem_domain hz _)⟩
    let Su : ℋ := T.toPMap u - (E₀ : ℂ) • (u : ℋ)
    let Sv : ℋ := T.toPMap v - (E₀ : ℂ) • (v : ℋ)
    Sv = (s : ℂ) • ((u : ℋ) - (v : ℋ)) ∧
    (⟪(v : ℋ), Sv⟫_ℂ).re ≤ (⟪(u : ℋ), Su⟫_ℂ).re ∧
    2 * s * ‖(u : ℋ) - (v : ℋ)‖ ^ 2 ≤ (⟪(u : ℋ), Su⟫_ℂ).re ∧
    ‖Sv‖ ≤ ‖Su‖ ∧
    ∃ hSv : Sv ∈ T.toPMap.domain,
      (⟪Sv, T.toPMap ⟨Sv, hSv⟩ - (E₀ : ℂ) • Sv⟫_ℂ).re ≤ s * ‖Su‖ ^ 2 := by
  intro E₀ hz R v Su Sv
  have hS := isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB
  have hres_spec := mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint hS
    (show E₀ - s < infSpectrum T.toPMap by dsimp only [E₀]; linarith)
  have hRnorm : ‖R‖ ≤ s⁻¹ := by
    have h := hres_spec.2
    have hsub : infSpectrum T.toPMap - (E₀ - s) = s := by dsimp only [E₀]; ring
    rw [hsub] at h
    exact h
  -- Basic resolvent identity: `S v = s • (u - v)`
  have hSv_eq : Sv = (s : ℂ) • ((u : ℋ) - (v : ℋ)) := by
    have happly : T.toPMap ⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ -
        ((E₀ - s : ℝ) : ℂ) • R (u : ℋ) = (u : ℋ) := subScalar_resolvent_apply hz (u : ℋ)
    have hTu : T.toPMap v = (s : ℂ) • T.toPMap ⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ := by
      have hv_eq : v = (s : ℂ) • (⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ : T.toPMap.domain) :=
        rfl
      rw [hv_eq, T.toPMap.map_smul]
    have hsub_u : T.toPMap ⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ -
        (E₀ : ℂ) • R (u : ℋ) + (s : ℂ) • R (u : ℋ) = (u : ℋ) := by
      have hdiff : ((E₀ - s : ℝ) : ℂ) • R (u : ℋ) = (E₀ : ℂ) • R (u : ℋ) - (s : ℂ) • R (u : ℋ) := by
        rw [Complex.ofReal_sub, sub_smul]
      rw [hdiff] at happly
      have habel : T.toPMap ⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ -
          (E₀ : ℂ) • R (u : ℋ) + (s : ℂ) • R (u : ℋ) =
          T.toPMap ⟨R (u : ℋ), resolvent_mem_domain hz (u : ℋ)⟩ -
            ((E₀ : ℂ) • R (u : ℋ) - (s : ℂ) • R (u : ℋ)) := by abel
      exact habel.trans happly
    have hmul := congrArg (fun x : ℋ => (s : ℂ) • x) hsub_u
    simp only [smul_add, smul_sub, ← hTu] at hmul
    change T.toPMap v - (E₀ : ℂ) • ((s : ℂ) • R (u : ℋ)) = (s : ℂ) • ((u : ℋ) - (s : ℂ) • R (u : ℋ))
    rw [smul_sub]
    have hcomm : (s : ℂ) • (E₀ : ℂ) • R (u : ℋ) = (E₀ : ℂ) • (s : ℂ) • R (u : ℋ) :=
      smul_comm _ _ _
    rw [hcomm] at hmul
    exact eq_sub_of_add_eq hmul
  -- Exact energy decomposition with `w = u - v`
  let w : T.toPMap.domain := u - v
  let Sw : ℋ := T.toPMap w - (E₀ : ℂ) • (w : ℋ)
  have hSu_split : Su = Sv + Sw := by
    dsimp only [Su, Sv, Sw, w]
    have hTw : T.toPMap (u - v) = T.toPMap u - T.toPMap v := T.toPMap.map_sub u v
    rw [hTw]
    change T.toPMap u - (E₀ : ℂ) • (u : ℋ) =
      (T.toPMap v - (E₀ : ℂ) • (v : ℋ)) + (T.toPMap u - T.toPMap v - (E₀ : ℂ) • ((u : ℋ) - (v : ℋ)))
    rw [smul_sub]
    abel
  have hsymm_vw : ⟪(v : ℋ), Sw⟫_ℂ = ⟪Sv, (w : ℋ)⟫_ℂ := by
    dsimp only [Sv, Sw]
    rw [inner_sub_right, inner_sub_left, T.isSymmetric.inner_eq v w]
    congr 1
    conv_lhs => rw [inner_smul_right]
    conv_rhs => rw [inner_smul_left, Complex.conj_ofReal]
  have hdecomp : (⟪(u : ℋ), Su⟫_ℂ).re =
      (⟪(v : ℋ), Sv⟫_ℂ).re + (⟪(w : ℋ), Sw⟫_ℂ).re + 2 * s * ‖(w : ℋ)‖ ^ 2 := by
    have hu_split : (u : ℋ) = (v : ℋ) + (w : ℋ) := by
      change (u : ℋ) = (v : ℋ) + ((u : ℋ) - (v : ℋ)); abel
    conv_lhs => rw [hu_split, hSu_split]
    rw [inner_add_left, inner_add_right, inner_add_right, hsymm_vw]
    have hcross : (⟪Sv, (w : ℋ)⟫_ℂ + ⟪(w : ℋ), Sv⟫_ℂ).re = 2 * s * ‖(w : ℋ)‖ ^ 2 := by
      have hconj : (⟪Sv, (w : ℋ)⟫_ℂ).re = (⟪(w : ℋ), Sv⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [Complex.add_re, hconj]
      have hwSv : (⟪(w : ℋ), Sv⟫_ℂ).re = s * ‖(w : ℋ)‖ ^ 2 := by
        rw [hSv_eq]
        exact re_inner_ofReal_smul_self s (w : ℋ)
      rw [hwSv]; ring
    simp only [Complex.add_re] at hcross ⊢
    linarith
  have hSv_nn : 0 ≤ (⟪(v : ℋ), Sv⟫_ℂ).re := shifted_inner_nonneg T hB v
  have hSw_nn : 0 ≤ (⟪(w : ℋ), Sw⟫_ℂ).re := shifted_inner_nonneg T hB w
  have hv_le : (⟪(v : ℋ), Sv⟫_ℂ).re ≤ (⟪(u : ℋ), Su⟫_ℂ).re := by
    have : 0 ≤ 2 * s * ‖(w : ℋ)‖ ^ 2 := by positivity
    linarith
  have hw_le : 2 * s * ‖(u : ℋ) - (v : ℋ)‖ ^ 2 ≤ (⟪(u : ℋ), Su⟫_ℂ).re := by
    change 2 * s * ‖(w : ℋ)‖ ^ 2 ≤ (⟪(u : ℋ), Su⟫_ℂ).re
    linarith
  -- Second-domain identity: `Sv ∈ D(T)` and `(T - (E₀ - s)) Sv = s • Su`
  have hSv_mem : Sv ∈ T.toPMap.domain := by
    rw [hSv_eq]
    exact T.toPMap.domain.smul_mem (s : ℂ) w.2
  have hTSv_eq : T.toPMap ⟨Sv, hSv_mem⟩ - ((E₀ - s : ℝ) : ℂ) • Sv = (s : ℂ) • Su := by
    have hsub : (⟨Sv, hSv_mem⟩ : T.toPMap.domain) = (s : ℂ) • w := Subtype.ext hSv_eq
    rw [hsub, T.toPMap.map_smul]
    have hTw : T.toPMap w = T.toPMap u - T.toPMap v := T.toPMap.map_sub u v
    rw [hTw, Complex.ofReal_sub, sub_smul]
    have hSv_coe : Sv = (s : ℂ) • (w : ℋ) := hSv_eq
    change (s : ℂ) • (T.toPMap u - T.toPMap v) - ((E₀ : ℂ) • Sv - (s : ℂ) • Sv) =
      (s : ℂ) • (T.toPMap u - (E₀ : ℂ) • (u : ℋ))
    have h1 : (E₀ : ℂ) • Sv = (s : ℂ) • ((E₀ : ℂ) • (u : ℋ) - (E₀ : ℂ) • (v : ℋ)) := by
      rw [hSv_coe, smul_comm (E₀ : ℂ) (s : ℂ)]
      congr 1
      exact smul_sub (E₀ : ℂ) (u : ℋ) (v : ℋ)
    have h2 : (s : ℂ) • Sv = (s : ℂ) • (T.toPMap v - (E₀ : ℂ) • (v : ℋ)) := rfl
    rw [h1, h2]
    simp only [smul_sub]
    abel
  have hSv_res : Sv = (s : ℂ) • R Su := by
    have h := resolvent_subScalar_apply hz ⟨Sv, hSv_mem⟩
    rw [hTSv_eq, map_smul] at h
    exact h.symm
  have hnorm_Sv : ‖Sv‖ ≤ ‖Su‖ := by
    rw [hSv_res, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc
      s * ‖R Su‖ ≤ s * (‖R‖ * ‖Su‖) := mul_le_mul_of_nonneg_left (R.le_opNorm Su) hs.le
      _ ≤ s * (s⁻¹ * ‖Su‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _)) hs.le
      _ = ‖Su‖ := by field_simp [hs.ne']
  have hquad_Sv : (⟪Sv, T.toPMap ⟨Sv, hSv_mem⟩ - (E₀ : ℂ) • Sv⟫_ℂ).re ≤ s * ‖Su‖ ^ 2 := by
    have hrew : T.toPMap ⟨Sv, hSv_mem⟩ - (E₀ : ℂ) • Sv = (s : ℂ) • Su - (s : ℂ) • Sv := by
      have h1 := hTSv_eq
      rw [Complex.ofReal_sub, sub_smul, sub_sub_eq_add_sub] at h1
      have h2 : (T.toPMap ⟨Sv, hSv_mem⟩ - (E₀ : ℂ) • Sv) + (s : ℂ) • Sv = (s : ℂ) • Su := by
        rw [← h1]; abel
      exact eq_sub_of_add_eq h2
    rw [hrew, inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul,
      re_inner_ofReal_smul_self]
    have hcs : (⟪Sv, Su⟫_ℂ).re ≤ ‖Su‖ ^ 2 := by
      calc
        (⟪Sv, Su⟫_ℂ).re ≤ ‖⟪Sv, Su⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖Sv‖ * ‖Su‖ := norm_inner_le_norm Sv Su
        _ ≤ ‖Su‖ * ‖Su‖ := mul_le_mul_of_nonneg_right hnorm_Sv (norm_nonneg _)
        _ = ‖Su‖ ^ 2 := (sq _).symm
    have h1 := mul_le_mul_of_nonneg_left hcs hs.le
    have h2 : 0 ≤ s * ‖Sv‖ ^ 2 := by positivity
    linarith
  exact ⟨hSv_eq, hv_le, hw_le, hnorm_Sv, hSv_mem, hquad_Sv⟩

/-- **Double-Smoothed Resolvent Weyl Sequence**:
for any semibounded self-adjoint operator `T` on a nontrivial Hilbert space `ℋ`, any energy scale
`μ > 0`, and any `0 < ε ≤ μ / 2`, there exist `ψ, r ∈ T.domain` with `‖ψ‖ = 1` and
`r = T ψ - (inf σ(T)) ψ` satisfying:
- `0 ≤ Re ⟪ψ, (T - E₀) ψ⟫ ≤ 8 ε`,
- `‖r‖ ≤ 2 ε`,
- `0 ≤ Re ⟪r, (T - E₀) r⟫ ≤ 4 μ ε²`. -/
theorem exists_double_smoothed_weyl [Nontrivial ℋ] (T : SelfAdjointOperator ℋ)
    (hB : T.toPMap.BddBelow) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hεμ : ε ≤ μ / 2) :
    ∃ (ψ r : T.toPMap.domain),
      ‖(ψ : ℋ)‖ = 1 ∧
      (r : ℋ) = T.toPMap ψ - (infSpectrum T.toPMap : ℂ) • (ψ : ℋ) ∧
      0 ≤ (⟪(ψ : ℋ), (r : ℋ)⟫_ℂ).re ∧
      (⟪(ψ : ℋ), (r : ℋ)⟫_ℂ).re ≤ 8 * ε ∧
      ‖(r : ℋ)‖ ≤ 2 * ε ∧
      0 ≤ (⟪(r : ℋ), T.toPMap r - (infSpectrum T.toPMap : ℂ) • (r : ℋ)⟫_ℂ).re ∧
      (⟪(r : ℋ), T.toPMap r - (infSpectrum T.toPMap : ℂ) • (r : ℋ)⟫_ℂ).re ≤ 4 * μ * ε ^ 2 := by
  set E₀ : ℝ := infSpectrum T.toPMap
  -- Pick unit `u ∈ D(T)` with `⟨u, (T - E₀) u⟩ < ε / 2` from `infSpectrum = rayleighInf`
  have hray : E₀ = rayleighInf T.toPMap := infSpectrum_eq_rayleighInf T.isSelfAdjoint hB
  let Sset : Set ℝ := {r : ℝ | ∃ x : T.toPMap.domain, ‖(x : ℋ)‖ = 1 ∧ r = (⟪(x : ℋ), T.toPMap x⟫_ℂ).re}
  have hSne : Sset.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : ℋ)
    have hmem : v₀ ∈ _root_.closure (T.toPMap.domain : Set ℋ) := T.dense_domain v₀
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨w, hw, hdist⟩ := hmem ‖v₀‖ (norm_pos_iff.2 hv₀)
    have hw0 : w ≠ 0 := fun h0 => by rw [h0, dist_zero_right] at hdist; exact lt_irrefl _ hdist
    let x : T.toPMap.domain := ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, T.toPMap.domain.smul_mem _ hw⟩
    have hx1 : ‖(x : ℋ)‖ = 1 := by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    exact ⟨(⟪(x : ℋ), T.toPMap x⟫_ℂ).re, x, hx1, rfl⟩
  have hlt : sInf Sset < E₀ + ε / 2 := by
    change rayleighInf T.toPMap < E₀ + ε / 2
    rw [← hray]; linarith
  obtain ⟨r₀, ⟨u, hu1, rfl⟩, hr₀_lt⟩ := (csInf_lt_iff
    ⟨E₀, by
      rintro r ⟨x, hx1, rfl⟩
      have h := (isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB).2 x
      rwa [hx1, one_pow, mul_one] at h⟩ hSne).1 hlt
  have hSu_re : (⟪(u : ℋ), T.toPMap u - (E₀ : ℂ) • (u : ℋ)⟫_ℂ).re < ε / 2 := by
    rw [inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self, hu1, one_pow, mul_one]
    linarith
  -- Step 1: resolvent smooth at scale `s = ε`
  have hstep1 := resolvent_smooth_step T hB hε u
  dsimp only at hstep1
  obtain ⟨hSv1_eq, hv1_re, hw1_le, _, _, _⟩ := hstep1
  set hz1 : ((E₀ - ε : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint
      (isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB) (by linarith)).1
  set v₁ : T.toPMap.domain :=
    ⟨(ε : ℂ) • resolvent T.toPMap ((E₀ - ε : ℝ) : ℂ) (u : ℋ),
      T.toPMap.domain.smul_mem _ (resolvent_mem_domain hz1 _)⟩
  have hw1_sq : ‖(u : ℋ) - (v₁ : ℋ)‖ ^ 2 < 1 / 4 := by
    have h1 : 2 * ε * ‖(u : ℋ) - (v₁ : ℋ)‖ ^ 2 < ε / 2 := lt_of_le_of_lt hw1_le hSu_re
    nlinarith
  have hw1_norm : ‖(u : ℋ) - (v₁ : ℋ)‖ < 1 / 2 := by
    nlinarith [norm_nonneg ((u : ℋ) - (v₁ : ℋ))]
  have hv1_norm : 1 / 2 < ‖(v₁ : ℋ)‖ := by
    have htri : ‖(u : ℋ)‖ - ‖(v₁ : ℋ)‖ ≤ ‖(u : ℋ) - (v₁ : ℋ)‖ := norm_sub_norm_le _ _
    rw [hu1] at htri
    linarith
  have hv1_pos : 0 < ‖(v₁ : ℋ)‖ := by linarith
  have hinv1 : ‖(v₁ : ℋ)‖⁻¹ < 2 := by
    rw [inv_lt_comm₀ hv1_pos (by positivity)]; linarith
  let ψ₁ : T.toPMap.domain := ((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • v₁
  have hψ1_norm : ‖(ψ₁ : ℋ)‖ = 1 := by
    change ‖((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₁ : ℋ)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hv1_pos.le),
      inv_mul_cancel₀ hv1_pos.ne']
  have hSψ1_eq : T.toPMap ψ₁ - (E₀ : ℂ) • (ψ₁ : ℋ) =
      ((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)) := by
    change T.toPMap (((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • v₁) -
        (E₀ : ℂ) • (((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₁ : ℋ)) = _
    rw [T.toPMap.map_smul, smul_comm (E₀ : ℂ), smul_sub]
  have hSψ1_norm : ‖T.toPMap ψ₁ - (E₀ : ℂ) • (ψ₁ : ℋ)‖ < ε := by
    have hnorm_smul : ∀ (a : ℝ) (z : ℋ), 0 ≤ a → ‖(a : ℂ) • z‖ = a * ‖z‖ := fun a z ha => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
    have hnorm1 : ‖((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ))‖ =
        ‖(v₁ : ℋ)‖⁻¹ * ‖T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)‖ :=
      hnorm_smul _ _ (inv_nonneg.2 hv1_pos.le)
    have hnorm2 : ‖T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)‖ = ε * ‖(u : ℋ) - (v₁ : ℋ)‖ := by
      rw [hSv1_eq]
      exact hnorm_smul _ _ hε.le
    rw [hSψ1_eq, hnorm1, hnorm2]
    calc
      ‖(v₁ : ℋ)‖⁻¹ * (ε * ‖(u : ℋ) - (v₁ : ℋ)‖)
          ≤ ‖(v₁ : ℋ)‖⁻¹ * (ε * (1 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1_norm.le hε.le) (by positivity)
      _ < 2 * (ε * (1 / 2)) := mul_lt_mul_of_pos_right hinv1 (by positivity)
      _ = ε := by ring
  have hψ1_re : (⟪(ψ₁ : ℋ), T.toPMap ψ₁ - (E₀ : ℂ) • (ψ₁ : ℋ)⟫_ℂ).re < 2 * ε := by
    rw [hSψ1_eq]
    change (⟪((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₁ : ℋ),
      ((‖(v₁ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ))⟫_ℂ).re < 2 * ε
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    have hinv_sq : ‖(v₁ : ℋ)‖⁻¹ * ‖(v₁ : ℋ)‖⁻¹ < 4 := by
      have : 0 ≤ ‖(v₁ : ℋ)‖⁻¹ := inv_nonneg.2 hv1_pos.le
      nlinarith
    have hv1_lt : (⟪(v₁ : ℋ), T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)⟫_ℂ).re < ε / 2 :=
      lt_of_le_of_lt hv1_re hSu_re
    have hv1_nn : 0 ≤ (⟪(v₁ : ℋ), T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)⟫_ℂ).re :=
      shifted_inner_nonneg T hB v₁
    calc
      ‖(v₁ : ℋ)‖⁻¹ * ‖(v₁ : ℋ)‖⁻¹ * (⟪(v₁ : ℋ), T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)⟫_ℂ).re
          ≤ 4 * (⟪(v₁ : ℋ), T.toPMap v₁ - (E₀ : ℂ) • (v₁ : ℋ)⟫_ℂ).re :=
            mul_le_mul_of_nonneg_right hinv_sq.le hv1_nn
      _ < 4 * (ε / 2) := mul_lt_mul_of_pos_left hv1_lt (by norm_num)
      _ = 2 * ε := by ring
  -- Step 2: resolvent smooth at scale `s = μ`
  have hstep2 := resolvent_smooth_step T hB hμ ψ₁
  dsimp only at hstep2
  obtain ⟨hSv2_eq, hv2_re, _, hnorm_Sv2, hSv2_mem, hquad_Sv2⟩ := hstep2
  set hz2 : ((E₀ - μ : ℝ) : ℂ) ∈ operatorResolventSet T.toPMap :=
    (mem_operatorResolventSet_of_lt_lowerBound T.isSelfAdjoint
      (isSemiboundedBelow_infSpectrum T.isSelfAdjoint hB) (by linarith)).1
  set v₂ : T.toPMap.domain :=
    ⟨(μ : ℂ) • resolvent T.toPMap ((E₀ - μ : ℝ) : ℂ) (ψ₁ : ℋ),
      T.toPMap.domain.smul_mem _ (resolvent_mem_domain hz2 _)⟩
  have hw2_norm : ‖(ψ₁ : ℋ) - (v₂ : ℋ)‖ < 1 / 2 := by
    have h1 : μ * ‖(ψ₁ : ℋ) - (v₂ : ℋ)‖ = ‖T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)‖ := by
      rw [hSv2_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    have h2 : μ * ‖(ψ₁ : ℋ) - (v₂ : ℋ)‖ < ε := by
      rw [h1]; exact lt_of_le_of_lt hnorm_Sv2 hSψ1_norm
    nlinarith
  have hv2_norm : 1 / 2 < ‖(v₂ : ℋ)‖ := by
    have htri : ‖(ψ₁ : ℋ)‖ - ‖(v₂ : ℋ)‖ ≤ ‖(ψ₁ : ℋ) - (v₂ : ℋ)‖ := norm_sub_norm_le _ _
    rw [hψ1_norm] at htri
    linarith
  have hv2_pos : 0 < ‖(v₂ : ℋ)‖ := by linarith
  have hinv2 : ‖(v₂ : ℋ)‖⁻¹ < 2 := by
    rw [inv_lt_comm₀ hv2_pos (by positivity)]; linarith
  have hinv2_sq : ‖(v₂ : ℋ)‖⁻¹ * ‖(v₂ : ℋ)‖⁻¹ ≤ 4 := by
    have : 0 ≤ ‖(v₂ : ℋ)‖⁻¹ := inv_nonneg.2 hv2_pos.le
    nlinarith
  let ψ₂ : T.toPMap.domain := ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • v₂
  have hψ2_norm : ‖(ψ₂ : ℋ)‖ = 1 := by
    change ‖((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₂ : ℋ)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hv2_pos.le),
      inv_mul_cancel₀ hv2_pos.ne']
  have hSψ2_eq : T.toPMap ψ₂ - (E₀ : ℂ) • (ψ₂ : ℋ) =
      ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)) := by
    change T.toPMap (((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • v₂) -
        (E₀ : ℂ) • (((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₂ : ℋ)) = _
    rw [T.toPMap.map_smul, smul_comm (E₀ : ℂ), smul_sub]
  let Sv₂ : T.toPMap.domain := ⟨T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ), hSv2_mem⟩
  let r : T.toPMap.domain := ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • Sv₂
  have hr_coe : (r : ℋ) = T.toPMap ψ₂ - (E₀ : ℂ) • (ψ₂ : ℋ) := hSψ2_eq.symm
  refine ⟨ψ₂, r, hψ2_norm, hr_coe, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr_coe]; exact shifted_inner_nonneg T hB ψ₂
  · rw [hr_coe, hSψ2_eq]
    change (⟪((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (v₂ : ℋ),
      ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ))⟫_ℂ).re ≤ 8 * ε
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    have hv2_nn : 0 ≤ (⟪(v₂ : ℋ), T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)⟫_ℂ).re :=
      shifted_inner_nonneg T hB v₂
    have hv2_le2 : (⟪(v₂ : ℋ), T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)⟫_ℂ).re ≤ 2 * ε :=
      (lt_of_le_of_lt hv2_re hψ1_re).le
    calc
      ‖(v₂ : ℋ)‖⁻¹ * ‖(v₂ : ℋ)‖⁻¹ * (⟪(v₂ : ℋ), T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)⟫_ℂ).re
          ≤ 4 * (⟪(v₂ : ℋ), T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)⟫_ℂ).re :=
            mul_le_mul_of_nonneg_right hinv2_sq hv2_nn
      _ ≤ 4 * (2 * ε) := mul_le_mul_of_nonneg_left hv2_le2 (by norm_num)
      _ = 8 * ε := by ring
  · rw [hr_coe, hSψ2_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hv2_pos.le)]
    have hnorm_v2 : ‖T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)‖ ≤ ε := (lt_of_le_of_lt hnorm_Sv2 hSψ1_norm).le
    calc
      ‖(v₂ : ℋ)‖⁻¹ * ‖T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)‖
          ≤ 2 * ‖T.toPMap v₂ - (E₀ : ℂ) • (v₂ : ℋ)‖ :=
            mul_le_mul_of_nonneg_right hinv2.le (norm_nonneg _)
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hnorm_v2 (by norm_num)
  · exact shifted_inner_nonneg T hB r
  · have hSr_eq : T.toPMap r - (E₀ : ℂ) • (r : ℋ) =
        ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)) := by
      change T.toPMap (((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • Sv₂) -
          (E₀ : ℂ) • (((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (Sv₂ : ℋ)) = _
      rw [T.toPMap.map_smul, smul_comm (E₀ : ℂ), ← smul_sub]
    rw [hSr_eq]
    change (⟪((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (Sv₂ : ℋ),
      ((‖(v₂ : ℋ)‖⁻¹ : ℝ) : ℂ) • (T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ))⟫_ℂ).re ≤ 4 * μ * ε ^ 2
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    have hq_nn : 0 ≤ (⟪(Sv₂ : ℋ), T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)⟫_ℂ).re :=
      shifted_inner_nonneg T hB Sv₂
    have hq_le : (⟪(Sv₂ : ℋ), T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)⟫_ℂ).re ≤ μ * ε ^ 2 := by
      calc
        (⟪(Sv₂ : ℋ), T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)⟫_ℂ).re
            ≤ μ * ‖T.toPMap ψ₁ - (E₀ : ℂ) • (ψ₁ : ℋ)‖ ^ 2 := hquad_Sv2
        _ ≤ μ * ε ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSψ1_norm.le 2) hμ.le
    calc
      ‖(v₂ : ℋ)‖⁻¹ * ‖(v₂ : ℋ)‖⁻¹ * (⟪(Sv₂ : ℋ), T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)⟫_ℂ).re
          ≤ 4 * (⟪(Sv₂ : ℋ), T.toPMap Sv₂ - (E₀ : ℂ) • (Sv₂ : ℋ)⟫_ℂ).re :=
            mul_le_mul_of_nonneg_right hinv2_sq hq_nn
      _ ≤ 4 * (μ * ε ^ 2) := mul_le_mul_of_nonneg_left hq_le (by norm_num)
      _ = 4 * μ * ε ^ 2 := by ring

end ResolventWeyl

/-! ### 2. `RealFiberSystem`: Self-Adjoint Operator Instantiation of Section 4 -/

/-- A family of semibounded self-adjoint fiber Hamiltonians `H(P)` with common quadratic form
domain `Qf`, symmetric velocity operators `V_μ`, quadratic dispersion expansion in `P`, and
the diamagnetic inequality `inf σ(H(P)) ≥ inf σ(H(0))`. -/
structure RealFiberSystem (d : ℕ) (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  /-- Bare mass `m > 0`. -/
  m : ℝ
  hm : 0 < m
  /-- Self-adjoint fiber Hamiltonians `H(P)`. -/
  H : (Fin d → ℝ) → SelfAdjointOperator ℋ
  hB : ∀ P, (H P).toPMap.BddBelow
  /-- Common quadratic form domain `Qf = Q(H(P))`. -/
  Qf : Submodule ℂ ℋ
  hdom : ∀ P, ((H P).form (hB P)).domain = Qf
  /-- Symmetric velocity operators `V_1, …, V_d` on `Qf`. -/
  V : Fin d → Qf →ₗ[ℂ] ℋ
  V_symm : ∀ (μ : Fin d) (ψ χ : Qf), ⟪(ψ : ℋ), V μ χ⟫_ℂ = ⟪V μ ψ, (χ : ℋ)⟫_ℂ
  /-- Quadratic expansion of the fiber form `q_P` in `P`. -/
  hform_eq : ∀ (P : Fin d → ℝ) (ψ : Qf),
    ((H P).form (hB P)).eval ⟨ψ.1, by rw [hdom P]; exact ψ.2⟩ =
      ((H 0).form (hB 0)).eval ⟨ψ.1, by rw [hdom 0]; exact ψ.2⟩ -
        (1 / m) * (∑ μ : Fin d, P μ * (⟪(ψ : ℋ), V μ ψ⟫_ℂ).re) +
        (∑ μ : Fin d, (P μ) ^ 2) / (2 * m) * ‖(ψ : ℋ)‖ ^ 2
  /-- Diamagnetic inequality `E(0) ≤ E(P)`. -/
  diamagnetic : ∀ P : Fin d → ℝ, infSpectrum (H 0).toPMap ≤ infSpectrum (H P).toPMap

namespace RealFiberSystem

variable {d : ℕ} {ℋ : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable (S : RealFiberSystem d ℋ)

/-- Ground-state energy `E(P) = inf σ(H(P))`. -/
def E (P : Fin d → ℝ) : ℝ :=
  infSpectrum (S.H P).toPMap

/-- Variational lower bound `E(P) ‖ψ‖² ≤ q_P(ψ)` for every `ψ ∈ Qf`. -/
theorem energy_mul_norm_sq_le_form [Nontrivial ℋ] (P : Fin d → ℝ) (ψ : S.Qf) :
    S.E P * ‖(ψ : ℋ)‖ ^ 2 ≤
      ((S.H P).form (S.hB P)).eval ⟨ψ.1, by rw [S.hdom P]; exact ψ.2⟩ := by
  set q := (S.H P).form (S.hB P)
  have hinf : S.E P = q.formInf := (S.H P).infSpectrum_eq_formInf (S.hB P)
  let x : q.domain := ⟨ψ.1, by rw [S.hdom P]; exact ψ.2⟩
  by_cases hx0 : (x : ℋ) = 0
  · have hx : x = 0 := Subtype.ext hx0
    change S.E P * ‖(x : ℋ)‖ ^ 2 ≤ q.eval x
    rw [hx0, norm_zero, zero_pow two_ne_zero, mul_zero, hx, q.eval_zero]
  · have hnx : 0 < ‖(x : ℋ)‖ := norm_pos_iff.2 hx0
    let u : q.domain := ((‖(x : ℋ)‖⁻¹ : ℝ) : ℂ) • x
    have hu1 : ‖(u : ℋ)‖ = 1 := by
      change ‖((‖(x : ℋ)‖⁻¹ : ℝ) : ℂ) • (x : ℋ)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnx.le),
        inv_mul_cancel₀ hnx.ne']
    have hbdd : BddBelow {r : ℝ | ∃ y : q.domain, ‖(y : ℋ)‖ = 1 ∧ r = q.eval y} := by
      obtain ⟨m₀, hm₀⟩ := q.bddBelow
      refine ⟨m₀, ?_⟩
      rintro r ⟨y, hy1, rfl⟩
      have h := hm₀ y
      rwa [hy1, one_pow, mul_one] at h
    have hle : S.E P ≤ q.eval u := by
      rw [hinf]
      exact csInf_le hbdd ⟨u, hu1, rfl⟩
    have hscale : q.eval u = q.eval x / ‖(x : ℋ)‖ ^ 2 := by
      rw [SemiboundedForm.eval_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnx.le),
        inv_pow, inv_mul_eq_div]
    rw [hscale, le_div_iff₀ (sq_pos_of_pos hnx)] at hle
    exact hle

/-- Canonical `PartI.Framework.FiberFamily` associated to a `RealFiberSystem`. -/
def toFiberFamily [Nontrivial ℋ] : FiberFamily d ℋ where
  m := S.m
  hm := S.hm
  E₀ := S.E 0
  Qf := S.Qf
  q₀ := fun ψ χ =>
    ((S.H 0).form (S.hB 0)).toSesq
      ⟨ψ.1, by rw [S.hdom 0]; exact ψ.2⟩
      ⟨χ.1, by rw [S.hdom 0]; exact χ.2⟩
  q₀_add_right := fun ψ χ₁ χ₂ =>
    ((S.H 0).form (S.hB 0)).toSesq ⟨ψ.1, by rw [S.hdom 0]; exact ψ.2⟩ |>.map_add
      ⟨χ₁.1, by rw [S.hdom 0]; exact χ₁.2⟩ ⟨χ₂.1, by rw [S.hdom 0]; exact χ₂.2⟩
  q₀_smul_right := fun c ψ χ => by
    have h := ((S.H 0).form (S.hB 0)).toSesq ⟨ψ.1, by rw [S.hdom 0]; exact ψ.2⟩ |>.map_smul c
      ⟨χ.1, by rw [S.hdom 0]; exact χ.2⟩
    simpa [smul_eq_mul] using h
  q₀_conj_symm := fun ψ χ => ((S.H 0).form (S.hB 0)).isHermitian _ _
  V := S.V
  V_symm := S.V_symm
  diamagnetic := fun P ψ => by
    have h1 := S.energy_mul_norm_sq_le_form P ψ
    have h2 : S.E 0 * ‖(ψ : ℋ)‖ ^ 2 ≤ S.E P * ‖(ψ : ℋ)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (S.diamagnetic P) (sq_nonneg _)
    have h3 := S.hform_eq P ψ
    change S.E 0 * ‖(ψ : ℋ)‖ ^ 2 ≤
      ((S.H 0).form (S.hB 0)).eval ⟨ψ.1, by rw [S.hdom 0]; exact ψ.2⟩ -
        (1 / S.m) * (∑ μ : Fin d, P μ * (⟪(ψ : ℋ), S.V μ ψ⟫_ℂ).re) +
        (∑ μ : Fin d, (P μ) ^ 2) / (2 * S.m) * ‖(ψ : ℋ)‖ ^ 2
    linarith

lemma toFiberFamily_qForm_eq [Nontrivial ℋ] (P : Fin d → ℝ) (ψ : S.Qf) :
    S.toFiberFamily.qForm P ψ =
      ((S.H P).form (S.hB P)).eval ⟨ψ.1, by rw [S.hdom P]; exact ψ.2⟩ := by
  exact (S.hform_eq P ψ).symm

/-- Variational upper bound `E(P) ≤ q_P(ψ)` for any normalized `ψ ∈ Qf`. -/
theorem energy_le_qForm [Nontrivial ℋ] (P : Fin d → ℝ) {ψ : S.Qf} (hψ : ‖(ψ : ℋ)‖ = 1) :
    S.E P ≤ S.toFiberFamily.qForm P ψ := by
  have h := S.energy_mul_norm_sq_le_form P ψ
  rw [hψ, one_pow, mul_one, ← S.toFiberFamily_qForm_eq P ψ] at h
  exact h

/-- Shifted fiber resolvent `R_τ(q) = (H(-q) - E₀ + τ)⁻¹ = resolvent (H(-q)) (E₀ - τ)`. -/
def shiftedFiberResolvent (q : Fin d → ℝ) (τ : ℝ) : ℋ →L[ℂ] ℋ :=
  resolvent (S.H (-q)).toPMap ((S.E 0 - τ : ℝ) : ℂ)

lemma mem_resolventSet_shiftedFiber [Nontrivial ℋ] (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((S.E 0 - τ : ℝ) : ℂ) ∈ operatorResolventSet (S.H (-q)).toPMap := by
  have hS := isSemiboundedBelow_infSpectrum (S.H (-q)).isSelfAdjoint (S.hB (-q))
  have hlt : S.E 0 - τ < infSpectrum (S.H (-q)).toPMap := by
    have hd := S.diamagnetic (-q)
    unfold E
    linarith
  exact (mem_operatorResolventSet_of_lt_lowerBound (S.H (-q)).isSelfAdjoint hS hlt).1

/-- For `τ > 0`, `R_τ(q) v` belongs to the operator domain `D(H(-q)) ⊆ Qf`. -/
lemma shiftedFiberResolvent_mem_Qf [Nontrivial ℋ] (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (v : ℋ) :
    S.shiftedFiberResolvent q τ v ∈ S.Qf := by
  have hdom := resolvent_mem_domain (S.mem_resolventSet_shiftedFiber q hτ) v
  have hsub := ((S.H (-q)).form_hasFormCore_domain (S.hB (-q))).le_domain hdom
  rwa [S.hdom (-q)] at hsub

/-- Form identity for `χ = R_τ(q) v`:
`q_{-q}(χ) - E₀ ‖χ‖² + τ ‖χ‖² = Re ⟪v, χ⟫` and `τ ‖χ‖² ≤ Re ⟪v, χ⟫`. -/
lemma shiftedFiberResolvent_form_eq [Nontrivial ℋ] (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (v : ℋ) :
    let χ : S.Qf := ⟨S.shiftedFiberResolvent q τ v, S.shiftedFiberResolvent_mem_Qf q hτ v⟩
    S.toFiberFamily.qForm (-q) χ - S.E 0 * ‖(χ : ℋ)‖ ^ 2 + τ * ‖(χ : ℋ)‖ ^ 2 =
      (⟪v, (χ : ℋ)⟫_ℂ).re ∧
    τ * ‖(χ : ℋ)‖ ^ 2 ≤ (⟪v, (χ : ℋ)⟫_ℂ).re := by
  intro χ
  have hz := S.mem_resolventSet_shiftedFiber q hτ
  have hdom : (χ : ℋ) ∈ (S.H (-q)).toPMap.domain := resolvent_mem_domain hz v
  have happly : (S.H (-q)).toPMap ⟨(χ : ℋ), hdom⟩ - ((S.E 0 - τ : ℝ) : ℂ) • (χ : ℋ) = v :=
    subScalar_resolvent_apply hz v
  have hfeval : S.toFiberFamily.qForm (-q) χ =
      (⟪(χ : ℋ), (S.H (-q)).toPMap ⟨(χ : ℋ), hdom⟩⟫_ℂ).re := by
    rw [S.toFiberFamily_qForm_eq (-q) χ]
    have he := (S.H (-q)).form_eval_domain (S.hB (-q)) ⟨(χ : ℋ), hdom⟩
    convert he using 2
  have hform : S.toFiberFamily.qForm (-q) χ - S.E 0 * ‖(χ : ℋ)‖ ^ 2 + τ * ‖(χ : ℋ)‖ ^ 2 =
      (⟪v, (χ : ℋ)⟫_ℂ).re := by
    have hinner := congrArg (fun w : ℋ => (⟪(χ : ℋ), w⟫_ℂ).re) happly
    rw [inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_self] at hinner
    have hconj : (⟪(χ : ℋ), v⟫_ℂ).re = (⟪v, (χ : ℋ)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hfeval, ← hconj]
    linarith
  have hnorm : τ * ‖(χ : ℋ)‖ ^ 2 ≤ (⟪v, (χ : ℋ)⟫_ℂ).re := by
    have hlow : S.E 0 * ‖(χ : ℋ)‖ ^ 2 ≤ S.toFiberFamily.qForm (-q) χ := by
      rw [S.toFiberFamily_qForm_eq (-q) χ]
      exact le_trans (mul_le_mul_of_nonneg_right (S.diamagnetic (-q)) (sq_nonneg _))
        (S.energy_mul_norm_sq_le_form (-q) χ)
    linarith
  exact ⟨hform, hnorm⟩

/-- **Real-Operator Corollary 4.6 (`cor:resolvent`, exact ground state)**:
for a normalized ground state `ψ₀ ∈ Qf` (`D₀(ψ₀) = 0`), unit vector `ε`, `q ∈ ℝ^d`, and `τ > 0`,
`‖(H(-q) - E₀ + τ)⁻¹ (ε · V ψ₀)‖ ≤ √((m / (2 τ)) (1 + ‖q‖² / (2 m τ)))`. -/
theorem cor_resolvent_exact [Nontrivial ℋ] {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ₀ : S.Qf} (hψ₀ : ‖(ψ₀ : ℋ)‖ = 1) (hgs : S.toFiberFamily.D₀ ψ₀ = 0)
    (q : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖S.shiftedFiberResolvent q τ (S.toFiberFamily.V_dir ε ψ₀)‖ ≤
      Real.sqrt ((S.m / (2 * τ)) * (1 + (∑ μ : Fin d, (q μ) ^ 2) / (2 * S.m * τ))) := by
  let χ : S.Qf := ⟨S.shiftedFiberResolvent q τ (S.toFiberFamily.V_dir ε ψ₀),
    S.shiftedFiberResolvent_mem_Qf q hτ _⟩
  obtain ⟨hform, hnorm⟩ := S.shiftedFiberResolvent_form_eq q hτ (S.toFiberFamily.V_dir ε ψ₀)
  obtain ⟨ha_le, hχ_le⟩ :=
    S.toFiberFamily.resolvent_comparison_groundState hε hψ₀ hgs q hτ χ hform hnorm
  have hsq : ‖(χ : ℋ)‖ ^ 2 ≤ (S.m / (2 * τ)) * (1 + (∑ μ : Fin d, (q μ) ^ 2) / (2 * S.m * τ)) := by
    calc
      ‖(χ : ℋ)‖ ^ 2 ≤ (1 / τ) * (⟪S.toFiberFamily.V_dir ε ψ₀, (χ : ℋ)⟫_ℂ).re := hχ_le
      _ ≤ (1 / τ) * ((S.m / 2) * (1 + (∑ μ : Fin d, (q μ) ^ 2) / (2 * S.m * τ))) :=
        mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ = (S.m / (2 * τ)) * (1 + (∑ μ : Fin d, (q μ) ^ 2) / (2 * S.m * τ)) := by ring
  exact Real.le_sqrt_of_sq_le hsq

/-- **Real-Operator Corollary 4.6 (`cor:resolvent`, quantitative approximate ground state)**:
for ANY normalized `ψ ∈ Qf` (no ground-state existence assumed!), unit vector `ε`, `q ∈ ℝ^d`,
`τ > 0`, and `s > 0` with `γ < 1`,
`‖(H(-q) - E₀ + τ)⁻¹ (ε · V ψ)‖ ≤ (1 / √τ) * ((B + δ₂) / (1 - γ) + √(δ₁ / (1 - γ)))`. -/
theorem cor_resolvent_approx [Nontrivial ℋ] {ε : Fin d → ℝ} (hε : ∑ μ : Fin d, (ε μ) ^ 2 = 1)
    {ψ : S.Qf} (hψ : ‖(ψ : ℋ)‖ = 1) (q : Fin d → ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    (hγ : Real.sqrt (2 * S.m) * s / Real.sqrt (τ * FiberFamily.shiftCoeff S.m τ (∑ μ : Fin d, (q μ) ^ 2)) < 1) :
    let qSq : ℝ := ∑ μ : Fin d, (q μ) ^ 2
    let t_q : ℝ := FiberFamily.shiftCoeff S.m τ qSq
    let B : ℝ := Real.sqrt ((S.m / 2) * (1 + qSq / (2 * S.m * τ)))
    let γ : ℝ := Real.sqrt (2 * S.m) * s / Real.sqrt (τ * t_q)
    let δ₁ : ℝ := Real.sqrt (S.m / 2) * (2 / s) * Real.sqrt (S.toFiberFamily.D₀ ψ)
    let δ₂ : ℝ := Real.sqrt (S.m / 2) * (1 / Real.sqrt τ) * Real.sqrt (S.toFiberFamily.D₀ ψ)
    ‖S.shiftedFiberResolvent q τ (S.toFiberFamily.V_dir ε ψ)‖ ≤
      (1 / Real.sqrt τ) * ((B + δ₂) / (1 - γ) + Real.sqrt (δ₁ / (1 - γ))) := by
  intro qSq t_q B γ δ₁ δ₂
  let χ : S.Qf := ⟨S.shiftedFiberResolvent q τ (S.toFiberFamily.V_dir ε ψ),
    S.shiftedFiberResolvent_mem_Qf q hτ _⟩
  obtain ⟨hform, hnorm⟩ := S.shiftedFiberResolvent_form_eq q hτ (S.toFiberFamily.V_dir ε ψ)
  obtain ⟨hsqrt_a, hχ_sq⟩ :=
    S.toFiberFamily.resolvent_comparison_approx hε hψ q hτ χ hform hnorm hs hγ
  have ha_nn : 0 ≤ (⟪S.toFiberFamily.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re :=
    le_trans (by positivity) hnorm
  have hnorm_le : ‖(χ : ℋ)‖ ≤ (1 / Real.sqrt τ) * Real.sqrt (⟪S.toFiberFamily.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re := by
    apply Real.le_sqrt_of_sq_le at hχ_sq
    calc
      ‖(χ : ℋ)‖ ≤ Real.sqrt ((1 / τ) * (⟪S.toFiberFamily.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re) := hχ_sq
      _ = Real.sqrt (1 / τ) * Real.sqrt (⟪S.toFiberFamily.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re :=
        Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt τ) * Real.sqrt (⟪S.toFiberFamily.V_dir ε ψ, (χ : ℋ)⟫_ℂ).re := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left hsqrt_a (by positivity))

end RealFiberSystem

/-! ### 3. 24-Element Chiral Octahedral Averaging and Phase 2 Unconditional Boost -/

/-- Exact first-moment cancellation under 24-element chiral octahedral averaging:
for any vectors `ε, v₀ : Fin 3 → ℝ`, `(1/24) ∑_{g ∈ O} ∑_μ ε_μ (g v₀)_μ = 0`. -/
theorem octahedral_avg_vector_zero (ε v₀ : Fin 3 → ℝ) :
    (1 / 24 : ℝ) * ∑ g : OctElem, ∑ μ : Fin 3, ε μ * octApplyFun g v₀ μ = 0 := by
  have hswap : ∑ g : OctElem, ∑ μ : Fin 3, ε μ * octApplyFun g v₀ μ =
      ∑ μ : Fin 3, ε μ * ∑ g : OctElem, octApplyFun g v₀ μ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hzero : ∀ μ : Fin 3, ∑ g : OctElem, octApplyFun g v₀ μ = 0 := fun μ => by
    have h := congrFun (sum_octApplyFun v₀) μ
    simpa [Finset.sum_apply] using h
  simp [hzero]

/-- Exact vanishing of any traceless bilinear tensor under 24-element chiral octahedral averaging
(eliminating ground-state uniqueness in Paper II, Lemma 5.2(i) and the cross term in `Q`):
if `∑_i B i i = 0`, then `(1/24) ∑_{g ∈ O} ∑_{i,j} (g ε)_i (g ε)_j B i j = 0`. -/
theorem octahedral_avg_transverse_bilinear_zero (ε : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (htrace : ∑ i : Fin 3, B i i = 0) :
    (1 / 24 : ℝ) * ∑ g : OctElem, ∑ i : Fin 3, ∑ j : Fin 3,
      octApplyFun g ε i * octApplyFun g ε j * B i j = 0 := by
  rw [avg_octApplyFun_quadratic ε B, htrace, mul_zero]

/-- Discriminant bound for a nonnegative quadratic polynomial:
if `η ≥ 0`, `Q ≥ 0`, and `0 ≤ η + θ L + θ² Q` for all `θ ∈ ℝ`, then `|L| ≤ 2 √(η Q)`. -/
lemma abs_linear_le_two_sqrt {η L Q : ℝ} (hη : 0 ≤ η) (hQ : 0 ≤ Q)
    (hpoly : ∀ θ : ℝ, 0 ≤ η + θ * L + θ ^ 2 * Q) :
    |L| ≤ 2 * Real.sqrt (η * Q) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    have hL0 : L = 0 := by
      by_contra hne
      have h1 := hpoly (-(η + 1) / L)
      have heq : -(η + 1) / L * L = -(η + 1) := div_mul_cancel₀ _ hne
      rw [heq] at h1
      linarith
    simp [hL0]
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ0)
    have h1 := hpoly (-L / (2 * Q))
    have hrew : η + (-L / (2 * Q)) * L + (-L / (2 * Q)) ^ 2 * Q = η - L ^ 2 / (4 * Q) := by
      field_simp [hQpos.ne']; ring
    rw [hrew] at h1
    have hL2 : L ^ 2 ≤ 4 * (η * Q) := by
      have hsub : L ^ 2 / (4 * Q) ≤ η := by linarith
      rw [div_le_iff₀ (by positivity)] at hsub
      linarith
    have hsq : |L| ^ 2 ≤ (2 * Real.sqrt (η * Q)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hη hQ)]
      linarith
    nlinarith [abs_nonneg L, Real.sqrt_nonneg (η * Q)]

/-- **Phase 2 Unconditional Coherent Boost (Paper II, Lemma 5.4 without ground state `ψ₀`)**:
if for every `δ > 0` there exist `η ∈ [0, δ]`, `L : ℝ`, and `Q ∈ [0, Q_* + δ]` satisfying the
octahedral-averaged polynomial bounds
`0 ≤ η + θ L + θ² Q` and `E(p ε) - E(0) ≤ η + p²/(2m) - 2θ p e S / m + θ L + θ² Q`
for all `p, θ ∈ ℝ`, then the exact Paper II Lemma 5.4 inequality holds with zero loss:
`E(p ε) - E(0) ≤ p²/(2m) - 2θ p e S / m + θ² Q_*` for all `p, θ ∈ ℝ`. -/
theorem partI_boost_of_approx_seq {E : Vec3 → ℝ} {m e S Q_star : ℝ} {ε : Vec3}
    (hQstar : 0 ≤ Q_star)
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ η L Q : ℝ, 0 ≤ η ∧ η ≤ δ ∧ 0 ≤ Q ∧ Q ≤ Q_star + δ ∧
        (∀ θ : ℝ, 0 ≤ η + θ * L + θ ^ 2 * Q) ∧
        (∀ p θ : ℝ, E (p • ε) - E 0 ≤
          η + p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L + θ ^ 2 * Q)) :
    ∀ p θ : ℝ, E (p • ε) - E 0 ≤ p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ ^ 2 * Q_star := by
  intro p θ
  by_contra hgt
  push Not at hgt
  set gap : ℝ := (E (p • ε) - E 0) - (p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ ^ 2 * Q_star)
  have hgap : 0 < gap := sub_pos.2 hgt
  -- Choose `δ > 0` small enough that `δ + 2 |θ| √(δ (Q_star + 1)) + θ² δ < gap`
  set M : ℝ := 1 + 2 * |θ| * Real.sqrt (Q_star + 1) + θ ^ 2
  have hM : 0 < M := by dsimp only [M]; positivity
  set δ : ℝ := min 1 ((gap / (2 * M)) ^ 2)
  have hδ_pos : 0 < δ := lt_min one_pos (sq_pos_of_pos (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq : Real.sqrt δ ≤ gap / (2 * M) := by
    calc
      Real.sqrt δ ≤ Real.sqrt ((gap / (2 * M)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = gap / (2 * M) := Real.sqrt_sq (by positivity)
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have h := Real.sq_sqrt hδ_pos.le
    nlinarith [Real.sqrt_nonneg δ]
  obtain ⟨η, L, Q, hη0, hηδ, hQ0, hQδ, hpoly, hboost⟩ := happrox δ hδ_pos
  have hL : |L| ≤ 2 * Real.sqrt (η * Q) := abs_linear_le_two_sqrt hη0 hQ0 hpoly
  have hθL : θ * L ≤ 2 * |θ| * Real.sqrt (Q_star + 1) * Real.sqrt δ := by
    have h1 : θ * L ≤ |θ| * |L| := by
      calc
        θ * L ≤ |θ * L| := le_abs_self _
        _ = |θ| * |L| := abs_mul θ L
    have h2 : Real.sqrt (η * Q) ≤ Real.sqrt (δ * (Q_star + 1)) := by
      refine Real.sqrt_le_sqrt ?_
      exact mul_le_mul hηδ (by linarith) hQ0 hδ_pos.le
    have h3 : Real.sqrt (δ * (Q_star + 1)) = Real.sqrt (Q_star + 1) * Real.sqrt δ := by
      rw [mul_comm, Real.sqrt_mul (by linarith)]
    calc
      θ * L ≤ |θ| * (2 * Real.sqrt (η * Q)) := mul_le_mul_of_nonneg_left hL (abs_nonneg θ) |>.trans' h1
      _ ≤ |θ| * (2 * (Real.sqrt (Q_star + 1) * Real.sqrt δ)) := by
        gcongr; exact h2.trans_eq h3
      _ = 2 * |θ| * Real.sqrt (Q_star + 1) * Real.sqrt δ := by ring
  have hrem : η + θ * L + θ ^ 2 * (Q - Q_star) ≤ M * Real.sqrt δ := by
    have hQdiff : θ ^ 2 * (Q - Q_star) ≤ θ ^ 2 * Real.sqrt δ :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
    have hη_le : η ≤ Real.sqrt δ := hηδ.trans hδ_le_sqrt
    dsimp only [M]
    linarith
  have hrem_lt : M * Real.sqrt δ < gap := by
    have h1 : M * Real.sqrt δ ≤ M * (gap / (2 * M)) := mul_le_mul_of_nonneg_left hδ_sq hM.le
    have h2 : M * (gap / (2 * M)) = gap / 2 := by field_simp [hM.ne']
    linarith
  have hb := hboost p θ
  dsimp only [gap] at hrem_lt
  linarith

/-- **Full Bridge from Approximate-Ground-State Coherent Boost to Paper II Theorem 3.1**:
combines `partI_boost_of_approx_seq`, `TrialOptimization.partI_energy_bound_of_boost`, and
`Model.Scaling.hLsOf_ge_of_inv_quad_upper` to prove BOTH inequalities of Paper II Theorem 3.1
(`E(P) - E(0) ≤ ‖P‖²/(2m) · (partIBound α σ)⁻¹` for all `P ∈ ℝ³`, and
`ENNReal.ofReal (partIBound α σ) ≤ hLsOf E m`). -/
theorem partI_theorem_3_1_of_approx_boost {E : Vec3 → ℝ} {m e K : ℝ}
    (hm : 0 < m) (hK : 0 < K)
    (hdiam : ∀ p : ℝ, E 0 ≤ E (p • stdBasis 2))
    (hboost_all : ∀ (ε : Vec3), ‖ε‖ = 1 → ∀ k₁ : ℝ, 0 < k₁ → k₁ < K →
      let S := partIS m k₁ K
      let Q_star := S * (1 + 2 * (e ^ 2 * S / m) + partIRho e m k₁ K)
      ∀ δ : ℝ, 0 < δ →
        ∃ η L Q : ℝ, 0 ≤ η ∧ η ≤ δ ∧ 0 ≤ Q ∧ Q ≤ Q_star + δ ∧
          (∀ θ : ℝ, 0 ≤ η + θ * L + θ ^ 2 * Q) ∧
          (∀ p θ : ℝ, E (p • ε) - E 0 ≤
            η + p ^ 2 / (2 * m) - 2 * θ * p * e * S / m + θ * L + θ ^ 2 * Q)) :
    let α := e ^ 2 / (4 * Real.pi)
    let σ := K / (2 * m)
    (∀ P : Vec3, E P - E 0 ≤ ‖P‖ ^ 2 / (2 * m) * (partIBound α σ)⁻¹) ∧
    ENNReal.ofReal (partIBound α σ) ≤ hLsOf E m := by
  intro α σ
  have hE_all : ∀ P : Vec3, E P - E 0 ≤ ‖P‖ ^ 2 / (2 * m) * (partIBound α σ)⁻¹ := by
    intro P
    by_cases hP : P = 0
    · subst hP; simp
    · have hPnorm : 0 < ‖P‖ := norm_pos_iff.2 hP
      let ε : Vec3 := ‖P‖⁻¹ • P
      have hε1 : ‖ε‖ = 1 := by
        dsimp only [ε]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hPnorm.le), inv_mul_cancel₀ hPnorm.ne']
      have hPeq : ‖P‖ • ε = P := by
        dsimp only [ε]
        rw [smul_smul, mul_inv_cancel₀ hPnorm.ne', one_smul]
      have hbound := partI_energy_bound_of_boost hm hK (p := ‖P‖) (E_diff := E P - E 0) (e := e)
        (fun k₁ hk₁ hk₁K => by
          have hS_pos : 0 < partIS m k₁ K := partIS_pos hm hk₁ hk₁K
          have hrho_nn : 0 ≤ partIRho e m k₁ K := partIRho_nonneg hm hk₁ hk₁K
          set Q_star := partIS m k₁ K * (1 + 2 * (e ^ 2 * partIS m k₁ K / m) + partIRho e m k₁ K)
          have hQ_pos : 0 < Q_star := by dsimp only [Q_star]; positivity
          refine ⟨Q_star, hQ_pos, le_rfl, fun θ => ?_⟩
          have h := partI_boost_of_approx_seq hQ_pos.le (hboost_all ε hε1 k₁ hk₁ hk₁K) ‖P‖ θ
          rwa [hPeq] at h)
      simpa [α, σ] using hbound
  have hpartI_pos : 0 < partIBound α σ := by
    have hα : 0 ≤ α := by dsimp only [α]; positivity
    have hσ : 0 < σ := by dsimp only [σ]; positivity
    have hx : 0 ≤ xK α σ := by
      unfold xK
      have : 0 < Real.log (1 + σ) := Real.log_pos (by linarith)
      positivity
    have hρ : 0 ≤ ρK α σ := ρK_nonneg hα hσ
    unfold partIBound
    positivity
  have hh : ENNReal.ofReal (partIBound α σ) ≤ hLsOf E m := by
    refine hLsOf_ge_of_inv_quad_upper hm hpartI_pos hdiam (Filter.Eventually.of_forall fun p => ?_)
    have h1 := hE_all (p • stdBasis 2)
    have hnorm : ‖p • stdBasis (d := 3) (2 : Fin 3)‖ ^ 2 = p ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one, sq_abs]
    rwa [hnorm] at h1
  exact ⟨hE_all, hh⟩

end PauliFierzUV.PaperII.PartI
