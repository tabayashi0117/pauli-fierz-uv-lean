import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper I, Lemma 6.5 (`lem:hardy`): Complex, form-domain, and `ε ↓ 0` Hardy inequality

Paper I is arXiv:2610.34122. This file completes Lemma 6.5 (`lem:hardy`) with targeted imports:
1. Real `C¹_c(E, ℝ)` regularized (`ε > 0`) Hardy inequality via ground-state substitution & IBP.
2. Complex `C¹_c(E, ℂ)` regularized (`ε > 0`) Hardy inequality (splitting into real & imaginary parts).
3. Extension to any `(ψ, dψ)` approximated in directional `H¹_S` graph norm by `C¹_c(E, ℂ)` functions,
   both for regularized `ε > 0` (Bochner integral) and unregularized `ε = 0` (`lintegral` via
   monotone convergence `ε = 1 / (m + 1) ↓ 0`, allowing `+∞` on `ker r`).
-/

open MeasureTheory Real Filter Topology
open scoped InnerProductSpace

namespace PauliFierzUV.PaperI

section HardyHelpers

private lemma contDiff_fderiv_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (v : E) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma hcs_sq' {E : Type*} [TopologicalSpace E] {ψ : E → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => ψ x ^ 2) := by
  have : (fun x => ψ x ^ 2) = fun x => ψ x * ψ x := by funext x; ring
  rw [this]
  exact hc.mul_left

private lemma hcs_norm_sq' {E α : Type*} [TopologicalSpace E] [NormedAddCommGroup α]
    {ψ : E → α} (hc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => ‖ψ x‖ ^ 2) := by
  have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖ψ x‖ * ‖ψ x‖ := by funext x; ring
  rw [this]
  exact hc.norm.mul_left

private lemma continuous_norm_sq' {E α : Type*} [TopologicalSpace E] [NormedAddCommGroup α]
    {ψ : E → α} (h : Continuous ψ) :
    Continuous (fun x => ‖ψ x‖ ^ 2) := by
  have : (fun x => ‖ψ x‖ ^ 2) = fun x => ‖ψ x‖ * ‖ψ x‖ := by funext x; ring
  rw [this]
  exact h.norm.mul h.norm

private noncomputable def fieldV' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : E →L[ℝ] F) (a : F) (t ε : ℝ) (q : E) : ℝ :=
  t * ⟪a, r q⟫_ℝ * (‖r q‖ ^ 2 + ε)⁻¹

private lemma contDiff_fieldV' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : E →L[ℝ] F) (a : F) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fieldV' r a t ε) := by
  have hD : ContDiff ℝ 1 (fun q => ‖r q‖ ^ 2 + ε) :=
    (r.contDiff.norm_sq ℝ).add contDiff_const
  have hne : ∀ q, ‖r q‖ ^ 2 + ε ≠ 0 := fun q => by positivity
  exact (contDiff_const.mul (contDiff_const.inner ℝ r.contDiff)).mul (hD.inv hne)

private lemma fderiv_fieldV' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : E →L[ℝ] F) (a : F) (t : ℝ) {ε : ℝ} (hε : 0 < ε) (q v : E) :
    fderiv ℝ (fieldV' r a t ε) q v
      = t * ⟪a, r v⟫_ℝ / (‖r q‖ ^ 2 + ε)
        - 2 * t * ⟪a, r q⟫_ℝ * ⟪r q, r v⟫_ℝ / (‖r q‖ ^ 2 + ε) ^ 2 := by
  have hne : ‖r q‖ ^ 2 + ε ≠ 0 := by positivity
  have hw : HasFDerivAt (fun q => ⟪a, r q⟫_ℝ) ((innerSL ℝ a).comp r) q :=
    ((innerSL ℝ a).comp r).hasFDerivAt
  have hD : HasFDerivAt (fun q => ‖r q‖ ^ 2 + ε)
      ((2 : ℕ) • (innerSL ℝ (r q)).comp r) q :=
    (r.hasFDerivAt.norm_sq).add_const ε
  have hDi := (hasDerivAt_inv hne).comp_hasFDerivAt q hD
  have hF : HasFDerivAt (fieldV' r a t ε) _ q := (hw.const_mul t).mul hDi
  rw [hF.fderiv]
  simp
  field_simp
  ring

private lemma pointwise' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn ε : ℝ}
    (hGn : 0 < Gn) (hε : 0 < ε)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn) (q : E) :
    g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε))
      ≤ ∑ i, (fderiv ℝ (fieldV' r (r (e i)) (g / (2 * Gn)) ε) q (e i)
          - fieldV' r (r (e i)) (g / (2 * Gn)) ε q ^ 2) := by
  set t : ℝ := g / (2 * Gn) with ht
  have ht0 : 0 < t := by positivity
  set u : ℝ := ‖r q‖ ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  set D : ℝ := u + ε with hD
  have hD0 : 0 < D := by positivity
  set S : ℝ := ∑ i, ⟪r (e i), r q⟫_ℝ ^ 2 with hS
  have hSb : S ≤ Gn * D := by
    have := hG (r q)
    have h2 : Gn * u ≤ Gn * D := mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hGn.le
    exact le_trans this h2
  have term : ∀ i, fderiv ℝ (fieldV' r (r (e i)) t ε) q (e i) - fieldV' r (r (e i)) t ε q ^ 2
      = t * ‖r (e i)‖ ^ 2 / D - (2 * t + t ^ 2) * ⟪r (e i), r q⟫_ℝ ^ 2 / D ^ 2 := by
    intro i
    have hcomm : ⟪r q, r (e i)⟫_ℝ = ⟪r (e i), r q⟫_ℝ := real_inner_comm _ _
    rw [fderiv_fieldV' r _ t hε, real_inner_self_eq_norm_sq, hcomm]
    simp only [fieldV']
    rw [← hu, ← hD]; field_simp; ring
  simp only [term]
  rw [Finset.sum_sub_distrib]
  have e1 : ∑ i, t * ‖r (e i)‖ ^ 2 / D = t * (g + 2 * Gn) / D := by
    rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2; linarith
  have e2 : ∑ i, (2 * t + t ^ 2) * ⟪r (e i), r q⟫_ℝ ^ 2 / D ^ 2 = (2 * t + t ^ 2) * S / D ^ 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [e1, e2]
  have hb : (2 * t + t ^ 2) * S / D ^ 2 ≤ (2 * t + t ^ 2) * Gn / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    have : (2 * t + t ^ 2) * S * D ≤ (2 * t + t ^ 2) * (Gn * D) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSb (by positivity)) hD0.le
    nlinarith
  have hk : g ^ 2 / (4 * Gn * D) = t * (g + 2 * Gn) / D - (2 * t + t ^ 2) * Gn / D := by
    rw [ht]; field_simp; ring
  rw [hk]; linarith

end HardyHelpers

section HardyExt

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma ibp' {V ψ : E → ℝ} (hV : ContDiff ℝ 1 V) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (v : E) :
    ∫ x, 2 * V x * ψ x * fderiv ℝ ψ x v ∂μ = - ∫ x, fderiv ℝ V x v * ψ x ^ 2 ∂μ := by
  have hg : ContDiff ℝ 1 (fun x => ψ x ^ 2) := hψ.pow 2
  have hcg := hcs_sq' hc
  have hdg : ∀ x, fderiv ℝ (fun x => ψ x ^ 2) x v = 2 * ψ x * fderiv ℝ ψ x v := by
    intro x
    have hd : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by norm_num) x).hasFDerivAt
    have := (hd.pow 2).fderiv
    rw [this]; simp
  have hcdg : HasCompactSupport (fun x => fderiv ℝ (fun x => ψ x ^ 2) x v) :=
    HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ => L v) (hcg.fderiv (𝕜 := ℝ)) (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := V)
    (g := fun x => ψ x ^ 2) (v := v)
    (((contDiff_fderiv_apply' hV v).mul hg.continuous).integrable_of_hasCompactSupport hcg.mul_left)
    ((hV.continuous.mul (contDiff_fderiv_apply' hg v)).integrable_of_hasCompactSupport
      hcdg.mul_left)
    ((hV.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcg.mul_left)
    (fun x _ => hV.differentiable (by norm_num) x)
    (fun x _ => hg.differentiable (by norm_num) x)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hdg]; ring

/-- Regularized Hardy inequality in field space for real `ψ ∈ C¹_c(E, ℝ)`. -/
theorem hardy_field_real_eps {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn ε : ℝ}
    (hGn : 0 < Gn) (hε : 0 < ε)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψ q ^ 2 ∂μ
      ≤ ∑ i, ∫ q, fderiv ℝ ψ q (e i) ^ 2 ∂μ := by
  set t : ℝ := g / (2 * Gn)
  have hψ2 := hcs_sq' hc
  let V : Fin n → E → ℝ := fun i => fieldV' r (r (e i)) t ε
  have hV : ∀ i, ContDiff ℝ 1 (V i) := fun i => contDiff_fieldV' r _ t hε
  have hdψ : ∀ i, Continuous fun q => fderiv ℝ ψ q (e i) := fun i => contDiff_fderiv_apply' hψ _
  have hcdψ : ∀ i, HasCompactSupport fun q => fderiv ℝ ψ q (e i) := fun i =>
    HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ => L (e i)) (hc.fderiv (𝕜 := ℝ)) (by simp)
  have cont_ψ := hψ.continuous
  have int1 : ∀ i, Integrable (fun q => fderiv ℝ ψ q (e i) ^ 2) μ := fun i =>
    ((hdψ i).pow 2).integrable_of_hasCompactSupport (hcs_sq' (hcdψ i))
  have int2 : ∀ i, Integrable (fun q => 2 * V i q * ψ q * fderiv ℝ ψ q (e i)) μ := fun i =>
    (((continuous_const.mul (hV i).continuous).mul cont_ψ).mul (hdψ i)).integrable_of_hasCompactSupport
      (hcdψ i).mul_left
  have int3 : ∀ i, Integrable (fun q => V i q ^ 2 * ψ q ^ 2) μ := fun i =>
    (((hV i).continuous.pow 2).mul (cont_ψ.pow 2)).integrable_of_hasCompactSupport hψ2.mul_left
  have int4 : ∀ i, Integrable (fun q => fderiv ℝ (V i) q (e i) * ψ q ^ 2) μ := fun i =>
    ((contDiff_fderiv_apply' (hV i) _).mul (cont_ψ.pow 2)).integrable_of_hasCompactSupport
      hψ2.mul_left
  have comp : ∀ i, ∫ q, (fderiv ℝ (V i) q (e i) - V i q ^ 2) * ψ q ^ 2 ∂μ
      ≤ ∫ q, fderiv ℝ ψ q (e i) ^ 2 ∂μ := by
    intro i
    have h0 : 0 ≤ ∫ q, (fderiv ℝ ψ q (e i) + V i q * ψ q) ^ 2 ∂μ :=
      integral_nonneg fun q => by positivity
    have hexp : ∫ q, (fderiv ℝ ψ q (e i) + V i q * ψ q) ^ 2 ∂μ
        = ∫ q, fderiv ℝ ψ q (e i) ^ 2 ∂μ + ∫ q, 2 * V i q * ψ q * fderiv ℝ ψ q (e i) ∂μ
          + ∫ q, V i q ^ 2 * ψ q ^ 2 ∂μ := by
      have i12 : Integrable (fun q => fderiv ℝ ψ q (e i) ^ 2
          + 2 * V i q * ψ q * fderiv ℝ ψ q (e i)) μ := (int1 i).add (int2 i)
      have hcong : ∫ q, (fderiv ℝ ψ q (e i) + V i q * ψ q) ^ 2 ∂μ
          = ∫ q, (fderiv ℝ ψ q (e i) ^ 2 + 2 * V i q * ψ q * fderiv ℝ ψ q (e i))
            + V i q ^ 2 * ψ q ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
      rw [hcong, integral_add i12 (int3 i), integral_add (int1 i) (int2 i)]
    have hsplit : ∫ q, (fderiv ℝ (V i) q (e i) - V i q ^ 2) * ψ q ^ 2 ∂μ
        = ∫ q, fderiv ℝ (V i) q (e i) * ψ q ^ 2 ∂μ - ∫ q, V i q ^ 2 * ψ q ^ 2 ∂μ := by
      rw [← integral_sub (int4 i) (int3 i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
    rw [hsplit]
    have hibp := ibp' (μ := μ) (hV i) hψ hc (e i)
    linarith
  have hDc : Continuous fun q => ‖r q‖ ^ 2 + ε := (r.continuous.norm.pow 2).add continuous_const
  have hne : ∀ q, ‖r q‖ ^ 2 + ε ≠ 0 := fun q => by positivity
  have hsumint : ∀ i ∈ Finset.univ,
      Integrable (fun q => (fderiv ℝ (V i) q (e i) - V i q ^ 2) * ψ q ^ 2) μ := fun i _ =>
    ((int4 i).sub (int3 i)).congr (Filter.Eventually.of_forall fun q => by simp only [Pi.sub_apply]; ring)
  have lhsint : Integrable (fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψ q ^ 2) μ := by
    have hc1 : Continuous fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) :=
      continuous_const.div (continuous_const.mul hDc) fun q => mul_ne_zero (by positivity) (hne q)
    exact (hc1.mul (cont_ψ.pow 2)).integrable_of_hasCompactSupport hψ2.mul_left
  calc ∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψ q ^ 2 ∂μ
      ≤ ∫ q, ∑ i, (fderiv ℝ (V i) q (e i) - V i q ^ 2) * ψ q ^ 2 ∂μ := by
        refine integral_mono lhsint (integrable_finsetSum _ hsumint) fun q => ?_
        simp only; rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (pointwise' e r hGn hε hG hg0 hg q) (sq_nonneg _)
    _ = ∑ i, ∫ q, (fderiv ℝ (V i) q (e i) - V i q ^ 2) * ψ q ^ 2 ∂μ := integral_finsetSum _ hsumint
    _ ≤ ∑ i, ∫ q, fderiv ℝ ψ q (e i) ^ 2 ∂μ := Finset.sum_le_sum fun i _ => comp i

/-- **Lemma 6.5 (`lem:hardy`), complex `C¹_c(E, ℂ)`, regularized (`ε > 0`)**:
splits `ψ = Re(ψ) + i Im(ψ)` and sums the real Hardy inequality. -/
theorem hardy_field_complex_eps {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn ε : ℝ}
    (hGn : 0 < Gn) (hε : 0 < ε)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn)
    {ψ : E → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2 ∂μ
      ≤ ∑ i, ∫ q, ‖fderiv ℝ ψ q (e i)‖ ^ 2 ∂μ := by
  let ψRe : E → ℝ := fun q => Complex.reCLM (ψ q)
  let ψIm : E → ℝ := fun q => Complex.imCLM (ψ q)
  have hRe_cd : ContDiff ℝ 1 ψRe := Complex.reCLM.contDiff.comp hψ
  have hIm_cd : ContDiff ℝ 1 ψIm := Complex.imCLM.contDiff.comp hψ
  have hRe_cs : HasCompactSupport ψRe := hc.comp_left (map_zero Complex.reCLM)
  have hIm_cs : HasCompactSupport ψIm := hc.comp_left (map_zero Complex.imCLM)
  have hRe := hardy_field_real_eps (μ := μ) e r hGn hε hG hg0 hg hRe_cd hRe_cs
  have hIm := hardy_field_real_eps (μ := μ) e r hGn hε hG hg0 hg hIm_cd hIm_cs
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hdf_Re : ∀ q i, fderiv ℝ ψRe q (e i) = Complex.reCLM (fderiv ℝ ψ q (e i)) := by
    intro q i
    have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.differentiable (by norm_num) q).hasFDerivAt
    have hcomp := (Complex.reCLM.hasFDerivAt.comp q hd).fderiv
    change fderiv ℝ (Complex.reCLM ∘ ψ) q (e i) = _
    rw [hcomp]; rfl
  have hdf_Im : ∀ q i, fderiv ℝ ψIm q (e i) = Complex.imCLM (fderiv ℝ ψ q (e i)) := by
    intro q i
    have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.differentiable (by norm_num) q).hasFDerivAt
    have hcomp := (Complex.imCLM.hasFDerivAt.comp q hd).fderiv
    change fderiv ℝ (Complex.imCLM ∘ ψ) q (e i) = _
    rw [hcomp]; rfl
  have hDc : Continuous fun q => ‖r q‖ ^ 2 + ε := (r.continuous.norm.pow 2).add continuous_const
  have hw_cont : Continuous fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) :=
    continuous_const.div (continuous_const.mul hDc) fun q => mul_ne_zero (by positivity) (by positivity)
  have hint_Re : Integrable (fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψRe q ^ 2) μ :=
    (hw_cont.mul (hRe_cd.continuous.pow 2)).integrable_of_hasCompactSupport (hcs_sq' hRe_cs).mul_left
  have hint_Im : Integrable (fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψIm q ^ 2) μ :=
    (hw_cont.mul (hIm_cd.continuous.pow 2)).integrable_of_hasCompactSupport (hcs_sq' hIm_cs).mul_left
  have hlhs : ∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2 ∂μ
      = (∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψRe q ^ 2 ∂μ)
        + (∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ψIm q ^ 2 ∂μ) := by
    rw [← integral_add hint_Re hint_Im]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only; rw [hnorm_sq (ψ q)]; ring
  have hd_int_Re : ∀ i, Integrable (fun q => fderiv ℝ ψRe q (e i) ^ 2) μ := fun i =>
    ((contDiff_fderiv_apply' hRe_cd (e i)).pow 2).integrable_of_hasCompactSupport
      (hcs_sq' (HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ => L (e i)) (hRe_cs.fderiv (𝕜 := ℝ)) (by simp)))
  have hd_int_Im : ∀ i, Integrable (fun q => fderiv ℝ ψIm q (e i) ^ 2) μ := fun i =>
    ((contDiff_fderiv_apply' hIm_cd (e i)).pow 2).integrable_of_hasCompactSupport
      (hcs_sq' (HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ => L (e i)) (hIm_cs.fderiv (𝕜 := ℝ)) (by simp)))
  have hrhs : ∑ i, ∫ q, ‖fderiv ℝ ψ q (e i)‖ ^ 2 ∂μ
      = (∑ i, ∫ q, fderiv ℝ ψRe q (e i) ^ 2 ∂μ) + (∑ i, ∫ q, fderiv ℝ ψIm q (e i) ^ 2 ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (hd_int_Re i) (hd_int_Im i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only; rw [hnorm_sq (fderiv ℝ ψ q (e i)), hdf_Re, hdf_Im]
  linarith

/-- Pointwise `δ`-weighted triangle inequality `‖u + v‖² ≤ (1 + δ) ‖u‖² + (1 + δ⁻¹) ‖v‖²`. -/
private lemma norm_add_sq_le_eps {α : Type*} [NormedAddCommGroup α] (u v : α) {δ : ℝ} (hδ : 0 < δ) :
    ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have h2 : 0 ≤ (√δ * ‖u‖ - (√δ)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
  have hsq : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hne : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  have hcross : 2 * ‖u‖ * ‖v‖ ≤ δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 := by
    have hmul : (√δ * ‖u‖ - (√δ)⁻¹ * ‖v‖) ^ 2 = δ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + δ⁻¹ * ‖v‖ ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, inv_pow, hsq]
      have : 2 * (√δ * ‖u‖) * ((√δ)⁻¹ * ‖v‖) = 2 * ‖u‖ * ‖v‖ := by field_simp
      linarith
    linarith
  nlinarith

/-- **Lemma 6.5 (`lem:hardy`), form-domain extension for `ε > 0`**:
For any `ψ : E → ℂ` and directional weak derivatives `dψ : Fin n → E → ℂ` in `L²(μ)`
approximated in directional `H¹_S` graph norm by a sequence `ψ_k ∈ C¹_c(E, ℂ)`, the regularized
Hardy inequality holds for `(ψ, dψ)`. -/
theorem hardy_field_of_approx_eps {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn ε : ℝ}
    (hGn : 0 < Gn) (hε : 0 < ε)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn)
    {ψ : E → ℂ} {dψ : Fin n → E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ μ)
    (hψ_int : Integrable (fun q => ‖ψ q‖ ^ 2) μ)
    (hdψ_meas : ∀ i, AEStronglyMeasurable (dψ i) μ)
    (hdψ_int : ∀ i, Integrable (fun q => ‖dψ i q‖ ^ 2) μ)
    (ψk : ℕ → E → ℂ)
    (hψk_cd : ∀ k, ContDiff ℝ 1 (ψk k))
    (hψk_cs : ∀ k, HasCompactSupport (ψk k))
    (hψk_L2 : Tendsto (fun k => ∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) atTop (nhds 0))
    (hψk_grad : ∀ i, Tendsto (fun k => ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) atTop (nhds 0)) :
    ∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2 ∂μ
      ≤ ∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ := by
  set w : E → ℝ := fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε))
  set M : ℝ := g ^ 2 / (4 * Gn * ε)
  have hM_nn : 0 ≤ M := by simp only [M]; positivity
  have hw_nn : ∀ q, 0 ≤ w q := fun q => by simp only [w]; positivity
  have hw_le : ∀ q, w q ≤ M := fun q => by
    simp only [w, M]
    exact div_le_div_of_nonneg_left (sq_nonneg g) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖r q‖]) (by positivity))
  have hw_cont : Continuous w :=
    continuous_const.div (continuous_const.mul ((r.continuous.norm.pow 2).add continuous_const))
      fun q => mul_ne_zero (by positivity) (by positivity)
  have hw_int : Integrable (fun q => w q * ‖ψ q‖ ^ 2) μ := by
    refine Integrable.mono' (hψ_int.const_mul M)
      (hw_cont.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn q) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hw_le q) (sq_nonneg _)
  -- Prove `∫ w ‖ψ‖² ≤ (1 + δ)² ∑ i ∫ ‖dψ i‖²` for every `δ > 0`, then let `δ ↓ 0`.
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      ∫ q, w q * ‖ψ q‖ ^ 2 ∂μ ≤ (1 + δ) ^ 2 * ∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ := by
    intro δ hδ
    have hstep : ∀ k : ℕ,
        ∫ q, w q * ‖ψ q‖ ^ 2 ∂μ
          ≤ (1 + δ) ^ 2 * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
            + (1 + δ) * (1 + δ⁻¹) * (∑ i, ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ)
            + (1 + δ⁻¹) * M * (∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) := by
      intro k
      have hψk_int : Integrable (fun q => ‖ψk k q‖ ^ 2) μ :=
        (continuous_norm_sq' (hψk_cd k).continuous).integrable_of_hasCompactSupport
          (hcs_norm_sq' (hψk_cs k))
      have hw_ψk_int : Integrable (fun q => w q * ‖ψk k q‖ ^ 2) μ :=
        (hw_cont.mul (continuous_norm_sq' (hψk_cd k).continuous)).integrable_of_hasCompactSupport
          ((hcs_norm_sq' (hψk_cs k)).mul_left)
      have hdiff_int : Integrable (fun q => ‖ψk k q - ψ q‖ ^ 2) μ := by
        refine Integrable.mono' ((hψk_int.const_mul 2).add (hψ_int.const_mul 2))
          ((((hψk_cd k).continuous.aestronglyMeasurable.sub hψ_meas).norm).pow 2) ?_
        exact Filter.Eventually.of_forall fun q => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h := norm_add_sq_le_eps (ψk k q) (-ψ q) one_pos
          simp only [Pi.add_apply, sub_eq_add_neg, norm_neg, inv_one] at h ⊢
          linarith
      -- Bound `∫ w ‖ψ‖² ≤ (1 + δ) ∫ w ‖ψk k‖² + (1 + δ⁻¹) M ∫ ‖ψk k - ψ‖²`.
      have hLHS : ∫ q, w q * ‖ψ q‖ ^ 2 ∂μ
          ≤ (1 + δ) * (∫ q, w q * ‖ψk k q‖ ^ 2 ∂μ)
            + (1 + δ⁻¹) * M * (∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) := by
        have hrhs_int : Integrable (fun q => (1 + δ) * (w q * ‖ψk k q‖ ^ 2)
            + (1 + δ⁻¹) * M * ‖ψk k q - ψ q‖ ^ 2) μ :=
          (hw_ψk_int.const_mul (1 + δ)).add (hdiff_int.const_mul ((1 + δ⁻¹) * M))
        calc ∫ q, w q * ‖ψ q‖ ^ 2 ∂μ
            ≤ ∫ q, ((1 + δ) * (w q * ‖ψk k q‖ ^ 2)
                + (1 + δ⁻¹) * M * ‖ψk k q - ψ q‖ ^ 2) ∂μ := by
              refine integral_mono hw_int hrhs_int fun q => ?_
              have htri := norm_add_sq_le_eps (ψk k q) (ψ q - ψk k q) hδ
              rw [add_sub_cancel, norm_sub_rev] at htri
              have h1 := mul_le_mul_of_nonneg_left htri (hw_nn q)
              have h2 : w q * ((1 + δ⁻¹) * ‖ψk k q - ψ q‖ ^ 2)
                  ≤ M * ((1 + δ⁻¹) * ‖ψk k q - ψ q‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (hw_le q) (by positivity)
              linarith
          _ = (1 + δ) * (∫ q, w q * ‖ψk k q‖ ^ 2 ∂μ)
              + (1 + δ⁻¹) * M * (∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) := by
              rw [integral_add (hw_ψk_int.const_mul _) (hdiff_int.const_mul _),
                integral_const_mul, integral_const_mul]
      -- Bound each gradient component `∫ ‖∂_i ψk k‖² ≤ (1 + δ) ∫ ‖dψ i‖² + (1 + δ⁻¹) ∫ ‖∂_i ψk k - dψ i‖²`.
      have hgrad_comp : ∀ i : Fin n,
          ∫ q, ‖fderiv ℝ (ψk k) q (e i)‖ ^ 2 ∂μ
            ≤ (1 + δ) * (∫ q, ‖dψ i q‖ ^ 2 ∂μ)
              + (1 + δ⁻¹) * (∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) := by
        intro i
        have hd_cont : Continuous fun q => fderiv ℝ (ψk k) q (e i) :=
          ((hψk_cd k).continuous_fderiv (by norm_num)).clm_apply continuous_const
        have hd_cs : HasCompactSupport fun q => fderiv ℝ (ψk k) q (e i) :=
          HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℂ => L (e i))
            ((hψk_cs k).fderiv (𝕜 := ℝ)) (by simp)
        have hd_ψk_int : Integrable (fun q => ‖fderiv ℝ (ψk k) q (e i)‖ ^ 2) μ :=
          (continuous_norm_sq' hd_cont).integrable_of_hasCompactSupport (hcs_norm_sq' hd_cs)
        have hgd_int : Integrable (fun q => ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2) μ := by
          refine Integrable.mono' ((hd_ψk_int.const_mul 2).add ((hdψ_int i).const_mul 2))
            (((hd_cont.aestronglyMeasurable.sub (hdψ_meas i)).norm).pow 2) ?_
          exact Filter.Eventually.of_forall fun q => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h := norm_add_sq_le_eps (fderiv ℝ (ψk k) q (e i)) (-dψ i q) one_pos
            simp only [Pi.add_apply, sub_eq_add_neg, norm_neg, inv_one] at h ⊢
            linarith
        calc ∫ q, ‖fderiv ℝ (ψk k) q (e i)‖ ^ 2 ∂μ
            ≤ ∫ q, ((1 + δ) * ‖dψ i q‖ ^ 2
                + (1 + δ⁻¹) * ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2) ∂μ := by
              refine integral_mono hd_ψk_int
                (((hdψ_int i).const_mul (1 + δ)).add (hgd_int.const_mul (1 + δ⁻¹))) fun q => ?_
              have htri := norm_add_sq_le_eps (dψ i q) (fderiv ℝ (ψk k) q (e i) - dψ i q) hδ
              rwa [add_sub_cancel] at htri
          _ = (1 + δ) * (∫ q, ‖dψ i q‖ ^ 2 ∂μ)
              + (1 + δ⁻¹) * (∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) := by
              rw [integral_add ((hdψ_int i).const_mul _) (hgd_int.const_mul _),
                integral_const_mul, integral_const_mul]
      have hhardy_k := hardy_field_complex_eps (μ := μ) e r hGn hε hG hg0 hg (hψk_cd k) (hψk_cs k)
      have hsum_grad : ∑ i, ∫ q, ‖fderiv ℝ (ψk k) q (e i)‖ ^ 2 ∂μ
          ≤ (1 + δ) * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
            + (1 + δ⁻¹) * (∑ i, ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hgrad_comp i
      have h1 : (1 + δ) * (∫ q, w q * ‖ψk k q‖ ^ 2 ∂μ)
          ≤ (1 + δ) * ((1 + δ) * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
            + (1 + δ⁻¹) * (∑ i, ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left (le_trans hhardy_k hsum_grad) (by linarith)
      linarith
    -- Pass to the limit `k → ∞`!
    have hgrad_sum_tend : Tendsto
        (fun k => ∑ i : Fin n, ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) atTop (nhds 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hψk_grad i
      rw [Finset.sum_const_zero] at h
      exact h
    have hrhs_tend : Tendsto (fun k =>
        (1 + δ) ^ 2 * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
          + (1 + δ) * (1 + δ⁻¹) * (∑ i, ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ)
          + (1 + δ⁻¹) * M * (∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ))
        atTop (nhds ((1 + δ) ^ 2 * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ))) := by
      have h1 := hgrad_sum_tend.const_mul ((1 + δ) * (1 + δ⁻¹))
      have h2 := hψk_L2.const_mul ((1 + δ⁻¹) * M)
      have h3 := (tendsto_const_nhds (x := (1 + δ) ^ 2 * (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)).add h1).add h2
      rw [mul_zero, mul_zero, add_zero, add_zero] at h3
      exact h3
    exact ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall hstep)
  -- Let `δ ↓ 0` along `δ_m = 1 / (m + 1)`.
  have htend_delta : Tendsto (fun m : ℕ =>
      (1 + 1 / ((m : ℝ) + 1)) ^ 2 * ∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
      atTop (nhds (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).add h0).pow 2).mul_const (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ)
    rw [add_zero, one_pow, one_mul] at h1
    exact h1
  exact ge_of_tendsto htend_delta (Filter.Eventually.of_forall fun m => hfor_delta _ (by positivity))

/-- Pointwise monotone convergence identity as `ε = 1 / (m + 1) ↓ 0` in `ENNReal`. -/
private lemma iSup_ofReal_div_add_inv_nat {c u a : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (ha : 0 ≤ a) :
    (⨆ m : ℕ, ENNReal.ofReal (c / (u + 1 / ((m : ℝ) + 1)) * a))
      = ENNReal.ofReal c * (ENNReal.ofReal u)⁻¹ * ENNReal.ofReal a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hu0 : u = 0
    · subst hu0
      have htop : ENNReal.ofReal c * (ENNReal.ofReal 0)⁻¹ * ENNReal.ofReal a = ⊤ := by
        simp only [ENNReal.ofReal_zero, ENNReal.inv_zero]
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne',
          ENNReal.top_mul (ENNReal.ofReal_pos.2 ha_pos).ne']
      rw [htop, eq_top_iff]
      refine le_of_forall_lt fun b hb => ?_
      rcases ENNReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hr_nn, hbr, _⟩
      -- Pick `m` with `c * (m + 1) * a > r`.
      rcases exists_nat_gt (r / (c * a)) with ⟨m, hm⟩
      refine lt_of_lt_of_le hbr (le_trans ?_ (le_iSup (fun k : ℕ =>
        ENNReal.ofReal (c / (0 + 1 / ((k : ℝ) + 1)) * a)) m))
      apply ENNReal.ofReal_le_ofReal
      have hEq : c / (0 + 1 / ((m : ℝ) + 1)) * a = c * a * ((m : ℝ) + 1) := by
        rw [zero_add]; field_simp
      rw [hEq]
      rw [div_lt_iff₀ (mul_pos hc ha_pos)] at hm
      nlinarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hrhs : ENNReal.ofReal c * (ENNReal.ofReal u)⁻¹ * ENNReal.ofReal a
          = ENNReal.ofReal (c / u * a) := by
        rw [← ENNReal.ofReal_inv_of_pos hu_pos, ← ENNReal.ofReal_mul hc.le,
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      rw [hrhs]
      apply le_antisymm
      · refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
        apply mul_le_mul_of_nonneg_right _ ha
        exact div_le_div_of_nonneg_left hc.le hu_pos (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      · have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (c / (u + 1 / ((m : ℝ) + 1)) * a))
            atTop (nhds (ENNReal.ofReal (c / u * a))) := by
          apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hden : Tendsto (fun m : ℕ => u + 1 / ((m : ℝ) + 1)) atTop (nhds u) := by
            have h := tendsto_const_nhds (x := u).add h0
            rwa [add_zero] at h
          exact (tendsto_const_nhds.div hden hu_pos.ne').mul_const a
        exact le_of_tendsto' htend fun m => le_iSup (fun k : ℕ =>
          ENNReal.ofReal (c / (u + 1 / ((k : ℝ) + 1)) * a)) m

/-- **Lemma 6.5 (`lem:hardy`), full unregularized (`ε = 0`) form-domain Hardy inequality**:
For any `(ψ, dψ)` approximated in directional `H¹_S` graph norm by `C¹_c(E, ℂ)` functions,
`∫⁻ q, (g² / (4 Gn ‖r q‖²)) ‖ψ q‖² ∂μ ≤ ∑_i ∫ ‖dψ_i‖² ∂μ` (allowing `+∞` on `ker r`). -/
theorem hardy_field_of_approx_lintegral {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn : ℝ}
    (hGn : 0 < Gn)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn)
    {ψ : E → ℂ} {dψ : Fin n → E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ μ)
    (hψ_int : Integrable (fun q => ‖ψ q‖ ^ 2) μ)
    (hdψ_meas : ∀ i, AEStronglyMeasurable (dψ i) μ)
    (hdψ_int : ∀ i, Integrable (fun q => ‖dψ i q‖ ^ 2) μ)
    (ψk : ℕ → E → ℂ)
    (hψk_cd : ∀ k, ContDiff ℝ 1 (ψk k))
    (hψk_cs : ∀ k, HasCompactSupport (ψk k))
    (hψk_L2 : Tendsto (fun k => ∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) atTop (nhds 0))
    (hψk_grad : ∀ i, Tendsto (fun k => ∫ q, ‖fderiv ℝ (ψk k) q (e i) - dψ i q‖ ^ 2 ∂μ) atTop (nhds 0)) :
    ∫⁻ q, ENNReal.ofReal (g ^ 2 / (4 * Gn)) * (ENNReal.ofReal (‖r q‖ ^ 2))⁻¹
        * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (∑ i, ∫ q, ‖dψ i q‖ ^ 2 ∂μ) := by
  let f : ℕ → E → ENNReal := fun m q =>
    ENNReal.ofReal (g ^ 2 / (4 * Gn) / (‖r q‖ ^ 2 + 1 / ((m : ℝ) + 1)) * ‖ψ q‖ ^ 2)
  have hpt : (fun q => ENNReal.ofReal (g ^ 2 / (4 * Gn)) * (ENNReal.ofReal (‖r q‖ ^ 2))⁻¹
        * ENNReal.ofReal (‖ψ q‖ ^ 2))
      = fun q => ⨆ m : ℕ, f m q := by
    funext q
    exact (iSup_ofReal_div_add_inv_nat (by positivity) (sq_nonneg _) (sq_nonneg _)).symm
  rw [hpt]
  have hmeas : ∀ m : ℕ, AEMeasurable (f m) μ := fun m => by
    have hwc : Continuous fun q => g ^ 2 / (4 * Gn) / (‖r q‖ ^ 2 + 1 / ((m : ℝ) + 1)) :=
      continuous_const.div ((r.continuous.norm.pow 2).add continuous_const) fun q => by positivity
    exact (hwc.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ q ∂μ, Monotone fun m => f m q := Filter.Eventually.of_forall fun q m1 m2 h12 => by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h12' : (m1 : ℝ) + 1 ≤ (m2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h12 1
    have hinv : (1 : ℝ) / ((m2 : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h12'
    linarith
  rw [MeasureTheory.lintegral_iSup' hmeas hmono]
  refine iSup_le fun m => ?_
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by simp only [ε]; positivity
  have hw_cont : Continuous fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) :=
    continuous_const.div (continuous_const.mul ((r.continuous.norm.pow 2).add continuous_const))
      fun q => mul_ne_zero (by positivity) (by positivity)
  have hint_m : Integrable (fun q => g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2) μ := by
    refine Integrable.mono' (hψ_int.const_mul (g ^ 2 / (4 * Gn * ε)))
      (hw_cont.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact div_le_div_of_nonneg_left (sq_nonneg g) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖r q‖]) (by positivity))
  have hlint_eq : ∫⁻ q, f m q ∂μ
      = ENNReal.ofReal (∫ q, g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2 ∂μ) := by
    have hf_eq : f m = fun q => ENNReal.ofReal (g ^ 2 / (4 * Gn * (‖r q‖ ^ 2 + ε)) * ‖ψ q‖ ^ 2) := by
      funext q; simp only [f, ε, div_div]
    rw [hf_eq]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_m
      (Filter.Eventually.of_forall fun q => by positivity)).symm
  rw [hlint_eq]
  apply ENNReal.ofReal_le_ofReal
  exact hardy_field_of_approx_eps e r hGn hε hG hg0 hg hψ_meas hψ_int hdψ_meas hdψ_int
    ψk hψk_cd hψk_cs hψk_L2 hψk_grad

/-- **Lemma 6.5 (`lem:hardy`), complex `C¹_c(E, ℂ)` with `ε = 0` (`lintegral`)**:
direct corollary taking the constant approximating sequence `ψk := fun _ => ψ`. -/
theorem hardy_field_complex_lintegral {n : ℕ} (e : Fin n → E) (r : E →L[ℝ] F) {Gn : ℝ}
    (hGn : 0 < Gn)
    (hG : ∀ y : F, ∑ i, ⟪r (e i), y⟫_ℝ ^ 2 ≤ Gn * ‖y‖ ^ 2)
    {g : ℝ} (hg0 : 0 < g) (hg : g = ∑ i, ‖r (e i)‖ ^ 2 - 2 * Gn)
    {ψ : E → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫⁻ q, ENNReal.ofReal (g ^ 2 / (4 * Gn)) * (ENNReal.ofReal (‖r q‖ ^ 2))⁻¹
        * ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (∑ i, ∫ q, ‖fderiv ℝ ψ q (e i)‖ ^ 2 ∂μ) := by
  have hψ_int : Integrable (fun q => ‖ψ q‖ ^ 2) μ :=
    (continuous_norm_sq' hψ.continuous).integrable_of_hasCompactSupport (hcs_norm_sq' hc)
  have hd_cont : ∀ i, Continuous fun q => fderiv ℝ ψ q (e i) := fun i =>
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd_cs : ∀ i, HasCompactSupport fun q => fderiv ℝ ψ q (e i) := fun i =>
    HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℂ => L (e i)) (hc.fderiv (𝕜 := ℝ)) (by simp)
  have hd_int : ∀ i, Integrable (fun q => ‖fderiv ℝ ψ q (e i)‖ ^ 2) μ := fun i =>
    (continuous_norm_sq' (hd_cont i)).integrable_of_hasCompactSupport (hcs_norm_sq' (hd_cs i))
  exact hardy_field_of_approx_lintegral e r hGn hG hg0 hg
    hψ.continuous.aestronglyMeasurable hψ_int
    (fun i => (hd_cont i).aestronglyMeasurable) hd_int
    (fun _ => ψ) (fun _ => hψ) (fun _ => hc)
    (by simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]; exact tendsto_const_nhds)
    (fun i => by simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]; exact tendsto_const_nhds)

end HardyExt

end PauliFierzUV.PaperI
