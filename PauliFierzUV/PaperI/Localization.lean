import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.IMS.Localization

/-!
# Paper I, Lemma 8.2 (`lem:IMS`): Continuous IMS Localization in Box `𝒞_e`

Paper I is arXiv:2610.34122. This module formalizes Lemma 8.2 (`lem:IMS`) on top of
`Foundations.Analysis.Cutoffs` (`imsWindow`) and `Foundations.Analysis.IMS.Localization`:
1. The scaled tensor-product smooth window
   `imsWindowScaled d n_e x := n_e^(-d/2) ∏_{i : Fin d} imsWindow (x i / n_e)`,
   with `ContDiff ℝ ∞`, compact support inside `openCubeD 0 n_e` (so `𝒞_e = (-n_e/2, n_e/2)³`
   for `d = 3`), `∫ J² = 1`, and `∫ |∇ J|² ≤ 2 d π² / n_e²` (hence `≤ 6 π² / n_e²` for `d = 3`).
2. Scalar magnetic continuous IMS bound with `imsWindowScaled 3 n_e` (`paperI_lemma_8_2_ims_magnetic`).
3. General Hilbert-space-valued (Fock-space-ready) continuous IMS localization identity and
   ground-state energy lower bound (`paperI_lemma_8_2_ims_hilbert_eq`,
   `paperI_lemma_8_2_ims_hilbert_lower_bound`, `paperI_lemma_8_2_ims_sInf`), yielding
   `E_0(H^(λ)) ≥ inf σ(h^∞_{n_e}) - 3 π² λ / n_e²`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS

namespace PauliFierzUV.PaperI

/-! ### Part 1: Scaled tensor-product IMS window `J(x) = n_e^(-d/2) ∏_i j(x_i / n_e)` -/

section ScaledIMSWindow

/-- Scaled `d`-dimensional tensor-product IMS window
`J(x) := n_e^(-d/2) ∏_{i : Fin d} imsWindow (x i / n_e)`. -/
noncomputable def imsWindowScaled (d : ℕ) (n_e : ℝ) (x : Vec d) : ℝ :=
  n_e ^ (-(d : ℝ) / 2) * ∏ i : Fin d, imsWindow (x i / n_e)

lemma contDiff_imsWindowScaled (d : ℕ) (n_e : ℝ) :
    ContDiff ℝ ∞ (imsWindowScaled d n_e) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ∞ (fun x : Vec d => ∏ i ∈ s, imsWindow (x i / n_e)) := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using contDiff_const) fun a t hat ih => ?_
    have hstep : (fun x : Vec d => ∏ i ∈ insert a t, imsWindow (x i / n_e))
        = fun x => imsWindow (x a / n_e) * ∏ i ∈ t, imsWindow (x i / n_e) := by
      funext x; exact Finset.prod_insert hat
    rw [hstep]
    have ha : ContDiff ℝ ∞ (fun x : Vec d => imsWindow (x a / n_e)) := by
      have heq : (fun x : Vec d => imsWindow (x a / n_e))
          = imsWindow ∘ fun x : Vec d => (EuclideanSpace.proj (𝕜 := ℝ) a x) / n_e := rfl
      rw [heq]
      exact contDiff_imsWindow.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.div_const n_e)
    exact ha.mul ih
  exact contDiff_const.mul (hprod Finset.univ)

lemma imsWindowScaled_nonneg (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) (x : Vec d) :
    0 ≤ imsWindowScaled d n_e x :=
  mul_nonneg (Real.rpow_nonneg hn.le _) (Finset.prod_nonneg fun _ _ => imsWindow_nonneg _)

lemma tsupport_imsWindowScaled_subset (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) :
    tsupport (imsWindowScaled d n_e) ⊆ openCubeD (0 : Vec d) n_e := by
  have hsub : tsupport (imsWindowScaled d n_e)
      ⊆ closedBox (fun _ : Fin d => -(9 / 20 : ℝ) * n_e) (fun _ => (9 / 20 : ℝ) * n_e) := by
    refine closure_minimal ?_ (isClosed_closedBox _ _)
    intro x hx i
    by_contra hnot
    apply hx
    have h0 : imsWindow (x i / n_e) = 0 := by
      have hnot_mem : x i / n_e ∉ tsupport imsWindow := by
        intro hm
        have hIcc := tsupport_imsWindow_subset_Icc hm
        apply hnot
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ hn).1 hIcc.1; linarith
        · have := (div_le_iff₀ hn).1 hIcc.2; linarith
      exact image_eq_zero_of_notMem_tsupport hnot_mem
    have hprod0 : ∏ j : Fin d, imsWindow (x j / n_e) = 0 :=
      Finset.prod_eq_zero (f := fun j => imsWindow (x j / n_e)) (Finset.mem_univ i) h0
    simp [imsWindowScaled, hprod0]
  refine hsub.trans fun x hx i => ?_
  have hi := hx i
  change x i ∈ Set.Ioo ((0 : Vec d) i - n_e / 2) ((0 : Vec d) i + n_e / 2)
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

lemma tsupport_imsWindowScaled_translate_subset (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) (y : Vec d) :
    tsupport (fun x => imsWindowScaled d n_e (x - y)) ⊆ openCubeD y n_e := by
  have hsub : tsupport (fun x => imsWindowScaled d n_e (x - y))
      ⊆ (fun x : Vec d => x - y) ⁻¹' tsupport (imsWindowScaled d n_e) :=
    tsupport_comp_subset_preimage (imsWindowScaled d n_e) (continuous_id.sub continuous_const)
  refine hsub.trans fun x hx i => ?_
  have hi := tsupport_imsWindowScaled_subset d hn hx i
  change (x - y) i ∈ Set.Ioo ((0 : Vec d) i - n_e / 2) ((0 : Vec d) i + n_e / 2) at hi
  change x i ∈ Set.Ioo (y i - n_e / 2) (y i + n_e / 2)
  simp only [PiLp.sub_apply, PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi ⊢
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

lemma hasCompactSupport_imsWindowScaled (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) :
    HasCompactSupport (imsWindowScaled d n_e) := by
  refine (isCompact_closedBox (fun _ : Fin d => -n_e / 2) (fun _ => n_e / 2)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine (tsupport_imsWindowScaled_subset d hn).trans fun x hx i => ?_
  have hi : x i ∈ Set.Ioo ((0 : Vec d) i - n_e / 2) ((0 : Vec d) i + n_e / 2) := hx i
  simp only [PiLp.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at hi
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Fubini product integral over `Vec d`. -/
private lemma integral_vec_prod (d : ℕ) (g : Fin d → ℝ → ℝ) :
    ∫ x : Vec d, ∏ i : Fin d, g i (x i) = ∏ i : Fin d, ∫ t : ℝ, g i t := by
  have hmp := measurePreserving_vecMeasurableEquivPi d
  have h1 := hmp.integral_comp (vecMeasurableEquivPi d).measurableEmbedding
    (fun p : Fin d → ℝ => ∏ i : Fin d, g i (p i))
  change ∫ x : Vec d, ∏ i : Fin d, g i (vecMeasurableEquivPi d x i) = ∏ i : Fin d, ∫ t : ℝ, g i t
  rw [h1, integral_fintype_prod_volume_eq_prod]

/-- 1D scaling integral `∫ t, f (t / a) = a * ∫ s, f s` for `a > 0`. -/
private lemma integral_comp_div_pos {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ t : ℝ, f (t / a) = a * ∫ s : ℝ, f s := by
  have hfun : (fun t : ℝ => f (t / a)) = fun t : ℝ => f (a⁻¹ • t) := by
    funext t; simp [div_eq_inv_mul, smul_eq_mul]
  rw [hfun, Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℝ) f ha.le]
  simp [Module.finrank_self, smul_eq_mul]

/-- Exact `L²` normalization `∫ J² = 1` for `J = imsWindowScaled d n_e`. -/
theorem integral_imsWindowScaled_sq (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) :
    ∫ x : Vec d, (imsWindowScaled d n_e x) ^ 2 = 1 := by
  have hpt : (fun x : Vec d => (imsWindowScaled d n_e x) ^ 2)
      = fun x => n_e ^ (-(d : ℝ)) * ∏ i : Fin d, (imsWindow (x i / n_e)) ^ 2 := by
    funext x
    unfold imsWindowScaled
    rw [mul_pow, Finset.prod_pow, ← Real.rpow_natCast (n_e ^ (-(d : ℝ) / 2)) 2,
      ← Real.rpow_mul hn.le]
    congr 2; push_cast; ring
  rw [hpt, integral_const_mul, integral_vec_prod d (fun _ t => (imsWindow (t / n_e)) ^ 2)]
  have hcoord : ∫ t : ℝ, (imsWindow (t / n_e)) ^ 2 = n_e := by
    rw [integral_comp_div_pos hn (fun s => (imsWindow s) ^ 2), integral_imsWindow_sq, mul_one]
  rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_natCast n_e d, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]

/-- Exact directional partial derivative of `imsWindowScaled d n_e` along `stdBasis k`. -/
lemma fderiv_imsWindowScaled_stdBasis (d : ℕ) (n_e : ℝ) (x : Vec d) (k : Fin d) :
    fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)
      = n_e ^ (-(d : ℝ) / 2) * (n_e⁻¹ * deriv imsWindow (x k / n_e)) *
          ∏ i ∈ Finset.univ.erase k, imsWindow (x i / n_e) := by
  -- Evaluate `fderiv` along `stdBasis k` via the 1D curve `t ↦ x + t • stdBasis k`.
  have hdiff : HasFDerivAt (imsWindowScaled d n_e) (fderiv ℝ (imsWindowScaled d n_e) x)
      (x + (0 : ℝ) • stdBasis k) := by
    simpa [zero_smul, add_zero] using
      ((contDiff_imsWindowScaled d n_e).differentiable (by simp) x).hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis k)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => imsWindowScaled d n_e (x + t • stdBasis k))
      (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) 0 := by
    change HasDerivAt (imsWindowScaled d n_e ∘ fun t : ℝ => x + t • stdBasis k) _ 0
    exact hdiff.comp_hasDerivAt 0 hcurve
  -- Rewrite the 1D curve so only the `k`-th factor depends on `t`.
  let C : ℝ := n_e ^ (-(d : ℝ) / 2) * ∏ i ∈ Finset.univ.erase k, imsWindow (x i / n_e)
  have hfun : (fun t : ℝ => imsWindowScaled d n_e (x + t • stdBasis k))
      = fun t : ℝ => C * imsWindow ((x k + t) / n_e) := by
    funext t
    unfold imsWindowScaled
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk : (x + t • stdBasis k) k = x k + t := by simp
    have hother : ∏ i ∈ Finset.univ.erase k, imsWindow ((x + t • stdBasis k) i / n_e)
        = ∏ i ∈ Finset.univ.erase k, imsWindow (x i / n_e) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := (Finset.mem_erase.1 hi).1
      simp [hne]
    rw [hk, hother]
    dsimp only [C]; ring
  have h1D : HasDerivAt (fun t : ℝ => C * imsWindow ((x k + t) / n_e))
      (C * (deriv imsWindow (x k / n_e) * n_e⁻¹)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (x k + t) / n_e) (1 / n_e) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x k)).div_const n_e
    have hj : HasDerivAt imsWindow (deriv imsWindow ((x k + 0) / n_e)) ((x k + 0) / n_e) :=
      ((contDiff_imsWindow.differentiable (by simp)) _).hasDerivAt
    have h1 := (hj.comp 0 hlin).const_mul C
    simpa [add_zero, one_div] using h1
  rw [hfun] at hcomp
  have heq := hcomp.unique h1D
  rw [heq]
  dsimp only [C]; ring

/-- Per-coordinate `L²` gradient bound: `∫ (∂_k J)² ≤ 2 π² / n_e²`. -/
theorem integral_fderiv_imsWindowScaled_sq_le (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) (k : Fin d) :
    ∫ x : Vec d, (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) ^ 2
      ≤ 2 * Real.pi ^ 2 / n_e ^ 2 := by
  let g : Fin d → ℝ → ℝ := fun i t =>
    if i = k then (deriv imsWindow (t / n_e)) ^ 2 else (imsWindow (t / n_e)) ^ 2
  have hpt : (fun x : Vec d => (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) ^ 2)
      = fun x => n_e ^ (-(d : ℝ)) * (n_e⁻¹) ^ 2 * ∏ i : Fin d, g i (x i) := by
    funext x
    rw [fderiv_imsWindowScaled_stdBasis d n_e x k,
      ← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ k)]
    have hgk : g k (x k) = (deriv imsWindow (x k / n_e)) ^ 2 := by simp [g]
    have hgo : ∏ i ∈ Finset.univ.erase k, g i (x i)
        = (∏ i ∈ Finset.univ.erase k, imsWindow (x i / n_e)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := (Finset.mem_erase.1 hi).1
      simp [g, hne]
    rw [hgk, hgo, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (n_e ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hn.le]
    have hexp : -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
    rw [hexp]; ring
  rw [hpt, integral_const_mul, integral_vec_prod,
    ← Finset.mul_prod_erase Finset.univ (fun i => ∫ t : ℝ, g i t) (Finset.mem_univ k)]
  have hgk_int : ∫ t : ℝ, g k t = n_e * ∫ s : ℝ, (deriv imsWindow s) ^ 2 := by
    simp only [g, ↓reduceIte]
    exact integral_comp_div_pos hn (fun s => (deriv imsWindow s) ^ 2)
  have hgo_int : ∏ i ∈ Finset.univ.erase k, ∫ t : ℝ, g i t = n_e ^ (d - 1) := by
    have hterm : ∀ i ∈ Finset.univ.erase k, ∫ t : ℝ, g i t = n_e := fun i hi => by
      have hne : i ≠ k := (Finset.mem_erase.1 hi).1
      simp only [g, hne, ↓reduceIte]
      rw [integral_comp_div_pos hn (fun s => (imsWindow s) ^ 2), integral_imsWindow_sq, mul_one]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [hgk_int, hgo_int]
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos k)
  have hpow_d : n_e * n_e ^ (d - 1) = n_e ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd_pos]
  have hcancel : n_e ^ (-(d : ℝ)) * (n_e⁻¹) ^ 2 * (n_e * (∫ s : ℝ, (deriv imsWindow s) ^ 2) * n_e ^ (d - 1))
      = (∫ s : ℝ, (deriv imsWindow s) ^ 2) / n_e ^ 2 := by
    have h1 : n_e * (∫ s : ℝ, (deriv imsWindow s) ^ 2) * n_e ^ (d - 1)
        = (n_e * n_e ^ (d - 1)) * ∫ s : ℝ, (deriv imsWindow s) ^ 2 := by ring
    rw [h1, hpow_d, ← mul_assoc, mul_right_comm (n_e ^ (-(d : ℝ))),
      ← Real.rpow_natCast n_e d, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, one_mul,
      inv_pow, div_eq_inv_mul]
  rw [hcancel]
  exact div_le_div_of_nonneg_right integral_deriv_imsWindow_sq_le (sq_nonneg n_e)

private lemma hasCompactSupport_sq_real {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => f x ^ 2) := by
  have heq : (fun x => f x ^ 2) = fun x => f x * f x := funext fun x => sq (f x)
  rw [heq]
  exact hf.mul_right

/-- Total `L²` gradient bound in dimension `d`: `∫ |∇ J|² ≤ 2 d π² / n_e²`. -/
theorem integral_grad_imsWindowScaled_sq_le (d : ℕ) {n_e : ℝ} (hn : 0 < n_e) :
    ∫ x : Vec d, ∑ k : Fin d, (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) ^ 2
      ≤ 2 * (d : ℝ) * Real.pi ^ 2 / n_e ^ 2 := by
  have hint : ∀ k : Fin d,
      Integrable (fun x : Vec d => (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x : Vec d => fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) :=
      ((contDiff_imsWindowScaled d n_e).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x : Vec d => fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) :=
      ((hasCompactSupport_imsWindowScaled d hn).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis k)) (by simp)
    exact (hcont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real hcs)
  rw [integral_finsetSum _ fun k _ => hint k]
  calc ∑ k : Fin d, ∫ x : Vec d, (fderiv ℝ (imsWindowScaled d n_e) x (stdBasis k)) ^ 2
      ≤ ∑ _k : Fin d, (2 * Real.pi ^ 2 / n_e ^ 2) :=
        Finset.sum_le_sum fun k _ => integral_fderiv_imsWindowScaled_sq_le d hn k
    _ = 2 * (d : ℝ) * Real.pi ^ 2 / n_e ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Paper I, Lemma 8.2 (`lem:IMS`) window bound (`d = 3`)**: `‖∇ J‖² ≤ 6 π² / n_e²`. -/
theorem integral_grad_imsWindowScaled3_sq_le {n_e : ℝ} (hn : 0 < n_e) :
    ∫ x : Vec3, ∑ k : Fin 3, (fderiv ℝ (imsWindowScaled 3 n_e) x (stdBasis k)) ^ 2
      ≤ 6 * Real.pi ^ 2 / n_e ^ 2 := by
  have h := integral_grad_imsWindowScaled_sq_le 3 hn
  norm_num at h ⊢
  linarith

end ScaledIMSWindow

/-! ### Part 2: Scalar magnetic and general Hilbert-space continuous IMS localization (`lem:IMS`) -/

section ContinuousIMS

/-- Shear map `(y, x) ↦ (x - y, x)` on `Vec d × Vec d` used in continuous IMS Fubini steps. -/
private def imsShearEquiv (d : ℕ) : (Vec d × Vec d) ≃ᵐ (Vec d × Vec d) where
  toFun p := (p.2 - p.1, p.2)
  invFun q := (q.2 - q.1, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_snd

private lemma measurePreserving_imsShearEquiv (d : ℕ) :
    MeasurePreserving (imsShearEquiv d) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(imsShearEquiv d).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (imsShearEquiv d).measurable hs,
    ← lintegral_indicator_one hs, ← lintegral_indicator_one ((imsShearEquiv d).measurable hs),
    lintegral_prod_symm _ (measurable_one.indicator ((imsShearEquiv d).measurable hs)).aemeasurable,
    lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hcomp : (fun y => ((imsShearEquiv d) ⁻¹' s).indicator (1 : Vec d × Vec d → ENNReal) (y, x)) =
      fun y => s.indicator (1 : Vec d × Vec d → ENNReal) (x - y, x) := by
    ext y
    by_cases h : (x - y, x) ∈ s
    · rw [Set.indicator_of_mem (show (y, x) ∈ (imsShearEquiv d) ⁻¹' s from h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show (y, x) ∉ (imsShearEquiv d) ⁻¹' s from h), Set.indicator_of_notMem h]
  rw [hcomp]
  exact lintegral_sub_left_eq_self (fun z => s.indicator (1 : Vec d × Vec d → ENNReal) (z, x)) x

/-- Commuting density integral under continuous IMS localization:
for `j ∈ C_c^∞(ℝ^d)` with `∫ j² = 1` and `f ∈ L¹(ℝ^d)`,
`∫_y ∫_x j(x - y)² f(x) dx dy = ∫_x f(x) dx`. -/
theorem ims_continuous_commuting {d : ℕ}
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (hc : HasCompactSupport j)
    (hnorm : ∫ z : Vec d, j z ^ 2 = 1)
    {f : Vec d → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : Vec d × Vec d => j (p.2 - p.1) ^ 2 * f p.2) (volume.prod volume) ∧
    (∫ y : Vec d, ∫ x : Vec d, j (x - y) ^ 2 * f x) = ∫ x : Vec d, f x := by
  have hj2_int : Integrable (fun z : Vec d => j z ^ 2) volume :=
    (hj.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real hc)
  have hprod_int : Integrable (fun p : Vec d × Vec d => j p.1 ^ 2 * f p.2) (volume.prod volume) :=
    hj2_int.mul_prod hf
  have hshear_int : Integrable (fun p : Vec d × Vec d => j (p.2 - p.1) ^ 2 * f p.2)
      (volume.prod volume) := by
    have h := (measurePreserving_imsShearEquiv d).integrable_comp_emb
      (imsShearEquiv d).measurableEmbedding |>.mpr hprod_int
    refine h.congr (Eventually.of_forall fun p => ?_)
    rfl
  refine ⟨hshear_int, ?_⟩
  rw [integral_integral_swap hshear_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_mul_const, integral_sub_left_eq_self (fun z => j z ^ 2) volume x, hnorm, one_mul]

/-- **General Hilbert-space (Fock-space-ready) continuous IMS kinetic identity**:
Let `ℋ` be any complex inner product space (such as bosonic Fock space `ℱ`), `phase : ℂ` a unit
phase (`‖phase‖ = 1`, covering both `phase = 1` for `∇ + i e A` and `phase = -I` for `p + e A`),
`j ∈ C_c^∞(ℝ^d; ℝ)` with `∫ j² = 1`, `ψ ∈ L²(ℝ^d; ℋ)`, and `K : Vec d → Fin d → ℋ` with
each component `K · i ∈ L²(ℝ^d; ℋ)`. Then
`∫_y ∫_x ∑_i ‖j(x - y) K_i(x) + phase * (∂_i j)(x - y) ψ(x)‖² dx dy`
`  = ∫_x ∑_i ‖K_i(x)‖² dx + (∫_z |∇ j(z)|² dz) * ∫_x ‖ψ(x)‖² dx`. -/
theorem paperI_lemma_8_2_ims_hilbert_eq {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {j : Vec d → ℝ} (hj : ContDiff ℝ ∞ j) (hc : HasCompactSupport j)
    (hnorm : ∫ z : Vec d, j z ^ 2 = 1)
    {phase : ℂ} (hphase : ‖phase‖ = 1)
    {ψ : Vec d → ℋ} (hψ : MemLp ψ 2 volume)
    {K : Vec d → Fin d → ℋ} (hK : ∀ i : Fin d, MemLp (fun x => K x i) 2 volume) :
    Integrable (fun p : Vec d × Vec d =>
        ∑ i : Fin d, ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
          (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2) (volume.prod volume) ∧
    (∫ y : Vec d, ∫ x : Vec d,
        ∑ i : Fin d, ‖(j (x - y) : ℂ) • K x i +
          (phase * (fderiv ℝ j (x - y) (stdBasis i) : ℂ)) • ψ x‖ ^ 2) =
      (∫ x : Vec d, ∑ i : Fin d, ‖K x i‖ ^ 2) +
      (∫ z : Vec d, ∑ i : Fin d, (fderiv ℝ j z (stdBasis i)) ^ 2) * (∫ x : Vec d, ‖ψ x‖ ^ 2) := by
  have hψ2_int : Integrable (fun x : Vec d => ‖ψ x‖ ^ 2) volume := hψ.norm.integrable_sq
  have hK2_int : ∀ i : Fin d, Integrable (fun x : Vec d => ‖K x i‖ ^ 2) volume :=
    fun i => (hK i).norm.integrable_sq
  have hKsum_int : Integrable (fun x : Vec d => ∑ i : Fin d, ‖K x i‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => hK2_int i
  have hj2_int : Integrable (fun z : Vec d => j z ^ 2) volume :=
    (hj.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real hc)
  have hdj_cont : ∀ i : Fin d, Continuous (fun z : Vec d => fderiv ℝ j z (stdBasis i)) := fun i =>
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdj_cs : ∀ i : Fin d, HasCompactSupport (fun z : Vec d => fderiv ℝ j z (stdBasis i)) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hdj2_int : ∀ i : Fin d, Integrable (fun z : Vec d => (fderiv ℝ j z (stdBasis i)) ^ 2) volume :=
    fun i => ((hdj_cont i).pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_real (hdj_cs i))
  have hjdj_int : ∀ i : Fin d, Integrable (fun z : Vec d => j z * fderiv ℝ j z (stdBasis i)) volume :=
    fun i => (hj.continuous.mul (hdj_cont i)).integrable_of_hasCompactSupport hc.mul_right
  have hdj_sum_int : Integrable (fun z : Vec d => ∑ i : Fin d, (fderiv ℝ j z (stdBasis i)) ^ 2) volume :=
    integrable_finsetSum _ fun i _ => hdj2_int i
  -- Step 1: Joint integrability on `Vec d × Vec d` via Cauchy–Schwarz bound & `imsShearEquiv`.
  have hsub_c : Continuous (fun p : Vec d × Vec d => p.2 - p.1) := continuous_snd.sub continuous_fst
  have hF_meas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
      ∑ i : Fin d, ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
        (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2) (volume.prod volume) := by
    have heq : (fun p : Vec d × Vec d =>
          ∑ i : Fin d, ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
            (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2) =
        ∑ i : Fin d, fun p : Vec d × Vec d =>
          ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
            (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2 := by
      ext p; simp
    rw [heq]
    refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
    have hj_m : AEStronglyMeasurable (fun p : Vec d × Vec d => (j (p.2 - p.1) : ℂ))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp (hj.continuous.comp hsub_c)).aestronglyMeasurable
    have hdj_m : AEStronglyMeasurable (fun p : Vec d × Vec d =>
        phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) (volume.prod volume) :=
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((hdj_cont i).comp hsub_c))).aestronglyMeasurable
    have hK_m : AEStronglyMeasurable (fun p : Vec d × Vec d => K p.2 i) (volume.prod volume) :=
      (hK i).aestronglyMeasurable.comp_snd
    have hψ_m : AEStronglyMeasurable (fun p : Vec d × Vec d => ψ p.2) (volume.prod volume) :=
      hψ.aestronglyMeasurable.comp_snd
    exact ((hj_m.smul hK_m).add (hdj_m.smul hψ_m)).norm.pow 2
  have hG_int : Integrable (fun p : Vec d × Vec d =>
      2 * (j p.1 ^ 2 * ∑ i : Fin d, ‖K p.2 i‖ ^ 2) +
      2 * ((∑ i : Fin d, (fderiv ℝ j p.1 (stdBasis i)) ^ 2) * ‖ψ p.2‖ ^ 2)) (volume.prod volume) :=
    ((hj2_int.mul_prod hKsum_int).const_mul 2).add ((hdj_sum_int.mul_prod hψ2_int).const_mul 2)
  have hG_shear : Integrable (fun p : Vec d × Vec d =>
      2 * (j (p.2 - p.1) ^ 2 * ∑ i : Fin d, ‖K p.2 i‖ ^ 2) +
      2 * ((∑ i : Fin d, (fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2) * ‖ψ p.2‖ ^ 2))
      (volume.prod volume) := by
    have h := (measurePreserving_imsShearEquiv d).integrable_comp_emb
      (imsShearEquiv d).measurableEmbedding |>.mpr hG_int
    refine h.congr (Eventually.of_forall fun _ => rfl)
  have hF_int : Integrable (fun p : Vec d × Vec d =>
      ∑ i : Fin d, ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
        (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2) (volume.prod volume) := by
    refine hG_shear.mono' hF_meas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt : ∀ i : Fin d,
        ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
          (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2 ≤
        2 * (j (p.2 - p.1) ^ 2 * ‖K p.2 i‖ ^ 2) +
        2 * ((fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2 * ‖ψ p.2‖ ^ 2) := fun i => by
      have htri : ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
            (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ≤
          |j (p.2 - p.1)| * ‖K p.2 i‖ + |fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs, le_rfl]
      have hsq : (|j (p.2 - p.1)| * ‖K p.2 i‖ + |fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖) ^ 2
          ≤ 2 * (|j (p.2 - p.1)| * ‖K p.2 i‖) ^ 2 +
            2 * (|fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖) ^ 2 := by
        nlinarith [sq_nonneg (|j (p.2 - p.1)| * ‖K p.2 i‖ -
          |fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖)]
      calc ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
              (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2
          ≤ (|j (p.2 - p.1)| * ‖K p.2 i‖ + |fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (|j (p.2 - p.1)| * ‖K p.2 i‖) ^ 2 +
            2 * (|fderiv ℝ j (p.2 - p.1) (stdBasis i)| * ‖ψ p.2‖) ^ 2 := hsq
        _ = 2 * (j (p.2 - p.1) ^ 2 * ‖K p.2 i‖ ^ 2) +
            2 * ((fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2 * ‖ψ p.2‖ ^ 2) := by
          simp only [mul_pow, sq_abs]
    calc ∑ i : Fin d, ‖(j (p.2 - p.1) : ℂ) • K p.2 i +
            (phase * (fderiv ℝ j (p.2 - p.1) (stdBasis i) : ℂ)) • ψ p.2‖ ^ 2
        ≤ ∑ i : Fin d, (2 * (j (p.2 - p.1) ^ 2 * ‖K p.2 i‖ ^ 2) +
            2 * ((fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2 * ‖ψ p.2‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * (j (p.2 - p.1) ^ 2 * ∑ i : Fin d, ‖K p.2 i‖ ^ 2) +
          2 * ((∑ i : Fin d, (fderiv ℝ j (p.2 - p.1) (stdBasis i)) ^ 2) * ‖ψ p.2‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_mul]
  -- Step 2: Swap integrals and evaluate the `y`-integral pointwise in `x` using `ims_pointwise_integral`.
  refine ⟨hF_int, ?_⟩
  rw [integral_integral_swap hF_int]
  have hinner : ∀ x : Vec d,
      (∫ y : Vec d, ∑ i : Fin d, ‖(j (x - y) : ℂ) • K x i +
          (phase * (fderiv ℝ j (x - y) (stdBasis i) : ℂ)) • ψ x‖ ^ 2) =
        (∑ i : Fin d, ‖K x i‖ ^ 2) +
        (∫ z : Vec d, ∑ i : Fin d, (fderiv ℝ j z (stdBasis i)) ^ 2) * ‖ψ x‖ ^ 2 := by
    intro x
    rw [integral_sub_left_eq_self (fun z => ∑ i : Fin d, ‖(j z : ℂ) • K x i +
      (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x‖ ^ 2) volume x]
    have hterm_z : ∀ i : Fin d, Integrable (fun z : Vec d =>
        ‖(j z : ℂ) • K x i + (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x‖ ^ 2) volume := fun i => by
      have hcont : Continuous (fun z : Vec d =>
          ‖(j z : ℂ) • K x i + (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x‖ ^ 2) :=
        (((Complex.continuous_ofReal.comp hj.continuous).smul continuous_const).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp (hdj_cont i))).smul
            continuous_const)).norm.pow 2
      have hcs : HasCompactSupport (fun z : Vec d =>
          ‖(j z : ℂ) • K x i + (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x‖ ^ 2) := by
        refine (hc.union (hdj_cs i)).of_isClosed_subset (isClosed_tsupport _) ?_
        refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
        intro z hz
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h1 : j z = 0 := image_eq_zero_of_notMem_tsupport hnot.1
        have h2 : fderiv ℝ j z (stdBasis i) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ j y (stdBasis i)) hnot.2
        exact hz (by simp [h1, h2])
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [integral_finsetSum _ fun i _ => hterm_z i]
    have hcoord : ∀ i : Fin d,
        (∫ z : Vec d, ‖(j z : ℂ) • K x i + (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x‖ ^ 2) =
          ‖K x i‖ ^ 2 + (∫ z : Vec d, (fderiv ℝ j z (stdBasis i)) ^ 2) * ‖ψ x‖ ^ 2 := fun i => by
      have hsmul : ∀ z : Vec d,
          (phase * (fderiv ℝ j z (stdBasis i) : ℂ)) • ψ x =
            (fderiv ℝ j z (stdBasis i) : ℂ) • (phase • ψ x) := fun z => by
        rw [mul_comm, mul_smul]
      simp_rw [hsmul]
      have hpt := ims_pointwise_integral hj2_int (hdj2_int i) (hjdj_int i) hnorm
        (integral_mul_fderiv_self_eq_zero (hj.of_le (by simp)) hc (stdBasis i))
        (K x i) (phase • ψ x)
      rw [norm_smul, hphase, one_mul] at hpt
      exact hpt
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← integral_finsetSum _ fun i _ => hdj2_int i]
  rw [integral_congr_ae (Eventually.of_forall hinner),
    integral_add hKsum_int (hψ2_int.const_mul _), integral_const_mul]

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Scalar magnetic continuous IMS bound on `ℝ³`**:
For `n_e > 0`, `lam ≥ 0`, `u ∈ H¹(ℝ³)` with weak gradient `g`, and measurable `A : ℝ³ → ℝ³`
with `magGradSq A u g ∈ L¹(ℝ³)`, letting `J := imsWindowScaled 3 n_e`,
`∫_y (λ/2) ∫_x |(∇ + i A)(J_y u)|² dx dy ≤ (λ/2) ∫_x |(∇ + i A) u|² dx + (3π² λ / n_e²) ∫_x |u|² dx`. -/
theorem paperI_lemma_8_2_ims_magnetic {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 ≤ lam)
    {u : Vec3 → ℂ} {g : Vec3 → Vec3C} (hu : HasWeakGradOn Set.univ u g)
    (A : Vec3 → Vec3) (hA_meas : AEStronglyMeasurable A volume)
    (hmag_int : Integrable (magGradSq A u g) volume) :
    ∫ y : Vec3, (lam / 2) * ∫ x : Vec3,
        magGradSq A (fun x => (imsWindowScaled 3 n_e (x - y) : ℂ) * u x)
          (fun x => (imsWindowScaled 3 n_e (x - y) : ℂ) • g x +
            u x • gradC (fun z => imsWindowScaled 3 n_e (z - y)) x) x ≤
      (lam / 2) * (∫ x : Vec3, magGradSq A u g x) +
      (3 * Real.pi ^ 2 * lam / n_e ^ 2) * (∫ x : Vec3, ‖u x‖ ^ 2) := by
  rw [integral_const_mul,
    ims_continuous_magnetic (contDiff_imsWindowScaled 3 n_e)
      (hasCompactSupport_imsWindowScaled 3 hn) (integral_imsWindowScaled_sq 3 hn)
      hu A hA_meas hmag_int,
    mul_add]
  have hgrad := integral_grad_imsWindowScaled3_sq_le hn
  have hu2_nn : 0 ≤ ∫ x : Vec3, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hterm : (lam / 2) * ((∫ y : Vec3, ∑ i : Fin 3,
        (fderiv ℝ (imsWindowScaled 3 n_e) y (stdBasis i)) ^ 2) * ∫ x : Vec3, ‖u x‖ ^ 2) ≤
      (3 * Real.pi ^ 2 * lam / n_e ^ 2) * ∫ x : Vec3, ‖u x‖ ^ 2 := by
    have hcoeff : (lam / 2) * (6 * Real.pi ^ 2 / n_e ^ 2) = 3 * Real.pi ^ 2 * lam / n_e ^ 2 := by
      ring
    rw [← mul_assoc, ← hcoeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad (by positivity)) hu2_nn
  linarith

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Vector-valued (Fock-space) quadratic-form lower bound**:
Let `ℋ` be any complex Hilbert space, `n_e > 0`, `lam ≥ 0`, `E_loc : ℝ`, `‖phase‖ = 1`.
If the localized form of `J_y Ψ` satisfies
`E_loc ∫ J(x - y)² ‖Ψ(x)‖² dx ≤ (λ/2) ∫ ∑_i ‖J(x - y) K_i(x) + phase (∂_i J)(x - y) Ψ(x)‖² dx + ∫ J(x - y)² f(x) dx`
for every `y ∈ ℝ³` (for instance via joint translation invariance and Lemma 8.1 `lem:Qform`),
then
`(E_loc - 3 π² λ / n_e²) ∫ ‖Ψ(x)‖² dx ≤ (λ/2) ∫ ∑_i ‖K_i(x)‖² dx + ∫ f(x) dx`. -/
theorem paperI_lemma_8_2_ims_hilbert_lower_bound {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {n_e lam : ℝ} (hn : 0 < n_e) (hlam : 0 ≤ lam) (E_loc : ℝ)
    {phase : ℂ} (hphase : ‖phase‖ = 1)
    {ψ : Vec3 → ℋ} (hψ : MemLp ψ 2 volume)
    {K : Vec3 → Fin 3 → ℋ} (hK : ∀ i : Fin 3, MemLp (fun x => K x i) 2 volume)
    {f : Vec3 → ℝ} (hf : Integrable f volume)
    (hloc : ∀ y : Vec3,
      E_loc * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖ψ x‖ ^ 2) ≤
        (lam / 2) * (∫ x : Vec3, ∑ i : Fin 3,
          ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K x i +
            (phase * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis i) : ℂ)) • ψ x‖ ^ 2) +
        ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f x) :
    (E_loc - 3 * Real.pi ^ 2 * lam / n_e ^ 2) * (∫ x : Vec3, ‖ψ x‖ ^ 2) ≤
      (lam / 2) * (∫ x : Vec3, ∑ i : Fin 3, ‖K x i‖ ^ 2) + ∫ x : Vec3, f x := by
  have hj := contDiff_imsWindowScaled 3 n_e
  have hcs := hasCompactSupport_imsWindowScaled 3 hn
  have hnorm := integral_imsWindowScaled_sq 3 hn
  obtain ⟨hK_joint, hK_eq⟩ := paperI_lemma_8_2_ims_hilbert_eq hj hcs hnorm hphase hψ hK
  obtain ⟨hf_joint, hf_eq⟩ := ims_continuous_commuting hj hcs hnorm hf
  obtain ⟨hψ_joint, hψ_eq⟩ := ims_continuous_commuting hj hcs hnorm hψ.norm.integrable_sq
  have hint_lhs : Integrable (fun y : Vec3 =>
      E_loc * ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖ψ x‖ ^ 2) volume :=
    hψ_joint.integral_prod_left.const_mul E_loc
  have hint_rhs1 : Integrable (fun y : Vec3 =>
      (lam / 2) * ∫ x : Vec3, ∑ i : Fin 3,
        ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K x i +
          (phase * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis i) : ℂ)) • ψ x‖ ^ 2) volume :=
    hK_joint.integral_prod_left.const_mul (lam / 2)
  have hint_rhs2 : Integrable (fun y : Vec3 =>
      ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f x) volume :=
    hf_joint.integral_prod_left
  have hint_mono := integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hloc
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_const_mul, hψ_eq, integral_add hint_rhs1 hint_rhs2, integral_const_mul,
    hK_eq, hf_eq] at hint_mono
  have hgrad := integral_grad_imsWindowScaled3_sq_le hn
  have hψ2_nn : 0 ≤ ∫ x : Vec3, ‖ψ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have herr : (lam / 2) * ((∫ z : Vec3, ∑ i : Fin 3,
        (fderiv ℝ (imsWindowScaled 3 n_e) z (stdBasis i)) ^ 2) * ∫ x : Vec3, ‖ψ x‖ ^ 2) ≤
      (3 * Real.pi ^ 2 * lam / n_e ^ 2) * ∫ x : Vec3, ‖ψ x‖ ^ 2 := by
    have hcoeff : (lam / 2) * (6 * Real.pi ^ 2 / n_e ^ 2) = 3 * Real.pi ^ 2 * lam / n_e ^ 2 := by
      ring
    rw [← mul_assoc, ← hcoeff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad (by positivity)) hψ2_nn
  linarith

/-- **Paper I, Lemma 8.2 (`lem:IMS`) — Variational infimum formulation**:
If every normalized state in a nonempty form core `S` satisfies the localized IMS lower bound
with threshold `E_loc`, then `E_loc - 3 π² λ / n_e² ≤ sInf S`. -/
theorem paperI_lemma_8_2_ims_sInf {S : Set ℝ} (hS : S.Nonempty)
    {n_e lam E_loc : ℝ} (hn : 0 < n_e) (hlam : 0 ≤ lam)
    (hcore : ∀ E ∈ S, ∃ (ℋ : Type) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (phase : ℂ) (ψ : Vec3 → ℋ) (K : Vec3 → Fin 3 → ℋ) (f : Vec3 → ℝ),
      ‖phase‖ = 1 ∧ MemLp ψ 2 volume ∧ (∀ i : Fin 3, MemLp (fun x => K x i) 2 volume) ∧
      Integrable f volume ∧ (∫ x : Vec3, ‖ψ x‖ ^ 2 = 1) ∧
      E = (lam / 2) * (∫ x : Vec3, ∑ i : Fin 3, ‖K x i‖ ^ 2) + (∫ x : Vec3, f x) ∧
      ∀ y : Vec3,
        E_loc * (∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * ‖ψ x‖ ^ 2) ≤
          (lam / 2) * (∫ x : Vec3, ∑ i : Fin 3,
            ‖(imsWindowScaled 3 n_e (x - y) : ℂ) • K x i +
              (phase * (fderiv ℝ (imsWindowScaled 3 n_e) (x - y) (stdBasis i) : ℂ)) • ψ x‖ ^ 2) +
          ∫ x : Vec3, (imsWindowScaled 3 n_e (x - y)) ^ 2 * f x) :
    E_loc - 3 * Real.pi ^ 2 * lam / n_e ^ 2 ≤ sInf S := by
  refine le_csInf hS fun E hE => ?_
  obtain ⟨ℋ, _, _, phase, ψ, K, f, hphase, hψ, hK, hf, hnorm1, rfl, hloc⟩ := hcore E hE
  have h := paperI_lemma_8_2_ims_hilbert_lower_bound hn hlam E_loc hphase hψ hK hf hloc
  rwa [hnorm1, mul_one] at h

end ContinuousIMS

end PauliFierzUV.PaperI

