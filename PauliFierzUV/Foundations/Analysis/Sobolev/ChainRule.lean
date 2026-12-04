import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Mollification, `C_c^∞` Density, Sobolev Chain Rule, Diamagnetic Inequality, and Phase Map

We establish the core real-variable `H¹(Ω)` calculus on any open set `Ω ⊆ ℝ^d`:
1. **Smooth mollification** `mollify ε hε f` via Mathlib's `ContDiffBump.normed`:
   - Smoothness (`mollify_contDiff`), compact support (`mollify_hasCompactSupport`),
     a.e. pointwise convergence (`mollify_ae_tendsto`),
   - Exact `L²` and `L¹` convergence (`tendsto_mollify_L2`, `tendsto_mollify_L1`) via
     `Continuous.compMeasurePreservingLp`,
   - Commutation with weak gradients on interior points (`fderiv_mollify_eq_mollify_weakGrad`).
2. **Density of `C_c^∞(ℝ^d)` in `H¹(ℝ^d)`** (and simultaneously in `L¹` if `u ∈ L¹`, preserving
   real nonnegativity) (`exists_contDiff_hasCompactSupport_approx_H1`).
3. **Smooth globally Lipschitz chain rule** on any open `Ω ⊆ ℝ^d`
   (`HasWeakGradOn.comp_contDiff_lipschitz`): for `F : ℂ → ℂ` of class `C¹` with `F 0 = 0` and
   `‖fderiv ℝ F z‖ ≤ L`, `F ∘ u ∈ H¹(Ω)` with weak gradient `DF(u) ∇u`.
4. **Level-set zero-gradient lemma** (`HasWeakGradOn.eq_zero_ae_on_zero_set`,
   `HasWeakGradOn.eq_zero_ae_on_levelSet`), **`|u| ∈ H¹(Ω)`** (`HasWeakGradOn.norm_abs`),
   **magnetic diamagnetic inequality** (`diamagnetic_pointwise_ae`, `diamagnetic_integral_le`),
   and **positive part `u_+ ∈ H¹(Ω)`** (`HasWeakGradOn.posPart`).
5. **Phase multiplication** (`phaseMap ν z = z^ν / |z|^{ν-1}`): `HasWeakGradOn.phaseMap` and the
   exact pointwise magnetic identity
   `|(∇ + iA) u|² = (1 - 1/ν²) |∇|u||² + (1/ν²) |(∇ + iνA)(phaseMap ν ∘ u)|²`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped Convolution ContDiff InnerProductSpace ENNReal

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### 1. Smooth Mollification via `ContDiffBump` -/

/-- Standard radial `ContDiffBump` centered at `0 : Vec d` with `rIn = ε / 2`, `rOut = ε`. -/
def stdBump (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Vec d) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Smooth mollification `(ρ_ε ⋆ f)(x) = ∫ y, ρ_ε(y) • f(x - y) dy` using `(stdBump d hε).normed`. -/
def mollify {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Vec d → E) : Vec d → E :=
  ((stdBump d hε).normed (volume : Measure (Vec d))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma mollify_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Vec d → E) (x : Vec d) :
    mollify ε hε f x =
      ∫ y : Vec d, (stdBump d hε).normed volume y • f (x - y) := by
  unfold mollify
  rw [convolution_def]
  rfl

lemma mollify_apply_swap {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Vec d → E) (x : Vec d) :
    mollify ε hε f x =
      ∫ y : Vec d, (stdBump d hε).normed volume (x - y) • f y := by
  unfold mollify
  rw [convolution_eq_swap]
  rfl

lemma mollify_contDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) {f : Vec d → E} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify ε hε f) :=
  ((stdBump d hε).hasCompactSupport_normed).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump d hε).contDiff_normed) hf

lemma mollify_hasCompactSupport {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E} (hf : HasCompactSupport f) :
    HasCompactSupport (mollify ε hε f) :=
  ((stdBump d hε).hasCompactSupport_normed).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma mollify_ae_tendsto {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Vec d → E} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n : ℕ => mollify (1 / ((n : ℝ) + 1)) (by positivity) f x) atTop (𝓝 (f x)) := by
  let φ : ℕ → ContDiffBump (0 : Vec d) := fun n => stdBump d (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hrOut : Tendsto (fun n : ℕ => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ (2 : ℝ) * (φ n).rIn :=
    Eventually.of_forall fun n => by dsimp only [φ, stdBump]; linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrOut hratio hf

private lemma measurePreserving_sub_left_vec {d : ℕ} (x : Vec d) :
    MeasurePreserving (fun y : Vec d => x - y) volume volume :=
  Measure.measurePreserving_sub_left volume x

/-- Pointwise Jensen / Cauchy–Schwarz bound for mollification error squared:
`‖mollify ε f x - f x‖² ≤ ∫ y, ρ_ε(y) * ‖f (x - y) - f x‖²`. -/
private lemma norm_mollify_sub_sq_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E}
    (hf : MemLp f 2 volume) (x : Vec d) :
    ‖mollify ε hε f x - f x‖ ^ 2 ≤
      ∫ y : Vec d, (stdBump d hε).normed volume y * ‖f (x - y) - f x‖ ^ 2 := by
  let ρ : Vec d → ℝ := (stdBump d hε).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump d hε).nonneg_normed
  have hρ_int : ∫ y : Vec d, ρ y = 1 := (stdBump d hε).integral_normed
  have hρ_L2 : MemLp ρ 2 volume :=
    ((stdBump d hε).continuous_normed).memLp_of_hasCompactSupport (stdBump d hε).hasCompactSupport_normed
  have hρ_L1 : Integrable ρ volume := (stdBump d hε).integrable_normed
  have hf_shift : MemLp (fun y : Vec d => f (x - y)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_sub_left_vec x)
  -- `ρ y • (f (x - y) - f x) = ρ y • f (x - y) - ρ y • f x`, both integrable!
  have hint1 : Integrable (fun y : Vec d => ρ y • f (x - y)) volume := by
    have hprod := hρ_L2.norm.integrable_mul hf_shift.norm
    refine hprod.mono' (((stdBump d hε).continuous_normed).aestronglyMeasurable.smul
      hf_shift.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]; exact le_rfl
  have hint2 : Integrable (fun y : Vec d => ρ y • f x) volume := hρ_L1.smul_const (f x)
  have hdiff_eq : mollify ε hε f x - f x = ∫ y : Vec d, ρ y • (f (x - y) - f x) := by
    rw [mollify_apply]
    have hfx : f x = ∫ y : Vec d, ρ y • f x := by
      rw [integral_smul_const, hρ_int, one_smul]
    conv_lhs => rw [hfx]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [smul_sub]
  rw [hdiff_eq]
  have htri : ‖∫ y : Vec d, ρ y • (f (x - y) - f x)‖ ≤ ∫ y : Vec d, ρ y * ‖f (x - y) - f x‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [norm_smul, Real.norm_of_nonneg (hρ_nn y)]
  -- Integrability of `ρ y * ‖f (x - y) - f x‖²` (since `ρ` is bounded and compactly supported!)
  obtain ⟨M, hM⟩ := ((stdBump d hε).continuous_normed (μ := (volume : Measure (Vec d)))).bounded_above_of_compact_support
    (stdBump d hε).hasCompactSupport_normed
  have hsq_int : Integrable (fun y : Vec d => ρ y * ‖f (x - y) - f x‖ ^ 2) volume := by
    have h1 : Integrable (fun y : Vec d => 2 * (max M 0 * ‖f (x - y)‖ ^ 2) + 2 * (ρ y * ‖f x‖ ^ 2)) volume :=
      ((hf_shift.norm.integrable_sq.const_mul (max M 0)).const_mul 2).add
        ((hρ_L1.mul_const (‖f x‖ ^ 2)).const_mul 2)
    have hmeas : AEStronglyMeasurable (fun y : Vec d => ρ y * ‖f (x - y) - f x‖ ^ 2) volume :=
      ((stdBump d hε).continuous_normed).aestronglyMeasurable.mul
        ((hf_shift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
    refine h1.mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn y) (sq_nonneg _))]
    have htri2 : ‖f (x - y) - f x‖ ^ 2 ≤ 2 * ‖f (x - y)‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
      have hsub := norm_sub_le (f (x - y)) (f x)
      nlinarith [sq_nonneg (‖f (x - y)‖ - ‖f x‖), norm_nonneg (f (x - y) - f x)]
    have hρ_le : ρ y ≤ max M 0 := by
      have := hM y
      rw [Real.norm_of_nonneg (hρ_nn y)] at this
      exact this.trans (le_max_left _ _)
    have hstep1 : ρ y * ‖f (x - y) - f x‖ ^ 2 ≤
        2 * (ρ y * ‖f (x - y)‖ ^ 2) + 2 * (ρ y * ‖f x‖ ^ 2) := by
      nlinarith [hρ_nn y]
    have hstep2 : ρ y * ‖f (x - y)‖ ^ 2 ≤ max M 0 * ‖f (x - y)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _)
    linarith
  have hlin_int : Integrable (fun y : Vec d => ρ y * ‖f (x - y) - f x‖) volume := by
    have hsub_int := hint1.norm.add hint2.norm
    have hmeas : AEStronglyMeasurable (fun y : Vec d => ρ y * ‖f (x - y) - f x‖) volume :=
      ((stdBump d hε).continuous_normed).aestronglyMeasurable.mul
        (hf_shift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
    refine hsub_int.mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn y) (norm_nonneg _))]
    have htri_y := norm_sub_le (f (x - y)) (f x)
    change ρ y * ‖f (x - y) - f x‖ ≤ ‖ρ y • f (x - y)‖ + ‖ρ y • f x‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hρ_nn y)]
    nlinarith [hρ_nn y]
  -- Cauchy–Schwarz via `∀ t : ℝ, 0 ≤ ∫ y, ρ y * (‖f(x-y) - f x‖ - t)²`
  have hcs : (∫ y : Vec d, ρ y * ‖f (x - y) - f x‖) ^ 2 ≤
      ∫ y : Vec d, ρ y * ‖f (x - y) - f x‖ ^ 2 := by
    set A : ℝ := ∫ y : Vec d, ρ y * ‖f (x - y) - f x‖
    set B : ℝ := ∫ y : Vec d, ρ y * ‖f (x - y) - f x‖ ^ 2
    have hquad : 0 ≤ ∫ y : Vec d, ρ y * (‖f (x - y) - f x‖ - A) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (hρ_nn y) (sq_nonneg _)
    have hexpand : (fun y : Vec d => ρ y * (‖f (x - y) - f x‖ - A) ^ 2) =
        fun y => (ρ y * ‖f (x - y) - f x‖ ^ 2 - 2 * A * (ρ y * ‖f (x - y) - f x‖)) + A ^ 2 * ρ y := by
      ext y; ring
    have hsub1 : Integrable (fun y : Vec d => ρ y * ‖f (x - y) - f x‖ ^ 2 - 2 * A * (ρ y * ‖f (x - y) - f x‖)) volume :=
      hsq_int.sub (hlin_int.const_mul _)
    rw [hexpand, integral_add hsub1 (hρ_L1.const_mul _),
      integral_sub hsq_int (hlin_int.const_mul _), integral_const_mul, integral_const_mul,
      hρ_int, mul_one] at hquad
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- Translation continuity in `L²(Vec d; E)`: `∫ x, ‖f (x - y) - f x‖² dx → 0` as `y → 0`. -/
lemma tendsto_integral_norm_sub_translate_sq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Vec d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun y : Vec d => ∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2) (𝓝 0) (𝓝 0) := by
  let F : Lp E 2 (volume : Measure (Vec d)) := hf.toLp f
  let g : Vec d → C(Vec d, Vec d) := fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hg_cont : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  have hmp : ∀ y : Vec d, MeasurePreserving (g y) volume volume := fun y =>
    measurePreserving_sub_right volume y
  have hT_cont : Continuous (fun y : Vec d => Lp.compMeasurePreserving (g y) (hmp y) F) :=
    continuous_const.compMeasurePreservingLp hg_cont hmp (by norm_num)
  have hT0 : Lp.compMeasurePreserving (g 0) (hmp 0) F = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp 0)] with x hx
    rw [hx]; simp [g]
  have hnorm_lim : Tendsto (fun y : Vec d => ‖Lp.compMeasurePreserving (g y) (hmp y) F - F‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    have hsub := ((hT_cont.tendsto 0).sub (tendsto_const_nhds (x := F))).norm.pow 2
    simpa [hT0] using hsub
  refine hnorm_lim.congr fun y => ?_
  have hLp_eq : ‖Lp.compMeasurePreserving (g y) (hmp y) F - F‖ ^ 2 =
      ∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2 := by
    set D : Lp E 2 (volume : Measure (Vec d)) := Lp.compMeasurePreserving (g y) (hmp y) F - F
    have hdef : ‖D‖ =
        ((∫⁻ x : Vec d, ‖(D : Vec d → E) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable D)]
      simp
    have hae : (fun x : Vec d => (D : Vec d → E) x) =ᵐ[volume] fun x => f (x - y) - f x := by
      filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (g y) (hmp y) F) F,
        Lp.coeFn_compMeasurePreserving F (hmp y),
        (hmp y).quasiMeasurePreserving.ae hf.coeFn_toLp,
        hf.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [D]
      rw [h1, Pi.sub_apply, h2, Function.comp_apply, h4]
      exact congrArg (· - f x) h3
    have hlin : ∫⁻ x : Vec d, ‖(D : Vec d → E) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2) := by
      have hdiff_mem : MemLp (fun x : Vec d => f (x - y) - f x) 2 volume :=
        (hf.comp_measurePreserving (hmp y)).sub hf
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_mem.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hdef, hlin, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
    norm_num
  exact hLp_eq

/-- Translation continuity in `L¹(Vec d; E)`: `∫ x, ‖f (x - y) - f x‖ dx → 0` as `y → 0`. -/
lemma tendsto_integral_norm_sub_translate {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Vec d → E} (hf : Integrable f volume) :
    Tendsto (fun y : Vec d => ∫ x : Vec d, ‖f (x - y) - f x‖) (𝓝 0) (𝓝 0) := by
  have hf1 : MemLp f 1 volume := (memLp_one_iff_integrable).mpr hf
  let F : Lp E 1 (volume : Measure (Vec d)) := hf1.toLp f
  let g : Vec d → C(Vec d, Vec d) := fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hg_cont : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  have hmp : ∀ y : Vec d, MeasurePreserving (g y) volume volume := fun y =>
    measurePreserving_sub_right volume y
  have hT_cont : Continuous (fun y : Vec d => Lp.compMeasurePreserving (g y) (hmp y) F) :=
    continuous_const.compMeasurePreservingLp hg_cont hmp (by norm_num)
  have hT0 : Lp.compMeasurePreserving (g 0) (hmp 0) F = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp 0)] with x hx
    rw [hx]; simp [g]
  have hnorm_lim : Tendsto (fun y : Vec d => ‖Lp.compMeasurePreserving (g y) (hmp y) F - F‖)
      (𝓝 0) (𝓝 0) := by
    have hsub := ((hT_cont.tendsto 0).sub (tendsto_const_nhds (x := F))).norm
    simpa [hT0] using hsub
  refine hnorm_lim.congr fun y => ?_
  set D : Lp E 1 (volume : Measure (Vec d)) := Lp.compMeasurePreserving (g y) (hmp y) F - F
  have hae : (fun x : Vec d => (D : Vec d → E) x) =ᵐ[volume] fun x => f (x - y) - f x := by
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (g y) (hmp y) F) F,
      Lp.coeFn_compMeasurePreserving F (hmp y),
      (hmp y).quasiMeasurePreserving.ae hf1.coeFn_toLp,
      hf1.coeFn_toLp] with x h1 h2 h3 h4
    dsimp only [D]
    rw [h1, Pi.sub_apply, h2, Function.comp_apply, h4]
    exact congrArg (· - f x) h3
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable D)]
  have hdiff_int : Integrable (fun x : Vec d => f (x - y) - f x) volume :=
    (hf.comp_sub_right y).sub hf
  have hlin : ∫⁻ x : Vec d, ‖(D : Vec d → E) x‖ₑ =
      ENNReal.ofReal (∫ x : Vec d, ‖f (x - y) - f x‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hdiff_int]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]

/-- **Mollification `L²` convergence**: for `f ∈ L²(Vec d; E)`, `mollify ε f ∈ L²` and
`∫ ‖mollify ε f x - f x‖² dx → 0` as `ε ↓ 0`. -/
theorem mollify_memLp_and_error_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E}
    (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 ≤ δ)
    (htrans : ∀ y : Vec d, ‖y‖ ≤ ε → ∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2 ≤ δ) :
    MemLp (mollify ε hε f) 2 volume ∧
      ∫ x : Vec d, ‖mollify ε hε f x - f x‖ ^ 2 ≤ δ := by
  let ρ : Vec d → ℝ := (stdBump d hε).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump d hε).nonneg_normed
  have hρ_int : ∫ y : Vec d, ρ y = 1 := (stdBump d hε).integral_normed
  have hρ_supp : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ ε := fun y hy => by
    have hmem : y ∈ tsupport ρ := subset_tsupport ρ hy
    rw [(stdBump d hε).tsupport_normed_eq] at hmem
    simpa [Metric.mem_closedBall, dist_zero_right, stdBump] using hmem
  have hmeas_mol : AEStronglyMeasurable (mollify ε hε f) volume :=
    (mollify_contDiff hε (hf.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable
  -- Show `∫⁻ x, ‖mollify ε f x - f x‖ₑ² ≤ ENNReal.ofReal δ` via Tonelli
  have hlin : ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal δ := by
    have hpt : ∀ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ 2 ≤
        ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ ^ 2 := fun x => by
      have h1 := norm_mollify_sub_sq_le hε hf x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_mono fun y => ?_
        rw [ENNReal.ofReal_mul (hρ_nn y), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · obtain ⟨M, hM⟩ := ((stdBump d hε).continuous_normed (μ := (volume : Measure (Vec d)))).bounded_above_of_compact_support
          (stdBump d hε).hasCompactSupport_normed
        have hf_shift : MemLp (fun y : Vec d => f (x - y)) 2 volume :=
          hf.comp_measurePreserving (measurePreserving_sub_left_vec x)
        have hdom : Integrable (fun y : Vec d => 2 * (max M 0 * ‖f (x - y)‖ ^ 2) + 2 * (ρ y * ‖f x‖ ^ 2)) volume :=
          ((hf_shift.norm.integrable_sq.const_mul (max M 0)).const_mul 2).add
            (((stdBump d hε).integrable_normed.mul_const (‖f x‖ ^ 2)).const_mul 2)
        refine hdom.mono' (((stdBump d hε).continuous_normed).aestronglyMeasurable.mul
          ((hf_shift.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2))
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn y) (sq_nonneg _))]
        have hsub := norm_sub_le (f (x - y)) (f x)
        have hρ_le : ρ y ≤ max M 0 := by
          have := hM y; rw [Real.norm_of_nonneg (hρ_nn y)] at this; exact this.trans (le_max_left _ _)
        have htri2 : ‖f (x - y) - f x‖ ^ 2 ≤ 2 * ‖f (x - y)‖ ^ 2 + 2 * ‖f x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖f (x - y)‖ - ‖f x‖), norm_nonneg (f (x - y) - f x)]
        have hstep1 : ρ y * ‖f (x - y) - f x‖ ^ 2 ≤ 2 * (ρ y * ‖f (x - y)‖ ^ 2) + 2 * (ρ y * ‖f x‖ ^ 2) := by
          nlinarith [hρ_nn y]
        have hstep2 : ρ y * ‖f (x - y)‖ ^ 2 ≤ max M 0 * ‖f (x - y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _)
        linarith
      · exact Eventually.of_forall fun y => mul_nonneg (hρ_nn y) (sq_nonneg _)
    have hm_prod : AEMeasurable (fun p : Vec d × Vec d => ENNReal.ofReal (ρ p.2) * ‖f (p.1 - p.2) - f p.1‖ₑ ^ 2)
        (volume.prod volume) := by
      have hsub_mp : QuasiMeasurePreserving (fun p : Vec d × Vec d => p.1 - p.2) (volume.prod volume) volume := by
        let sh : Vec d × Vec d ≃ᵐ Vec d × Vec d :=
          { toFun := fun p => (p.1 - p.2, p.2)
            invFun := fun p => (p.1 + p.2, p.2)
            left_inv := fun ⟨x, y⟩ => by ext <;> simp
            right_inv := fun ⟨z, y⟩ => by ext <;> simp
            measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
            measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
        have hmp_sh : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
          refine ⟨sh.measurable, Measure.ext fun s hs => ?_⟩
          rw [Measure.map_apply sh.measurable hs, ← lintegral_indicator_one hs,
            ← lintegral_indicator_one (sh.measurable hs),
            lintegral_prod_symm _ (measurable_one.indicator (sh.measurable hs)).aemeasurable,
            lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
          refine lintegral_congr fun y => ?_
          have hcomp : (fun x => (sh ⁻¹' s).indicator (1 : Vec d × Vec d → ENNReal) (x, y)) =
              fun x => s.indicator (1 : Vec d × Vec d → ENNReal) (x - y, y) := by
            ext x; by_cases h : (x - y, y) ∈ s
            · rw [Set.indicator_of_mem (show (x, y) ∈ sh ⁻¹' s from h), Set.indicator_of_mem h]; rfl
            · rw [Set.indicator_of_notMem (show (x, y) ∉ sh ⁻¹' s from h), Set.indicator_of_notMem h]
          rw [hcomp]
          exact lintegral_sub_right_eq_self (fun z => s.indicator (1 : Vec d × Vec d → ENNReal) (z, y)) y
        refine ⟨measurable_fst.sub measurable_snd, ?_⟩
        have hcomp_eq : (fun p : Vec d × Vec d => p.1 - p.2) = Prod.fst ∘ sh := rfl
        rw [hcomp_eq, ← Measure.map_map measurable_fst sh.measurable, hmp_sh.map_eq]
        exact (Measure.map_fst_prod (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))).symm ▸
          Measure.smul_absolutelyContinuous
      have h1 : AEStronglyMeasurable (fun p : Vec d × Vec d => f (p.1 - p.2)) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving hsub_mp
      have h2 : AEStronglyMeasurable (fun p : Vec d × Vec d => f p.1) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_fst
      exact ((ENNReal.continuous_ofReal.comp ((stdBump d hε).continuous_normed.comp continuous_snd)).aemeasurable).mul
        ((h1.sub h2).enorm.pow_const 2)
    calc ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ 2
        ≤ ∫⁻ x : Vec d, ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ ^ 2 := lintegral_mono hpt
      _ = ∫⁻ y : Vec d, ∫⁻ x : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ ^ 2 :=
          lintegral_lintegral_swap hm_prod
      _ = ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ∫⁻ x : Vec d, ‖f (x - y) - f x‖ₑ ^ 2 := by
          refine lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ENNReal.ofReal δ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : ρ y = 0
          · simp [hy]
          · have hdiff_mem : MemLp (fun x : Vec d => f (x - y) - f x) 2 volume :=
              (hf.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hf
            have hlin_y : ∫⁻ x : Vec d, ‖f (x - y) - f x‖ₑ ^ 2 =
                ENNReal.ofReal (∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2) := by
              rw [ofReal_integral_eq_lintegral_ofReal hdiff_mem.norm.integrable_sq
                (Eventually.of_forall fun _ => sq_nonneg _)]
              refine lintegral_congr fun x => ?_
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            rw [hlin_y]
            gcongr
            exact htrans y (hρ_supp y hy)
      _ = (∫⁻ y : Vec d, ENNReal.ofReal (ρ y)) * ENNReal.ofReal δ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal δ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (stdBump d hε).integrable_normed
            (Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one, one_mul]
  have hdiff_mem : MemLp (fun x : Vec d => mollify ε hε f x - f x) 2 volume := by
    have hdm : AEStronglyMeasurable (fun x : Vec d => mollify ε hε f x - f x) volume :=
      hmeas_mol.sub hf.aestronglyMeasurable
    change eLpNorm (fun x : Vec d => mollify ε hε f x - f x) 2 volume < (⊤ : ℝ≥0∞)
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num) hdm]
    simp only [ENNReal.toReal_ofNat]
    have hsq : ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ 2 :=
      lintegral_congr fun x => ENNReal.rpow_two _
    rw [hsq]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hmem : MemLp (mollify ε hε f) 2 volume := by
    have heq : mollify ε hε f = (fun x => mollify ε hε f x - f x) + f := by ext x; simp
    rw [heq]
    exact hdiff_mem.add hf
  refine ⟨hmem, ?_⟩
  have hint_eq : (∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ^ 2).toReal =
      ∫ x : Vec d, ‖mollify ε hε f x - f x‖ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hdiff_mem.norm.integrable_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hint_eq, ← ENNReal.toReal_ofReal hδ]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

/-- Unconditional `L²` membership of `mollify ε hε f` for `f ∈ L²(Vec d; E)`. -/
lemma mollify_memLp {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E} (hf : MemLp f 2 volume) :
    MemLp (mollify ε hε f) 2 volume := by
  refine (mollify_memLp_and_error_bound hε hf (δ := 4 * ∫ x : Vec d, ‖f x‖ ^ 2)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) fun y _ => ?_).1
  have hsh : MemLp (fun x : Vec d => f (x - y)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hs : Integrable (fun x : Vec d => 2 * ‖f (x - y)‖ ^ 2 + 2 * ‖f x‖ ^ 2) volume :=
    (hsh.norm.integrable_sq.const_mul 2).add (hf.norm.integrable_sq.const_mul 2)
  have hle : ∫ x : Vec d, ‖f (x - y) - f x‖ ^ 2 ≤ ∫ x : Vec d, (2 * ‖f (x - y)‖ ^ 2 + 2 * ‖f x‖ ^ 2) :=
    integral_mono (hsh.sub hf).norm.integrable_sq hs fun x => by
      have hsub := norm_sub_le (f (x - y)) (f x)
      nlinarith [sq_nonneg (‖f (x - y)‖ - ‖f x‖), norm_nonneg (f (x - y) - f x)]
  rw [integral_add (hsh.norm.integrable_sq.const_mul 2) (hf.norm.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun x => ‖f x‖ ^ 2) y] at hle
  linarith

/-- `L¹` mollification error bound: if `∫ ‖f(x-y) - f x‖ ≤ δ` for `‖y‖ ≤ ε`, then
`mollify ε f` is integrable and `∫ ‖mollify ε f x - f x‖ ≤ δ`. -/
theorem mollify_integrable_and_L1_error_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E}
    (hf : Integrable f volume) {δ : ℝ} (hδ : 0 ≤ δ)
    (htrans : ∀ y : Vec d, ‖y‖ ≤ ε → ∫ x : Vec d, ‖f (x - y) - f x‖ ≤ δ) :
    Integrable (mollify ε hε f) volume ∧
      ∫ x : Vec d, ‖mollify ε hε f x - f x‖ ≤ δ := by
  let ρ : Vec d → ℝ := (stdBump d hε).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump d hε).nonneg_normed
  have hρ_int : ∫ y : Vec d, ρ y = 1 := (stdBump d hε).integral_normed
  have hρ_supp : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ ε := fun y hy => by
    have hmem : y ∈ tsupport ρ := subset_tsupport ρ hy
    rw [(stdBump d hε).tsupport_normed_eq] at hmem
    simpa [Metric.mem_closedBall, dist_zero_right, stdBump] using hmem
  have hmeas_mol : AEStronglyMeasurable (mollify ε hε f) volume :=
    (mollify_contDiff hε hf.locallyIntegrable).continuous.aestronglyMeasurable
  have hlin : ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ≤ ENNReal.ofReal δ := by
    have hpt : ∀ x : Vec d, ‖mollify ε hε f x - f x‖ₑ ≤
        ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ := fun x => by
      obtain ⟨M, hM⟩ := ((stdBump d hε).continuous_normed (μ := (volume : Measure (Vec d)))).bounded_above_of_compact_support
        (stdBump d hε).hasCompactSupport_normed
      have hf_shift : Integrable (fun y : Vec d => f (x - y)) volume := hf.comp_sub_left x
      have hint1 : Integrable (fun y : Vec d => ρ y • f (x - y)) volume := by
        refine (hf_shift.norm.const_mul (max M 0)).mono'
          (((stdBump d hε).continuous_normed).aestronglyMeasurable.smul hf_shift.aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn y)]
        have := hM y; rw [Real.norm_of_nonneg (hρ_nn y)] at this
        exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (norm_nonneg _)
      have hint2 : Integrable (fun y : Vec d => ρ y • f x) volume :=
        (stdBump d hε).integrable_normed.smul_const (f x)
      have hdiff_eq : mollify ε hε f x - f x = ∫ y : Vec d, ρ y • (f (x - y) - f x) := by
        rw [mollify_apply]
        have hfx : f x = ∫ y : Vec d, ρ y • f x := by rw [integral_smul_const, hρ_int, one_smul]
        conv_lhs => rw [hfx]
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [smul_sub])
      rw [hdiff_eq]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (hρ_nn y),
        ENNReal.ofReal_mul (hρ_nn y), ofReal_norm]
    have hsub_mp : QuasiMeasurePreserving (fun p : Vec d × Vec d => p.1 - p.2) (volume.prod volume) volume := by
      let sh : Vec d × Vec d ≃ᵐ Vec d × Vec d :=
        { toFun := fun p => (p.1 - p.2, p.2)
          invFun := fun p => (p.1 + p.2, p.2)
          left_inv := fun ⟨x, y⟩ => by ext <;> simp
          right_inv := fun ⟨z, y⟩ => by ext <;> simp
          measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
          measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
      have hmp_sh : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
        refine ⟨sh.measurable, Measure.ext fun s hs => ?_⟩
        rw [Measure.map_apply sh.measurable hs, ← lintegral_indicator_one hs,
          ← lintegral_indicator_one (sh.measurable hs),
          lintegral_prod_symm _ (measurable_one.indicator (sh.measurable hs)).aemeasurable,
          lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
        refine lintegral_congr fun y => ?_
        have hcomp : (fun x => (sh ⁻¹' s).indicator (1 : Vec d × Vec d → ENNReal) (x, y)) =
            fun x => s.indicator (1 : Vec d × Vec d → ENNReal) (x - y, y) := by
          ext x; by_cases h : (x - y, y) ∈ s
          · rw [Set.indicator_of_mem (show (x, y) ∈ sh ⁻¹' s from h), Set.indicator_of_mem h]; rfl
          · rw [Set.indicator_of_notMem (show (x, y) ∉ sh ⁻¹' s from h), Set.indicator_of_notMem h]
        rw [hcomp]
        exact lintegral_sub_right_eq_self (fun z => s.indicator (1 : Vec d × Vec d → ENNReal) (z, y)) y
      refine ⟨measurable_fst.sub measurable_snd, ?_⟩
      have hcomp_eq : (fun p : Vec d × Vec d => p.1 - p.2) = Prod.fst ∘ sh := rfl
      rw [hcomp_eq, ← Measure.map_map measurable_fst sh.measurable, hmp_sh.map_eq]
      exact (Measure.map_fst_prod (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))).symm ▸
        Measure.smul_absolutelyContinuous
    have hm_prod : AEMeasurable (fun p : Vec d × Vec d => ENNReal.ofReal (ρ p.2) * ‖f (p.1 - p.2) - f p.1‖ₑ)
        (volume.prod volume) :=
      ((ENNReal.continuous_ofReal.comp ((stdBump d hε).continuous_normed.comp continuous_snd)).aemeasurable).mul
        ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving hsub_mp).sub hf.aestronglyMeasurable.comp_fst).enorm
    calc ∫⁻ x : Vec d, ‖mollify ε hε f x - f x‖ₑ
        ≤ ∫⁻ x : Vec d, ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ := lintegral_mono hpt
      _ = ∫⁻ y : Vec d, ∫⁻ x : Vec d, ENNReal.ofReal (ρ y) * ‖f (x - y) - f x‖ₑ :=
          lintegral_lintegral_swap hm_prod
      _ = ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ∫⁻ x : Vec d, ‖f (x - y) - f x‖ₑ := by
          refine lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ y : Vec d, ENNReal.ofReal (ρ y) * ENNReal.ofReal δ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : ρ y = 0
          · simp [hy]
          · have hdiff_int : Integrable (fun x : Vec d => f (x - y) - f x) volume :=
              (hf.comp_sub_right y).sub hf
            rw [← ofReal_integral_norm_eq_lintegral_enorm hdiff_int]
            gcongr
            exact htrans y (hρ_supp y hy)
      _ = (∫⁻ y : Vec d, ENNReal.ofReal (ρ y)) * ENNReal.ofReal δ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal δ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (stdBump d hε).integrable_normed
            (Eventually.of_forall hρ_nn), hρ_int, ENNReal.ofReal_one, one_mul]
  have hdiff_int : Integrable (fun x : Vec d => mollify ε hε f x - f x) volume :=
    ⟨hmeas_mol.sub hf.aestronglyMeasurable, lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  have hint : Integrable (mollify ε hε f) volume := by
    have heq : mollify ε hε f = (fun x => mollify ε hε f x - f x) + f := by ext x; simp
    rw [heq]; exact hdiff_int.add hf
  refine ⟨hint, ?_⟩
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm hdiff_int, ← ENNReal.toReal_ofReal hδ]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

/-- Unconditional `L¹` integrability of `mollify ε hε f` for `f ∈ L¹(Vec d; E)`. -/
lemma mollify_integrable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec d → E} (hf : Integrable f volume) :
    Integrable (mollify ε hε f) volume := by
  refine (mollify_integrable_and_L1_error_bound hε hf (δ := 2 * ∫ x : Vec d, ‖f x‖)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)) fun y _ => ?_).1
  have hsh : Integrable (fun x : Vec d => f (x - y)) volume := hf.comp_sub_right y
  have hle : ∫ x : Vec d, ‖f (x - y) - f x‖ ≤ ∫ x : Vec d, (‖f (x - y)‖ + ‖f x‖) :=
    integral_mono (hsh.sub hf).norm (hsh.norm.add hf.norm) fun x => norm_sub_le _ _
  rw [integral_add hsh.norm hf.norm, integral_sub_right_eq_self (fun x => ‖f x‖) y] at hle
  linarith

/-- **Weak gradient commutes with mollification** at every interior point `x` with `closedBall x ε ⊆ Ω`. -/
theorem fderiv_mollify_eq_mollify_weakGrad {d : ℕ} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    {ε : ℝ} (hε : 0 < ε) {x : Vec d} (hx : Metric.closedBall x ε ⊆ Ω) (i : Fin d) :
    fderiv ℝ (mollify ε hε (Ω.indicator u)) x (stdBasis i) =
      (mollify ε hε (Ω.indicator g) x) i := by
  let ρ : Vec d → ℝ := (stdBump d hε).normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := (stdBump d hε).contDiff_normed
  have hρ_cs : HasCompactSupport ρ := (stdBump d hε).hasCompactSupport_normed
  have hu_loc : LocallyIntegrable (Ω.indicator u) volume :=
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu.1).locallyIntegrable one_le_two
  -- Differentiate convolution on the left: `∂_i (ρ ⋆ u_0)(x) = ∫ y, (∂_i ρ)(x - y) • u_0(y)`
  have hfd := hρ_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ_cd.of_le (by simp)) hu_loc x
  have happ := congrArg (fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) hfd.fderiv
  have hL : fderiv ℝ (mollify ε hε (Ω.indicator u)) x (stdBasis i) =
      ∫ y : Vec d, (fderiv ℝ ρ (x - y) (stdBasis i) : ℂ) * Ω.indicator u y := by
    rw [show mollify ε hε (Ω.indicator u) =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ω.indicator u from rfl, happ]
    rw [convolution_eq_swap]
    have hint_pre : Integrable (fun y : Vec d =>
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).precompL (Vec d)) (fderiv ℝ ρ (x - y))
          (Ω.indicator u y)) volume := by
      have hce := (hρ_cs.fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).precompL (Vec d))
        (hρ_cd.continuous_fderiv (by simp)) hu_loc x
      simpa only [sub_sub_cancel] using hce.comp_sub_left x
    have heval := (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).integral_comp_comm hint_pre
    change (ContinuousLinearMap.apply ℝ ℂ (stdBasis i))
        (∫ y : Vec d, ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).precompL (Vec d))
          (fderiv ℝ ρ (x - y)) (Ω.indicator u y)) = _
    rw [← heval]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Complex.real_smul]
  rw [hL]
  -- Define test function `φ(y) = ρ(x - y)` supported in `closedBall x ε ⊆ Ω`
  let φ : Vec d → ℝ := fun y => ρ (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_tsupp : tsupport φ ⊆ Metric.closedBall x ε := by
    have hsub : Function.support φ ⊆ Metric.closedBall x ε := fun y hy => by
      have h1 : x - y ∈ tsupport ρ := subset_tsupport ρ hy
      rw [(stdBump d hε).tsupport_normed_eq] at h1
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, stdBump] using h1
    exact closure_minimal hsub Metric.isClosed_closedBall
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport φ).trans hφ_tsupp)
  have hφ_supp : tsupport φ ⊆ Ω := hφ_tsupp.trans hx
  have hφ_deriv : ∀ y : Vec d, fderiv ℝ φ y (stdBasis i) = -(fderiv ℝ ρ (x - y) (stdBasis i)) := fun y => by
    have h1 : HasFDerivAt (fun z : Vec d => x - z) (0 - ContinuousLinearMap.id ℝ (Vec d)) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    have h2 := ((hρ_cd.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y h1
    have hcomp : φ = ρ ∘ fun z => x - z := rfl
    rw [hcomp, h2.fderiv]
    simp
  have hweak := hu.2.2 φ hφ_cd hφ_cs hφ_supp i
  -- Convert `∫ y in Ω, ...` to `∫ y, ...` using `tsupport φ ⊆ Ω`
  have hLHS : ∫ y : Vec d, (fderiv ℝ ρ (x - y) (stdBasis i) : ℂ) * Ω.indicator u y =
      -∫ y in Ω, (fderiv ℝ φ y (stdBasis i) : ℂ) * u y := by
    rw [← integral_neg, ← integral_indicator hΩ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hφ_deriv y]; push_cast; ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  have hRHS : (mollify ε hε (Ω.indicator g) x) i = ∫ y in Ω, (φ y : ℂ) * g y i := by
    rw [mollify_apply_swap]
    have hg_loc : LocallyIntegrable (Ω.indicator g) volume :=
      ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu.2.1).locallyIntegrable one_le_two
    have hint_g : Integrable (fun y : Vec d => ρ (x - y) • Ω.indicator g y) volume := by
      have hce := hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (stdBump d hε).continuous_normed hg_loc x
      convert hce.comp_sub_left x using 1
      funext y
      simp [sub_sub_cancel]
    have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hint_g
    change (EuclideanSpace.proj (𝕜 := ℂ) i) (∫ y : Vec d, ρ (x - y) • Ω.indicator g y) = _
    rw [← hproj, ← integral_indicator hΩ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · simp [Set.indicator_of_mem hy, φ, Complex.real_smul]
    · simp [Set.indicator_of_notMem hy]
  rw [hLHS, hweak, neg_neg, hRHS]

/-! ### 2. Smooth Globally Lipschitz Chain Rule on Any Open `Ω ⊆ ℝ^d` -/

/-- **Smooth Globally Lipschitz Chain Rule** on any open `Ω ⊆ ℝ^d`:
if `u ∈ H¹(Ω)` has weak gradient `g` and `F : ℂ → ℂ` is `C¹` (over `ℝ`) with `F 0 = 0` and
uniformly bounded derivative `‖fderiv ℝ F z‖ ≤ L`, then `F ∘ u ∈ H¹(Ω)` with weak gradient
`x ↦ (DF(u x)(g x i))_i`. -/
theorem HasWeakGradOn.comp_contDiff_lipschitz {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {L : ℝ} (hL : 0 ≤ L) (hFL : ∀ z : ℂ, ‖fderiv ℝ F z‖ ≤ L) :
    HasWeakGradOn Ω (fun x => F (u x))
      (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => fderiv ℝ F (u x) (g x i)) := by
  have hLip : ∀ z₁ z₂ : ℂ, ‖F z₁ - F z₂‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ z₂ =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hF.differentiable (by simp) z)) (fun z _ => hFL z)
      (Set.mem_univ z₂) (Set.mem_univ z₁)
  have hF_bd : ∀ z : ℂ, ‖F z‖ ≤ L * ‖z‖ := fun z => by
    simpa [hF0] using hLip z 0
  have hmem_Fu : MemLp (fun x => F (u x)) 2 (volume.restrict Ω) := by
    refine (hu.1.norm.const_mul L).mono'
      (hF.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => hF_bd (u x))
  let gF : Vec d → VecC d := fun x =>
    (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => fderiv ℝ F (u x) (g x i)
  have hmem_gF : MemLp gF 2 (volume.restrict Ω) := by
    have hmeas_gF : AEStronglyMeasurable gF (volume.restrict Ω) := by
      have heq : gF = fun x => ∑ i : Fin d, (fderiv ℝ F (u x) (g x i)) • EuclideanSpace.single i (1 : ℂ) := by
        ext x j
        simp [gF, WithLp.equiv_symm_apply, Finset.sum_apply, Pi.single_apply]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      have hDF : AEStronglyMeasurable (fun x => fderiv ℝ F (u x)) (volume.restrict Ω) :=
        (hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable hu.1.aestronglyMeasurable
      have hgi : AEStronglyMeasurable (fun x => g x i) (volume.restrict Ω) :=
        (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
      have happ_m : AEStronglyMeasurable (fun x => fderiv ℝ F (u x) (g x i)) (volume.restrict Ω) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp_aestronglyMeasurable
          (hDF.prodMk hgi)
      exact happ_m.smul aestronglyMeasurable_const
    refine (hu.2.1.norm.const_mul L).mono' hmeas_gF (Eventually.of_forall fun x => ?_)
    have hsq : ‖gF x‖ ^ 2 ≤ (L * ‖g x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖fderiv ℝ F (u x) (g x i)‖ ≤ L * ‖g x i‖ :=
        ((fderiv ℝ F (u x)).le_opNorm (g x i)).trans (mul_le_mul_of_nonneg_right (hFL (u x)) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa only [gF, WithLp.equiv_symm_apply, mul_pow] using h2
    have hnn1 : 0 ≤ ‖gF x‖ := norm_nonneg _
    have hnn2 : 0 ≤ L * ‖g x‖ := mul_nonneg hL (norm_nonneg _)
    nlinarith
  refine ⟨hmem_Fu, hmem_gF, fun φ hφ hc hsupp i => ?_⟩
  -- Pick `N : ℕ` so that `∀ n ≥ N, ∀ x ∈ tsupport φ, closedBall x (1 / (n + 1)) ⊆ Ω`
  have hdist_pos : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ tsupport φ, Metric.closedBall x r₀ ⊆ Ω := by
    by_cases hne : (tsupport φ).Nonempty
    · have hcover : ∀ x ∈ tsupport φ, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ Ω := fun x hx => by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x (hsupp hx)
        exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
      choose r hr_pos hr_sub using hcover
      have hopen : ∀ x : tsupport φ, IsOpen (Metric.ball (x : Vec d) (r x x.2)) := fun x =>
        Metric.isOpen_ball
      have hsub_cov : tsupport φ ⊆ ⋃ x : tsupport φ, Metric.ball (x : Vec d) (r x x.2) := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
      obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ hopen hsub_cov
      have ht_ne : t.Nonempty := by
        obtain ⟨x0, hx0⟩ := hne
        have hmem := ht hx0
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨y, hy, _⟩ := hmem
        exact ⟨y, hy⟩
      let r₀ : ℝ := (t.inf' ht_ne fun y => r y y.2) / 2
      have hr₀_pos : 0 < r₀ := by
        apply half_pos
        rw [Finset.lt_inf'_iff]
        intro y _; exact hr_pos y y.2
      refine ⟨r₀, hr₀_pos, fun x hx z hz => ?_⟩
      have hmem := ht hx
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hy_t, hx_ball⟩ := hmem
      have hr0_le : r₀ ≤ r y y.2 / 2 := by
        dsimp only [r₀]; gcongr; exact Finset.inf'_le (fun w : tsupport φ => r w w.2) hy_t
      have hdist_zy : dist z (y : Vec d) < 2 * r y y.2 := by
        have h1 : dist z x ≤ r₀ := Metric.mem_closedBall.mp hz
        have h2 : dist x (y : Vec d) < r y y.2 := Metric.mem_ball.mp hx_ball
        linarith [dist_triangle z x (y : Vec d)]
      exact hr_sub y y.2 hdist_zy
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx => by simp [hne] at hx⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hdist_pos
  -- Sequence of mollified functions `u_n = mollify (1/(n+1)) (Ω.indicator u)`
  let u₀ : Vec d → ℂ := Ω.indicator u
  let g₀ : Vec d → VecC d := Ω.indicator g
  have hu₀_L2 : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hu.1
  have hg₀_L2 : MemLp g₀ 2 volume := (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hu.2.1
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp only [eps]; positivity
  let un : ℕ → Vec d → ℂ := fun n => mollify (eps n) (heps_pos n) u₀
  let gn : ℕ → Vec d → VecC d := fun n => mollify (eps n) (heps_pos n) g₀
  -- For `eps n ≤ r₀`, classical IBP holds on `F ∘ un n` against `φ`
  have hibp_n : ∀ᶠ n : ℕ in atTop,
      ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (un n x) =
        -∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i) := by
    have hev : ∀ᶠ n : ℕ in atTop, eps n ≤ r₀ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hr₀_pos))
    filter_upwards [hev] with n hn
    have hFun_cd : ContDiff ℝ 1 (fun x => F (un n x)) :=
      hF.comp ((mollify_contDiff (heps_pos n) (hu₀_L2.locallyIntegrable one_le_two)).of_le (by simp))
    have hfd_Fun : ∀ x : Vec d, x ∈ tsupport φ →
        fderiv ℝ (fun y => F (un n y)) x (stdBasis i) = fderiv ℝ F (un n x) (gn n x i) := fun x hx => by
      have h1 := (hF.differentiable (by simp) (un n x)).hasFDerivAt
      have h2 := ((mollify_contDiff (heps_pos n) (hu₀_L2.locallyIntegrable one_le_two)).differentiable
        (by simp) x).hasFDerivAt
      have hcomp := h1.comp x h2
      have hfn : (fun y => F (un n y)) = F ∘ un n := rfl
      rw [hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      congr 1
      exact fderiv_mollify_eq_mollify_weakGrad hΩ.measurableSet hu (heps_pos n)
        ((Metric.closedBall_subset_closedBall hn).trans (hr₀_sub x hx)) i
    -- Apply Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` on `ℝ^d`
    let φC : Vec d → ℂ := fun x => (φ x : ℂ)
    have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
    have hcφC : HasCompactSupport φC := hc.comp_left Complex.ofReal_zero
    have hderiv_φC : ∀ x, fderiv ℝ φC x (stdBasis i) = (fderiv ℝ φ x (stdBasis i) : ℂ) := fun x => by
      have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
      have hfn : φC = Complex.ofRealCLM ∘ φ := rfl
      rw [hfn, h2.fderiv]; rfl
    have hdφ_cont : Continuous (fun x => fderiv ℝ φC x (stdBasis i)) :=
      (hφC.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φC x (stdBasis i)) :=
      (hcφC.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
    have hdFun_cont : Continuous (fun x => fderiv ℝ (fun y => F (un n y)) x (stdBasis i)) :=
      (hFun_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := φC) (g := fun x => F (un n x)) (v := stdBasis i)
      ((hdφ_cont.mul hFun_cd.continuous).integrable_of_hasCompactSupport hdφ_cs.mul_right)
      ((hφC.continuous.mul hdFun_cont).integrable_of_hasCompactSupport hcφC.mul_right)
      ((hφC.continuous.mul hFun_cd.continuous).integrable_of_hasCompactSupport hcφC.mul_right)
      (fun x _ => hφC.differentiable (by simp) x)
      (fun x _ => hFun_cd.differentiable (by simp) x)
    have hLfull : ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (un n x) =
        ∫ x : Vec d, fderiv ℝ φC x (stdBasis i) * F (un n x) := by
      simp_rw [← hderiv_φC]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp (tsupport_fderiv_subset ℝ hmem))
      rw [hderiv_φC, h0]; simp
    have hRfull : ∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i) =
        ∫ x : Vec d, φC x * fderiv ℝ (fun y => F (un n y)) x (stdBasis i) := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ tsupport φ
      · rw [Set.indicator_of_mem (hsupp hx), hfd_Fun x hx]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hxΩ : x ∈ Ω
        · simp [Set.indicator_of_mem hxΩ, φC, h0]
        · simp [Set.indicator_of_notMem hxΩ, φC, h0]
    rw [hLfull, hRfull, hibp, neg_neg]
  -- Now prove `un n → u₀` in `L²` and a.e., and `gn n → g₀` in `L²`!
  have hun_L2 : Tendsto (fun n : ℕ => ∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have htr := tendsto_integral_norm_sub_translate_sq hu₀_L2
    rw [Metric.tendsto_nhds_nhds] at htr
    obtain ⟨η, hη_pos, hη⟩ := htr (δ / 2) (half_pos hδ)
    have hev : ∀ᶠ n : ℕ in atTop, eps n < η :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    have hbd := (mollify_memLp_and_error_bound (heps_pos n) hu₀_L2 (half_pos hδ).le
      (fun y hy => by
        have hlt : dist y 0 < η := by
          rw [dist_zero_right]; exact lt_of_le_of_lt hy (hN n hn)
        have hres := hη hlt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hres
        exact hres.le)).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    linarith
  have hgn_L2 : Tendsto (fun n : ℕ => ∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have htr := tendsto_integral_norm_sub_translate_sq hg₀_L2
    rw [Metric.tendsto_nhds_nhds] at htr
    obtain ⟨η, hη_pos, hη⟩ := htr (δ / 2) (half_pos hδ)
    have hev : ∀ᶠ n : ℕ in atTop, eps n < η :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    have hbd := (mollify_memLp_and_error_bound (heps_pos n) hg₀_L2 (half_pos hδ).le
      (fun y hy => by
        have hlt : dist y 0 < η := by
          rw [dist_zero_right]; exact lt_of_le_of_lt hy (hN n hn)
        have hres := hη hlt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hres
        exact hres.le)).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    linarith
  have hun_ae : ∀ᵐ x ∂(volume : Measure (Vec d)), Tendsto (fun n : ℕ => un n x) atTop (𝓝 (u₀ x)) :=
    mollify_ae_tendsto (hu₀_L2.locallyIntegrable one_le_two)
  -- Helper: Cauchy–Schwarz `‖∫ x in Ω, ψ(x) * v(x)‖ ≤ √(∫ |ψ|²) * √(∫ |v|²)`
  have hcs_L2 : ∀ (ψ : Vec d → ℝ) (v : Vec d → ℂ),
      MemLp ψ 2 (volume.restrict Ω) → MemLp v 2 (volume.restrict Ω) →
      ‖∫ x in Ω, (ψ x : ℂ) * v x‖ ≤
        Real.sqrt (∫ x in Ω, |ψ x| ^ 2) * Real.sqrt (∫ x in Ω, ‖v x‖ ^ 2) := fun ψ v hψ hv => by
    have htri : ‖∫ x in Ω, (ψ x : ℂ) * v x‖ ≤ ∫ x in Ω, |ψ x| * ‖v x‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod_int : Integrable (fun x => |ψ x| * ‖v x‖) (volume.restrict Ω) :=
      hψ.norm.integrable_mul hv.norm
    have hsq1 : Integrable (fun x => |ψ x| ^ 2) (volume.restrict Ω) := hψ.norm.integrable_sq
    have hsq2 : Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict Ω) := hv.norm.integrable_sq
    -- Quadratic discriminant `∀ t, 0 ≤ ∫ (t |ψ| - ‖v‖)²`
    have hsq_le : (∫ x in Ω, |ψ x| * ‖v x‖) ^ 2 ≤
        (∫ x in Ω, |ψ x| ^ 2) * (∫ x in Ω, ‖v x‖ ^ 2) := by
      set A := ∫ x in Ω, |ψ x| ^ 2
      set B := ∫ x in Ω, ‖v x‖ ^ 2
      set C := ∫ x in Ω, |ψ x| * ‖v x‖
      have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
      rcases hA_nn.eq_or_lt with hA0 | hApos
      · have hzero : ∀ᵐ x ∂(volume.restrict Ω), |ψ x| ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hsq1).mp hA0.symm
        have hC0 : C = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hzero] with x hx
          have h0 : |ψ x| = 0 := sq_eq_zero_iff.mp hx
          simp [h0]
        simp [hC0, ← hA0]
      · have hq : 0 ≤ ∫ x in Ω, ((C / A) * |ψ x| - ‖v x‖) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun x => ((C / A) * |ψ x| - ‖v x‖) ^ 2) =
            fun x => ((C / A) ^ 2 * |ψ x| ^ 2 - 2 * (C / A) * (|ψ x| * ‖v x‖)) + ‖v x‖ ^ 2 := by
          ext x; ring
        have hsub1 : Integrable (fun x => (C / A) ^ 2 * |ψ x| ^ 2 - 2 * (C / A) * (|ψ x| * ‖v x‖))
            (volume.restrict Ω) := (hsq1.const_mul _).sub (hprod_int.const_mul _)
        rw [hexp, integral_add hsub1 hsq2,
          integral_sub (hsq1.const_mul _) (hprod_int.const_mul _),
          integral_const_mul, integral_const_mul] at hq
        have hmul := mul_nonneg hApos.le hq
        have halg : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
          field_simp [hApos.ne']; ring
        linarith
    have h1_nn : 0 ≤ ‖∫ x in Ω, (ψ x : ℂ) * v x‖ := norm_nonneg _
    have h2_nn : 0 ≤ Real.sqrt (∫ x in Ω, |ψ x| ^ 2) * Real.sqrt (∫ x in Ω, ‖v x‖ ^ 2) := by positivity
    have hsq_final : ‖∫ x in Ω, (ψ x : ℂ) * v x‖ ^ 2 ≤
        (Real.sqrt (∫ x in Ω, |ψ x| ^ 2) * Real.sqrt (∫ x in Ω, ‖v x‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact (pow_le_pow_left₀ h1_nn htri 2).trans hsq_le
    nlinarith
  -- LHS limit: `∫_Ω ∂_i φ * F(un n) → ∫_Ω ∂_i φ * F(u)`
  have hL_lim : Tendsto (fun n : ℕ => ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (un n x))
      atTop (𝓝 (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (u x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
    have hdφ_L2 : MemLp (fun x => fderiv ℝ φ x (stdBasis i)) 2 (volume.restrict Ω) :=
      (hdφ_cont.memLp_of_hasCompactSupport hdφ_cs).restrict Ω
    set Cφ : ℝ := Real.sqrt (∫ x in Ω, |fderiv ℝ φ x (stdBasis i)| ^ 2)
    have hdom : Tendsto (fun n : ℕ => Cφ * L * Real.sqrt (∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hun_L2).const_mul (Cφ * L)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdom
    have hun_mem : MemLp (un n) 2 (volume.restrict Ω) := (mollify_memLp (heps_pos n) hu₀_L2).restrict Ω
    have hFun_mem : MemLp (fun x => F (un n x)) 2 (volume.restrict Ω) :=
      (hun_mem.norm.const_mul L).mono' (hF.continuous.comp_aestronglyMeasurable hun_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x => hF_bd (un n x))
    have hsub_int : (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (un n x)) -
        (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (u x)) =
        ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (F (un n x) - F (u x)) := by
      rw [← integral_sub (integrable_contDiff_mul_memLp hFun_mem hdφ_cont hdφ_cs)
        (integrable_contDiff_mul_memLp hmem_Fu hdφ_cont hdφ_cs)]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsub_int]
    have hdiff_mem : MemLp (fun x => F (un n x) - F (u x)) 2 (volume.restrict Ω) :=
      hFun_mem.sub hmem_Fu
    have hcs1 := hcs_L2 (fun x => fderiv ℝ φ x (stdBasis i)) (fun x => F (un n x) - F (u x)) hdφ_L2 hdiff_mem
    have hnorm_le : ∫ x in Ω, ‖F (un n x) - F (u x)‖ ^ 2 ≤
        L ^ 2 * ∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2 := by
      have hsub_L2 : MemLp (fun x : Vec d => un n x - u₀ x) 2 volume :=
        (mollify_memLp (heps_pos n) hu₀_L2).sub hu₀_L2
      calc ∫ x in Ω, ‖F (un n x) - F (u x)‖ ^ 2
          ≤ ∫ x in Ω, L ^ 2 * ‖un n x - u₀ x‖ ^ 2 := by
            refine setIntegral_mono_on hdiff_mem.norm.integrable_sq
              (hsub_L2.norm.integrable_sq.const_mul (L ^ 2)).restrict hΩ.measurableSet fun x hx => ?_
            have h1 := hLip (un n x) (u x)
            have h2 : u₀ x = u x := Set.indicator_of_mem hx u
            rw [h2]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            simpa only [mul_pow] using hsq
        _ = L ^ 2 * ∫ x in Ω, ‖un n x - u₀ x‖ ^ 2 := integral_const_mul _ _
        _ ≤ L ^ 2 * ∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
            exact setIntegral_le_integral hsub_L2.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    calc ‖∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (F (un n x) - F (u x))‖
        ≤ Cφ * Real.sqrt (∫ x in Ω, ‖F (un n x) - F (u x)‖ ^ 2) := hcs1
      _ ≤ Cφ * Real.sqrt (L ^ 2 * ∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_le) (Real.sqrt_nonneg _)
      _ = Cφ * L * Real.sqrt (∫ x : Vec d, ‖un n x - u₀ x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL, mul_assoc]
  -- RHS limit: `-∫_Ω φ * DF(un n)(gn n i) → -∫_Ω φ * DF(u)(g i)`
  have hR_lim : Tendsto (fun n : ℕ => -∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i))
      atTop (𝓝 (-∫ x in Ω, (φ x : ℂ) * gF x i)) := by
    refine Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hφ_L2 : MemLp φ 2 (volume.restrict Ω) := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
    set Cφ0 : ℝ := Real.sqrt (∫ x in Ω, |φ x| ^ 2)
    -- Split `DF(un n)(gn n i) - DF(u)(g i) = DF(un n)(gn n i - g i) + (DF(un n) - DF(u))(g i)`
    have hterm1_lim : Tendsto (fun n : ℕ => Cφ0 * L * Real.sqrt (∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hgn_L2).const_mul (Cφ0 * L)
    have hterm2_lim : Tendsto (fun n : ℕ =>
        ∫ x in Ω, ‖(φ x : ℂ) * (fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i))‖)
        atTop (𝓝 0) := by
      have hdom_int : Integrable (fun x => (2 * L) * (‖(φ x : ℂ) * g x i‖)) (volume.restrict Ω) :=
        (integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hu.2.1 i) hφ.continuous hc).norm.const_mul (2 * L)
      have hzero : ∫ _x in Ω, (0 : ℝ) = 0 := integral_zero _ _
      rw [← hzero]
      refine tendsto_integral_of_dominated_convergence (fun x => (2 * L) * ‖(φ x : ℂ) * g x i‖)
        ?_ hdom_int ?_ ?_
      · intro n
        have hDF : AEStronglyMeasurable (fun x => fderiv ℝ F (un n x)) (volume.restrict Ω) :=
          ((hF.continuous_fderiv (by simp)).comp
            (mollify_contDiff (heps_pos n) (hu₀_L2.locallyIntegrable one_le_two)).continuous).aestronglyMeasurable
        have hDF0 : AEStronglyMeasurable (fun x => fderiv ℝ F (u x)) (volume.restrict Ω) :=
          (hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable hu.1.aestronglyMeasurable
        have hgi : AEStronglyMeasurable (fun x => g x i) (volume.restrict Ω) :=
          (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
        have hDF_g := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp_aestronglyMeasurable
          (hDF.prodMk hgi)
        have hDF0_g := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp_aestronglyMeasurable
          (hDF0.prodMk hgi)
        exact ((Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable.mul
          (hDF_g.sub hDF0_g)).norm
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
        have hdiff_le : ‖fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i)‖ ≤ 2 * L * ‖g x i‖ := by
          have h1 := ((fderiv ℝ F (un n x)).le_opNorm (g x i)).trans
            (mul_le_mul_of_nonneg_right (hFL (un n x)) (norm_nonneg _))
          have h2 := ((fderiv ℝ F (u x)).le_opNorm (g x i)).trans
            (mul_le_mul_of_nonneg_right (hFL (u x)) (norm_nonneg _))
          linarith [norm_sub_le (fderiv ℝ F (un n x) (g x i)) (fderiv ℝ F (u x) (g x i))]
        calc ‖(φ x : ℂ)‖ * ‖fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i)‖
            ≤ ‖(φ x : ℂ)‖ * (2 * L * ‖g x i‖) := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
          _ = (2 * L) * (‖(φ x : ℂ)‖ * ‖g x i‖) := by ring
      · filter_upwards [ae_restrict_of_ae hun_ae, ae_restrict_mem hΩ.measurableSet] with x hx_lim hxΩ
        dsimp only [u₀] at hx_lim
        rw [Set.indicator_of_mem hxΩ u] at hx_lim
        have hDF_lim : Tendsto (fun n => fderiv ℝ F (un n x)) atTop (𝓝 (fderiv ℝ F (u x))) :=
          ((hF.continuous_fderiv (by simp)).tendsto (u x)).comp hx_lim
        have happ_lim : Tendsto (fun n => fderiv ℝ F (un n x) (g x i)) atTop (𝓝 (fderiv ℝ F (u x) (g x i))) :=
          ((ContinuousLinearMap.apply ℝ ℂ (g x i)).continuous.tendsto _).comp hDF_lim
        have hsub_lim : Tendsto (fun n => (φ x : ℂ) * (fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i)))
            atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (φ x : ℂ))).mul
            (happ_lim.sub (tendsto_const_nhds (x := fderiv ℝ F (u x) (g x i)))))
        simpa using hsub_lim.norm
    have hsum_lim : Tendsto (fun n : ℕ =>
        Cφ0 * L * Real.sqrt (∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2) +
        ∫ x in Ω, ‖(φ x : ℂ) * (fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i))‖)
        atTop (𝓝 0) := by
      simpa using hterm1_lim.add hterm2_lim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum_lim
    have hgn_mem : MemLp (gn n) 2 (volume.restrict Ω) := (mollify_memLp (heps_pos n) hg₀_L2).restrict Ω
    have hDF_gn_mem : MemLp (fun x => fderiv ℝ F (un n x) (gn n x i)) 2 (volume.restrict Ω) := by
      have hDF : AEStronglyMeasurable (fun x => fderiv ℝ F (un n x)) (volume.restrict Ω) :=
        ((hF.continuous_fderiv (by simp)).comp
          (mollify_contDiff (heps_pos n) (hu₀_L2.locallyIntegrable one_le_two)).continuous).aestronglyMeasurable
      have hgni : MemLp (fun x => gn n x i) 2 (volume.restrict Ω) := hasWeakGradOn_coord_memLp hgn_mem i
      have hm_app := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp_aestronglyMeasurable
        (hDF.prodMk hgni.aestronglyMeasurable)
      refine (hgni.norm.const_mul L).mono' hm_app
        (Eventually.of_forall fun x =>
          ((fderiv ℝ F (un n x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hFL _) (norm_nonneg _)))
    have hDF_g_mem : MemLp (fun x => fderiv ℝ F (un n x) (g x i)) 2 (volume.restrict Ω) := by
      have hDF : AEStronglyMeasurable (fun x => fderiv ℝ F (un n x)) (volume.restrict Ω) :=
        ((hF.continuous_fderiv (by simp)).comp
          (mollify_contDiff (heps_pos n) (hu₀_L2.locallyIntegrable one_le_two)).continuous).aestronglyMeasurable
      have hgi : MemLp (fun x => g x i) 2 (volume.restrict Ω) := hasWeakGradOn_coord_memLp hu.2.1 i
      have hm_app := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp_aestronglyMeasurable
        (hDF.prodMk hgi.aestronglyMeasurable)
      refine (hgi.norm.const_mul L).mono' hm_app
        (Eventually.of_forall fun x =>
          ((fderiv ℝ F (un n x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hFL _) (norm_nonneg _)))
    have hgF_i : MemLp (fun x => gF x i) 2 (volume.restrict Ω) := hasWeakGradOn_coord_memLp hmem_gF i
    have hsplit_int : (∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i)) -
        (∫ x in Ω, (φ x : ℂ) * gF x i) =
        (∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i - g x i)) +
        (∫ x in Ω, (φ x : ℂ) * (fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i))) := by
      have hI1 := integrable_contDiff_mul_memLp hDF_gn_mem hφ.continuous hc
      have hI2 := integrable_contDiff_mul_memLp hDF_g_mem hφ.continuous hc
      have hI3 := integrable_contDiff_mul_memLp hgF_i hφ.continuous hc
      have hA : (∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i)) -
          (∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (g x i)) =
          ∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i - g x i) := by
        rw [← integral_sub hI1 hI2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [map_sub]; ring
      have hB : (∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (g x i)) -
          (∫ x in Ω, (φ x : ℂ) * gF x i) =
          ∫ x in Ω, (φ x : ℂ) * (fderiv ℝ F (un n x) (g x i) - fderiv ℝ F (u x) (g x i)) := by
        rw [← integral_sub hI2 hI3]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [gF, WithLp.equiv_symm_apply]; ring
      linear_combination hA + hB
    rw [hsplit_int]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_le_integral_norm _))
    have hdiff_g : MemLp (fun x => fderiv ℝ F (un n x) (gn n x i - g x i)) 2 (volume.restrict Ω) := by
      have heq : (fun x => fderiv ℝ F (un n x) (gn n x i - g x i)) =
          fun x => fderiv ℝ F (un n x) (gn n x i) - fderiv ℝ F (un n x) (g x i) := by
        ext x; exact map_sub _ _ _
      rw [heq]; exact hDF_gn_mem.sub hDF_g_mem
    have hcs1 := hcs_L2 φ (fun x => fderiv ℝ F (un n x) (gn n x i - g x i)) hφ_L2 hdiff_g
    have hnorm_le : ∫ x in Ω, ‖fderiv ℝ F (un n x) (gn n x i - g x i)‖ ^ 2 ≤
        L ^ 2 * ∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2 := by
      have hsub_L2 : MemLp (fun x : Vec d => gn n x - g₀ x) 2 volume :=
        (mollify_memLp (heps_pos n) hg₀_L2).sub hg₀_L2
      calc ∫ x in Ω, ‖fderiv ℝ F (un n x) (gn n x i - g x i)‖ ^ 2
          ≤ ∫ x in Ω, L ^ 2 * ‖gn n x - g₀ x‖ ^ 2 := by
            refine setIntegral_mono_on hdiff_g.norm.integrable_sq
              (hsub_L2.norm.integrable_sq.const_mul (L ^ 2)).restrict hΩ.measurableSet fun x hx => ?_
            have h1 : ‖fderiv ℝ F (un n x) (gn n x i - g x i)‖ ≤ L * ‖gn n x i - g x i‖ :=
              ((fderiv ℝ F (un n x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hFL _) (norm_nonneg _))
            have h2 : ‖gn n x i - g x i‖ ≤ ‖gn n x - g₀ x‖ := by
              have hg0 : g₀ x = g x := Set.indicator_of_mem hx g
              rw [hg0]
              have := PiLp.norm_apply_le (gn n x - g x) i
              simpa [PiLp.sub_apply] using this
            have h3 : ‖fderiv ℝ F (un n x) (gn n x i - g x i)‖ ≤ L * ‖gn n x - g₀ x‖ :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hL)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
            simpa only [mul_pow] using hsq
        _ = L ^ 2 * ∫ x in Ω, ‖gn n x - g₀ x‖ ^ 2 := integral_const_mul _ _
        _ ≤ L ^ 2 * ∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
            exact setIntegral_le_integral hsub_L2.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    calc ‖∫ x in Ω, (φ x : ℂ) * fderiv ℝ F (un n x) (gn n x i - g x i)‖
        ≤ Cφ0 * Real.sqrt (∫ x in Ω, ‖fderiv ℝ F (un n x) (gn n x i - g x i)‖ ^ 2) := hcs1
      _ ≤ Cφ0 * Real.sqrt (L ^ 2 * ∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_le) (Real.sqrt_nonneg _)
      _ = Cφ0 * L * Real.sqrt (∫ x : Vec d, ‖gn n x - g₀ x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL, mul_assoc]
  exact tendsto_nhds_unique (hL_lim.congr' hibp_n) hR_lim

/-! ### 3. Level-Set Zero-Gradient, `|u| ∈ H¹`, Diamagnetic Inequality, and `u_+ ∈ H¹` -/

/-- Helper: real Fréchet derivative of `z ↦ ‖z‖²` on `ℂ` is `h ↦ 2 Re(conj z * h)`. -/
private lemma hasFDerivAt_norm_sq_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • (innerSL ℝ z)) z := by
  have h : HasFDerivAt (fun w : ℂ => ⟪w, w⟫_ℝ) _ z :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) z).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) z)
  have heq : (fun w : ℂ => ⟪w, w⟫_ℝ) = fun w : ℂ => ‖w‖ ^ 2 := by
    ext w; exact real_inner_self_eq_norm_sq w
  rw [heq] at h
  convert h using 1
  ext h'
  simp [innerSL_apply_apply, real_inner_comm]
  ring

/-- Smooth approximation `F_ε(z) = (‖z‖² / (‖z‖² + ε²)) • z` for the level-set zero-gradient lemma. -/
private def levelCut (ε : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ 2 / (‖z‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) * z

private lemma hasFDerivAt_levelCut {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (levelCut ε)
      ((‖z‖ ^ 2 / (‖z‖ ^ 2 + ε ^ 2)) • ContinuousLinearMap.id ℝ ℂ +
        (((2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) * z) •
          (Complex.ofRealCLM.comp (innerSL ℝ z))) z := by
  have hden_pos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hnum := hasFDerivAt_norm_sq_complex z
  have hden := hnum.add_const (ε ^ 2)
  have hinv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt z hden
  have hquot : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 / (‖w‖ ^ 2 + ε ^ 2))
      ((2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) • innerSL ℝ z) z := by
    have hm := hnum.mul hinv
    have hfn : ((fun w : ℂ => ‖w‖ ^ 2) * (Inv.inv ∘ fun w : ℂ => ‖w‖ ^ 2 + ε ^ 2)) =
        fun w : ℂ => ‖w‖ ^ 2 / (‖w‖ ^ 2 + ε ^ 2) := by
      ext w; simp [div_eq_mul_inv]
    rw [hfn] at hm
    convert hm using 1
    ext h'
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply]
    field_simp [hden_pos.ne']
    ring
  have hquotC := Complex.ofRealCLM.hasFDerivAt.comp z hquot
  have hprod := hquotC.mul (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) z)
  have hfn_cut : ((Complex.ofRealCLM ∘ fun w : ℂ => ‖w‖ ^ 2 / (‖w‖ ^ 2 + ε ^ 2)) * id) = levelCut ε := by
    ext w; simp [levelCut]
  rw [hfn_cut] at hprod
  convert hprod using 1
  ext h'
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, innerSL_apply_apply, smul_eq_mul,
    Function.comp_apply, id_eq]
  push_cast
  ring

private lemma norm_fderiv_levelCut_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (levelCut ε) z‖ ≤ 3 / 2 := by
  rw [(hasFDerivAt_levelCut hε z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_
  have hden_pos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, innerSL_apply_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖((‖z‖ ^ 2 / (‖z‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) * h‖ ≤ 1 * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr (by linarith [sq_nonneg ε])) (norm_nonneg _)
  have h2 : ‖(((2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) * z) * (⟪z, h⟫_ℝ : ℂ)‖ ≤ (1 / 2) * ‖h‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have hcs : |⟪z, h⟫_ℝ| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
    have ham : 4 * (‖z‖ ^ 2 * ε ^ 2) ≤ (‖z‖ ^ 2 + ε ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖z‖ ^ 2 - ε ^ 2)]
    have hfrac : 2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 * ‖z‖ ^ 2 ≤ 1 / 2 := by
      have : 2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 * ‖z‖ ^ 2 = (2 * (‖z‖ ^ 2 * ε ^ 2)) / (‖z‖ ^ 2 + ε ^ 2) ^ 2 := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) * ‖z‖ * |⟪z, h⟫_ℝ|
        ≤ (2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2) * ‖z‖ * (‖z‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 * ‖z‖ ^ 2) * ‖h‖ := by ring
      _ ≤ (1 / 2) * ‖h‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
  linarith

/-- **General `C¹`-Approximation Limit Theorem for Weak Gradients**:
If `F_n : ℂ → ℂ` are `C¹` with `F_n 0 = 0`, uniformly bounded derivative `‖DF_n(z)‖ ≤ L`,
and converge pointwise `F_n(z) → F(z)` and `DF_n(z)[h] → G(z, h)` for all `z, h : ℂ`, then
for any open `Ω` and `HasWeakGradOn Ω u g`, `F ∘ u ∈ H¹(Ω)` with weak gradient `(G(u x, g x i))_i`. -/
theorem HasWeakGradOn.of_tendsto_approx {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    {Fn : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {G : ℂ → ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hFn_cd : ∀ n, ContDiff ℝ 1 (Fn n))
    (hFn0 : ∀ n, Fn n 0 = 0)
    (hFnL : ∀ n z, ‖fderiv ℝ (Fn n) z‖ ≤ L)
    (hF_lim : ∀ z, Tendsto (fun n => Fn n z) atTop (𝓝 (F z)))
    (hG_lim : ∀ z h, Tendsto (fun n => fderiv ℝ (Fn n) z h) atTop (𝓝 (G z h))) :
    HasWeakGradOn Ω (fun x => F (u x))
      (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => G (u x) (g x i)) := by
  have hweak_n : ∀ n, HasWeakGradOn Ω (fun x => Fn n (u x))
      (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => fderiv ℝ (Fn n) (u x) (g x i)) :=
    fun n => HasWeakGradOn.comp_contDiff_lipschitz hΩ hu (hFn_cd n) (hFn0 n) hL (hFnL n)
  have hFn_bd : ∀ n z, ‖Fn n z‖ ≤ L * ‖z‖ := fun n z => by
    have hLip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hFn_cd n).differentiable (by simp) w) (fun w _ => hFnL n w)
      (Set.mem_univ 0) (Set.mem_univ z)
    simpa [hFn0 n] using hLip
  have hF_bd : ∀ z, ‖F z‖ ≤ L * ‖z‖ := fun z =>
    le_of_tendsto ((hF_lim z).norm) (Eventually.of_forall fun n => hFn_bd n z)
  have hG_bd : ∀ z h, ‖G z h‖ ≤ L * ‖h‖ := fun z h =>
    le_of_tendsto ((hG_lim z h).norm) (Eventually.of_forall fun n =>
      ((fderiv ℝ (Fn n) z).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hFnL n z) (norm_nonneg _)))
  have hmem_F : MemLp (fun x => F (u x)) 2 (volume.restrict Ω) := by
    have hmeas : AEStronglyMeasurable (fun x => F (u x)) (volume.restrict Ω) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hweak_n n).1.aestronglyMeasurable)
        (Eventually.of_forall fun x => hF_lim (u x))
    exact (hu.1.norm.const_mul L).mono' hmeas (Eventually.of_forall fun x => hF_bd (u x))
  let gG : Vec d → VecC d := fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => G (u x) (g x i)
  have hmem_gG : MemLp gG 2 (volume.restrict Ω) := by
    have hlim_vec : ∀ x, Tendsto (fun n => (WithLp.equiv 2 (Fin d → ℂ)).symm
        fun i => fderiv ℝ (Fn n) (u x) (g x i)) atTop (𝓝 (gG x)) := fun x => by
      have hpi : Tendsto (fun n (i : Fin d) => fderiv ℝ (Fn n) (u x) (g x i)) atTop
          (𝓝 fun i : Fin d => G (u x) (g x i)) :=
        tendsto_pi_nhds.mpr fun i => hG_lim (u x) (g x i)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).tendsto _).comp hpi
    have hmeas : AEStronglyMeasurable gG (volume.restrict Ω) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hweak_n n).2.1.aestronglyMeasurable)
        (Eventually.of_forall hlim_vec)
    refine (hu.2.1.norm.const_mul L).mono' hmeas (Eventually.of_forall fun x => ?_)
    have hsq : ‖gG x‖ ^ 2 ≤ (L * ‖g x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd (u x) (g x i)) 2
      simpa only [gG, WithLp.equiv_symm_apply, mul_pow] using h1
    have hnn1 : 0 ≤ ‖gG x‖ := norm_nonneg _
    have hnn2 : 0 ≤ L * ‖g x‖ := mul_nonneg hL (norm_nonneg _)
    nlinarith
  refine ⟨hmem_F, hmem_gG, fun φ hφ hc hsupp i => ?_⟩
  have hdφ_cont : Continuous (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ φ x (stdBasis i)) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (stdBasis i)) (by simp)
  have hL_dom : Integrable (fun x => L * ‖(fderiv ℝ φ x (stdBasis i) : ℂ) * u x‖) (volume.restrict Ω) :=
    (integrable_contDiff_mul_memLp hu.1 hdφ_cont hdφ_cs).norm.const_mul L
  have hL_lim : Tendsto (fun n => ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * Fn n (u x))
      atTop (𝓝 (∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * F (u x))) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hL_dom ?_ ?_
    · intro n
      exact (Complex.continuous_ofReal.comp hdφ_cont).aestronglyMeasurable.mul (hweak_n n).1.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul]
      calc ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ * ‖Fn n (u x)‖
          ≤ ‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ * (L * ‖u x‖) :=
            mul_le_mul_of_nonneg_left (hFn_bd n (u x)) (norm_nonneg _)
        _ = L * (‖(fderiv ℝ φ x (stdBasis i) : ℂ)‖ * ‖u x‖) := by ring
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (hF_lim (u x))
  have hR_dom : Integrable (fun x => L * ‖(φ x : ℂ) * g x i‖) (volume.restrict Ω) :=
    (integrable_contDiff_mul_memLp (hasWeakGradOn_coord_memLp hu.2.1 i) hφ.continuous hc).norm.const_mul L
  have hR_lim : Tendsto (fun n => -∫ x in Ω, (φ x : ℂ) * fderiv ℝ (Fn n) (u x) (g x i))
      atTop (𝓝 (-∫ x in Ω, (φ x : ℂ) * gG x i)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence _ ?_ hR_dom ?_ ?_
    · intro n
      exact (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable.mul
        (hasWeakGradOn_coord_memLp (hweak_n n).2.1 i).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖fderiv ℝ (Fn n) (u x) (g x i)‖ ≤ L * ‖g x i‖ :=
        ((fderiv ℝ (Fn n) (u x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hFnL n (u x)) (norm_nonneg _))
      calc ‖(φ x : ℂ)‖ * ‖fderiv ℝ (Fn n) (u x) (g x i)‖
          ≤ ‖(φ x : ℂ)‖ * (L * ‖g x i‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = L * (‖(φ x : ℂ)‖ * ‖g x i‖) := by ring
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (hG_lim (u x) (g x i))
  have heq_n : ∀ n, ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * Fn n (u x) =
      -∫ x in Ω, (φ x : ℂ) * fderiv ℝ (Fn n) (u x) (g x i) := fun n => by
    simpa [WithLp.equiv_symm_apply] using (hweak_n n).2.2 φ hφ hc hsupp i
  exact tendsto_nhds_unique (hL_lim.congr heq_n) hR_lim

/-- **Level-Set Zero-Gradient Lemma (at `0`)**: for any open `Ω ⊆ ℝ^d` and `HasWeakGradOn Ω u g`,
`g x = 0` almost everywhere on `{x ∈ Ω | u x = 0}`. -/
theorem HasWeakGradOn.eq_zero_ae_on_zero_set {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → g x = 0 := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hFn_cd : ∀ n, ContDiff ℝ 1 (levelCut (eps n)) := fun n => by
    unfold levelCut
    have hnorm2 : ContDiff ℝ 1 (fun z : ℂ => ‖z‖ ^ 2) := by
      have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => ⟪z, z⟫_ℝ := by
        ext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id
    have hden_ne : ∀ z : ℂ, ‖z‖ ^ 2 + eps n ^ 2 ≠ 0 := fun z => (by positivity : 0 < ‖z‖ ^ 2 + eps n ^ 2).ne'
    exact (Complex.ofRealCLM.contDiff.comp (hnorm2.div (hnorm2.add contDiff_const) hden_ne)).mul contDiff_id
  have hFn0 : ∀ n, levelCut (eps n) 0 = 0 := fun n => by simp [levelCut]
  have hF_lim : ∀ z : ℂ, Tendsto (fun n => levelCut (eps n) z) atTop (𝓝 z) := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [levelCut]
    · have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hden : Tendsto (fun n => ‖z‖ ^ 2 + eps n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (heps_lim.pow 2)
      have hq : Tendsto (fun n => ‖z‖ ^ 2 / (‖z‖ ^ 2 + eps n ^ 2)) atTop (𝓝 1) := by
        have hdiv := (tendsto_const_nhds (x := ‖z‖ ^ 2)).div hden hz2.ne'
        rw [div_self hz2.ne'] at hdiv
        exact hdiv
      simpa [levelCut] using (Complex.continuous_ofReal.tendsto 1 |>.comp hq).mul tendsto_const_nhds
  have hG_lim : ∀ z h : ℂ, Tendsto (fun n => fderiv ℝ (levelCut (eps n)) z h) atTop
      (𝓝 (if z = 0 then 0 else h)) := fun z h => by
    simp_rw [(hasFDerivAt_levelCut (heps_pos _) z).fderiv]
    by_cases hz : z = 0
    · subst hz; simp
    · simp only [hz, ↓reduceIte]
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hden : Tendsto (fun n => ‖z‖ ^ 2 + eps n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (heps_lim.pow 2)
      have h1 : Tendsto (fun n => ‖z‖ ^ 2 / (‖z‖ ^ 2 + eps n ^ 2)) atTop (𝓝 1) := by
        have hdiv := (tendsto_const_nhds (x := ‖z‖ ^ 2)).div hden hz2.ne'
        rw [div_self hz2.ne'] at hdiv
        exact hdiv
      have h2 : Tendsto (fun n => 2 * eps n ^ 2 / (‖z‖ ^ 2 + eps n ^ 2) ^ 2) atTop (𝓝 0) := by
        have hnum : Tendsto (fun n => 2 * eps n ^ 2) atTop (𝓝 0) := by
          simpa using (heps_lim.pow 2).const_mul 2
        have hdiv := hnum.div (hden.pow 2) (pow_ne_zero 2 hz2.ne')
        rw [zero_div] at hdiv
        exact hdiv
      have hlim_sum : Tendsto (fun n =>
          (‖z‖ ^ 2 / (‖z‖ ^ 2 + eps n ^ 2)) • h +
          ((((2 * eps n ^ 2 / (‖z‖ ^ 2 + eps n ^ 2) ^ 2 : ℝ) : ℂ) * z) • (⟪z, h⟫_ℝ : ℂ)))
          atTop (𝓝 ((1 : ℝ) • h + ((0 : ℂ) * z) • (⟪z, h⟫_ℝ : ℂ))) :=
        (h1.smul tendsto_const_nhds).add
          (((Complex.continuous_ofReal.tendsto 0 |>.comp h2).mul tendsto_const_nhds).smul tendsto_const_nhds)
      simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, one_smul, zero_mul, zero_smul, add_zero] using hlim_sum
  have hweak_nz := HasWeakGradOn.of_tendsto_approx hΩ hu (L := 3 / 2) (by norm_num)
    hFn_cd hFn0 (fun n z => norm_fderiv_levelCut_le (heps_pos n) z) hF_lim hG_lim
  have hae := HasWeakGradOn.unique_ae hΩ hu hweak_nz
  filter_upwards [hae] with x hx hu0
  rw [hx]
  ext i
  simp [WithLp.equiv_symm_apply, hu0]

/-- Smooth radial norm approximation `H_ε(z) = √(‖z‖² + ε²) - ε` (as a real-embedded complex value). -/
private def absSmooth (ε : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (‖z‖ ^ 2 + ε ^ 2) - ε : ℝ) : ℂ)

private lemma hasFDerivAt_absSmooth {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (absSmooth ε)
      (((Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ : ℝ) • (Complex.ofRealCLM.comp (innerSL ℝ z))) z := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have h1 := (hasFDerivAt_norm_sq_complex z).add_const (ε ^ 2)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z h1
  have hsub := hsqrt.sub_const ε
  have hC := Complex.ofRealCLM.hasFDerivAt.comp z hsub
  change HasFDerivAt (absSmooth ε) _ z at hC
  convert hC using 1
  ext h'
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma norm_fderiv_absSmooth_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (absSmooth ε) z‖ ≤ 1 := by
  rw [(hasFDerivAt_absSmooth hε z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.norm_eq_abs]
  have hcs : |⟪z, h⟫_ℝ| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
  have hle : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hdiv : (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * ‖z‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos), mul_one]; exact hle
  calc (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * |⟪z, h⟫_ℝ|
      ≤ (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * (‖z‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * ‖z‖) * ‖h‖ := by ring
    _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

/-- **`|u| ∈ H¹(Ω)` with exact weak gradient** `∇|u| = 1_{u ≠ 0} Re(ū ∇u) / |u|`. -/
theorem HasWeakGradOn.norm_abs {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g) :
    HasWeakGradOn Ω (fun x => (‖u x‖ : ℂ))
      (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
        if u x = 0 then 0 else ((⟪u x, g x i⟫_ℝ / ‖u x‖ : ℝ) : ℂ)) := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hFn_cd : ∀ n, ContDiff ℝ 1 (absSmooth (eps n)) := fun n => by
    unfold absSmooth
    have hnorm2 : ContDiff ℝ 1 (fun z : ℂ => ‖z‖ ^ 2) := by
      have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => ⟪z, z⟫_ℝ := by
        ext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id
    have hpos : ∀ z : ℂ, ‖z‖ ^ 2 + eps n ^ 2 ≠ 0 := fun z => (by positivity : 0 < ‖z‖ ^ 2 + eps n ^ 2).ne'
    exact Complex.ofRealCLM.contDiff.comp (((hnorm2.add contDiff_const).sqrt hpos).sub contDiff_const)
  have hFn0 : ∀ n, absSmooth (eps n) 0 = 0 := fun n => by
    simp [absSmooth, Real.sqrt_sq (heps_pos n).le]
  have hF_lim : ∀ z : ℂ, Tendsto (fun n => absSmooth (eps n) z) atTop (𝓝 (‖z‖ : ℂ)) := fun z => by
    have hsq : Tendsto (fun n => Real.sqrt (‖z‖ ^ 2 + eps n ^ 2) - eps n) atTop (𝓝 ‖z‖) := by
      have h1 : Tendsto (fun n => ‖z‖ ^ 2 + eps n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (heps_lim.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto (‖z‖ ^ 2) |>.comp h1).sub heps_lim
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg z)] using h2
    exact (Complex.continuous_ofReal.tendsto ‖z‖).comp hsq
  have hG_lim : ∀ z h : ℂ, Tendsto (fun n => fderiv ℝ (absSmooth (eps n)) z h) atTop
      (𝓝 (if z = 0 then 0 else ((⟪z, h⟫_ℝ / ‖z‖ : ℝ) : ℂ))) := fun z h => by
    simp_rw [(hasFDerivAt_absSmooth (heps_pos _) z).fderiv]
    by_cases hz : z = 0
    · subst hz; simp
    · simp only [hz, ↓reduceIte]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h1 : Tendsto (fun n => Real.sqrt (‖z‖ ^ 2 + eps n ^ 2)) atTop (𝓝 ‖z‖) := by
        have hsq : Tendsto (fun n => ‖z‖ ^ 2 + eps n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
          simpa using tendsto_const_nhds.add (heps_lim.pow 2)
        have hcomp := (Real.continuous_sqrt.tendsto (‖z‖ ^ 2)).comp hsq
        rw [Real.sqrt_sq (norm_nonneg z)] at hcomp
        exact hcomp
      have hdiv : Tendsto (fun n => (Real.sqrt (‖z‖ ^ 2 + eps n ^ 2))⁻¹ * ⟪z, h⟫_ℝ) atTop
          (𝓝 (⟪z, h⟫_ℝ / ‖z‖)) := by
        simpa [div_eq_inv_mul] using (h1.inv₀ hz_pos.ne').mul tendsto_const_nhds
      have hC := (Complex.continuous_ofReal.tendsto _).comp hdiv
      refine hC.congr fun n => ?_
      simp [innerSL_apply_apply, Complex.real_smul]; ring
  exact HasWeakGradOn.of_tendsto_approx hΩ hu zero_le_one hFn_cd hFn0
    (fun n z => norm_fderiv_absSmooth_le (heps_pos n) z) hF_lim hG_lim

/-- **Pointwise Magnetic Diamagnetic Inequality**:
For any `u, g, A`, `|∇|u||_i ≤ |g_i + i A_i u|` at every point! -/
theorem diamagnetic_pointwise {d : ℕ} (A : Vec d → Vec d) (u : Vec d → ℂ) (g : Vec d → VecC d)
    (x : Vec d) (i : Fin d) :
    ‖(if u x = 0 then (0 : ℂ) else ((⟪u x, g x i⟫_ℝ / ‖u x‖ : ℝ) : ℂ))‖ ≤
      ‖g x i + Complex.I * (A x i : ℂ) * u x‖ := by
  by_cases hu0 : u x = 0
  · simp [hu0]
  · simp only [hu0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (norm_pos_iff.mpr hu0)]
    have horth : ⟪u x, Complex.I * (A x i : ℂ) * u x⟫_ℝ = 0 := by
      rw [Complex.inner]
      have hcalc : (Complex.I * (A x i : ℂ) * u x) * starRingEnd ℂ (u x) =
          Complex.I * ((A x i * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : u x * starRingEnd ℂ (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (Complex.I * (A x i : ℂ) * u x) * starRingEnd ℂ (u x)
            = Complex.I * (A x i : ℂ) * (u x * starRingEnd ℂ (u x)) := by ring
          _ = Complex.I * (A x i : ℂ) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
          _ = Complex.I * ((A x i * ‖u x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcalc, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have hadd : ⟪u x, g x i⟫_ℝ = ⟪u x, g x i + Complex.I * (A x i : ℂ) * u x⟫_ℝ := by
      rw [inner_add_right, horth, add_zero]
    rw [hadd, div_le_iff₀ (norm_pos_iff.mpr hu0), mul_comm ‖g x i + Complex.I * (A x i : ℂ) * u x‖ ‖u x‖]
    exact abs_real_inner_le_norm (u x) (g x i + Complex.I * (A x i : ℂ) * u x)

/-- **Integral Magnetic Diamagnetic Inequality** on any open `Ω ⊆ ℝ^d`:
`∫_Ω |∇|u||² ≤ ∫_Ω |(∇ + i A) u|²`. -/
theorem diamagnetic_integral_le {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    (A : Vec d → Vec d) (hmag_int : Integrable (magGradSq A u g) (volume.restrict Ω)) :
    ∫ x in Ω, ‖weakGradOn Ω (fun y => (‖u y‖ : ℂ)) x‖ ^ 2 ≤ ∫ x in Ω, magGradSq A u g x := by
  have habs := HasWeakGradOn.norm_abs hΩ hu
  have hae := HasWeakGradOn.weakGradOn_ae_eq hΩ habs
  have hnorm_eq : (fun x => ‖weakGradOn Ω (fun y => (‖u y‖ : ℂ)) x‖ ^ 2) =ᵐ[volume.restrict Ω]
      fun x => ∑ i : Fin d, ‖(if u x = 0 then (0 : ℂ) else ((⟪u x, g x i⟫_ℝ / ‖u x‖ : ℝ) : ℂ))‖ ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, EuclideanSpace.norm_sq_eq]
    rfl
  rw [integral_congr_ae hnorm_eq]
  refine integral_mono_ae (habs.2.1.norm.integrable_sq.congr (Eventually.of_forall fun x => by
    dsimp only; rw [EuclideanSpace.norm_sq_eq]; rfl)) hmag_int (Eventually.of_forall fun x => ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (diamagnetic_pointwise A u g x i) 2

/-- **Positive Part `u_+ ∈ H¹(Ω)`** for real-valued `u ∈ H¹(Ω)` (`max (u x) 0 = (u x + |u x|) / 2`). -/
theorem HasWeakGradOn.posPart {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℝ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω (fun x => (u x : ℂ)) g) :
    HasWeakGradOn Ω (fun x => ((max (u x) 0 : ℝ) : ℂ))
      (fun x => if 0 < u x then g x else 0) := by
  have habs := HasWeakGradOn.norm_abs hΩ hu
  have hsum := HasWeakGradOn.add hu habs
  have hhalf := HasWeakGradOn.smul ((2 : ℂ)⁻¹) hsum
  have hu_pos_eq : (fun x => (2 : ℂ)⁻¹ • ((u x : ℂ) + (‖(u x : ℂ)‖ : ℂ))) =
      fun x => ((max (u x) 0 : ℝ) : ℂ) := by
    ext x
    simp only [Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
    rw [← Complex.ofReal_add]
    have hmax : max (u x) 0 = (u x + |u x|) / 2 := by
      rcases le_total 0 (u x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    rw [hmax, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hzero_ae := HasWeakGradOn.eq_zero_ae_on_zero_set hΩ hu
  have hg_real : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d, (g x i).im = 0 := by
    have hconj : HasWeakGradOn Ω (fun x => (u x : ℂ))
        (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => starRingEnd ℂ (g x i)) := by
      have hmem_c : MemLp (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => starRingEnd ℂ (g x i))
          2 (volume.restrict Ω) := by
        have hmeas : AEStronglyMeasurable
            (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => starRingEnd ℂ (g x i))
            (volume.restrict Ω) := by
          have heq : (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => starRingEnd ℂ (g x i)) =
              fun x => ∑ i : Fin d, (starRingEnd ℂ (g x i)) • EuclideanSpace.single i (1 : ℂ) := by
            ext x j
            simp [WithLp.equiv_symm_apply, Finset.sum_apply, Pi.single_apply]
          rw [heq]
          refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
          exact (Complex.continuous_conj.comp_aestronglyMeasurable
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable
              hu.2.1.aestronglyMeasurable)).smul aestronglyMeasurable_const
        refine hu.2.1.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
        have hsq : ‖(WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => starRingEnd ℂ (g x i))‖ ^ 2 = ‖g x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by simp [WithLp.equiv_symm_apply]
        have hnn1 := norm_nonneg ((WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => starRingEnd ℂ (g x i)))
        have hnn2 := norm_nonneg (g x)
        nlinarith
      refine ⟨hu.1, hmem_c, fun φ hφ hc hsupp i => ?_⟩
      have h1 := congrArg (starRingEnd ℂ) (hu.2.2 φ hφ hc hsupp i)
      rw [← integral_conj, map_neg, ← integral_conj] at h1
      have hL : (∫ x in Ω, starRingEnd ℂ ((fderiv ℝ φ x (stdBasis i) : ℂ) * (u x : ℂ))) =
          ∫ x in Ω, (fderiv ℝ φ x (stdBasis i) : ℂ) * (u x : ℂ) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have hR : (∫ x in Ω, starRingEnd ℂ ((φ x : ℂ) * g x i)) =
          ∫ x in Ω, (φ x : ℂ) * starRingEnd ℂ (g x i) := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => by
          rw [map_mul, Complex.conj_ofReal]
      rw [hL, hR] at h1
      simpa [WithLp.equiv_symm_apply] using h1
    filter_upwards [HasWeakGradOn.unique_ae hΩ hu hconj] with x hx i
    have hci : g x i = starRingEnd ℂ (g x i) := by
      have := congrArg (fun v : VecC d => v i) hx
      simpa [WithLp.equiv_symm_apply] using this
    have him := congrArg Complex.im hci
    simp only [Complex.conj_im] at him
    linarith
  have hg_eq_ae : (fun x => (2 : ℂ)⁻¹ • (g x + (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
        if (u x : ℂ) = 0 then 0 else ((⟪(u x : ℂ), g x i⟫_ℝ / ‖(u x : ℂ)‖ : ℝ) : ℂ))) =ᵐ[volume.restrict Ω]
      fun x => if 0 < u x then g x else 0 := by
    filter_upwards [hzero_ae, hg_real] with x hx0 hxim
    rcases lt_trichotomy (u x) 0 with hneg | h0 | hpos
    · simp only [not_lt.mpr hneg.le, ↓reduceIte]
      ext i
      have hne : (u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, WithLp.equiv_symm_apply,
        hne, ↓reduceIte, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      have hre : ⟪(u x : ℂ), g x i⟫_ℝ = u x * (g x i).re := by
        rw [Complex.inner, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hg_re : g x i = ((g x i).re : ℂ) := Complex.ext rfl (by simp [hxim i])
      have hdiv : u x * (g x i).re / -u x = -(g x i).re := by field_simp [hneg.ne]
      rw [hre, hdiv, hg_re]; simp only [Complex.ofReal_re]; push_cast; ring
    · have hu0C : (u x : ℂ) = 0 := by simp [h0]
      have hgx : g x = 0 := hx0 hu0C
      ext i; simp [h0, hgx, WithLp.equiv_symm_apply]
    · simp only [hpos, ↓reduceIte]
      ext i
      have hne : (u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simp only [PiLp.smul_apply, PiLp.add_apply, WithLp.equiv_symm_apply,
        hne, ↓reduceIte, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have hre : ⟪(u x : ℂ), g x i⟫_ℝ = u x * (g x i).re := by
        rw [Complex.inner, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hg_re : g x i = ((g x i).re : ℂ) := Complex.ext rfl (by simp [hxim i])
      have hdiv : u x * (g x i).re / u x = (g x i).re := by field_simp [hpos.ne']
      rw [hre, hdiv, hg_re]; simp only [Complex.ofReal_re]; ring
  have hhalf' : HasWeakGradOn Ω (fun x => (2 : ℂ)⁻¹ • ((u x : ℂ) + (‖(u x : ℂ)‖ : ℂ)))
      (fun x => (2 : ℂ)⁻¹ • (g x + (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
        if (u x : ℂ) = 0 then 0 else ((⟪(u x : ℂ), g x i⟫_ℝ / ‖(u x : ℂ)‖ : ℝ) : ℂ))) := hhalf
  rw [hu_pos_eq] at hhalf'
  exact HasWeakGradOn.congr_ae hhalf' (EventuallyEq.refl _ _) hg_eq_ae

/-! ### 4. Phase Multiplication Map `F_ν(z) = z^ν / |z|^{ν-1}` -/

/-- Phase multiplication map `F_ν(z) = z^ν / |z|^{ν-1}` (`F_ν(0) = 0`), multiplying the complex
argument by `ν` while preserving the modulus `‖F_ν(z)‖ = ‖z‖`. -/
def phaseMap (ν : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)

lemma norm_phaseMap {ν : ℕ} (hν : 1 ≤ ν) (z : ℂ) : ‖phaseMap ν z‖ = ‖z‖ := by
  unfold phaseMap
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
    have hpow : ‖z‖ ^ ν = ‖z‖ ^ (ν - 1) * ‖z‖ := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

/-- Smooth approximation `F_{ν,ε}(z) = z^ν / (‖z‖² + ε²)^{(ν-1)/2}`. -/
private def phaseSmooth (ν : ℕ) (ε : ℝ) (z : ℂ) : ℂ :=
  z ^ ν / ((((‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2) : ℝ)) : ℂ)

private lemma hasFDerivAt_phaseSmooth {ν : ℕ} (hν : 1 ≤ ν) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (phaseSmooth ν ε)
      ((((ν : ℂ) * z ^ (ν - 1)) / ((((‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2) : ℝ)) : ℂ)) •
          ContinuousLinearMap.id ℝ ℂ -
        ((((ν - 1 : ℕ) : ℂ) * z ^ ν) / ((((‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2) : ℝ)) : ℂ)) •
          (Complex.ofRealCLM.comp (innerSL ℝ z))) z := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  set s : ℝ := ((ν - 1 : ℕ) : ℝ) / 2
  have hpow_z : HasFDerivAt (fun w : ℂ => w ^ ν) (((ν : ℂ) * z ^ (ν - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
    have h1 := ((hasDerivAt_pow ν z).hasFDerivAt).restrictScalars ℝ
    convert h1 using 1
    ext h'
    change ((ν : ℂ) * z ^ (ν - 1)) * h' = h' * ((ν : ℂ) * z ^ (ν - 1))
    ring
  have hinv_real : HasFDerivAt (fun w : ℂ => (‖w‖ ^ 2 + ε ^ 2) ^ (-s))
      ((-(2 * s) * (‖z‖ ^ 2 + ε ^ 2) ^ (-s - 1)) • innerSL ℝ z) z := by
    have h1 := (hasFDerivAt_norm_sq_complex z).add_const (ε ^ 2)
    have h2 := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := -s)).comp_hasFDerivAt z h1
    have hfn : ((fun x : ℝ => x ^ (-s)) ∘ fun w : ℂ => ‖w‖ ^ 2 + ε ^ 2) =
        fun w : ℂ => (‖w‖ ^ 2 + ε ^ 2) ^ (-s) := rfl
    rw [hfn] at h2
    convert h2 using 1
    ext h'
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hinv_C : HasFDerivAt (fun w : ℂ => (((‖w‖ ^ 2 + ε ^ 2) ^ (-s) : ℝ) : ℂ))
      (((-(2 * s) * (‖z‖ ^ 2 + ε ^ 2) ^ (-s - 1) : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ z))) z := by
    have hC := Complex.ofRealCLM.hasFDerivAt.comp z hinv_real
    have hfn : (Complex.ofRealCLM ∘ fun w : ℂ => (‖w‖ ^ 2 + ε ^ 2) ^ (-s)) =
        fun w : ℂ => (((‖w‖ ^ 2 + ε ^ 2) ^ (-s) : ℝ) : ℂ) := rfl
    rw [hfn] at hC
    convert hC using 1
    ext h'
    simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    push_cast
    ring
  have hprod := hpow_z.mul hinv_C
  have hfn_ph : ((fun w : ℂ => w ^ ν) * fun w : ℂ => (((‖w‖ ^ 2 + ε ^ 2) ^ (-s) : ℝ) : ℂ)) =
      phaseSmooth ν ε := by
    ext w
    have hw_pos : 0 < ‖w‖ ^ 2 + ε ^ 2 := by positivity
    simp only [Pi.mul_apply, phaseSmooth, s, Real.rpow_neg hw_pos.le, Complex.ofReal_inv, div_eq_mul_inv]
  rw [hfn_ph] at hprod
  convert hprod using 1
  ext h'
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have h2s : 2 * s = ((ν - 1 : ℕ) : ℝ) := by dsimp only [s]; ring
  have hexp1 : (‖z‖ ^ 2 + ε ^ 2) ^ (-s) = ((‖z‖ ^ 2 + ε ^ 2) ^ s)⁻¹ := Real.rpow_neg hpos.le s
  have hexp2 : (‖z‖ ^ 2 + ε ^ 2) ^ (-s - 1) = ((‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2))⁻¹ := by
    have hnu : ((ν + 1 : ℕ) : ℝ) = ((ν - 1 : ℕ) : ℝ) + 2 := by
      have : ν + 1 = (ν - 1) + 2 := by omega
      exact_mod_cast this
    have heq : -s - 1 = -(((ν + 1 : ℕ) : ℝ) / 2) := by dsimp only [s]; linarith
    rw [heq, Real.rpow_neg hpos.le]
  rw [h2s, hexp1, hexp2]
  push_cast
  ring

private lemma norm_fderiv_phaseSmooth_le {ν : ℕ} (hν : 1 ≤ ν) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (phaseSmooth ν ε) z‖ ≤ 2 * (ν : ℝ) - 1 := by
  rw [(hasFDerivAt_phaseSmooth hν hε z).fderiv]
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hnu_ge : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun h => ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  have hr_le : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hr_pow : ∀ k : ℕ, ‖z‖ ^ k ≤ (‖z‖ ^ 2 + ε ^ 2) ^ ((k : ℝ) / 2) := fun k => by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hr_le k
    rw [Real.sqrt_eq_rpow] at h1
    rw [← Real.rpow_natCast ((‖z‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hpos.le] at h1
    simpa [div_eq_mul_inv, mul_comm] using h1
  have hterm1 : ‖((ν : ℂ) * z ^ (ν - 1)) / ↑((‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2)) * h‖ ≤
      (ν : ℝ) * ‖h‖ := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    have hq : ‖z‖ ^ (ν - 1) / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hpos _)).mpr (hr_pow (ν - 1))
    calc (ν : ℝ) * ‖z‖ ^ (ν - 1) / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2) * ‖h‖
        = (ν : ℝ) * (‖z‖ ^ (ν - 1) / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2)) * ‖h‖ := by ring
      _ ≤ (ν : ℝ) * 1 * ‖h‖ := by gcongr
      _ = (ν : ℝ) * ‖h‖ := by ring
  have hterm2 : ‖(((ν - 1 : ℕ) : ℂ) * z ^ ν) / ↑((‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2)) * ↑⟪z, h⟫_ℝ‖ ≤
      ((ν : ℝ) - 1) * ‖h‖ := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.norm_eq_abs]
    have hcs : |⟪z, h⟫_ℝ| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
    have hq : ‖z‖ ^ (ν + 1) / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hpos _)).mpr (hr_pow (ν + 1))
    have hcast : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by rw [Nat.cast_sub hν, Nat.cast_one]
    rw [hcast]
    calc ((ν : ℝ) - 1) * ‖z‖ ^ ν / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2) * |⟪z, h⟫_ℝ|
        ≤ ((ν : ℝ) - 1) * ‖z‖ ^ ν / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2) * (‖z‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((ν : ℝ) - 1) * (‖z‖ ^ (ν + 1) / (‖z‖ ^ 2 + ε ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2)) * ‖h‖ := by
          rw [pow_succ]; ring
      _ ≤ ((ν : ℝ) - 1) * 1 * ‖h‖ := by gcongr
      _ = ((ν : ℝ) - 1) * ‖h‖ := by ring
  linarith

/-- Explicit coordinate derivative `DF_ν(z)[w]` of the phase multiplication map `phaseMap ν`. -/
def phaseMapDeriv (ν : ℕ) (z w : ℂ) : ℂ :=
  if z = 0 then 0 else
    ((ν : ℂ) * z ^ (ν - 1) * w) / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ) -
    (((ν - 1 : ℕ) : ℂ) * z ^ ν * (⟪z, w⟫_ℝ : ℂ)) / ((‖z‖ ^ (ν + 1) : ℝ) : ℂ)

/-- **Phase Multiplication Theorem (`HasWeakGradOn.phaseMap`)**:
for any integer `ν ≥ 1` and `HasWeakGradOn Ω u g` on open `Ω`, `phaseMap ν ∘ u ∈ H¹(Ω)` with
weak gradient `x ↦ (phaseMapDeriv ν (u x) (g x i))_i`. -/
theorem HasWeakGradOn.phaseMap {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g)
    {ν : ℕ} (hν : 1 ≤ ν) :
    HasWeakGradOn Ω (fun x => Analysis.phaseMap ν (u x))
      (fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => phaseMapDeriv ν (u x) (g x i)) := by
  rcases eq_or_lt_of_le hν with rfl | hν2
  · have hu_eq : u =ᵐ[volume.restrict Ω] fun x => Analysis.phaseMap 1 (u x) :=
      Eventually.of_forall fun x => by
        unfold Analysis.phaseMap; by_cases hx : u x = 0 <;> simp [hx]
    have hg_eq : g =ᵐ[volume.restrict Ω]
        fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => phaseMapDeriv 1 (u x) (g x i) := by
      filter_upwards [HasWeakGradOn.eq_zero_ae_on_zero_set hΩ hu] with x hx
      ext i
      unfold phaseMapDeriv
      by_cases hu0 : u x = 0
      · simp [hu0, hx hu0, WithLp.equiv_symm_apply]
      · simp [hu0, WithLp.equiv_symm_apply]
    exact HasWeakGradOn.congr_ae hu hu_eq hg_eq
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnu_ge : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hFn_cd : ∀ n, ContDiff ℝ 1 (phaseSmooth ν (eps n)) := fun n => by
    have hnorm2 : ContDiff ℝ 1 (fun z : ℂ => ‖z‖ ^ 2) := by
      have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => ⟪z, z⟫_ℝ := by
        ext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id
    have hpos : ∀ z : ℂ, ‖z‖ ^ 2 + eps n ^ 2 ≠ 0 := fun z => (by positivity : 0 < ‖z‖ ^ 2 + eps n ^ 2).ne'
    have hrew : phaseSmooth ν (eps n) = fun z : ℂ =>
        z ^ ν * (((‖z‖ ^ 2 + eps n ^ 2) ^ (-(((ν - 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
      ext z
      have hz_pos : 0 < ‖z‖ ^ 2 + eps n ^ 2 := by positivity
      simp only [phaseSmooth, Real.rpow_neg hz_pos.le, Complex.ofReal_inv, div_eq_mul_inv]
    rw [hrew]
    exact ((contDiff_id (𝕜 := ℝ) (E := ℂ)).pow ν).mul
      (Complex.ofRealCLM.contDiff.comp ((hnorm2.add contDiff_const).rpow_const_of_ne hpos))
  have hFn0 : ∀ n, phaseSmooth ν (eps n) 0 = 0 := fun n => by
    simp [phaseSmooth, zero_pow (by omega : ν ≠ 0)]
  have hpow_lim : ∀ (z : ℂ) (k : ℕ), z ≠ 0 →
      Tendsto (fun n => (‖z‖ ^ 2 + eps n ^ 2) ^ ((k : ℝ) / 2)) atTop (𝓝 (‖z‖ ^ k)) := fun z k hz => by
    have h1 : Tendsto (fun n => ‖z‖ ^ 2 + eps n ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (heps_lim.pow 2)
    have h2 : Tendsto (fun n => (‖z‖ ^ 2 + eps n ^ 2) ^ ((k : ℝ) / 2)) atTop
        (𝓝 ((‖z‖ ^ 2) ^ ((k : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const (‖z‖ ^ 2) ((k : ℝ) / 2)
        (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne')).tendsto.comp h1
    have hval : (‖z‖ ^ 2) ^ ((k : ℝ) / 2) = ‖z‖ ^ k := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
      have he : (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
      rw [he, Real.rpow_natCast]
    rwa [hval] at h2
  have hF_lim : ∀ z : ℂ, Tendsto (fun n => phaseSmooth ν (eps n) z) atTop (𝓝 (Analysis.phaseMap ν z)) := fun z => by
    by_cases hz : z = 0
    · subst hz; simp [phaseSmooth, Analysis.phaseMap, zero_pow (by omega : ν ≠ 0)]
    · unfold phaseSmooth Analysis.phaseMap
      simp only [hz, ↓reduceIte]
      have hden_ne : ((‖z‖ ^ (ν - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
      exact tendsto_const_nhds.div ((Complex.continuous_ofReal.tendsto _).comp (hpow_lim z (ν - 1) hz)) hden_ne
  have hG_lim : ∀ z w : ℂ, Tendsto (fun n => fderiv ℝ (phaseSmooth ν (eps n)) z w) atTop
      (𝓝 (phaseMapDeriv ν z w)) := fun z w => by
    simp_rw [(hasFDerivAt_phaseSmooth hν (heps_pos _) z).fderiv]
    by_cases hz : z = 0
    · subst hz
      unfold phaseMapDeriv
      simp only [↓reduceIte]
      have hne1 : ν - 1 ≠ 0 := by omega
      have hne2 : ν ≠ 0 := by omega
      simp [zero_pow hne1, zero_pow hne2]
    · unfold phaseMapDeriv
      simp only [hz, ↓reduceIte]
      have hden1_ne : ((‖z‖ ^ (ν - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
      have hden2_ne : ((‖z‖ ^ (ν + 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
      have hlim1 : Tendsto (fun n =>
          ((ν : ℂ) * z ^ (ν - 1)) / ↑((‖z‖ ^ 2 + eps n ^ 2) ^ (((ν - 1 : ℕ) : ℝ) / 2)) * w) atTop
          (𝓝 (((ν : ℂ) * z ^ (ν - 1)) / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ) * w)) :=
        (tendsto_const_nhds.div ((Complex.continuous_ofReal.tendsto _).comp (hpow_lim z (ν - 1) hz)) hden1_ne).mul
          tendsto_const_nhds
      have hlim2 : Tendsto (fun n =>
          (((ν - 1 : ℕ) : ℂ) * z ^ ν) / ↑((‖z‖ ^ 2 + eps n ^ 2) ^ (((ν + 1 : ℕ) : ℝ) / 2)) * (⟪z, w⟫_ℝ : ℂ)) atTop
          (𝓝 ((((ν - 1 : ℕ) : ℂ) * z ^ ν) / ((‖z‖ ^ (ν + 1) : ℝ) : ℂ) * (⟪z, w⟫_ℝ : ℂ))) :=
        (tendsto_const_nhds.div ((Complex.continuous_ofReal.tendsto _).comp (hpow_lim z (ν + 1) hz)) hden2_ne).mul
          tendsto_const_nhds
      have hsub := hlim1.sub hlim2
      simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, div_mul_eq_mul_div] using hsub
  exact HasWeakGradOn.of_tendsto_approx hΩ hu (by linarith) hFn_cd hFn0
    (fun n z => norm_fderiv_phaseSmooth_le hν (heps_pos n) z) hF_lim hG_lim

/-- **Exact Pointwise Magnetic Phase-Multiplication Identity** (Paper I `lem:phase`):
for `ν ≥ 1`, any `z ≠ 0`, `w : ℂ`, `a : ℝ`:
`‖w + i a z‖² = (1 - 1 / ν²) * (⟪z, w⟫_ℝ / ‖z‖)² + (1 / ν²) * ‖phaseMapDeriv ν z w + i ν a (phaseMap ν z)‖²`. -/
theorem phaseMap_magnetic_identity {ν : ℕ} (hν : 1 ≤ ν) {z : ℂ} (hz : z ≠ 0) (w : ℂ) (a : ℝ) :
    ‖w + Complex.I * (a : ℂ) * z‖ ^ 2 =
      (1 - ((ν : ℝ) ^ 2)⁻¹) * (⟪z, w⟫_ℝ / ‖z‖) ^ 2 +
      ((ν : ℝ) ^ 2)⁻¹ * ‖phaseMapDeriv ν z w + Complex.I * ((ν : ℝ) * a : ℂ) * phaseMap ν z‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnu_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  let e : ℂ := z / (‖z‖ : ℂ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, div_self hz_pos.ne']
  have he_inv : starRingEnd ℂ e * e = 1 := by
    rw [Complex.conj_mul', he_norm]; simp
  have he_pow_norm : ∀ k : ℕ, ‖e ^ k‖ = 1 := fun k => by rw [norm_pow, he_norm, one_pow]
  -- Decompose `starRingEnd ℂ e * w = α + i β`
  let q : ℂ := starRingEnd ℂ e * w
  set α : ℝ := q.re
  set β : ℝ := q.im
  have hα : α = ⟪z, w⟫_ℝ / ‖z‖ := by
    dsimp only [α, q, e]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_re, mul_comm, ← Complex.inner]
  have hL : ‖w + Complex.I * (a : ℂ) * z‖ ^ 2 = α ^ 2 + (β + a * ‖z‖) ^ 2 := by
    have hmul : ‖w + Complex.I * (a : ℂ) * z‖ = ‖starRingEnd ℂ e * (w + Complex.I * (a : ℂ) * z)‖ := by
      rw [norm_mul, Complex.norm_conj, he_norm, one_mul]
    rw [hmul]
    have hcalc : starRingEnd ℂ e * (w + Complex.I * (a : ℂ) * z) =
        (α : ℂ) + ((β + a * ‖z‖ : ℝ) : ℂ) * Complex.I := by
      have hz_eq : z = (‖z‖ : ℂ) * e := by
        dsimp only [e]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
      have h1 : starRingEnd ℂ e * (Complex.I * (a : ℂ) * z) = ((a * ‖z‖ : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [hz_eq]
        calc starRingEnd ℂ e * (Complex.I * (a : ℂ) * ((‖z‖ : ℂ) * e))
            = (starRingEnd ℂ e * e) * ((a : ℂ) * (‖z‖ : ℂ) * Complex.I) := by ring
          _ = ((a * ‖z‖ : ℝ) : ℂ) * Complex.I := by rw [he_inv, one_mul]; push_cast; ring
      rw [mul_add, h1, show starRingEnd ℂ e * w = q from rfl, ← Complex.re_add_im q]
      push_cast; ring
    rw [hcalc, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hR : ‖phaseMapDeriv ν z w + Complex.I * ((ν : ℝ) * a : ℂ) * phaseMap ν z‖ ^ 2 =
      α ^ 2 + ((ν : ℝ) * (β + a * ‖z‖)) ^ 2 := by
    have hmul : ‖phaseMapDeriv ν z w + Complex.I * ((ν : ℝ) * a : ℂ) * phaseMap ν z‖ =
        ‖starRingEnd ℂ (e ^ ν) * (phaseMapDeriv ν z w + Complex.I * ((ν : ℝ) * a : ℂ) * phaseMap ν z)‖ := by
      rw [norm_mul, Complex.norm_conj, he_pow_norm ν, one_mul]
    rw [hmul]
    have hpow_z : ∀ k : ℕ, z ^ k / ((‖z‖ ^ k : ℝ) : ℂ) = e ^ k := fun k => by
      simp [e, div_pow, Complex.ofReal_pow]
    have hph : phaseMap ν z = (‖z‖ : ℂ) * e ^ ν := by
      unfold phaseMap; simp only [hz, ↓reduceIte]
      have h1 : z ^ ν = z * z ^ (ν - 1) := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
      have h2 : e ^ ν = e * e ^ (ν - 1) := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h1, h2, mul_div_assoc, hpow_z (ν - 1)]
      dsimp only [e]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
    have hder : phaseMapDeriv ν z w =
        (ν : ℂ) * e ^ (ν - 1) * w - (((ν - 1 : ℕ) : ℂ) * (α : ℂ)) * e ^ ν := by
      unfold phaseMapDeriv; simp only [hz, ↓reduceIte]
      have h1 : ((ν : ℂ) * z ^ (ν - 1) * w) / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ) = (ν : ℂ) * e ^ (ν - 1) * w := by
        rw [← hpow_z (ν - 1)]; ring
      have h2 : (((ν - 1 : ℕ) : ℂ) * z ^ ν * (⟪z, w⟫_ℝ : ℂ)) / ((‖z‖ ^ (ν + 1) : ℝ) : ℂ) =
          (((ν - 1 : ℕ) : ℂ) * (α : ℂ)) * e ^ ν := by
        rw [hα, Complex.ofReal_div, pow_succ, Complex.ofReal_mul, ← hpow_z ν]
        field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne', Complex.ofReal_ne_zero.mpr (pow_ne_zero ν hz_pos.ne')]
      rw [h1, h2]
    have hcalc : starRingEnd ℂ (e ^ ν) * (phaseMapDeriv ν z w + Complex.I * ((ν : ℝ) * a : ℂ) * phaseMap ν z) =
        (α : ℂ) + (((ν : ℝ) * (β + a * ‖z‖) : ℝ) : ℂ) * Complex.I := by
      rw [hder, hph]
      have he_pow_inv : starRingEnd ℂ (e ^ ν) * e ^ ν = 1 := by
        rw [Complex.conj_mul', he_pow_norm ν]; simp
      have he_shift : starRingEnd ℂ (e ^ ν) * e ^ (ν - 1) = starRingEnd ℂ e := by
        have h1 : e ^ ν = e * e ^ (ν - 1) := by
          conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h1, map_mul, mul_assoc, Complex.conj_mul', he_pow_norm (ν - 1)]
        simp
      have htermA : starRingEnd ℂ (e ^ ν) * ((ν : ℂ) * e ^ (ν - 1) * w) = (ν : ℂ) * q := by
        calc starRingEnd ℂ (e ^ ν) * ((ν : ℂ) * e ^ (ν - 1) * w)
            = (ν : ℂ) * ((starRingEnd ℂ (e ^ ν) * e ^ (ν - 1)) * w) := by ring
          _ = (ν : ℂ) * q := by rw [he_shift]
      have htermB : starRingEnd ℂ (e ^ ν) * ((((ν - 1 : ℕ) : ℂ) * (α : ℂ)) * e ^ ν) =
          (((ν : ℝ) - 1 : ℝ) : ℂ) * (α : ℂ) := by
        have hcast : ((ν - 1 : ℕ) : ℂ) = (((ν : ℝ) - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Nat.cast_sub hν, Nat.cast_one]
        calc starRingEnd ℂ (e ^ ν) * ((((ν - 1 : ℕ) : ℂ) * (α : ℂ)) * e ^ ν)
            = (((ν - 1 : ℕ) : ℂ) * (α : ℂ)) * (starRingEnd ℂ (e ^ ν) * e ^ ν) := by ring
          _ = (((ν : ℝ) - 1 : ℝ) : ℂ) * (α : ℂ) := by rw [he_pow_inv, mul_one, hcast]
      have htermC : starRingEnd ℂ (e ^ ν) * (Complex.I * ((ν : ℝ) * a : ℂ) * ((‖z‖ : ℂ) * e ^ ν)) =
          (((ν : ℝ) * a * ‖z‖ : ℝ) : ℂ) * Complex.I := by
        calc starRingEnd ℂ (e ^ ν) * (Complex.I * ((ν : ℝ) * a : ℂ) * ((‖z‖ : ℂ) * e ^ ν))
            = (starRingEnd ℂ (e ^ ν) * e ^ ν) * (((ν : ℝ) * a : ℂ) * (‖z‖ : ℂ) * Complex.I) := by ring
          _ = (((ν : ℝ) * a * ‖z‖ : ℝ) : ℂ) * Complex.I := by rw [he_pow_inv, one_mul]; push_cast; ring
      rw [mul_add, mul_sub, htermA, htermB, htermC, ← Complex.re_add_im q]
      push_cast; ring
    rw [hcalc, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  rw [hL, hR, ← hα]
  field_simp [hnu_pos.ne']
  ring

end PauliFierzUV.Foundations.Analysis

