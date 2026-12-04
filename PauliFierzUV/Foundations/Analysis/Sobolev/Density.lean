import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Cutoffs
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule

/-!
# Level-Set Lemma, `C_c^∞(ℝ^d)` Density in `H¹(ℝ^d)` / `H¹ ∩ L¹`, and Variational Equivalences

Building on `Sobolev/WeakGrad.lean` and `Sobolev/ChainRule.lean`, we prove:
1. **General Level-Set Zero-Gradient Lemma** (`HasWeakGradOn.eq_zero_ae_on_levelSet`):
   on any open `Ω ⊆ ℝ^d` and any constant `c : ℂ`, `u x = c → g x = 0` a.e. on `Ω`.
2. **Smooth Compact-Support Density** (`exists_contDiff_hasCompactSupport_approx_H1`,
   `exists_contDiff_hasCompactSupport_approx_H1_L1`):
   any `u ∈ H¹(ℝ^d; ℂ)` (resp. `H¹ ∩ L¹`) is approximated simultaneously in `H¹` (and `L¹`)
   by `φ ∈ C_c^∞(ℝ^d; ℂ)` via radial cutoff `radialShell0 R (R + 1)` followed by `mollify δ`,
   preserving real nonnegativity (`(u x).im = 0 ∧ 0 ≤ (u x).re` a.e. ⇒ everywhere for `φ`).
3. **Variational Class Equivalences for `∫ |∇u|² + β (∫ |u|)²`**
   (`inf_nashEnergy_eq_smooth_nonneg`, `inf_nashEnergy_eq_contDiff1_nonneg`):
   for every `d : ℕ` and `β ≥ 0`, the infimum over normalized `H¹ ∩ L¹(ℝ^d; ℂ)` equals the
   infimum over real nonnegative normalized `C_c^∞(ℝ^d; ℝ)` and `C¹_c(ℝ^d; ℝ)`.
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### 1. Constant Functions and Arbitrary Level-Set Zero-Gradient Lemma -/

/-- Classical coordinate gradient of a complex-valued function `φ : Vec d → ℂ`. -/
def gradCComplex {d : ℕ} (φ : Vec d → ℂ) (x : Vec d) : VecC d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun i => fderiv ℝ φ x (stdBasis i)

@[simp]
lemma gradCComplex_apply {d : ℕ} (φ : Vec d → ℂ) (x : Vec d) (i : Fin d) :
    gradCComplex φ x i = fderiv ℝ φ x (stdBasis i) := rfl

lemma gradCComplex_ofReal {d : ℕ} {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Vec d) :
    gradCComplex (fun y => (φ y : ℂ)) x = gradC φ x := by
  ext i
  simp only [gradCComplex_apply, gradC_apply]
  have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
  have hfn : (fun y : Vec d => (φ y : ℂ)) = Complex.ofRealCLM ∘ φ := rfl
  rw [hfn, h2.fderiv]
  rfl

/-- Any constant function `c : ℂ` belongs to `H¹(Ω)` with weak gradient `0` when `volume Ω < ⊤`. -/
lemma HasWeakGradOn.const_of_measure_lt_top {d : ℕ} {Ω : Set (Vec d)}
    (hfin : volume Ω < ⊤) (c : ℂ) :
    HasWeakGradOn Ω (fun _ => c) 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hcont : ContDiff ℝ 1 (fun _ : Vec d => c) := contDiff_const
  have hgrad0 : (fun x : Vec d => (WithLp.equiv 2 (Fin d → ℂ)).symm
      (fun i => fderiv ℝ (fun _ : Vec d => c) x (stdBasis i))) = 0 := by
    ext x i
    simp [WithLp.equiv_symm_apply, fderiv_const_apply]
  have h := HasWeakGradOn.of_contDiff (Ω := Ω) hcont (memLp_const c) (by rw [hgrad0]; exact MemLp.zero)
  rwa [hgrad0] at h

/-- **General Level-Set Zero-Gradient Lemma**:
for any open `Ω ⊆ ℝ^d`, `HasWeakGradOn Ω u g`, and any constant `c : ℂ`,
`g x = 0` almost everywhere on `{x ∈ Ω | u x = c}`. -/
theorem HasWeakGradOn.eq_zero_ae_on_levelSet {d : ℕ} {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Ω u g) (c : ℂ) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = c → g x = 0 := by
  let toVec : (Fin d → ℚ) → Vec d := fun q => (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (q i : ℝ)
  let I := { p : (Fin d → ℚ) × ℚ // (0 : ℝ) < (p.2 : ℝ) ∧ Metric.ball (toVec p.1) (p.2 : ℝ) ⊆ Ω }
  have : Countable I := Subtype.countable
  have hball_ae : ∀ p : I, ∀ᵐ x ∂volume, x ∈ Metric.ball (toVec p.1.1) (p.1.2 : ℝ) →
      u x = c → g x = 0 := fun p => by
    let B := Metric.ball (toVec p.1.1) (p.1.2 : ℝ)
    have huB : HasWeakGradOn B u g := HasWeakGradOn.mono_open p.2.2 hu
    have hcB : HasWeakGradOn B (fun _ => c) 0 :=
      HasWeakGradOn.const_of_measure_lt_top measure_ball_lt_top c
    have hsub := HasWeakGradOn.congr_ae (HasWeakGradOn.sub huB hcB)
      (EventuallyEq.refl _ _) (Eventually.of_forall fun x => sub_zero (g x))
    have hzero := HasWeakGradOn.eq_zero_ae_on_zero_set Metric.isOpen_ball hsub
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hzero
    filter_upwards [hzero] with x hx hxB huc
    exact hx hxB (sub_eq_zero.mpr huc)
  have hall : ∀ᵐ x ∂volume, ∀ p : I, x ∈ Metric.ball (toVec p.1.1) (p.1.2 : ℝ) →
      u x = c → g x = 0 := ae_all_iff.mpr hball_ae
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hall] with x hx hxΩ huc
  obtain ⟨δ, hδ_pos, hball_δ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity) hr_lo
  have hq_ex : ∀ i : Fin d, ∃ qi : ℚ, x i - δ / (4 * ((d : ℝ) + 1)) < (qi : ℝ) ∧
      (qi : ℝ) < x i + δ / (4 * ((d : ℝ) + 1)) := fun i =>
    exists_rat_btwn (by
      have hpos : 0 < δ / (4 * ((d : ℝ) + 1)) := by positivity
      linarith)
  choose q hq_lo hq_hi using hq_ex
  have hdist_xq : dist x (toVec q) < δ / 4 := by
    rw [dist_eq_norm]
    have hsq : ‖x - toVec q‖ ^ 2 < (δ / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(x - toVec q) i‖ ^ 2 ≤ (δ / (4 * ((d : ℝ) + 1))) ^ 2 := fun i => by
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have habs : |x i - toVec q i| ≤ δ / (4 * ((d : ℝ) + 1)) := by
          rw [abs_le]
          simp only [toVec, WithLp.equiv_symm_apply]
          constructor <;> linarith [hq_lo i, hq_hi i]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin d, ‖(x - toVec q) i‖ ^ 2
          ≤ ∑ _i : Fin d, (δ / (4 * ((d : ℝ) + 1))) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = (d : ℝ) * (δ / (4 * ((d : ℝ) + 1))) ^ 2 := by simp
        _ < ((d : ℝ) + 1) ^ 2 * (δ / (4 * ((d : ℝ) + 1))) ^ 2 := by
            have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
            exact mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (δ / 4) ^ 2 := by
            have hne : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hnn1 : 0 ≤ ‖x - toVec q‖ := norm_nonneg _
    have hnn2 : 0 ≤ δ / 4 := by positivity
    nlinarith
  have hsub_Ω : Metric.ball (toVec q) (r : ℝ) ⊆ Ω := fun y hy => by
    refine hball_δ ?_
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y (toVec q) + dist (toVec q) x := dist_triangle _ _ _
      _ = dist y (toVec q) + dist x (toVec q) := by rw [dist_comm (toVec q) x]
      _ < (r : ℝ) + δ / 4 := add_lt_add hy hdist_xq
      _ < δ := by linarith
  exact hx ⟨(q, r), hr_pos, hsub_Ω⟩ (lt_trans hdist_xq hr_lo) huc

/-! ### 2. Smooth Compact-Support Density in `H¹(ℝ^d)` and `H¹(ℝ^d) ∩ L¹(ℝ^d)` -/

/-- Auxiliary: `radialShell0 R (R + 1)` has compact support inside `closedBall 0 (R + 1)` and
uniform derivative bound `‖fderiv ℝ (radialShell0 R (R + 1)) x‖ ≤ 16 * Real.pi`. -/
private lemma hasCompactSupport_radialShell0 {d : ℕ} (R : ℝ) :
    HasCompactSupport (radialShell0 (d := d) R (R + 1)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) (R + 1)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (radialShell0_of_norm_ge (by linarith : R < R + 1) hgt.le)

private lemma norm_fderiv_radialShell0_le {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Vec d) :
    ‖fderiv ℝ (radialShell0 (d := d) R (R + 1)) x‖ ≤ 16 * Real.pi := by
  have hsq := fderiv_radialShell_sq_sum_le hR (by linarith : R < R + 1) x
  have h1 : ‖fderiv ℝ (radialShell0 (d := d) R (R + 1)) x‖ ^ 2 ≤ (16 * Real.pi) ^ 2 := by
    have hsub : R + 1 - R = 1 := by ring
    rw [hsub, div_one] at hsq
    linarith [sq_nonneg ‖fderiv ℝ (radialShell1 (d := d) R (R + 1)) x‖]
  have hnn1 : 0 ≤ ‖fderiv ℝ (radialShell0 (d := d) R (R + 1)) x‖ := norm_nonneg _
  have hnn2 : 0 ≤ 16 * Real.pi := by positivity
  nlinarith

private lemma fderiv_radialShell0_eq_zero_of_norm_lt {d : ℕ} {R : ℝ} {x : Vec d}
    (hx : ‖x‖ < R) :
    fderiv ℝ (radialShell0 (d := d) R (R + 1)) x = 0 := by
  have hev : radialShell0 (d := d) R (R + 1) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hyn : ‖y‖ ≤ R := by
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - x) x
      linarith
    exact radialShell0_of_norm_le (by linarith) hyn
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Mollification preserves real nonnegativity everywhere when the input is real nonnegative a.e. -/
lemma mollify_real_nonneg_of_ae {d : ℕ} {ε : ℝ} (hε : 0 < ε) {v : Vec d → ℂ}
    (hv : MemLp v 2 volume) (hnn : ∀ᵐ x ∂volume, (v x).im = 0 ∧ 0 ≤ (v x).re) (x : Vec d) :
    (mollify ε hε v x).im = 0 ∧ 0 ≤ (mollify ε hε v x).re := by
  let ρ : Vec d → ℝ := (stdBump d hε).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := (stdBump d hε).nonneg_normed
  have hρ_L2 : MemLp ρ 2 volume :=
    ((stdBump d hε).continuous_normed).memLp_of_hasCompactSupport (stdBump d hε).hasCompactSupport_normed
  have hv_shift : MemLp (fun y : Vec d => v (x - y)) 2 volume :=
    hv.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hint : Integrable (fun y : Vec d => ρ y • v (x - y)) volume := by
    refine (hρ_L2.norm.integrable_mul hv_shift.norm).mono'
      (((stdBump d hε).continuous_normed).aestronglyMeasurable.smul hv_shift.aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [norm_smul]; exact le_rfl)
  have hnn_shift : ∀ᵐ y ∂volume, (v (x - y)).im = 0 ∧ 0 ≤ (v (x - y)).re :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hnn
  rw [mollify_apply]
  constructor
  · have him := Complex.imCLM.integral_comp_comm hint
    rw [Complex.imCLM_apply] at him
    rw [← him]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hnn_shift] with y hy
    simp [Complex.imCLM_apply, Complex.real_smul, hy.1]
  · have hre := Complex.reCLM.integral_comp_comm hint
    rw [Complex.reCLM_apply] at hre
    rw [← hre]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnn_shift] with y hy
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hρ_nn y) hy.2

/-- **Master Smooth Compact-Support Density Theorem in `H¹(ℝ^d)` (and optionally `L¹(ℝ^d)`)**:
Given `HasWeakGradOn Set.univ u g` and `ε > 0`, there exists `φ ∈ C_c^∞(ℝ^d; ℂ)` with
`∫ ‖φ - u‖² < ε` and `∫ ‖gradCComplex φ - g‖² < ε`.
Furthermore:
- if `Integrable u volume`, simultaneously `∫ ‖φ - u‖ < ε`;
- if `u` is real and nonnegative a.e., then `φ` is real and nonnegative everywhere. -/
theorem exists_contDiff_hasCompactSupport_approx_H1_master {d : ℕ}
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℂ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x : Vec d, ‖φ x - u x‖ ^ 2 < ε) ∧
      (∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 < ε) ∧
      (Integrable u volume → ∫ x : Vec d, ‖φ x - u x‖ < ε) ∧
      ((∀ᵐ x ∂volume, (u x).im = 0 ∧ 0 ≤ (u x).re) → ∀ x : Vec d, (φ x).im = 0 ∧ 0 ≤ (φ x).re) := by
  have hu_L2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1
  have hg_L2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hu.2.1
  -- Step 1: Radial cutoff `v_n = radialShell0 (n+1) (n+2) * u` converges to `u` in `H¹` (and `L¹`)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n, 0 < R n := fun n => by dsimp only [R]; positivity
  let χ : ℕ → Vec d → ℝ := fun n => radialShell0 (R n) (R n + 1)
  have hχ_cd : ∀ n, ContDiff ℝ ∞ (χ n) := fun n => contDiff_radialShell0 (hR_pos n) (by linarith)
  have hχ_cs : ∀ n, HasCompactSupport (χ n) := fun n => hasCompactSupport_radialShell0 (R n)
  have hχ_01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x =>
    ⟨eta0_nonneg _, eta0_le_one _⟩
  have hχ_bd : ∀ n x, |χ n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (hχ_01 n x).1]; exact (hχ_01 n x).2
  have hχ_fd : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ 16 * Real.pi := fun n x =>
    norm_fderiv_radialShell0_le (hR_pos n) x
  let vn : ℕ → Vec d → ℂ := fun n x => (χ n x : ℂ) * u x
  let gn : ℕ → Vec d → VecC d := fun n x => (χ n x : ℂ) • g x + u x • gradC (χ n) x
  have hweak_n : ∀ n, HasWeakGradOn Set.univ (vn n) (gn n) := fun n =>
    IMS.HasWeakGradOn.mul_real_of_bounded MeasurableSet.univ hu (hχ_cd n)
      (fun x _ => hχ_bd n x) (fun x _ => hχ_fd n x)
  have hvn_lim_L2 : Tendsto (fun n => ∫ x : Vec d, ‖vn n x - u x‖ ^ 2) atTop (𝓝 0) := by
    have hzero : ∫ _x : Vec d, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ 2)
      (fun n => (((hweak_n n).1.aestronglyMeasurable.sub hu.1.aestronglyMeasurable).norm.pow 2).mono_measure
        (by rw [Measure.restrict_univ]))
      hu_L2.norm.integrable_sq (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq : vn n x - u x = (((χ n x - 1 : ℝ) : ℂ)) * u x := by simp only [vn]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have habs : |χ n x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hχ_01 n x).1, (hχ_01 n x).2]
      have hsq : |χ n x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (χ n x - 1)]
      nlinarith [sq_nonneg ‖u x‖]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hle : ‖x‖ ≤ R n := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [R]; linarith
      have h1 : χ n x = 1 := radialShell0_of_norm_le (by linarith) hle
      simp [vn, h1]
  have hgn_lim_L2 : Tendsto (fun n => ∫ x : Vec d, ‖gn n x - g x‖ ^ 2) atTop (𝓝 0) := by
    have hzero : ∫ _x : Vec d, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hzero]
    have hdom : Integrable (fun x : Vec d => 2 * ‖g x‖ ^ 2 + 2 * ((d : ℝ) * (16 * Real.pi) ^ 2 * ‖u x‖ ^ 2)) volume :=
      (hg_L2.norm.integrable_sq.const_mul 2).add
        ((hu_L2.norm.integrable_sq.const_mul ((d : ℝ) * (16 * Real.pi) ^ 2)).const_mul 2)
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (((hweak_n n).2.1.aestronglyMeasurable.sub hu.2.1.aestronglyMeasurable).norm.pow 2).mono_measure
        (by rw [Measure.restrict_univ]))
      hdom (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq : gn n x - g x = (((χ n x - 1 : ℝ) : ℂ) • g x) + u x • gradC (χ n) x := by
        simp only [gn]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
      rw [heq]
      have htri := norm_add_le (((χ n x - 1 : ℝ) : ℂ) • g x) (u x • gradC (χ n) x)
      have hsq_tri : ‖((χ n x - 1 : ℝ) : ℂ) • g x + u x • gradC (χ n) x‖ ^ 2 ≤
          2 * ‖((χ n x - 1 : ℝ) : ℂ) • g x‖ ^ 2 + 2 * ‖u x • gradC (χ n) x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖((χ n x - 1 : ℝ) : ℂ) • g x‖ - ‖u x • gradC (χ n) x‖),
          norm_nonneg (((χ n x - 1 : ℝ) : ℂ) • g x + u x • gradC (χ n) x)]
      have h1 : ‖((χ n x - 1 : ℝ) : ℂ) • g x‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have habs : |χ n x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hχ_01 n x).1, (hχ_01 n x).2]
        have hsq : |χ n x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (χ n x - 1)]
        nlinarith [sq_nonneg ‖g x‖]
      have h2 : ‖u x • gradC (χ n) x‖ ^ 2 ≤ (d : ℝ) * (16 * Real.pi) ^ 2 * ‖u x‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        have hgc : ‖gradC (χ n) x‖ ≤ Real.sqrt d * (16 * Real.pi) :=
          (norm_gradC_le (χ n) x).trans
            (mul_le_mul_of_nonneg_left (hχ_fd n x) (Real.sqrt_nonneg _))
        have hgc2 : ‖gradC (χ n) x‖ ^ 2 ≤ (d : ℝ) * (16 * Real.pi) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hgc 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at this
        nlinarith [sq_nonneg ‖u x‖]
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hlt : ‖x‖ < R n := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [R]; linarith
      have h1 : χ n x = 1 := radialShell0_of_norm_le (by linarith) hlt.le
      have hfd0 : fderiv ℝ (χ n) x = 0 := fderiv_radialShell0_eq_zero_of_norm_lt hlt
      have hgc0 : gradC (χ n) x = 0 := by ext i; simp [gradC_apply, hfd0]
      simp [gn, h1, hgc0]
  have hvn_lim_L1 : Integrable u volume → Tendsto (fun n => ∫ x : Vec d, ‖vn n x - u x‖) atTop (𝓝 0) := by
    intro hu_L1
    have hzero : ∫ _x : Vec d, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun n => (((hweak_n n).1.aestronglyMeasurable.sub hu.1.aestronglyMeasurable).norm).mono_measure
        (by rw [Measure.restrict_univ]))
      hu_L1.norm (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      have heq : vn n x - u x = (((χ n x - 1 : ℝ) : ℂ)) * u x := by simp only [vn]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |χ n x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hχ_01 n x).1, (hχ_01 n x).2]
      nlinarith [norm_nonneg (u x)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hle : ‖x‖ ≤ R n := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [R]; linarith
      have h1 : χ n x = 1 := radialShell0_of_norm_le (by linarith) hle
      simp [vn, h1]
  -- Choose a single `N : ℕ` making all cutoff errors `< ε / 4`
  have hev1 : ∀ᶠ n in atTop, ∫ x : Vec d, ‖vn n x - u x‖ ^ 2 < ε / 4 :=
    hvn_lim_L2.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n in atTop, ∫ x : Vec d, ‖gn n x - g x‖ ^ 2 < ε / 4 :=
    hgn_lim_L2.eventually (gt_mem_nhds (by positivity))
  have hev3 : ∀ᶠ n in atTop, Integrable u volume → ∫ x : Vec d, ‖vn n x - u x‖ < ε / 2 := by
    by_cases hL1 : Integrable u volume
    · filter_upwards [(hvn_lim_L1 hL1).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with n hn _
      exact hn
    · exact Eventually.of_forall fun _ h => absurd h hL1
  obtain ⟨N, hN1, hN2, hN3⟩ := (hev1.and (hev2.and hev3)).exists
  -- Step 2: Mollify `v := vn N` (compactly supported, in `H¹(ℝ^d)` and `L¹(ℝ^d)`!)
  let v : Vec d → ℂ := vn N
  let gv : Vec d → VecC d := gn N
  have hv_weak : HasWeakGradOn Set.univ v gv := hweak_n N
  have hv_L2 : MemLp v 2 volume := by simpa [Measure.restrict_univ] using hv_weak.1
  have hgv_L2 : MemLp gv 2 volume := by simpa [Measure.restrict_univ] using hv_weak.2.1
  have hv_cs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact (hχ_cs N) fun x hx => ?_
    rw [Function.mem_support] at hx
    have hχne : χ N x ≠ 0 := by intro h0; apply hx; simp [v, vn, h0]
    exact subset_tsupport (χ N) hχne
  have hv_L1 : Integrable v volume := by
    have hχ_L2 : MemLp (χ N) 2 volume := (hχ_cd N).continuous.memLp_of_hasCompactSupport (hχ_cs N)
    refine (hχ_L2.norm.integrable_mul hu_L2.norm).mono' hv_L2.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simp only [v, vn, norm_mul, Complex.norm_real]; exact le_rfl)
  -- Choose `δ > 0` so mollification errors for `v` (in `L²` and `L¹`) and `gv` (in `L²`) are small
  have htr_v2 := Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_sub_translate_sq hv_L2) (ε / 4) (by positivity)
  have htr_g2 := Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_sub_translate_sq hgv_L2) (ε / 4) (by positivity)
  have htr_v1 := Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_sub_translate hv_L1) (ε / 2) (by positivity)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := htr_v2
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := htr_g2
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := htr_v1
  let δ : ℝ := min (min η₁ η₂) η₃ / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; positivity
  have hδ_lt1 : δ < η₁ := by
    have : min (min η₁ η₂) η₃ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [δ]; linarith
  have hδ_lt2 : δ < η₂ := by
    have : min (min η₁ η₂) η₃ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ]; linarith
  have hδ_lt3 : δ < η₃ := by
    have : min (min η₁ η₂) η₃ ≤ η₃ := min_le_right _ _
    dsimp only [δ]; linarith
  let φ : Vec d → ℂ := mollify δ hδ_pos v
  have hφ_cd : ContDiff ℝ ∞ φ := mollify_contDiff hδ_pos (hv_L2.locallyIntegrable one_le_two)
  have hφ_cs : HasCompactSupport φ := mollify_hasCompactSupport hδ_pos hv_cs
  have hφ_grad : gradCComplex φ = mollify δ hδ_pos gv := by
    ext x i
    have h1 := fderiv_mollify_eq_mollify_weakGrad (Ω := Set.univ) MeasurableSet.univ hv_weak hδ_pos
      (Set.subset_univ (Metric.closedBall x δ)) i
    simpa only [gradCComplex_apply, Set.indicator_univ] using h1
  have hv_mol_L2 : MemLp φ 2 volume ∧ ∫ x : Vec d, ‖φ x - v x‖ ^ 2 ≤ ε / 4 := by
    refine mollify_memLp_and_error_bound hδ_pos hv_L2 (by positivity) fun y hy => ?_
    have hres := hη₁ (show dist y 0 < η₁ by rw [dist_zero_right]; exact lt_of_le_of_lt hy hδ_lt1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hres
    exact hres.le
  have hgv_mol_L2 : MemLp (gradCComplex φ) 2 volume ∧ ∫ x : Vec d, ‖gradCComplex φ x - gv x‖ ^ 2 ≤ ε / 4 := by
    rw [hφ_grad]
    refine mollify_memLp_and_error_bound hδ_pos hgv_L2 (by positivity) fun y hy => ?_
    have hres := hη₂ (show dist y 0 < η₂ by rw [dist_zero_right]; exact lt_of_le_of_lt hy hδ_lt2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hres
    exact hres.le
  have hv_mol_L1 : Integrable φ volume ∧ ∫ x : Vec d, ‖φ x - v x‖ ≤ ε / 2 := by
    refine mollify_integrable_and_L1_error_bound hδ_pos hv_L1 (by positivity) fun y hy => ?_
    have hres := hη₃ (show dist y 0 < η₃ by rw [dist_zero_right]; exact lt_of_le_of_lt hy hδ_lt3)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hres
    exact hres.le
  refine ⟨φ, hφ_cd, hφ_cs, ?_, ?_, ?_, ?_⟩
  · -- `∫ ‖φ - u‖² ≤ 2 ∫ ‖φ - v‖² + 2 ∫ ‖v - u‖² < ε`
    have hiA : Integrable (fun x : Vec d => 2 * ‖φ x - v x‖ ^ 2) volume :=
      (hv_mol_L2.1.sub hv_L2).norm.integrable_sq.const_mul 2
    have hiB : Integrable (fun x : Vec d => 2 * ‖v x - u x‖ ^ 2) volume :=
      (hv_L2.sub hu_L2).norm.integrable_sq.const_mul 2
    have h1 : Integrable (fun x : Vec d => ‖φ x - u x‖ ^ 2) volume := (hv_mol_L2.1.sub hu_L2).norm.integrable_sq
    have hle : ∫ x : Vec d, ‖φ x - u x‖ ^ 2 ≤ ∫ x : Vec d, (2 * ‖φ x - v x‖ ^ 2 + 2 * ‖v x - u x‖ ^ 2) :=
      integral_mono h1 (hiA.add hiB) fun x => by
        have htri : ‖φ x - u x‖ ≤ ‖φ x - v x‖ + ‖v x - u x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (φ x - v x) (v x - u x)
        nlinarith [sq_nonneg (‖φ x - v x‖ - ‖v x - u x‖), norm_nonneg (φ x - u x)]
    rw [integral_add hiA hiB, integral_const_mul, integral_const_mul] at hle
    linarith [hv_mol_L2.2]
  · -- `∫ ‖gradCComplex φ - g‖² ≤ 2 ∫ ‖gradCComplex φ - gv‖² + 2 ∫ ‖gv - g‖² < ε`
    have hiA : Integrable (fun x : Vec d => 2 * ‖gradCComplex φ x - gv x‖ ^ 2) volume :=
      (hgv_mol_L2.1.sub hgv_L2).norm.integrable_sq.const_mul 2
    have hiB : Integrable (fun x : Vec d => 2 * ‖gv x - g x‖ ^ 2) volume :=
      (hgv_L2.sub hg_L2).norm.integrable_sq.const_mul 2
    have h1 : Integrable (fun x : Vec d => ‖gradCComplex φ x - g x‖ ^ 2) volume :=
      (hgv_mol_L2.1.sub hg_L2).norm.integrable_sq
    have hle : ∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 ≤
        ∫ x : Vec d, (2 * ‖gradCComplex φ x - gv x‖ ^ 2 + 2 * ‖gv x - g x‖ ^ 2) :=
      integral_mono h1 (hiA.add hiB) fun x => by
        have htri : ‖gradCComplex φ x - g x‖ ≤ ‖gradCComplex φ x - gv x‖ + ‖gv x - g x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (gradCComplex φ x - gv x) (gv x - g x)
        nlinarith [sq_nonneg (‖gradCComplex φ x - gv x‖ - ‖gv x - g x‖), norm_nonneg (gradCComplex φ x - g x)]
    rw [integral_add hiA hiB, integral_const_mul, integral_const_mul] at hle
    linarith [hgv_mol_L2.2]
  · -- `L¹` bound when `Integrable u volume`
    intro hu_L1
    have hiA : Integrable (fun x : Vec d => ‖φ x - v x‖) volume := (hv_mol_L1.1.sub hv_L1).norm
    have hiB : Integrable (fun x : Vec d => ‖v x - u x‖) volume := (hv_L1.sub hu_L1).norm
    have hle : ∫ x : Vec d, ‖φ x - u x‖ ≤ ∫ x : Vec d, (‖φ x - v x‖ + ‖v x - u x‖) :=
      integral_mono (hv_mol_L1.1.sub hu_L1).norm (hiA.add hiB) fun x => by
        simpa [sub_add_sub_cancel] using norm_add_le (φ x - v x) (v x - u x)
    rw [integral_add hiA hiB] at hle
    linarith [hv_mol_L1.2, hN3 hu_L1]
  · -- Preservation of real nonnegativity
    intro hnn x
    have hv_nn : ∀ᵐ y ∂volume, (v y).im = 0 ∧ 0 ≤ (v y).re := by
      filter_upwards [hnn] with y hy
      refine ⟨?_, ?_⟩
      · simp [v, vn, hy.1]
      · simp only [v, vn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (hχ_01 N y).1 hy.2
    exact mollify_real_nonneg_of_ae hδ_pos hv_L2 hv_nn x

/-- **Density of `C_c^∞(ℝ^d; ℂ)` in `H¹(ℝ^d; ℂ)`**. -/
theorem exists_contDiff_hasCompactSupport_approx_H1 {d : ℕ}
    {u : Vec d → ℂ} {g : Vec d → VecC d} (hu : HasWeakGradOn Set.univ u g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℂ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x : Vec d, ‖φ x - u x‖ ^ 2 < ε) ∧
      (∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 < ε) := by
  obtain ⟨φ, h1, h2, h3, h4, _, _⟩ := exists_contDiff_hasCompactSupport_approx_H1_master hu hε
  exact ⟨φ, h1, h2, h3, h4⟩

/-- **Real Nonnegative `C_c^∞(ℝ^d; ℝ)` Density in `H¹ ∩ L¹` for real nonnegative functions**. -/
theorem exists_contDiff_hasCompactSupport_real_nonneg_approx_H1_L1 {d : ℕ}
    {u : Vec d → ℝ} {g : Vec d → VecC d}
    (hu : HasWeakGradOn Set.univ (fun x => (u x : ℂ)) g)
    (hu_L1 : Integrable u volume) (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec d → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∫ x : Vec d, (φ x - u x) ^ 2 < ε) ∧
      (∫ x : Vec d, ‖gradC φ x - g x‖ ^ 2 < ε) ∧
      (∫ x : Vec d, |φ x - u x| < ε) := by
  have huC_L1 : Integrable (fun x => (u x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hu_L1
  have huC_nn : ∀ᵐ x ∂volume, ((u x : ℂ)).im = 0 ∧ 0 ≤ ((u x : ℂ)).re := by
    filter_upwards [hu_nn] with x hx
    exact ⟨Complex.ofReal_im _, by simpa using hx⟩
  obtain ⟨φC, hcd, hcs, hL2, hG2, hL1, hnnC⟩ :=
    exists_contDiff_hasCompactSupport_approx_H1_master hu hε
  let φ : Vec d → ℝ := fun x => (φC x).re
  have hφC_eq : ∀ x, φC x = (φ x : ℂ) := fun x => Complex.ext rfl (by simp [(hnnC huC_nn x).1])
  have hφ_cd : ContDiff ℝ ∞ φ := Complex.reCLM.contDiff.comp hcd
  have hφ_cs : HasCompactSupport φ := hcs.comp_left Complex.zero_re
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => (hnnC huC_nn x).2
  have hφ_grad : ∀ x, gradC φ x = gradCComplex φC x := fun x => by
    have hfun : φC = fun y => (φ y : ℂ) := funext hφC_eq
    rw [hfun, gradCComplex_ofReal (hφ_cd.of_le (by simp))]
  refine ⟨φ, hφ_cd, hφ_cs, hφ_nn, ?_, ?_, ?_⟩
  · have heq : (fun x : Vec d => (φ x - u x) ^ 2) = fun x => ‖φC x - (u x : ℂ)‖ ^ 2 := by
      ext x; rw [hφC_eq x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq]; exact hL2
  · simp_rw [hφ_grad]; exact hG2
  · have heq : (fun x : Vec d => |φ x - u x|) = fun x => ‖φC x - (u x : ℂ)‖ := by
      ext x; rw [hφC_eq x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]; exact hL1 huC_L1

/-! ### 3. Variational Class Equivalences (`H¹ ∩ L¹` ↔ real nonneg `C¹_c` ↔ real nonneg `C_c^∞`) -/

/-- Variational Nash-type energy `E_β(u, g) = ∫ ‖g‖² + β (∫ ‖u‖)²` on `ℝ^d`. -/
def nashEnergy {d : ℕ} (β : ℝ) (u : Vec d → ℂ) (g : Vec d → VecC d) : ℝ :=
  (∫ x : Vec d, ‖g x‖ ^ 2) + β * (∫ x : Vec d, ‖u x‖) ^ 2

/-- Infimum of `nashEnergy β` over normalized complex `H¹(ℝ^d) ∩ L¹(ℝ^d)`. -/
def nashInfH1 (d : ℕ) (β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = nashEnergy β u g }

/-- Infimum of `nashEnergy β` over normalized real nonnegative `C_c^∞(ℝ^d; ℝ)`. -/
def nashInfSmoothNonneg (d : ℕ) (β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = nashEnergy β (fun x => (φ x : ℂ)) (gradC φ) }

/-- Infimum of `nashEnergy β` over normalized real nonnegative `C¹_c(ℝ^d; ℝ)`. -/
def nashInfC1Nonneg (d : ℕ) (β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = nashEnergy β (fun x => (φ x : ℂ)) (gradC φ) }

/-- Existence of a normalized real nonnegative `C_c^∞(ℝ^d; ℝ)` test function (`stdBump` normalized). -/
lemma exists_normalized_smooth_nonneg (d : ℕ) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ∫ x : Vec d, (φ x) ^ 2 = 1 := by
  let b : Vec d → ℝ := (stdBump d zero_lt_one).normed volume
  have hb_cd : ContDiff ℝ ∞ b := (stdBump d zero_lt_one).contDiff_normed
  have hb_cs : HasCompactSupport b := (stdBump d zero_lt_one).hasCompactSupport_normed
  have hb_nn : ∀ x, 0 ≤ b x := (stdBump d zero_lt_one).nonneg_normed
  have hb_L2 : MemLp b 2 volume := hb_cd.continuous.memLp_of_hasCompactSupport hb_cs
  have hb_int_pos : 0 < ∫ x : Vec d, (b x) ^ 2 := by
    have hnn_int : 0 ≤ ∫ x : Vec d, (b x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rcases hnn_int.eq_or_lt with h0 | hpos
    · exfalso
      have hae : (fun x : Vec d => (b x) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          (by simpa [sq_abs] using hb_L2.norm.integrable_sq)).mp h0.symm
      have hb0 : b =ᵐ[volume] 0 := hae.mono fun x hx => sq_eq_zero_iff.mp hx
      have hint0 : ∫ x : Vec d, b x = 0 := integral_eq_zero_of_ae hb0
      have hint1 : ∫ x : Vec d, b x = 1 := (stdBump d zero_lt_one).integral_normed
      linarith
    · exact hpos
  let c : ℝ := (Real.sqrt (∫ x : Vec d, (b x) ^ 2))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hb_int_pos)
  refine ⟨fun x => c * b x, contDiff_const.mul hb_cd, hb_cs.mul_left,
    fun x => mul_nonneg hc_pos.le (hb_nn x), ?_⟩
  have hsq : (fun x : Vec d => (c * b x) ^ 2) = fun x => c ^ 2 * (b x) ^ 2 := by ext x; ring
  rw [hsq, integral_const_mul]
  dsimp only [c]
  rw [inv_pow, Real.sq_sqrt hb_int_pos.le, inv_mul_cancel₀ hb_int_pos.ne']

/-- Helper: triangle-type `L²` norm comparison `|√A - √B| ≤ √C` when `‖a - b‖² ≤ c`. -/
private lemma abs_sqrt_integral_sub_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Vec d → E} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    |Real.sqrt (∫ x : Vec d, ‖a x‖ ^ 2) - Real.sqrt (∫ x : Vec d, ‖b x‖ ^ 2)| ≤
      Real.sqrt (∫ x : Vec d, ‖a x - b x‖ ^ 2) := by
  have hnorm_eq : ∀ {f : Vec d → E} (hf : MemLp f 2 volume),
      ‖hf.toLp f‖ = Real.sqrt (∫ x : Vec d, ‖f x‖ ^ 2) := fun {f} hf => by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _)]
    have hlin : ∫⁻ x : Vec d, ‖(hf.toLp f : Vec d → E) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : Vec d, ‖f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [ENNReal.toReal_ofNat]
    rw [hlin, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
      Real.sqrt_eq_rpow]
  have hdiff_eq : ‖ha.toLp a - hb.toLp b‖ = Real.sqrt (∫ x : Vec d, ‖a x - b x‖ ^ 2) := by
    have hsub : ha.toLp a - hb.toLp b = (ha.sub hb).toLp (a - b) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (ha.toLp a) (hb.toLp b), ha.coeFn_toLp, hb.coeFn_toLp,
        (ha.sub hb).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
    rw [hsub, hnorm_eq (ha.sub hb)]; rfl
  rw [← hnorm_eq ha, ← hnorm_eq hb, ← hdiff_eq]
  exact abs_norm_sub_norm_le (ha.toLp a) (hb.toLp b)

/-- **Variational Equivalence (`H¹ ∩ L¹` = real nonneg `C_c^∞` = real nonneg `C¹_c`)**:
for any `d : ℕ` and `β ≥ 0`, `nashInfH1 d β = nashInfSmoothNonneg d β` and
`nashInfH1 d β = nashInfC1Nonneg d β`. -/
theorem nashInfH1_eq_smooth_nonneg (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    nashInfH1 d β = nashInfSmoothNonneg d β := by
  let S_H1 := { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = nashEnergy β u g }
  let S_sm := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = nashEnergy β (fun x => (φ x : ℂ)) (gradC φ) }
  have hsub : S_sm ⊆ S_H1 := by
    rintro E ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
    refine ⟨fun x => (φ x : ℂ), gradC φ, ?_, ?_, ?_, rfl⟩
    · have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
        (Complex.ofRealCLM.contDiff.comp (hcd.of_le (by simp))) (hcs.comp_left Complex.ofReal_zero)
      change HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) (gradCComplex (fun y => (φ y : ℂ))) at h1
      have heq : gradCComplex (fun y => (φ y : ℂ)) = gradC φ :=
        funext fun x => gradCComplex_ofReal (hcd.of_le (by simp)) x
      rwa [heq] at h1
    · exact Complex.ofRealCLM.integrable_comp (hcd.continuous.integrable_of_hasCompactSupport hcs)
    · simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm
  have hS_sm_ne : S_sm.Nonempty := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_normalized_smooth_nonneg d
    exact ⟨nashEnergy β (fun x => (φ x : ℂ)) (gradC φ), φ, h1, h2, h3, h4, rfl⟩
  have hS_H1_bdd : BddBelow S_H1 := ⟨0, by
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold nashEnergy
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hβ (sq_nonneg _))⟩
  apply le_antisymm
  · exact csInf_le_csInf hS_H1_bdd hS_sm_ne hsub
  · -- Show `nashInfSmoothNonneg d β ≤ nashEnergy β u g` for every `(u, g) ∈ S_H1`
    refine le_csInf (hS_sm_ne.mono hsub) ?_
    rintro E ⟨u, g, hu, hu_L1, hu_norm, rfl⟩
    -- Step 1: Replace `u` by `|u| ≥ 0` via the diamagnetic inequality (`A = 0`)
    have habs := HasWeakGradOn.norm_abs isOpen_univ hu
    let r : Vec d → ℝ := fun x => ‖u x‖
    let gr : Vec d → VecC d := fun x => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
      if u x = 0 then 0 else ((⟪u x, g x i⟫_ℝ / ‖u x‖ : ℝ) : ℂ)
    have hr_weak : HasWeakGradOn Set.univ (fun x => (r x : ℂ)) gr := habs
    have hr_L2 : MemLp r 2 volume := by
      have h1 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1
      exact h1.norm
    have hgr_L2 : MemLp gr 2 volume :=
      Measure.restrict_univ (μ := (volume : Measure (Vec d))) ▸ habs.2.1
    have hgr_le : ∫ x : Vec d, ‖gr x‖ ^ 2 ≤ ∫ x : Vec d, ‖g x‖ ^ 2 := by
      have hg_L2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hu.2.1
      refine integral_mono hgr_L2.norm.integrable_sq hg_L2.norm.integrable_sq fun x => ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hpt := diamagnetic_pointwise (0 : Vec d → Vec d) u g x i
      simp only [Pi.zero_apply, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hpt
      exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
    -- Step 2: Show `nashInfSmoothNonneg d β ≤ nashEnergy β |u| gr + η` for all `η > 0`
    have hle_abs : nashInfSmoothNonneg d β ≤ nashEnergy β (fun x => (r x : ℂ)) gr := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      -- Build sequence `φ_n ∈ C_c^∞(ℝ^d; ℝ)` nonnegative with errors `< 1/(n+1)`
      have happrox : ∀ n : ℕ, ∃ φ : Vec d → ℝ,
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
          (∫ x : Vec d, (φ x - r x) ^ 2 < 1 / ((n : ℝ) + 1)) ∧
          (∫ x : Vec d, ‖gradC φ x - gr x‖ ^ 2 < 1 / ((n : ℝ) + 1)) ∧
          (∫ x : Vec d, |φ x - r x| < 1 / ((n : ℝ) + 1)) := fun n =>
        exists_contDiff_hasCompactSupport_real_nonneg_approx_H1_L1 hr_weak hu_L1.norm
          (Eventually.of_forall fun _ => norm_nonneg _) (by positivity)
      choose φn hφ_cd hφ_cs hφ_nn hφ_L2 hφ_G2 hφ_L1 using happrox
      have h1div : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsqrt_1div : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1div
      -- `‖φn‖₂ → 1`, `‖∇φn‖₂ → ‖gr‖₂`, `‖φn‖₁ → ‖r‖₁`
      have hnorm_lim : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, (φn n x) ^ 2)) atTop (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt_1div
        have hφ_mem : MemLp (φn n) 2 volume := (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)
        have h1 := abs_sqrt_integral_sub_le hφ_mem hr_L2
        have hr_norm : ∫ x : Vec d, (r x) ^ 2 = 1 := hu_norm
        simp only [Real.norm_eq_abs, sq_abs] at h1 ⊢
        rw [hr_norm, Real.sqrt_one] at h1
        exact h1.trans (Real.sqrt_le_sqrt (hφ_L2 n).le)
      have hgrad_lim : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖gradC (φn n) x‖ ^ 2)) atTop
          (𝓝 (Real.sqrt (∫ x : Vec d, ‖gr x‖ ^ 2))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt_1div
        have hgc_mem : MemLp (gradC (φn n)) 2 volume := by
          have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
            (Complex.ofRealCLM.contDiff.comp ((hφ_cd n).of_le (by simp))) ((hφ_cs n).comp_left Complex.ofReal_zero)
          change HasWeakGradOn Set.univ (fun x => (φn n x : ℂ)) (gradCComplex (fun y => (φn n y : ℂ))) at h1
          have heq : gradCComplex (fun y => (φn n y : ℂ)) = gradC (φn n) :=
            funext fun x => gradCComplex_ofReal ((hφ_cd n).of_le (by simp)) x
          rw [heq] at h1
          exact Measure.restrict_univ (μ := (volume : Measure (Vec d))) ▸ h1.2.1
        have h1 := abs_sqrt_integral_sub_le hgc_mem hgr_L2
        exact h1.trans (Real.sqrt_le_sqrt (hφ_G2 n).le)
      have hL1_lim : Tendsto (fun n : ℕ => ∫ x : Vec d, |φn n x|) atTop (𝓝 (∫ x : Vec d, ‖u x‖)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1div
        have hφ_int : Integrable (φn n) volume := (hφ_cd n).continuous.integrable_of_hasCompactSupport (hφ_cs n)
        rw [Real.norm_eq_abs]
        have hsub_int : (∫ x : Vec d, |φn n x|) - (∫ x : Vec d, r x) = ∫ x : Vec d, (|φn n x| - r x) :=
          (integral_sub hφ_int.abs hu_L1.norm).symm
        calc |(∫ x : Vec d, |φn n x|) - (∫ x : Vec d, ‖u x‖)|
            = |∫ x : Vec d, (|φn n x| - r x)| := by rw [hsub_int]
          _ ≤ ∫ x : Vec d, abs (|φn n x| - r x) := abs_integral_le_integral_abs
          _ ≤ ∫ x : Vec d, |φn n x - r x| := by
              refine integral_mono (hφ_int.abs.sub hu_L1.norm).abs (hφ_int.sub hu_L1.norm).abs fun x => ?_
              have hr_nn : r x = |r x| := (abs_of_nonneg (norm_nonneg _)).symm
              conv_lhs => rw [hr_nn]
              exact abs_abs_sub_abs_le_abs_sub (φn n x) (r x)
          _ ≤ 1 / ((n : ℝ) + 1) := (hφ_L1 n).le
      -- Renormalized energy converges to `nashEnergy β |u| gr`!
      let En : ℕ → ℝ := fun n =>
        ((Real.sqrt (∫ x : Vec d, ‖gradC (φn n) x‖ ^ 2)) ^ 2 + β * (∫ x : Vec d, |φn n x|) ^ 2) /
          (Real.sqrt (∫ x : Vec d, (φn n x) ^ 2)) ^ 2
      have hEn_lim : Tendsto En atTop (𝓝 (nashEnergy β (fun x => (r x : ℂ)) gr)) := by
        have hnum := (hgrad_lim.pow 2).add ((hL1_lim.pow 2).const_mul β)
        have hden := hnorm_lim.pow 2
        have hq := hnum.div hden (by norm_num)
        have htarget : ((Real.sqrt (∫ x : Vec d, ‖gr x‖ ^ 2)) ^ 2 + β * (∫ x : Vec d, ‖u x‖) ^ 2) / 1 ^ 2 =
            nashEnergy β (fun x => (r x : ℂ)) gr := by
          unfold nashEnergy
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), one_pow, div_one]
          simp [r]
        rwa [htarget] at hq
      have hev_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (∫ x : Vec d, (φn n x) ^ 2) :=
        hnorm_lim.eventually (lt_mem_nhds zero_lt_one)
      have hev_lt : ∀ᶠ n in atTop, En n < nashEnergy β (fun x => (r x : ℂ)) gr + η :=
        hEn_lim.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn_pos, hn_lt⟩ := (hev_pos.and hev_lt).exists
      let c : ℝ := (Real.sqrt (∫ x : Vec d, (φn n x) ^ 2))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hn_pos
      let ψ : Vec d → ℝ := fun x => c * φn n x
      have hψ_mem : nashEnergy β (fun x => (ψ x : ℂ)) (gradC ψ) ∈ S_sm := by
        refine ⟨ψ, contDiff_const.mul (hφ_cd n), (hφ_cs n).mul_left,
          fun x => mul_nonneg hc_pos.le (hφ_nn n x), ?_, rfl⟩
        have hsq : (fun x : Vec d => (ψ x) ^ 2) = fun x => c ^ 2 * (φn n x) ^ 2 := by ext x; dsimp only [ψ]; ring
        rw [hsq, integral_const_mul]
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hne : ∫ x : Vec d, (φn n x) ^ 2 ≠ 0 := by
          intro h0; rw [h0, Real.sqrt_zero] at hn_pos; exact lt_irrefl 0 hn_pos
        exact inv_mul_cancel₀ hne
      have hψ_eq : nashEnergy β (fun x => (ψ x : ℂ)) (gradC ψ) = En n := by
        unfold nashEnergy
        have hgc : ∀ x : Vec d, ‖gradC ψ x‖ ^ 2 = c ^ 2 * ‖gradC (φn n) x‖ ^ 2 := fun x => by
          have hfd : fderiv ℝ ψ x = c • fderiv ℝ (φn n) x := by
            have h1 := ((hφ_cd n).differentiable (by simp) x).hasFDerivAt.const_mul c
            exact h1.fderiv
          have hvec : gradC ψ x = (c : ℂ) • gradC (φn n) x := by
            ext i; simp [gradC_apply, hfd, smul_apply, Complex.ofReal_mul]
          rw [hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
        have hu1 : ∀ x : Vec d, ‖(ψ x : ℂ)‖ = c * |φn n x| := fun x => by
          simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
        simp_rw [hgc, hu1]
        rw [integral_const_mul, integral_const_mul, mul_pow]
        dsimp only [En, c]
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), inv_pow, div_eq_inv_mul]
        ring
      have hS_sm_bdd : BddBelow S_sm := hS_H1_bdd.mono hsub
      exact (csInf_le hS_sm_bdd hψ_mem).trans (by rw [hψ_eq]; exact hn_lt.le)
    refine hle_abs.trans ?_
    unfold nashEnergy
    have hr_L1_eq : (∫ x : Vec d, ‖(r x : ℂ)‖) = ∫ x : Vec d, ‖u x‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [r, Complex.norm_real]
    rw [hr_L1_eq]
    linarith

/-- Equivalence with `C¹_c` nonnegative normalized functions as well. -/
theorem nashInfH1_eq_c1_nonneg (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    nashInfH1 d β = nashInfC1Nonneg d β := by
  let S_H1 := { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = nashEnergy β u g }
  let S_c1 := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = nashEnergy β (fun x => (φ x : ℂ)) (gradC φ) }
  let S_sm := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = nashEnergy β (fun x => (φ x : ℂ)) (gradC φ) }
  have hsub1 : S_sm ⊆ S_c1 := by
    rintro E ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
    exact ⟨φ, hcd.of_le (by simp), hcs, hnn, hnorm, rfl⟩
  have hsub2 : S_c1 ⊆ S_H1 := by
    rintro E ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
    refine ⟨fun x => (φ x : ℂ), gradC φ, ?_, ?_, ?_, rfl⟩
    · have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ)
        (Complex.ofRealCLM.contDiff.comp hcd) (hcs.comp_left Complex.ofReal_zero)
      change HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) (gradCComplex (fun y => (φ y : ℂ))) at h1
      have heq : gradCComplex (fun y => (φ y : ℂ)) = gradC φ :=
        funext fun x => gradCComplex_ofReal hcd x
      rwa [heq] at h1
    · exact Complex.ofRealCLM.integrable_comp (hcd.continuous.integrable_of_hasCompactSupport hcs)
    · simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm
  have hS_sm_ne : S_sm.Nonempty := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_normalized_smooth_nonneg d
    exact ⟨nashEnergy β (fun x => (φ x : ℂ)) (gradC φ), φ, h1, h2, h3, h4, rfl⟩
  have hS_H1_bdd : BddBelow S_H1 := ⟨0, by
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold nashEnergy
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hβ (sq_nonneg _))⟩
  have hle1 : nashInfH1 d β ≤ nashInfC1Nonneg d β :=
    csInf_le_csInf hS_H1_bdd (hS_sm_ne.mono hsub1) hsub2
  have hle2 : nashInfC1Nonneg d β ≤ nashInfSmoothNonneg d β :=
    csInf_le_csInf (hS_H1_bdd.mono hsub2) hS_sm_ne hsub1
  linarith [nashInfH1_eq_smooth_nonneg d hβ]

end PauliFierzUV.Foundations.Analysis
