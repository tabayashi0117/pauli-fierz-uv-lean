import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.PaperI.MinimizerODE

/-!
# Paper I, Section 3.3: Full `H¹ ∩ L¹` Comparison Functional `F[β]`, Density, and Scaling

Paper I is arXiv:2610.34122. This module upgrades the `C¹_c` scaling of `FunctionalScaling.lean`
to the full Sobolev space `H¹(ℝ^d) ∩ L¹(ℝ^d)` using `Foundations.Analysis.Sobolev.Density`
and `PaperI.MinimizerODE`:
1. Defines the Paper I comparison functional
   `pfCompEnergy κ β u g := (κ / 2) ∫ ‖g‖² + β ∫ ‖u‖`
   and the four variational infima over normalized complex `H¹ ∩ L¹`, real nonnegative `H¹ ∩ L¹`,
   real nonnegative `C¹_c`, and real nonnegative `C^∞_c`.
2. Proves all four infima are identical (`pfFinfH1 = pfFinfH1Nonneg = pfFinfC1Nonneg = pfFinfSmoothNonneg`)
   for all `d : ℕ`, `κ ≥ 0`, `β ≥ 0`.
3. Proves the exact norm identity `‖gradC φ x‖² = ‖fderiv ℝ φ x‖²` for `C¹` real functions `φ`,
   identifying `pfFinfC1Nonneg` with the operator-norm `C¹_c` infimum.
4. Proves the exact scaling laws on `H¹ ∩ L¹`:
   `F[β] = β^(4/7) F[1]` and `F_λ[β] = λ^(3/7) β^(4/7) F[1]` in `d = 3`.
5. Proves `pfFinfH1 3 1 1 ≤ F1Closed x1Root` via the explicit `C¹_c` minimizer `uStar`, and
   reduces `pfFinfH1 3 1 1 = F1Closed x1Root` directly to the 3D sharp Nash inequality via
   weighted AM–GM.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace Pointwise
open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.IMS

namespace PauliFierzUV.PaperI

/-! ### Part 1: Comparison functional and variational infima -/

section ComparisonFunctional

/-- Paper I comparison functional `𝓕_{κ,β}(u, g) = (κ / 2) ‖∇ u‖₂² + β ‖u‖₁` on `ℝ^d`. -/
noncomputable def pfCompEnergy {d : ℕ} (κ β : ℝ) (u : Vec d → ℂ) (g : Vec d → VecC d) : ℝ :=
  (κ / 2) * (∫ x : Vec d, ‖g x‖ ^ 2) + β * ∫ x : Vec d, ‖u x‖

/-- Infimum of `pfCompEnergy κ β` over normalized complex `H¹(ℝ^d) ∩ L¹(ℝ^d)`. -/
noncomputable def pfFinfH1 (d : ℕ) (κ β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = pfCompEnergy κ β u g }

/-- Infimum of `pfCompEnergy κ β` over normalized real nonnegative `H¹(ℝ^d) ∩ L¹(ℝ^d)`
(`φ = |φ|` as in Paper I Section 3.3). -/
noncomputable def pfFinfH1Nonneg (d : ℕ) (κ β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ (fun x => (u x : ℂ)) g ∧ Integrable u volume ∧
    (∀ x, 0 ≤ u x) ∧ (∫ x : Vec d, (u x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (u x : ℂ)) g }

/-- Infimum of `pfCompEnergy κ β` over normalized real nonnegative `C¹_c(ℝ^d; ℝ)`. -/
noncomputable def pfFinfC1Nonneg (d : ℕ) (κ β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }

/-- Infimum of `pfCompEnergy κ β` over normalized real nonnegative `C_c^∞(ℝ^d; ℝ)`. -/
noncomputable def pfFinfSmoothNonneg (d : ℕ) (κ β : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }

/-- Helper: `L²` triangle comparison `|√(∫ ‖a‖²) - √(∫ ‖b‖²)| ≤ √(∫ ‖a - b‖²)`. -/
private lemma abs_sqrt_int_sub_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma hasWeakGradOn_real_of_contDiff_hasCompactSupport {d : ℕ} {φ : Vec d → ℝ}
    (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    HasWeakGradOn Set.univ (fun x => (φ x : ℂ)) (gradC φ) := by
  have huC : ContDiff ℝ 1 (fun x : Vec d => (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcd
  have hcsC : HasCompactSupport (fun x : Vec d => (φ x : ℂ)) :=
    hcs.comp_left Complex.ofReal_zero
  have h1 := HasWeakGradOn.of_contDiff_hasCompactSupport (Ω := Set.univ) huC hcsC
  have heq : (fun x : Vec d => (WithLp.equiv 2 (Fin d → ℂ)).symm fun i =>
      fderiv ℝ (fun y : Vec d => (φ y : ℂ)) x (stdBasis i)) = gradC φ := by
    funext x
    ext i
    have hd : HasFDerivAt φ (fderiv ℝ φ x) x := (hcd.differentiable (by norm_num) x).hasFDerivAt
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (stdBasis i) = (fderiv ℝ φ x (stdBasis i) : ℂ)
    rw [hcomp]; rfl
  rwa [heq] at h1

/-- **Density equivalence (1)**: `pfFinfH1 d κ β = pfFinfSmoothNonneg d κ β` for `κ ≥ 0, β ≥ 0`. -/
theorem pfFinfH1_eq_smooth_nonneg (d : ℕ) {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    pfFinfH1 d κ β = pfFinfSmoothNonneg d κ β := by
  let S_H1 := { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = pfCompEnergy κ β u g }
  let S_sm := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }
  have hsub : S_sm ⊆ S_H1 := by
    rintro E ⟨φ, hcd, hcs, _, hnorm, rfl⟩
    refine ⟨fun x => (φ x : ℂ), gradC φ,
      hasWeakGradOn_real_of_contDiff_hasCompactSupport (hcd.of_le (by simp)) hcs,
      Complex.ofRealCLM.integrable_comp (hcd.continuous.integrable_of_hasCompactSupport hcs),
      by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm, rfl⟩
  have hS_sm_ne : S_sm.Nonempty := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_normalized_smooth_nonneg d
    exact ⟨pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ), φ, h1, h2, h3, h4, rfl⟩
  have hS_H1_bdd : BddBelow S_H1 := ⟨0, by
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hβ (integral_nonneg fun _ => norm_nonneg _))⟩
  apply le_antisymm
  · exact csInf_le_csInf hS_H1_bdd hS_sm_ne hsub
  · refine le_csInf (hS_sm_ne.mono hsub) ?_
    rintro E ⟨u, g, hu, hu_L1, hu_norm, rfl⟩
    -- Replace `u` by `r = |u| ≥ 0` via diamagnetic inequality (`A = 0`).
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
    -- Show `pfFinfSmoothNonneg d κ β ≤ pfCompEnergy κ β |u| gr + η` for all `η > 0`.
    have hle_abs : pfFinfSmoothNonneg d κ β ≤ pfCompEnergy κ β (fun x => (r x : ℂ)) gr := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have happrox : ∀ n : ℕ, ∃ φ : Vec d → ℝ,
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
          (∫ x : Vec d, (φ x - r x) ^ 2 < 1 / ((n : ℝ) + 1)) ∧
          (∫ x : Vec d, ‖gradC φ x - gr x‖ ^ 2 < 1 / ((n : ℝ) + 1)) ∧
          (∫ x : Vec d, |φ x - r x| < 1 / ((n : ℝ) + 1)) := fun n =>
        exists_contDiff_hasCompactSupport_real_nonneg_approx_H1_L1 hr_weak hu_L1.norm
          (Eventually.of_forall fun _ => norm_nonneg _)
          (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      choose φn hφ_cd hφ_cs hφ_nn hφ_L2 hφ_G2 hφ_L1 using happrox
      have h1div : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsqrt_1div : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1div
      have hnorm_lim : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, (φn n x) ^ 2)) atTop (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt_1div
        have hφ_mem : MemLp (φn n) 2 volume := (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)
        have h1 := abs_sqrt_int_sub_le hφ_mem hr_L2
        have hr_norm : ∫ x : Vec d, (r x) ^ 2 = 1 := hu_norm
        simp only [Real.norm_eq_abs, sq_abs] at h1 ⊢
        rw [hr_norm, Real.sqrt_one] at h1
        exact h1.trans (Real.sqrt_le_sqrt (hφ_L2 n).le)
      have hgrad_lim : Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec d, ‖gradC (φn n) x‖ ^ 2)) atTop
          (𝓝 (Real.sqrt (∫ x : Vec d, ‖gr x‖ ^ 2))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt_1div
        have hgc_mem : MemLp (gradC (φn n)) 2 volume :=
          Measure.restrict_univ (μ := (volume : Measure (Vec d))) ▸
            (hasWeakGradOn_real_of_contDiff_hasCompactSupport ((hφ_cd n).of_le (by simp)) (hφ_cs n)).2.1
        exact (abs_sqrt_int_sub_le hgc_mem hgr_L2).trans (Real.sqrt_le_sqrt (hφ_G2 n).le)
      have hL1_lim : Tendsto (fun n : ℕ => ∫ x : Vec d, |φn n x|) atTop (𝓝 (∫ x : Vec d, ‖u x‖)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1div
        have hφ_int : Integrable (φn n) volume :=
          (hφ_cd n).continuous.integrable_of_hasCompactSupport (hφ_cs n)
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
      -- Renormalized energy (linear in `‖φ_n‖₁`!):
      let En : ℕ → ℝ := fun n =>
        (κ / 2) * (Real.sqrt (∫ x : Vec d, ‖gradC (φn n) x‖ ^ 2)) ^ 2 /
            (Real.sqrt (∫ x : Vec d, (φn n x) ^ 2)) ^ 2
          + β * (∫ x : Vec d, |φn n x|) / Real.sqrt (∫ x : Vec d, (φn n x) ^ 2)
      have hEn_lim : Tendsto En atTop (𝓝 (pfCompEnergy κ β (fun x => (r x : ℂ)) gr)) := by
        have ht1 := ((hgrad_lim.pow 2).const_mul (κ / 2)).div (hnorm_lim.pow 2) (by norm_num)
        have ht2 := (hL1_lim.const_mul β).div hnorm_lim (by norm_num)
        have hsum := ht1.add ht2
        have htarget :
            (κ / 2) * (Real.sqrt (∫ x : Vec d, ‖gr x‖ ^ 2)) ^ 2 / 1 ^ 2
              + β * (∫ x : Vec d, ‖u x‖) / 1
            = pfCompEnergy κ β (fun x => (r x : ℂ)) gr := by
          unfold pfCompEnergy
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), one_pow, div_one, div_one]
          simp [r]
        rwa [htarget] at hsum
      have hev_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (∫ x : Vec d, (φn n x) ^ 2) :=
        hnorm_lim.eventually (lt_mem_nhds zero_lt_one)
      have hev_lt : ∀ᶠ n in atTop, En n < pfCompEnergy κ β (fun x => (r x : ℂ)) gr + η :=
        hEn_lim.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn_pos, hn_lt⟩ := (hev_pos.and hev_lt).exists
      let c : ℝ := (Real.sqrt (∫ x : Vec d, (φn n x) ^ 2))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hn_pos
      let ψ : Vec d → ℝ := fun x => c * φn n x
      have hψ_mem : pfCompEnergy κ β (fun x => (ψ x : ℂ)) (gradC ψ) ∈ S_sm := by
        refine ⟨ψ, contDiff_const.mul (hφ_cd n), (hφ_cs n).mul_left,
          fun x => mul_nonneg hc_pos.le (hφ_nn n x), ?_, rfl⟩
        have hsq : (fun x : Vec d => (ψ x) ^ 2) = fun x => c ^ 2 * (φn n x) ^ 2 := by
          ext x; dsimp only [ψ]; ring
        rw [hsq, integral_const_mul]
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hne : ∫ x : Vec d, (φn n x) ^ 2 ≠ 0 := by
          intro h0; rw [h0, Real.sqrt_zero] at hn_pos; exact lt_irrefl 0 hn_pos
        exact inv_mul_cancel₀ hne
      have hψ_eq : pfCompEnergy κ β (fun x => (ψ x : ℂ)) (gradC ψ) = En n := by
        unfold pfCompEnergy
        have hgc : ∀ x : Vec d, ‖gradC ψ x‖ ^ 2 = c ^ 2 * ‖gradC (φn n) x‖ ^ 2 := fun x => by
          have hfd : fderiv ℝ ψ x = c • fderiv ℝ (φn n) x :=
            ((hφ_cd n).differentiable (by simp) x).hasFDerivAt.const_mul c |>.fderiv
          have hvec : gradC ψ x = (c : ℂ) • gradC (φn n) x := by
            ext i; simp [gradC_apply, hfd, smul_apply, Complex.ofReal_mul]
          rw [hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
        have hu1 : ∀ x : Vec d, ‖(ψ x : ℂ)‖ = c * |φn n x| := fun x => by
          simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
        simp_rw [hgc, hu1]
        rw [integral_const_mul, integral_const_mul]
        dsimp only [En, c]
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), inv_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have hS_sm_bdd : BddBelow S_sm := hS_H1_bdd.mono hsub
      exact (csInf_le hS_sm_bdd hψ_mem).trans (by rw [hψ_eq]; exact hn_lt.le)
    refine hle_abs.trans ?_
    unfold pfCompEnergy
    have hr_L1_eq : (∫ x : Vec d, ‖(r x : ℂ)‖) = ∫ x : Vec d, ‖u x‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [r, Complex.norm_real]
    rw [hr_L1_eq]
    have hkin_le : (κ / 2) * ∫ x : Vec d, ‖gr x‖ ^ 2 ≤ (κ / 2) * ∫ x : Vec d, ‖g x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hgr_le (by positivity)
    linarith

/-- **Density equivalence (2)**: `pfFinfH1 d κ β = pfFinfC1Nonneg d κ β` for `κ ≥ 0, β ≥ 0`. -/
theorem pfFinfH1_eq_c1_nonneg (d : ℕ) {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    pfFinfH1 d κ β = pfFinfC1Nonneg d κ β := by
  let S_H1 := { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = pfCompEnergy κ β u g }
  let S_c1 := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }
  let S_sm := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }
  have hsub1 : S_sm ⊆ S_c1 := by
    rintro E ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
    exact ⟨φ, hcd.of_le (by simp), hcs, hnn, hnorm, rfl⟩
  have hsub2 : S_c1 ⊆ S_H1 := by
    rintro E ⟨φ, hcd, hcs, _, hnorm, rfl⟩
    exact ⟨fun x => (φ x : ℂ), gradC φ, hasWeakGradOn_real_of_contDiff_hasCompactSupport hcd hcs,
      Complex.ofRealCLM.integrable_comp (hcd.continuous.integrable_of_hasCompactSupport hcs),
      by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm, rfl⟩
  have hS_sm_ne : S_sm.Nonempty := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_normalized_smooth_nonneg d
    exact ⟨pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ), φ, h1, h2, h3, h4, rfl⟩
  have hS_H1_bdd : BddBelow S_H1 := ⟨0, by
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hβ (integral_nonneg fun _ => norm_nonneg _))⟩
  have hle1 : pfFinfH1 d κ β ≤ pfFinfC1Nonneg d κ β :=
    csInf_le_csInf hS_H1_bdd (hS_sm_ne.mono hsub1) hsub2
  have hle2 : pfFinfC1Nonneg d κ β ≤ pfFinfSmoothNonneg d κ β :=
    csInf_le_csInf (hS_H1_bdd.mono hsub2) hS_sm_ne hsub1
  linarith [pfFinfH1_eq_smooth_nonneg d hκ hβ]

/-- **Density equivalence (3)**: `pfFinfH1 d κ β = pfFinfH1Nonneg d κ β` (agreement of the
complex `H¹ ∩ L¹` infimum and Paper I's `φ = |φ| ∈ H¹ ∩ L¹` definition). -/
theorem pfFinfH1_eq_h1_nonneg (d : ℕ) {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    pfFinfH1 d κ β = pfFinfH1Nonneg d κ β := by
  let S_H1 := { E : ℝ | ∃ (u : Vec d → ℂ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
    (∫ x : Vec d, ‖u x‖ ^ 2 = 1) ∧ E = pfCompEnergy κ β u g }
  let S_nn := { E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → VecC d),
    HasWeakGradOn Set.univ (fun x => (u x : ℂ)) g ∧ Integrable u volume ∧
    (∀ x, 0 ≤ u x) ∧ (∫ x : Vec d, (u x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (u x : ℂ)) g }
  let S_sm := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }
  have hsub1 : S_sm ⊆ S_nn := by
    rintro E ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
    exact ⟨φ, gradC φ, hasWeakGradOn_real_of_contDiff_hasCompactSupport (hcd.of_le (by simp)) hcs,
      hcd.continuous.integrable_of_hasCompactSupport hcs, hnn, hnorm, rfl⟩
  have hsub2 : S_nn ⊆ S_H1 := by
    rintro E ⟨u, g, hu, hu_L1, _, hu_norm, rfl⟩
    exact ⟨fun x => (u x : ℂ), g, hu, Complex.ofRealCLM.integrable_comp hu_L1,
      by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu_norm, rfl⟩
  have hS_sm_ne : S_sm.Nonempty := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_normalized_smooth_nonneg d
    exact ⟨pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ), φ, h1, h2, h3, h4, rfl⟩
  have hS_H1_bdd : BddBelow S_H1 := ⟨0, by
    rintro E ⟨u, g, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hβ (integral_nonneg fun _ => norm_nonneg _))⟩
  have hle1 : pfFinfH1 d κ β ≤ pfFinfH1Nonneg d κ β :=
    csInf_le_csInf hS_H1_bdd (hS_sm_ne.mono hsub1) hsub2
  have hle2 : pfFinfH1Nonneg d κ β ≤ pfFinfSmoothNonneg d κ β :=
    csInf_le_csInf (hS_H1_bdd.mono hsub2) hS_sm_ne hsub1
  linarith [pfFinfH1_eq_smooth_nonneg d hκ hβ]

/-- Pointwise identity between Euclidean gradient norm squared `‖gradC φ x‖²` and Fréchet
derivative operator norm squared `‖fderiv ℝ φ x‖²` on `Vec d`. -/
lemma norm_gradC_sq_eq_opNorm_fderiv_sq {d : ℕ} (φ : Vec d → ℝ) (x : Vec d) :
    ‖gradC φ x‖ ^ 2 = ‖fderiv ℝ φ x‖ ^ 2 := by
  set L : Vec d →L[ℝ] ℝ := fderiv ℝ φ x
  set v : Vec d := (InnerProductSpace.toDual ℝ (Vec d)).symm L
  have hL : ∀ w : Vec d, L w = ⟪v, w⟫_ℝ := fun w => by simp [v]
  have hnorm_L : ‖L‖ = ‖v‖ := by
    simp [v]
  rw [hnorm_L, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin d, ‖gradC φ x i‖ ^ 2 = ‖⟪EuclideanSpace.basisFun (Fin d) ℝ i, v⟫_ℝ‖ ^ 2 := by
    intro i
    simp only [gradC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hbi : EuclideanSpace.basisFun (Fin d) ℝ i = stdBasis i := by
      ext j; simp [EuclideanSpace.basisFun_apply]
    rw [hbi, real_inner_comm, ← hL (stdBasis i)]
  simp_rw [hcoord]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right v

end ComparisonFunctional

/-! ### Part 2: Exact dilation scaling on `H¹ ∩ L¹` -/

section ScalingH1

private noncomputable def pfDilate {d : ℕ} (R : ℝ) (φ : Vec d → ℝ) : Vec d → ℝ :=
  fun x => R ^ (-(d : ℝ) / 2) * φ (R⁻¹ • x)

private lemma pfDilate_inv {d : ℕ} {R : ℝ} (hR : 0 < R) (φ : Vec d → ℝ) :
    pfDilate R (pfDilate R⁻¹ φ) = φ := by
  funext x
  simp only [pfDilate, inv_inv, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [← mul_assoc, Real.inv_rpow hR.le, mul_inv_cancel₀ (by positivity), one_mul]

private lemma rpow_dim_cancel {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (R ^ (-(d : ℝ) / 2)) ^ 2 * R ^ d = 1 := by
  rw [← Real.rpow_natCast R d, ← Real.rpow_natCast (R ^ (-(d : ℝ) / 2)) 2,
    ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  have : -(d : ℝ) / 2 * (2 : ℕ) + (d : ℝ) = 0 := by push_cast; ring
  rw [this, Real.rpow_zero]

private lemma pfDilate_admissible {d : ℕ} {R : ℝ} (hR : 0 < R) {φ : Vec d → ℝ}
    (hcd : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hnn : ∀ x, 0 ≤ φ x)
    (hnorm : ∫ x : Vec d, (φ x) ^ 2 = 1) :
    ContDiff ℝ 1 (pfDilate R φ) ∧ HasCompactSupport (pfDilate R φ) ∧
      (∀ x, 0 ≤ pfDilate R φ x) ∧ (∫ x : Vec d, (pfDilate R φ x) ^ 2 = 1) := by
  have hfin : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  refine ⟨contDiff_const.mul (hcd.comp (contDiff_id.const_smul R⁻¹)),
    (hcs.comp_smul (inv_ne_zero hR.ne')).mul_left,
    fun x => mul_nonneg (by positivity) (hnn _), ?_⟩
  simp only [pfDilate, mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec d)) (fun y => (φ y) ^ 2) hR.le,
    hfin, hnorm, smul_eq_mul, mul_one, rpow_dim_cancel hR]

private lemma pfCompEnergy_dilate {d : ℕ} {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β)
    {φ : Vec d → ℝ} (hcd : ContDiff ℝ 1 φ) (hnn : ∀ x, 0 ≤ φ x) :
    let R := (κ / β) ^ (2 / ((d : ℝ) + 4))
    pfCompEnergy κ β (fun x => (pfDilate R φ x : ℂ)) (gradC (pfDilate R φ))
      = κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4))
          * pfCompEnergy 1 1 (fun x => (φ x : ℂ)) (gradC φ) := by
  intro R
  have hR : 0 < R := by positivity
  have hd4 : 0 < (d : ℝ) + 4 := by positivity
  have hfin : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  have hkin : ∫ x : Vec d, ‖gradC (pfDilate R φ) x‖ ^ 2
      = R ^ (-2 : ℝ) * ∫ x : Vec d, ‖gradC φ x‖ ^ 2 := by
    simp_rw [norm_gradC_sq_eq_opNorm_fderiv_sq]
    have hfd : ∀ x : Vec d,
        fderiv ℝ (pfDilate R φ) x = (R ^ (-(d : ℝ) / 2) * R⁻¹) • fderiv ℝ φ (R⁻¹ • x) := by
      intro x
      have hd1 : HasFDerivAt φ (fderiv ℝ φ (R⁻¹ • x)) (R⁻¹ • x) :=
        (hcd.differentiable (by norm_num) _).hasFDerivAt
      have hd2 : HasFDerivAt (fun y : Vec d => R⁻¹ • y)
          (R⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x :=
        (ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_smul R⁻¹
      have hd3 := (hd1.comp x hd2).const_mul (R ^ (-(d : ℝ) / 2))
      have hd3' : HasFDerivAt (pfDilate R φ)
          ((R ^ (-(d : ℝ) / 2) * R⁻¹) • fderiv ℝ φ (R⁻¹ • x)) x := by
        refine hd3.congr_fderiv ?_
        ext v; simp [smul_smul]
      exact hd3'.fderiv
    have hpt : ∀ x : Vec d, ‖fderiv ℝ (pfDilate R φ) x‖ ^ 2
        = (R ^ (-(d : ℝ) / 2) * R⁻¹) ^ 2 * ‖fderiv ℝ φ (R⁻¹ • x)‖ ^ 2 := fun x => by
      rw [hfd x, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec d))
        (fun y => ‖fderiv ℝ φ y‖ ^ 2) hR.le, hfin, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [mul_pow, mul_comm (_ ^ 2) (R⁻¹ ^ 2), mul_assoc, rpow_dim_cancel hR, mul_one, inv_pow,
      Real.rpow_neg hR.le]
    norm_num
  have hmass : ∫ x : Vec d, ‖(pfDilate R φ x : ℂ)‖
      = R ^ ((d : ℝ) / 2) * ∫ x : Vec d, ‖(φ x : ℂ)‖ := by
    have h1 : ∀ x : Vec d, ‖(pfDilate R φ x : ℂ)‖ = R ^ (-(d : ℝ) / 2) * φ (R⁻¹ • x) := fun x => by
      simp only [pfDilate, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (hnn _))
    have h2 : ∀ x : Vec d, ‖(φ x : ℂ)‖ = φ x := fun x => by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    simp_rw [h1, h2]
    rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec d)) φ hR.le, hfin,
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]
    congr 1; ring
  have hc1 : κ * R ^ (-2 : ℝ) = κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4)) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    dsimp only [R]
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
    field_simp; ring
  have hc2 : β * R ^ ((d : ℝ) / 2) = κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4)) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    dsimp only [R]
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
    field_simp; ring
  unfold pfCompEnergy
  rw [hkin, hmass]
  calc κ / 2 * (R ^ (-2 : ℝ) * ∫ x : Vec d, ‖gradC φ x‖ ^ 2)
          + β * (R ^ ((d : ℝ) / 2) * ∫ x : Vec d, ‖(φ x : ℂ)‖)
      = (κ * R ^ (-2 : ℝ)) / 2 * (∫ x : Vec d, ‖gradC φ x‖ ^ 2)
          + (β * R ^ ((d : ℝ) / 2)) * ∫ x : Vec d, ‖(φ x : ℂ)‖ := by ring
    _ = κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4))
          * (1 / 2 * (∫ x : Vec d, ‖gradC φ x‖ ^ 2) + 1 * ∫ x : Vec d, ‖(φ x : ℂ)‖) := by
          rw [hc1, hc2]; ring

/-- **Exact scaling of `pfFinfH1` in dimension `d`**:
`F_κ[β] = κ^(d/(d+4)) β^(4/(d+4)) F_1[1]` for all `κ, β > 0`. -/
theorem pfFinfH1_scaling (d : ℕ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    pfFinfH1 d κ β = κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4)) * pfFinfH1 d 1 1 := by
  rw [pfFinfH1_eq_c1_nonneg d hκ.le hβ.le, pfFinfH1_eq_c1_nonneg d zero_le_one zero_le_one]
  set s : ℝ := κ ^ ((d : ℝ) / ((d : ℝ) + 4)) * β ^ (4 / ((d : ℝ) + 4))
  set R : ℝ := (κ / β) ^ (2 / ((d : ℝ) + 4))
  have hR : 0 < R := by positivity
  let S_kb := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy κ β (fun x => (φ x : ℂ)) (gradC φ) }
  let S_11 := { E : ℝ | ∃ φ : Vec d → ℝ,
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∫ x : Vec d, (φ x) ^ 2 = 1) ∧
    E = pfCompEnergy 1 1 (fun x => (φ x : ℂ)) (gradC φ) }
  have hset : S_kb = s • S_11 := by
    ext v
    simp only [Set.mem_smul_set, smul_eq_mul, S_kb, S_11, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩
      obtain ⟨hcd', hcs', hnn', hnorm'⟩ := pfDilate_admissible (inv_pos.2 hR) hcd hcs hnn hnorm
      refine ⟨pfCompEnergy 1 1 (fun x => (pfDilate R⁻¹ φ x : ℂ)) (gradC (pfDilate R⁻¹ φ)),
        ⟨pfDilate R⁻¹ φ, hcd', hcs', hnn', hnorm', rfl⟩, ?_⟩
      have h := pfCompEnergy_dilate hκ hβ hcd' hnn'
      dsimp only at h
      rw [← show R = (κ / β) ^ (2 / ((d : ℝ) + 4)) from rfl, pfDilate_inv hR] at h
      exact h.symm
    · rintro ⟨w, ⟨φ, hcd, hcs, hnn, hnorm, rfl⟩, rfl⟩
      obtain ⟨hcd', hcs', hnn', hnorm'⟩ := pfDilate_admissible hR hcd hcs hnn hnorm
      exact ⟨pfDilate R φ, hcd', hcs', hnn', hnorm', (pfCompEnergy_dilate hκ hβ hcd hnn).symm⟩
  unfold pfFinfC1Nonneg
  change sInf S_kb = s * sInf S_11
  rw [hset, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]

/-- **Section 3.3, `d = 3`**: `F[β] = β^(4/7) F[1]` on full `H¹(ℝ³) ∩ L¹(ℝ³)`. -/
theorem pfFinfH1_scaling_dim3 {β : ℝ} (hβ : 0 < β) :
    pfFinfH1 3 1 β = β ^ (4 / 7 : ℝ) * pfFinfH1 3 1 1 := by
  rw [pfFinfH1_scaling 3 one_pos hβ]
  norm_num

/-- **Section 3.3, `d = 3`**: `F_λ[β] = λ^(3/7) β^(4/7) F[1]` on full `H¹(ℝ³) ∩ L¹(ℝ³)`. -/
theorem pfFinfH1_lambda_scaling_dim3 {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    pfFinfH1 3 lam β = lam ^ (3 / 7 : ℝ) * β ^ (4 / 7 : ℝ) * pfFinfH1 3 1 1 := by
  rw [pfFinfH1_scaling 3 hlam hβ]
  norm_num

end ScalingH1

/-! ### Part 3: Link to the explicit minimizer `uStar` and sharp Nash inequality -/

section MinimizerLink

/-- **Proposition B.1(a),(b), upper bound `F[1] ≤ F1Closed x₁`**:
Evaluating `pfCompEnergy 1 1` on the explicit normalized `C¹_c(ℝ³)` minimizer `uStar` proves
`pfFinfH1 3 1 1 ≤ F1Closed x1Root`. -/
theorem pfFinfH1_le_F1Closed : pfFinfH1 3 1 1 ≤ F1Closed x1Root := by
  rw [pfFinfH1_eq_c1_nonneg 3 zero_le_one zero_le_one]
  have hbdd : BddBelow { E : ℝ | ∃ φ : Vec 3 → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∫ x : Vec 3, (φ x) ^ 2 = 1) ∧
      E = pfCompEnergy 1 1 (fun x => (φ x : ℂ)) (gradC φ) } := by
    refine ⟨0, ?_⟩
    rintro E ⟨φ, _, _, _, _, rfl⟩
    unfold pfCompEnergy
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg zero_le_one (integral_nonneg fun _ => norm_nonneg _))
  have hmem : F1Closed x1Root ∈ { E : ℝ | ∃ φ : Vec 3 → ℝ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∫ x : Vec 3, (φ x) ^ 2 = 1) ∧
      E = pfCompEnergy 1 1 (fun x => (φ x : ℂ)) (gradC φ) } := by
    refine ⟨uStar, contDiff_uStar, hasCompactSupport_uStar, uStar_nonneg,
      integral_uStar_L2_sq, ?_⟩
    unfold pfCompEnergy
    have hgrad : ∀ x : Vec3, ‖gradC uStar x‖ ^ 2 = ∑ k : Fin 3, (fderiv ℝ uStar x (stdBasis k)) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [gradC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have habs : ∀ x : Vec3, ‖(uStar x : ℂ)‖ = |uStar x| := fun x => by
      simp [Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hgrad, habs, one_mul]
    exact uStar_energy_eq_F1Closed.symm
  exact csInf_le hbdd hmem

/-- **Weighted AM–GM reduction from the 3D sharp Nash inequality to `F[1] = F1Closed x₁`**:
If the 3D sharp Nash inequality `(∫ ‖u‖²)^(5/3) ≤ nashConst3D * (∫ ‖g‖²) * (∫ ‖u‖)^(4/3)` holds for
every `(u, g) ∈ H¹(ℝ³) ∩ L¹(ℝ³)`, then `pfFinfH1 3 1 1 = F1Closed x1Root`. -/
theorem pfFinfH1_eq_F1Closed_of_sharpNash
    (hNash : ∀ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
      HasWeakGradOn Set.univ u g → Integrable u volume →
      (∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ)
        ≤ nashConst3D * (∫ x : Vec3, ‖g x‖ ^ 2) * (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ)) :
    pfFinfH1 3 1 1 = F1Closed x1Root := by
  apply le_antisymm pfFinfH1_le_F1Closed
  -- Show `F1Closed x1Root ≤ pfCompEnergy 1 1 u g` for every normalized `(u, g) ∈ H¹ ∩ L¹`.
  have hne : { E : ℝ | ∃ (u : Vec3 → ℂ) (g : Vec3 → Vec3C),
      HasWeakGradOn Set.univ u g ∧ Integrable u volume ∧
      (∫ x : Vec3, ‖u x‖ ^ 2 = 1) ∧ E = pfCompEnergy 1 1 u g }.Nonempty := by
    obtain ⟨φ, h1, h2, _, h4⟩ := exists_normalized_smooth_nonneg 3
    exact ⟨pfCompEnergy 1 1 (fun x => (φ x : ℂ)) (gradC φ), fun x => (φ x : ℂ), gradC φ,
      hasWeakGradOn_real_of_contDiff_hasCompactSupport (h1.of_le (by simp)) h2,
      Complex.ofRealCLM.integrable_comp (h1.continuous.integrable_of_hasCompactSupport h2),
      by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h4, rfl⟩
  refine le_csInf hne ?_
  rintro E ⟨u, g, hu, hu_L1, hu_norm, rfl⟩
  have hCN_pos : 0 < nashConst3D := by
    unfold nashConst3D
    have hx := x1Root_pos
    have hpi := pi_pos
    positivity
  set K : ℝ := ∫ x : Vec3, ‖g x‖ ^ 2
  set M : ℝ := ∫ x : Vec3, ‖u x‖
  have hK_nn : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hn : 1 ≤ (nashConst3D * K) * M ^ (4 / 3 : ℝ) := by
    simpa only [hu_norm, Real.one_rpow] using hNash u g hu hu_L1
  -- Since `1 ≤ nashConst3D * K * M^(4/3)`, we have `K > 0` and `M > 0`.
  have hM_pos : 0 < M := by
    rcases hM_nn.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0), mul_zero] at hn
      linarith
    · exact hpos
  have hK_pos : 0 < K := by
    rcases hK_nn.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, mul_zero, zero_mul] at hn
      linarith
    · exact hpos
  -- Apply weighted AM–GM with weights `3/7` and `4/7` to `a = (7/6) K` and `b = (7/4) M`.
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 3 / 7 by norm_num) (show (0 : ℝ) ≤ 4 / 7 by norm_num)
    (show (0 : ℝ) ≤ (7 / 6) * K by positivity) (show (0 : ℝ) ≤ (7 / 4) * M by positivity)
    (by norm_num)
  have hsum_eq : (3 / 7 : ℝ) * ((7 / 6) * K) + (4 / 7 : ℝ) * ((7 / 4) * M)
      = pfCompEnergy 1 1 u g := by
    unfold pfCompEnergy; ring
  rw [hsum_eq] at hamgm
  -- From `1 ≤ nashConst3D * K * M^(4/3)` deduce `nashConst3D^(-3/7) ≤ K^(3/7) * M^(4/7)`.
  have hpow : (nashConst3D) ^ (-3 / 7 : ℝ) ≤ K ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ) := by
    have hinv : nashConst3D⁻¹ ≤ K * M ^ (4 / 3 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' hCN_pos]
      linarith [show nashConst3D * (K * M ^ (4 / 3 : ℝ)) = nashConst3D * K * M ^ (4 / 3 : ℝ) by ring]
    have hr := Real.rpow_le_rpow (by positivity) hinv (show (0 : ℝ) ≤ 3 / 7 by norm_num)
    rw [Real.inv_rpow hCN_pos.le, ← Real.rpow_neg hCN_pos.le,
      Real.mul_rpow hK_pos.le (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le] at hr
    have he1 : -(3 / 7 : ℝ) = -3 / 7 := by ring
    have he2 : (4 / 3 : ℝ) * (3 / 7 : ℝ) = 4 / 7 := by ring
    rwa [he1, he2] at hr
  have hgeom : ((7 / 6 : ℝ) * K) ^ (3 / 7 : ℝ) * ((7 / 4 : ℝ) * M) ^ (4 / 7 : ℝ)
      = ((7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ)) * (K ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hK_pos.le, Real.mul_rpow (by norm_num) hM_pos.le]
    have hcoeff : (7 / 6 : ℝ) ^ (3 / 7 : ℝ) * (7 / 4 : ℝ) ^ (4 / 7 : ℝ)
        = (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) := by
      apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    calc (7 / 6 : ℝ) ^ (3 / 7 : ℝ) * K ^ (3 / 7 : ℝ) * ((7 / 4 : ℝ) ^ (4 / 7 : ℝ) * M ^ (4 / 7 : ℝ))
        = ((7 / 6 : ℝ) ^ (3 / 7 : ℝ) * (7 / 4 : ℝ) ^ (4 / 7 : ℝ)) * (K ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) := by ring
      _ = ((7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ)) * (K ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) := by rw [hcoeff]
  rw [F1Closed_eq_nash_formula]
  calc (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ)
      ≤ ((7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ)) * (K ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((7 / 6 : ℝ) * K) ^ (3 / 7 : ℝ) * ((7 / 4 : ℝ) * M) ^ (4 / 7 : ℝ) := hgeom.symm
    _ ≤ pfCompEnergy 1 1 u g := hamgm

end MinimizerLink

end PauliFierzUV.PaperI
