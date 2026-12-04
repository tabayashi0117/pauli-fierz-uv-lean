import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.PaperI.AgmonLattice
import PauliFierzUV.PaperI.CoherentBound
import PauliFierzUV.PaperI.FiniteModeModel
import PauliFierzUV.PaperI.FrameJensen
import PauliFierzUV.PaperI.GramTrace
import PauliFierzUV.PaperI.HardyFieldSpaceExt
import PauliFierzUV.PaperI.NeumannBasis
import PauliFierzUV.PaperI.TorusGeometry

/-!
# Paper I, Corollary 6.7 (`cor:hardy`): Local Gauge-Projection Trace and Hardy Inequality

Paper I is arXiv:2610.34122. This module proves all three parts of Corollary 6.7 (`cor:hardy`):

1. **Corollary 6.7(a) (`paperI_corollary_6_7_a`, `paperI_corollary_6_7_a_nat`)**:
   For every cube `Q = openCube c s` in `ℝ³` with `s ≥ 1`,
   `Tr(P_{∇,Q} 1_Q Π' 1_Q P_{∇,Q}) ≤ min ((π / 3) s³) (C_D |∂Q|)`,
   where `|∂Q| = 6 s²`, with explicit constants `C_D = 20` for real `s ≥ 1` and `C_D = 14` for
   integer `s ≥ 1`. Exported both on `VecFieldL2 (openCube c s)` and on `L²(ℝ³; ℂ³)`.
2. **Corollary 6.7(b) (`paperI_corollary_6_7_b_complex`, `paperI_corollary_6_7_b_approx`,
   `paperI_corollary_6_7_b_upper`)**:
   On the odd-`L` torus `𝕋_L` with `0 < s ≤ L`, the projected field map
   `r'_Q(q) = P'_Q 1_Q Π' X q` is a real linear contraction (`‖r'_Q q‖ ≤ ‖q‖`), its Gram matrix
   satisfies `‖G'_Q‖ ≤ 1`, and for `h_Q := max 0 (tr G'_Q - 2)` the unregularized field-space Hardy
   inequality `-Δ_{S_Q} ≥ h_Q² / (4 u'_Q(q))` holds for both `C¹_c` and form-domain states, with
   `h_Q ≤ tr G'_Q ≤ tr G_Q ≤ ρ_m^{𝕋_L} s³`.
3. **Corollary 6.7(c) (`paperI_corollary_6_7_c_R3`, `tendsto_hardyGapTorus`,
   `paperI_corollary_6_7_c_torus`)**:
   With `C₀ = 800 < 801 = C` and a translation-independent threshold `gramThresholdL s`:
   - On `ℝ³`, `h_Q ≥ (1 - 800 log(2 + s) / s)_+ (π / 3) s³` for every integer `s ≥ 1` and corner `a₀`;
   - As `L → ∞`, `h_Q^{(L)} → h_Q` uniformly across all corners `a₀ ∈ ℝ³`;
   - On `𝕋_L` for `L ≥ gramThresholdL s`, `h_Q^{(L)} ≥ (1 - 801 log(2 + s) / s)_+ (π / 3) s³` and
     `h_Q^{(L)} ≤ π s³`.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff Matrix

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Analysis.Fourier (physFourierInt physFourierInvInt physFourierₗᵢ
  norm_physFourierₗᵢ inner_physFourierₗᵢ physFourierₗᵢ_eq_physFourierInt_ae
  transverseKernelInt transverseKernelInt_zero transverseKernelInt_eq_closedForm
  transverseKernel_hs_le_three)

/-! ### Section 1: Countable Orthonormal Trace Bounds for `Π'` and `P` -/

section OrthonormalTraceBounds

/-- **Bessel–Tonelli trace bound for `Π' M_w`** on any countable orthonormal family in `L²(ℝ³; ℂ³)`:
for `w ∈ L²(ℝ³; ℝ) ∩ L^∞(ℝ³; ℝ)`, `∑'_i ‖Π' (M_w (v i))‖² ≤ (π / 3) ∫ w²`. -/
lemma tsum_norm_bandProjR3_mul_weight_orthonormal_le {w : Vec3 → ℝ} {M : ℝ}
    (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) (hw_L2 : MemLp w 2 volume)
    {ι : Type*} [Countable ι] {v : ι → Lp Vec3C 2 (volume : Measure Vec3)} (hv : Orthonormal ℂ v) :
    let Mw := realWeightMulOp (E := Vec3C) hw_m hw_bd
    ∑' i : ι, ENNReal.ofReal (‖bandProjR3 (Mw (v i))‖ ^ 2)
      ≤ ENNReal.ofReal ((π / 3) * ∫ x : Vec3, w x ^ 2) := by
  intro Mw
  have hpi := pi_pos
  have hmem_phi : ∀ (k : Vec3) (j : Fin 3),
      MemLp (fun x : Vec3 => ((((2 * π) ^ (-(3 : ℝ) / 2) * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) • transverseProjC k (stdBasisC j)) 2 volume := by
    intro k j
    refine (hw_L2.norm.const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable (hw_m.const_mul _)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul aestronglyMeasurable_const)
    · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) ((norm_transverseProjC_le k _).trans_eq (norm_stdBasisC j))
  let phi : Vec3 → Fin 3 → Lp Vec3C 2 (volume : Measure Vec3) := fun k j => (hmem_phi k j).toLp _
  have hnorm_phi_sq : ∀ (k : Vec3) (j : Fin 3),
      ‖phi k j‖ ^ 2 = ((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC j)‖ ^ 2 * ∫ x : Vec3, w x ^ 2 := by
    intro k j
    rw [lp_norm_sq_eq_integral']
    have hpt : (fun x : Vec3 => ‖(phi k j : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => (((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC j)‖ ^ 2) * w x ^ 2 := by
      filter_upwards [(hmem_phi k j).coeFn_toLp] with x hx
      rw [hx, norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, mul_pow, sq_abs,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      norm_cast; ring
    rw [integral_congr_ae hpt, integral_const_mul]
  have hwf_L1 : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
      Integrable (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) volume := fun f => by
    have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(f : Vec3 → Vec3C) x‖) volume :=
      hw_L2.norm.integrable_mul (Lp.memLp f).norm
    refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).smul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_real]
  have hinner_pt : ∀ (f : Lp Vec3C 2 (volume : Measure Vec3)) (k : Vec3) (j : Fin 3),
      ⟪phi k j, f⟫_ℂ =
        (transverseProjC k ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
          vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) k)) j := by
    intro f k j
    rw [L2.inner_def]
    have h1 : ∫ x : Vec3, ⟪(phi k j : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ =
        ∫ x : Vec3, ⟪transverseProjC k (stdBasisC j),
          ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
            (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((w x : ℂ) • (f : Vec3 → Vec3C) x)))⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [(hmem_phi k j).coeFn_toLp] with x hx
      rw [hx, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_mul]
      ring
    rw [h1]
    have hint_v : Integrable (fun x : Vec3 =>
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((w x : ℂ) • (f : Vec3 → Vec3C) x)) volume := by
      refine (hwf_L1 f).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul (hwf_L1 f).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcomm := (innerSL ℂ (transverseProjC k (stdBasisC j))).integral_comp_comm
      (hint_v.smul ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)))
    simp only [innerSL_apply_apply, Pi.smul_apply] at hcomm
    rw [hcomm, integral_smul]
    have hvec_eq : (∫ a : Vec3, Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) • ((w a : ℂ) • (f : Vec3 → Vec3C) a)) =
        vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) k := by
      ext r
      have hci := (vec3CProjCLM r).integral_comp_comm hint_v
      simpa [vec3CProjCLM, vec3PhysFourierInt, physFourierInt] using hci.symm
    rw [hvec_eq, ← inner_transverseProjC_self, inner_stdBasisC_left]
  have hnorm_eq : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
      ENNReal.ofReal (‖bandProjR3 (Mw f)‖ ^ 2) =
        ∫⁻ k in Metric.ball (0 : Vec3) π, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2) := by
    intro f
    have hwf_L2 : MemLp (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) 2 volume := by
      refine ((Lp.memLp f).norm.const_mul (max M 0)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).smul (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hw_bd x).trans (le_max_left _ _)) (norm_nonneg _)
    have hMw_eq : Mw f = hwf_L2.toLp _ := by
      apply Lp.ext
      exact (realWeightMulOp_coeFn_ae hw_m hw_bd f).trans hwf_L2.coeFn_toLp.symm
    have hfhat := vec3PhysFourierₗᵢ_eq_int_ae (hwf_L1 f) hwf_L2
    rw [← hMw_eq] at hfhat
    have hint_ball : IntegrableOn (fun k : Vec3 => ∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := by
      have hint0 : IntegrableOn (fun k : Vec3 =>
            ‖transverseProjC k ((vec3PhysFourierₗᵢ (Mw f) : Vec3 → Vec3C) k)‖ ^ 2)
          (Metric.ball (0 : Vec3) π) volume := by
        refine (Lp.memLp (vec3PhysFourierₗᵢ (Mw f))).norm.integrable_sq.integrableOn.mono' ?_ ?_
        · exact ((measurable_transverseProjC.comp_aemeasurable
            (aemeasurable_id.prodMk (Lp.aestronglyMeasurable _).aemeasurable)).norm.pow_const 2).aestronglyMeasurable.restrict
        · exact Eventually.of_forall fun k => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
      refine hint0.congr ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      simp_rw [hinner_pt f k, ← hk, norm_sq_vecC]
    rw [norm_bandProjR3_sq (Mw f)]
    have heq_int : ∫ k in Metric.ball (0 : Vec3) π,
          ‖transverseProjC k ((vec3PhysFourierₗᵢ (Mw f) : Vec3 → Vec3C) k)‖ ^ 2
        = ∫ k in Metric.ball (0 : Vec3) π, ∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      simp_rw [hinner_pt f k, ← hk, norm_sq_vecC]
    rw [heq_int, ofReal_integral_eq_lintegral_ofReal hint_ball
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hmeas_term : ∀ i : ι,
      AEMeasurable (fun k : Vec3 => ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2))
        (volume.restrict (Metric.ball (0 : Vec3) π)) := fun i => by
    have hcont_F : Continuous (fun k : Vec3 =>
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
          vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (v i : Vec3 → Vec3C) x) k)) := by
      have hpi_cont : Continuous (fun k : Vec3 => fun r : Fin 3 =>
          physFourierInt (fun x : Vec3 => ((w x : ℂ) • (v i : Vec3 → Vec3C) x) r) k) :=
        continuous_pi fun r =>
          Fourier.continuous_physFourierInt ((vec3CProjCLM r).integrable_comp (hwf_L1 (v i)))
      exact (continuous_const (y := (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))).smul
        ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hpi_cont)
    have hpt : (fun k : Vec3 => ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2)) = fun k =>
        ENNReal.ofReal (‖transverseProjC k ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
          vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (v i : Vec3 → Vec3C) x) k)‖ ^ 2) := by
      funext k; simp_rw [hinner_pt (v i) k, norm_sq_vecC]
    rw [hpt]
    exact (((continuous_norm.measurable.comp
      (measurable_transverseProjC.comp (measurable_id.prodMk hcont_F.measurable))).pow_const 2).ennreal_ofReal).aemeasurable
  simp_rw [hnorm_eq]
  rw [← lintegral_tsum hmeas_term]
  have hbessel : ∀ k : Vec3, k ≠ 0 →
      (∑' i : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2))
        ≤ ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * 2 * ∫ x : Vec3, w x ^ 2) := fun k hk => by
    have hsum_comm : (∑' i : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2))
        = ∑ j : Fin 3, ∑' i : ι, ENNReal.ofReal (‖⟪v i, phi k j⟫_ℂ‖ ^ 2) := by
      have h1 : ∀ i : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2) =
          ∑ j : Fin 3, ENNReal.ofReal (‖⟪v i, phi k j⟫_ℂ‖ ^ 2) := fun i => by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]
      simp_rw [h1, Fin.sum_univ_three, ENNReal.tsum_add]
    rw [hsum_comm]
    have hle : ∑ j : Fin 3, ∑' i : ι, ENNReal.ofReal (‖⟪v i, phi k j⟫_ℂ‖ ^ 2)
        ≤ ∑ j : Fin 3, ENNReal.ofReal (‖phi k j‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => orthonormal_bessel_ennreal hv (phi k j)
    refine hle.trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    simp_rw [hnorm_phi_sq k]
    have htr2 : ∑ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 2 := by
      have hcomp : ∀ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 1 - (k j) ^ 2 / ‖k‖ ^ 2 := fun j => by
        have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.2 hk) 2
        have hin : ⟪vecToComplex 3 k, stdBasisC j⟫_ℂ = (k j : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          fin_cases j <;> simp [stdBasisC, stdBasis]
        have hre : (⟪stdBasisC j, transverseProjC k (stdBasisC j)⟫_ℂ).re = 1 - (k j) ^ 2 / ‖k‖ ^ 2 := by
          unfold transverseProjC
          simp only [hk, ↓reduceIte, inner_sub_right, inner_smul_right, hin]
          have h1 : ⟪stdBasisC j, stdBasisC j⟫_ℂ = 1 := by
            rw [inner_stdBasisC_left]; simp [stdBasisC, stdBasis]
          have h2 : ⟪stdBasisC j, vecToComplex 3 k⟫_ℂ = (k j : ℂ) := by
            rw [inner_stdBasisC_left]; simp
          rw [h1, h2]
          have hsq : ((k j : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ) = (((k j) ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hsq, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
        have hnorm_p : ‖transverseProjC k (stdBasisC j)‖ ^ 2 =
            (⟪stdBasisC j, transverseProjC k (stdBasisC j)⟫_ℂ).re := by
          calc ‖transverseProjC k (stdBasisC j)‖ ^ 2
              = (⟪transverseProjC k (stdBasisC j), transverseProjC k (stdBasisC j)⟫_ℂ).re :=
                (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
            _ = (⟪stdBasisC j, transverseProjC k (transverseProjC k (stdBasisC j))⟫_ℂ).re := by
                rw [← inner_transverseProjC_self]
            _ = (⟪stdBasisC j, transverseProjC k (stdBasisC j)⟫_ℂ).re := by
                rw [transverseProjC_idempotent]
        rw [hnorm_p, hre]
      simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← norm_sq_vec]
      rw [div_self (pow_pos (norm_pos_iff.2 hk) 2).ne']
      norm_num
    rw [← Finset.sum_mul, ← Finset.mul_sum, htr2]
  have hae_ne : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  calc ∫⁻ k in Metric.ball (0 : Vec3) π,
          ∑' i : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, v i⟫_ℂ‖ ^ 2)
      ≤ ∫⁻ _k in Metric.ball (0 : Vec3) π,
          ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * 2 * ∫ x : Vec3, w x ^ 2) :=
        lintegral_mono_ae (hae_ne.mono hbessel)
    _ = ENNReal.ofReal ((π / 3) * ∫ x : Vec3, w x ^ 2) := by
        rw [setLIntegral_const, volume_ball_vec3 hpi.le,
          ← ENNReal.ofReal_mul (by
            have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)]
        congr 1
        field_simp [hpi.ne']; ring

/-- **Bessel–Tonelli trace bound for `P M_w`** on any countable orthonormal family in `L²(ℝ³; ℂ)`:
for `w ∈ L²(ℝ³; ℝ) ∩ L^∞(ℝ³; ℝ)`, `∑'_i ‖P (M_w (v i))‖² ≤ (π / 6) ∫ w²`. -/
lemma tsum_norm_scalarBandProjR3_mul_weight_orthonormal_le {w : Vec3 → ℝ} {M : ℝ}
    (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) (hw_L2 : MemLp w 2 volume)
    {ι : Type*} [Countable ι] {v : ι → Lp ℂ 2 (volume : Measure Vec3)} (hv : Orthonormal ℂ v) :
    let Mw := realWeightMulOp (E := ℂ) hw_m hw_bd
    ∑' i : ι, ENNReal.ofReal (‖scalarBandProjR3 (Mw (v i))‖ ^ 2)
      ≤ ENNReal.ofReal ((π / 6) * ∫ x : Vec3, w x ^ 2) := by
  intro Mw
  have hpi := pi_pos
  have hmem_phi : ∀ k : Vec3,
      MemLp (fun x : Vec3 => (((2 * π) ^ (-(3 : ℝ) / 2) * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) 2 volume := fun k => by
    refine (hw_L2.norm.const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hw_m.const_mul _)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
      show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  let phi : Vec3 → Lp ℂ 2 (volume : Measure Vec3) := fun k => (hmem_phi k).toLp _
  have hnorm_phi_sq : ∀ k : Vec3, ‖phi k‖ ^ 2 = ((2 * π) ^ 3)⁻¹ * ∫ x : Vec3, w x ^ 2 := fun k => by
    rw [lp_norm_sq_eq_integral']
    have hpt : (fun x : Vec3 => ‖(phi k : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x => ((2 * π) ^ 3)⁻¹ * w x ^ 2 := by
      filter_upwards [(hmem_phi k).coeFn_toLp] with x hx
      rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, mul_pow, sq_abs,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      norm_cast
    rw [integral_congr_ae hpt, integral_const_mul]
  have hinner_pt : ∀ (f : Lp ℂ 2 (volume : Measure Vec3)) (k : Vec3),
      ⟪phi k, f⟫_ℂ = ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        physFourierInt (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) k) := fun f k => by
    rw [L2.inner_def]
    unfold physFourierInt
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_phi k).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hnorm_eq : ∀ f : Lp ℂ 2 (volume : Measure Vec3),
      ENNReal.ofReal (‖scalarBandProjR3 (Mw f)‖ ^ 2) =
        ∫⁻ k in Metric.ball (0 : Vec3) π, ENNReal.ofReal (‖⟪phi k, f⟫_ℂ‖ ^ 2) := fun f => by
    have hwf_L1 : Integrable (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) volume := by
      have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(f : Vec3 → ℂ) x‖) volume :=
        hw_L2.norm.integrable_mul (Lp.memLp f).norm
      refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).mul
        (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => by rw [norm_mul, Complex.norm_real])
    have hwf_L2 : MemLp (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) 2 volume := by
      refine ((Lp.memLp f).norm.const_mul (max M 0)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).mul (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hw_bd x).trans (le_max_left _ _)) (norm_nonneg _)
    have hMw_eq : Mw f = hwf_L2.toLp _ := by
      apply Lp.ext
      exact (realWeightMulOp_coeFn_ae hw_m hw_bd f).trans hwf_L2.coeFn_toLp.symm
    have hfhat := physFourierₗᵢ_eq_physFourierInt_ae hwf_L1 hwf_L2
    rw [← hMw_eq] at hfhat
    have hint_ball : IntegrableOn (fun k : Vec3 => ‖⟪phi k, f⟫_ℂ‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := by
      refine (Lp.memLp (physFourierₗᵢ 3 (Mw f))).norm.integrable_sq.integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      rw [hinner_pt f k, hk]; norm_num
    rw [norm_scalarBandProjR3_sq (Mw f)]
    have heq_int : ∫ k in Metric.ball (0 : Vec3) π, ‖(physFourierₗᵢ 3 (Mw f) : Vec3 → ℂ) k‖ ^ 2
        = ∫ k in Metric.ball (0 : Vec3) π, ‖⟪phi k, f⟫_ℂ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      rw [hinner_pt f k, hk]; norm_num
    rw [heq_int, ofReal_integral_eq_lintegral_ofReal hint_ball (Eventually.of_forall fun _ => sq_nonneg _)]
  have hmeas_term : ∀ i : ι, AEMeasurable (fun k : Vec3 => ENNReal.ofReal (‖⟪phi k, v i⟫_ℂ‖ ^ 2))
      (volume.restrict (Metric.ball (0 : Vec3) π)) := fun i => by
    have hwf_L1 : Integrable (fun x : Vec3 => (w x : ℂ) * (v i : Vec3 → ℂ) x) volume := by
      have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(v i : Vec3 → ℂ) x‖) volume :=
        hw_L2.norm.integrable_mul (Lp.memLp (v i)).norm
      refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).mul
        (Lp.aestronglyMeasurable (v i))) (Eventually.of_forall fun x => by rw [norm_mul, Complex.norm_real])
    have hpt : (fun k : Vec3 => ENNReal.ofReal (‖⟪phi k, v i⟫_ℂ‖ ^ 2)) = fun k =>
        ENNReal.ofReal (‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          physFourierInt (fun x : Vec3 => (w x : ℂ) * (v i : Vec3 → ℂ) x) k)‖ ^ 2) := by
      funext k; rw [hinner_pt (v i) k]
    rw [hpt]
    exact ((continuous_const.mul (Fourier.continuous_physFourierInt hwf_L1)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
  simp_rw [hnorm_eq]
  rw [← lintegral_tsum hmeas_term]
  have hbessel : ∀ k : Vec3, (∑' i : ι, ENNReal.ofReal (‖⟪phi k, v i⟫_ℂ‖ ^ 2)) ≤
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * ∫ x : Vec3, w x ^ 2) := fun k => by
    rw [← hnorm_phi_sq k]
    have hrew : (fun i : ι => ENNReal.ofReal (‖⟪phi k, v i⟫_ℂ‖ ^ 2)) =
        fun i => ENNReal.ofReal (‖⟪v i, phi k⟫_ℂ‖ ^ 2) := funext fun i => by rw [norm_inner_symm]
    rw [hrew]
    exact orthonormal_bessel_ennreal hv (phi k)
  calc ∫⁻ k in Metric.ball (0 : Vec3) π, ∑' i : ι, ENNReal.ofReal (‖⟪phi k, v i⟫_ℂ‖ ^ 2)
      ≤ ∫⁻ _k in Metric.ball (0 : Vec3) π, ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * ∫ x : Vec3, w x ^ 2) :=
        lintegral_mono hbessel
    _ = ENNReal.ofReal ((π / 6) * ∫ x : Vec3, w x ^ 2) := by
        rw [setLIntegral_const, volume_ball_vec3 hpi.le,
          ← ENNReal.ofReal_mul (by
            have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)]
        congr 1
        field_simp [hpi.ne']; ring

/-- Componentwise domination `Π' ≤ P`: `‖bandProjR3 f‖² ≤ ∑ j, ‖scalarBandProjR3 (f_j)‖²`. -/
lemma norm_bandProjR3_sq_le_sum_scalar (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ‖bandProjR3 f‖ ^ 2 ≤ ∑ j : Fin 3, ‖scalarBandProjR3 ((vec3CProjCLM j).compLp f)‖ ^ 2 := by
  rw [norm_bandProjR3_sq]
  simp_rw [norm_scalarBandProjR3_sq]
  have hint_j : ∀ j : Fin 3,
      IntegrableOn (fun k : Vec3 => ‖((physFourierₗᵢ 3 ((vec3CProjCLM j).compLp f) : Lp ℂ 2 volume) : Vec3 → ℂ) k‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := fun j =>
    (Lp.memLp _).norm.integrable_sq.integrableOn
  have hint_lhs : IntegrableOn (fun k : Vec3 =>
        ‖transverseProjC k ((vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k)‖ ^ 2)
      (Metric.ball (0 : Vec3) π) volume := by
    refine (Lp.memLp (vec3PhysFourierₗᵢ f)).norm.integrable_sq.integrableOn.mono' ?_ ?_
    · exact ((measurable_transverseProjC.comp_aemeasurable
        (aemeasurable_id.prodMk (Lp.aestronglyMeasurable _).aemeasurable)).norm.pow_const 2).aestronglyMeasurable.restrict
    · exact Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
  rw [← integral_finsetSum Finset.univ fun j _ => hint_j j]
  -- Coordinatewise Fourier transform equality `(vec3PhysFourierₗᵢ f k) j = (physFourierₗᵢ 3 (f_j)) k` a.e.:
  have hcoord_ae : ∀ j : Fin 3,
      (fun k : Vec3 => ((vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k) j) =ᵐ[volume]
        ((physFourierₗᵢ 3 ((vec3CProjCLM j).compLp f) : Lp ℂ 2 volume) : Vec3 → ℂ) := fun j => by
    have h1 : (vec3CProjCLM j).compLp (vec3PhysFourierₗᵢ f) = physFourierₗᵢ 3 ((vec3CProjCLM j).compLp f) := by
      have h := congrArg (fun g : WithLp 2 (Fin 3 → Lp ℂ 2 volume) => g.ofLp j)
        (lpVec3CEquiv.apply_symm_apply ((WithLp.equiv 2 _).symm fun i => physFourierₗᵢ 3 ((vec3CProjCLM i).compLp f)))
      exact h
    have h2 := (vec3CProjCLM j).coeFn_compLp (vec3PhysFourierₗᵢ f)
    rw [h1] at h2
    exact Filter.EventuallyEq.symm h2
  refine integral_mono_ae hint_lhs (integrable_finsetSum Finset.univ fun j _ => hint_j j) ?_
  filter_upwards [ae_restrict_of_ae (hcoord_ae 0), ae_restrict_of_ae (hcoord_ae 1),
    ae_restrict_of_ae (hcoord_ae 2)] with k h0 h1 h2
  have hle : ‖transverseProjC k ((vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k)‖ ^ 2 ≤
      ‖(vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
  refine hle.trans_eq ?_
  rw [norm_sq_vecC, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]

end OrthonormalTraceBounds

/-! ### Section 2: Tent Cutoff, Translation Covariance, and Corollary 6.7(a) -/

section TentCutoffAndPartA

/-- 1D piecewise-linear tent cutoff `ϱ(t) = max 0 (min 1 (min t (s - t)))` on `(0, s)`. -/
def tent1D (s t : ℝ) : ℝ :=
  max 0 (min 1 (min t (s - t)))

/-- Piecewise derivative `ϱ'(t)` on `(0, s)` (`+1` on `(0, 1)`, `-1` on `(s - 1, s)`, `0` elsewhere). -/
def tent1DDeriv (s t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 1 else if s - 1 < t ∧ t < s then -1 else 0

/-- 3D product tent cutoff `χ(x) = ∏_i ϱ(x_i)` on `(0, s)³`. -/
def tent3D (s : ℝ) (x : Vec3) : ℝ :=
  ∏ i : Fin 3, tent1D s (x i)

/-- Coordinate partial derivative `∂_j χ(x) = ϱ'(x_j) ∏_{i ≠ j} ϱ(x_i)`. -/
def gradTent3D (s : ℝ) (x : Vec3) (j : Fin 3) : ℝ :=
  tent1DDeriv s (x j) * ∏ i ∈ Finset.univ.erase j, tent1D s (x i)

lemma continuous_tent1D (s : ℝ) : Continuous (tent1D s) := by
  unfold tent1D; fun_prop

lemma measurable_tent1DDeriv (s : ℝ) : Measurable (tent1DDeriv s) := by
  unfold tent1DDeriv
  have h1 : MeasurableSet {t : ℝ | 0 < t ∧ t < 1} := measurableSet_Ioo
  have h2 : MeasurableSet {t : ℝ | s - 1 < t ∧ t < s} := measurableSet_Ioo
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

lemma continuous_tent3D (s : ℝ) : Continuous (tent3D s) :=
  continuous_finsetProd Finset.univ fun i _ =>
    (continuous_tent1D s).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma measurable_gradTent3D (s : ℝ) (j : Fin 3) : Measurable (fun x : Vec3 => gradTent3D s x j) := by
  unfold gradTent3D
  refine ((measurable_tent1DDeriv s).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).mul ?_
  exact Finset.measurable_prod _ fun i _ =>
    ((continuous_tent1D s).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable

lemma tent1D_nonneg_le_one (s t : ℝ) : 0 ≤ tent1D s t ∧ tent1D s t ≤ 1 := by
  unfold tent1D
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma tent1D_eq_left {s t : ℝ} (hs : 2 ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : tent1D s t = t := by
  unfold tent1D
  rw [min_eq_left (by linarith : t ≤ s - t), min_eq_right ht1, max_eq_right ht0]

lemma tent1D_eq_mid {s t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ s - 1) : tent1D s t = 1 := by
  unfold tent1D
  rw [min_eq_left (le_min ht1 (by linarith : 1 ≤ s - t)), max_eq_right zero_le_one]

lemma tent1D_eq_right {s t : ℝ} (hs : 2 ≤ s) (ht1 : s - 1 ≤ t) (ht2 : t ≤ s) : tent1D s t = s - t := by
  unfold tent1D
  rw [min_eq_right (by linarith : s - t ≤ t), min_eq_right (by linarith : s - t ≤ 1),
    max_eq_right (by linarith : 0 ≤ s - t)]

lemma tent3D_nonneg_le_one (s : ℝ) (x : Vec3) : 0 ≤ tent3D s x ∧ tent3D s x ≤ 1 := by
  unfold tent3D
  rw [Fin.prod_univ_three]
  have h0 := tent1D_nonneg_le_one s (x 0)
  have h1 := tent1D_nonneg_le_one s (x 1)
  have h2 := tent1D_nonneg_le_one s (x 2)
  have h01 : tent1D s (x 0) * tent1D s (x 1) ≤ 1 := by nlinarith
  exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1, by nlinarith [mul_nonneg h0.1 h1.1]⟩

lemma abs_gradTent3D_le_one (s : ℝ) (x : Vec3) (j : Fin 3) : |gradTent3D s x j| ≤ 1 := by
  unfold gradTent3D
  rw [abs_mul]
  have hd : |tent1DDeriv s (x j)| ≤ 1 := by
    unfold tent1DDeriv; split_ifs <;> norm_num
  have h0 := tent1D_nonneg_le_one s (x 0)
  have h1 := tent1D_nonneg_le_one s (x 1)
  have h2 := tent1D_nonneg_le_one s (x 2)
  have hp : |∏ i ∈ Finset.univ.erase j, tent1D s (x i)| ≤ 1 := by
    fin_cases j
    · change |∏ i ∈ Finset.univ.erase (0 : Fin 3), tent1D s (x i)| ≤ 1
      have heq : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [heq, Finset.prod_pair (by decide), abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      nlinarith
    · change |∏ i ∈ Finset.univ.erase (1 : Fin 3), tent1D s (x i)| ≤ 1
      have heq : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      rw [heq, Finset.prod_pair (by decide), abs_of_nonneg (mul_nonneg h0.1 h2.1)]
      nlinarith
    · change |∏ i ∈ Finset.univ.erase (2 : Fin 3), tent1D s (x i)| ≤ 1
      have heq : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [heq, Finset.prod_pair (by decide), abs_of_nonneg (mul_nonneg h0.1 h1.1)]
      nlinarith
  nlinarith [abs_nonneg (tent1DDeriv s (x j)), abs_nonneg (∏ i ∈ Finset.univ.erase j, tent1D s (x i))]

/-- Integral of `1_{(0, 1) ∪ (s - 1, s)}` on `(0, s)` for `s ≥ 2` equals `2`. -/
private lemma intervalIntegral_boundaryStrip1D {s : ℝ} (hs : 2 ≤ s) :
    ∫ t in (0 : ℝ)..s, (Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s).indicator (fun _ => (1 : ℝ)) t = 2 := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioo (s - 1) s) :=
    Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]
  rw [intervalIntegral.integral_of_le hs0, integral_Ioc_eq_integral_Ioo]
  have heq : ∫ t in Ioo (0 : ℝ) s, (Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s).indicator (fun _ => (1 : ℝ)) t =
      ∫ t in Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s, (1 : ℝ) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s
    · have hts : t ∈ Ioo (0 : ℝ) s := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem hts]
    · by_cases hts : t ∈ Ioo (0 : ℝ) s <;> simp [Set.indicator_of_notMem ht, hts]
  rw [heq, setIntegral_union hdisj measurableSet_Ioo
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Measure.real, Measure.real, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- `∫_{Q_s} (1 - χ)² ≤ 6 s²` for `s ≥ 2`. -/
lemma integral_one_sub_tent3D_sq_le {s : ℝ} (hs : 2 ≤ s) :
    ∫ x in openOriginCube s, (1 - tent3D s x) ^ 2 ≤ 6 * s ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  let strip : ℝ → ℝ := (Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s).indicator (fun _ => (1 : ℝ))
  have hstrip_int : ∀ i : Fin 3, IntegrableOn (fun x : Vec3 => strip (x i)) (openOriginCube s) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    refine (integrableOn_const (C := (1 : ℝ)) (hs := (volume_openBox_lt_top _ _).ne)).mono' ?_ ?_
    · exact ((measurable_const.indicator (measurableSet_Ioo.union measurableSet_Ioo)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      dsimp only [strip]
      by_cases h : x i ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s <;> simp [h]
  have hstrip_val : ∀ i : Fin 3, ∫ x in openOriginCube s, strip (x i) = 2 * s ^ 2 := fun i => by
    let g : Fin 3 → ℝ → ℝ := fun j t => if j = i then strip t else 1
    have hprod : (fun x : Vec3 => strip (x i)) = fun x => ∏ j : Fin 3, g j (x j) := by
      funext x; simp [g, Finset.prod_ite_eq']
    rw [hprod, setIntegral_openOriginCube_prod hs0 g]
    have h1 : ∫ t in (0 : ℝ)..s, (1 : ℝ) = s := by simp
    have h2 : ∫ t in (0 : ℝ)..s, strip t = 2 := intervalIntegral_boundaryStrip1D hs
    fin_cases i <;> simp [g, Fin.prod_univ_three, h1, h2] <;> ring
  have hlhs_int : IntegrableOn (fun x : Vec3 => (1 - tent3D s x) ^ 2) (openOriginCube s) volume :=
    (((continuous_const.sub (continuous_tent3D s)).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hmono : ∫ x in openOriginCube s, (1 - tent3D s x) ^ 2 ≤
      ∫ x in openOriginCube s, ∑ i : Fin 3, strip (x i) := by
    refine setIntegral_mono_on hlhs_int (integrable_finsetSum Finset.univ fun i _ => hstrip_int i)
      (measurableSet_openBox _ _) fun x hx => ?_
    by_cases hmid : ∀ i : Fin 3, 1 ≤ x i ∧ x i ≤ s - 1
    · have h1 : tent3D s x = 1 := by
        unfold tent3D
        exact Finset.prod_eq_one fun i _ => tent1D_eq_mid (hmid i).1 (hmid i).2
      rw [h1, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun i _ => by
        dsimp only [strip]; by_cases h : x i ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s <;> simp [h]
    · push Not at hmid
      rcases hmid with ⟨i₀, hi₀⟩
      have hx0 := hx i₀
      have hmem : x i₀ ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s := by
        by_cases hlt : x i₀ < 1
        · exact Or.inl ⟨hx0.1, hlt⟩
        · push Not at hlt
          exact Or.inr ⟨hi₀ hlt, hx0.2⟩
      have hchi := tent3D_nonneg_le_one s x
      have hsq : (1 - tent3D s x) ^ 2 ≤ 1 := by nlinarith
      have hle_sum : strip (x i₀) ≤ ∑ i : Fin 3, strip (x i) :=
        Finset.single_le_sum (f := fun i : Fin 3 => strip (x i)) (fun i _ => by
          dsimp only [strip]; by_cases h : x i ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s <;> simp [h])
          (Finset.mem_univ i₀)
      have h1 : strip (x i₀) = 1 := Set.indicator_of_mem hmem _
      linarith
  calc ∫ x in openOriginCube s, (1 - tent3D s x) ^ 2
      ≤ ∫ x in openOriginCube s, ∑ i : Fin 3, strip (x i) := hmono
    _ = ∑ i : Fin 3, ∫ x in openOriginCube s, strip (x i) :=
        integral_finsetSum Finset.univ fun i _ => hstrip_int i
    _ = ∑ _i : Fin 3, 2 * s ^ 2 := Finset.sum_congr rfl fun i _ => hstrip_val i
    _ = 6 * s ^ 2 := by simp; ring

/-- `∫_{Q_s} (∂_j χ)² ≤ 2 s²` for each `j : Fin 3` and `s ≥ 2`. -/
lemma integral_gradTent3D_sq_le {s : ℝ} (hs : 2 ≤ s) (j : Fin 3) :
    ∫ x in openOriginCube s, (gradTent3D s x j) ^ 2 ≤ 2 * s ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  let strip : ℝ → ℝ := (Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s).indicator (fun _ => (1 : ℝ))
  have hstrip_int : IntegrableOn (fun x : Vec3 => strip (x j)) (openOriginCube s) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := (volume_openBox_lt_top _ _).ne)).mono'
      (((measurable_const.indicator (measurableSet_Ioo.union measurableSet_Ioo)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        dsimp only [strip]; by_cases h : x j ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s <;> simp [h])
  have hlhs_int : IntegrableOn (fun x : Vec3 => (gradTent3D s x j) ^ 2) (openOriginCube s) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := (volume_openBox_lt_top _ _).ne)).mono'
      ((measurable_gradTent3D s j).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := abs_gradTent3D_le_one s x j
    nlinarith [sq_abs (gradTent3D s x j), abs_nonneg (gradTent3D s x j)]
  have hmono : ∫ x in openOriginCube s, (gradTent3D s x j) ^ 2 ≤
      ∫ x in openOriginCube s, strip (x j) := by
    refine setIntegral_mono_on hlhs_int hstrip_int (measurableSet_openBox _ _) fun x _ => ?_
    by_cases hmem : x j ∈ Ioo (0 : ℝ) 1 ∪ Ioo (s - 1) s
    · rw [show strip (x j) = 1 from Set.indicator_of_mem hmem _]
      have h := abs_gradTent3D_le_one s x j
      nlinarith [sq_abs (gradTent3D s x j), abs_nonneg (gradTent3D s x j)]
    · have h0 : tent1DDeriv s (x j) = 0 := by
        unfold tent1DDeriv
        have h1 : ¬ (0 < x j ∧ x j < 1) := fun h => hmem (Or.inl h)
        have h2 : ¬ (s - 1 < x j ∧ x j < s) := fun h => hmem (Or.inr h)
        simp [h1, h2]
      rw [show gradTent3D s x j = 0 by simp [gradTent3D, h0], zero_pow two_ne_zero]
      dsimp only [strip]; simp [hmem]
  have hstrip_val : ∫ x in openOriginCube s, strip (x j) = 2 * s ^ 2 := by
    let g : Fin 3 → ℝ → ℝ := fun i t => if i = j then strip t else 1
    have hprod : (fun x : Vec3 => strip (x j)) = fun x => ∏ i : Fin 3, g i (x i) := by
      funext x; simp [g, Finset.prod_ite_eq']
    rw [hprod, setIntegral_openOriginCube_prod hs0 g]
    have h1 : ∫ t in (0 : ℝ)..s, (1 : ℝ) = s := by simp
    have h2 : ∫ t in (0 : ℝ)..s, strip t = 2 := intervalIntegral_boundaryStrip1D hs
    fin_cases j <;> simp [g, Fin.prod_univ_three, h1, h2] <;> ring
  exact hmono.trans_eq hstrip_val

/-- 3D complex product-function integral on `openOriginCube s = (0, s)³`. -/
private lemma setIntegral_openOriginCube_prod_complex {s : ℝ} (hs : 0 ≤ s) (f : Fin 3 → ℝ → ℂ) :
    ∫ x in openOriginCube s, ∏ i : Fin 3, f i (x i) = ∏ i : Fin 3, ∫ t in (0 : ℝ)..s, f i t := by
  have heq : ∫ x in openOriginCube s, ∏ i : Fin 3, f i (x i) =
      ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s), ∏ i : Fin 3, f i (y i) := by
    have hpre : openOriginCube s = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) =
      fun y => ∏ i : Fin 3, (Ioo (0 : ℝ) s).indicator (f i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]

/-- Exact 3-piece 1D integration by parts for `tent1D s * neumannCos1D s m` on `[0, s]` (`s ≥ 2`). -/
private lemma intervalIntegral_tent1D_neumannCos1D_ibp {s : ℝ} (hs : 2 ≤ s) (m : ℕ) (θ : ℝ) :
    ∫ t in (0 : ℝ)..s,
        ((tent1DDeriv s t * neumannCos1D s m t + tent1D s t * neumannCos1DDeriv s m t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ))
      = Complex.I * (θ : ℂ) *
          ∫ t in (0 : ℝ)..s,
            ((tent1D s t * neumannCos1D s m t : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ))
  have hE_deriv : ∀ t : ℝ, HasDerivAt E ((-Complex.I * (θ : ℂ)) * E t) t := fun t => by
    have harg : (fun u : ℝ => -Complex.I * ((θ * u : ℝ) : ℂ)) =
        fun u : ℝ => (-Complex.I * (θ : ℂ)) * (u : ℂ) := by funext u; push_cast; ring
    have hlin : HasDerivAt (fun u : ℝ => -Complex.I * ((θ * u : ℝ) : ℂ)) (-Complex.I * (θ : ℂ)) t := by
      rw [harg]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (θ : ℂ))
    simpa [E, mul_comm] using hlin.cexp
  have hE_cont : Continuous E := continuous_iff_continuousAt.2 fun t => (hE_deriv t).continuousAt
  -- Helper: smooth product rule on an affine piece `a * t + b`.
  have hpiece : ∀ (a b u v : ℝ), u ≤ v →
      (∫ t in u..v, (((a * neumannCos1D s m t + (a * t + b) * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t)) -
        Complex.I * (θ : ℂ) * ∫ t in u..v, (((a * t + b) * neumannCos1D s m t : ℝ) : ℂ) * E t =
      (((a * v + b) * neumannCos1D s m v : ℝ) : ℂ) * E v -
        (((a * u + b) * neumannCos1D s m u : ℝ) : ℂ) * E u := fun a b u v _ => by
    let F : ℝ → ℂ := fun t => (((a * t + b) * neumannCos1D s m t : ℝ) : ℂ) * E t
    let G₁ : ℝ → ℂ := fun t => ((a * neumannCos1D s m t + (a * t + b) * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t
    let G₂ : ℝ → ℂ := fun t => (Complex.I * (θ : ℂ)) * ((((a * t + b) * neumannCos1D s m t : ℝ) : ℂ) * E t)
    have hG₁_cont : Continuous G₁ :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_neumannCos1D s m)).add
        (((continuous_const.mul continuous_id).add continuous_const).mul (continuous_neumannCos1DDeriv s m)))).mul hE_cont
    have hG₂_cont : Continuous G₂ :=
      continuous_const.mul ((Complex.continuous_ofReal.comp
        (((continuous_const.mul continuous_id).add continuous_const).mul (continuous_neumannCos1D s m))).mul hE_cont)
    have hderiv : ∀ t ∈ uIcc u v, HasDerivAt F (G₁ t - G₂ t) t := fun t _ => by
      have haff : HasDerivAt (fun x : ℝ => a * x + b) a t := by
        simpa [mul_one] using ((hasDerivAt_id' t).const_mul a).add_const b
      have hreal : HasDerivAt (fun x : ℝ => (a * x + b) * neumannCos1D s m x)
          (a * neumannCos1D s m t + (a * t + b) * neumannCos1DDeriv s m t) t :=
        haff.mul (hasDerivAt_neumannCos1D m t)
      have hc : HasDerivAt (fun x : ℝ => (((a * x + b) * neumannCos1D s m x : ℝ) : ℂ))
          ((a * neumannCos1D s m t + (a * t + b) * neumannCos1DDeriv s m t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal
      refine (hc.mul (hE_deriv t)).congr_deriv ?_
      dsimp only [G₁, G₂]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hG₁_cont.sub hG₂_cont).intervalIntegrable u v)
    rw [intervalIntegral.integral_sub (hG₁_cont.intervalIntegrable u v) (hG₂_cont.intervalIntegrable u v),
      intervalIntegral.integral_const_mul] at hftc
    exact hftc
  -- Split LHS and RHS integrals at `0 ≤ 1 ≤ s - 1 ≤ s`!
  let Lfun : ℝ → ℂ := fun t =>
    ((tent1DDeriv s t * neumannCos1D s m t + tent1D s t * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t
  let Rfun : ℝ → ℂ := fun t => ((tent1D s t * neumannCos1D s m t : ℝ) : ℂ) * E t
  have hR_int : ∀ u v : ℝ, IntervalIntegrable Rfun volume u v := fun u v =>
    ((Complex.continuous_ofReal.comp ((continuous_tent1D s).mul (continuous_neumannCos1D s m))).mul
      hE_cont).intervalIntegrable u v
  have hL_int : ∀ u v : ℝ, IntervalIntegrable Lfun volume u v := fun u v => by
    have hm : Measurable Lfun :=
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_tent1DDeriv s).mul (continuous_neumannCos1D s m).measurable).add
          ((continuous_tent1D s).measurable.mul (continuous_neumannCos1DDeriv s m).measurable))).mul
        hE_cont.measurable
    obtain ⟨C₁, hC₁⟩ := (isCompact_uIcc (a := u) (b := v)).exists_bound_of_continuousOn
      (continuous_neumannCos1D s m).continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_uIcc (a := u) (b := v)).exists_bound_of_continuousOn
      (continuous_neumannCos1DDeriv s m).continuousOn
    refine (intervalIntegrable_const (c := max C₁ 0 + max C₂ 0)).mono_fun' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htu : t ∈ uIcc u v := Set.Ioc_subset_Icc_self ht
    have hE1 : ‖E t‖ = 1 := by
      dsimp only [E]
      rw [show -Complex.I * ((θ * t : ℝ) : ℂ) = ((-(θ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hd1 : |tent1DDeriv s t| ≤ 1 := by unfold tent1DDeriv; split_ifs <;> norm_num
    have ht1 : |tent1D s t| ≤ 1 := by
      have h := tent1D_nonneg_le_one s t; rw [abs_of_nonneg h.1]; exact h.2
    have hc1 : |neumannCos1D s m t| ≤ max C₁ 0 := (hC₁ t htu).trans (le_max_left _ _)
    have hc2 : |neumannCos1DDeriv s m t| ≤ max C₂ 0 := (hC₂ t htu).trans (le_max_left _ _)
    dsimp only [Lfun]
    rw [norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |tent1DDeriv s t * neumannCos1D s m t + tent1D s t * neumannCos1DDeriv s m t|
        ≤ |tent1DDeriv s t * neumannCos1D s m t| + |tent1D s t * neumannCos1DDeriv s m t| := abs_add_le _ _
      _ = |tent1DDeriv s t| * |neumannCos1D s m t| + |tent1D s t| * |neumannCos1DDeriv s m t| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * max C₁ 0 + 1 * max C₂ 0 := add_le_add
          (mul_le_mul hd1 hc1 (abs_nonneg _) zero_le_one)
          (mul_le_mul ht1 hc2 (abs_nonneg _) zero_le_one)
      _ = max C₁ 0 + max C₂ 0 := by ring
  -- Evaluate the 3 pieces using `integral_Ioc_eq_integral_Ioo` so boundary points don't affect `tent1DDeriv`!
  have h1 : (∫ t in (0 : ℝ)..1, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (0 : ℝ)..1, Rfun t =
      (((1 * 1 + 0) * neumannCos1D s m 1 : ℝ) : ℂ) * E 1 - 0 := by
    have hL1 : ∫ t in (0 : ℝ)..1, Lfun t =
        ∫ t in (0 : ℝ)..1, (((1 * neumannCos1D s m t + (1 * t + 0) * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      dsimp only [Lfun]
      rw [tent1D_eq_left hs ht.1.le ht.2.le,
        show tent1DDeriv s t = 1 by simp [tent1DDeriv, ht.1, ht.2]]
      ring_nf
    have hR1 : ∫ t in (0 : ℝ)..1, Rfun t =
        ∫ t in (0 : ℝ)..1, (((1 * t + 0) * neumannCos1D s m t : ℝ) : ℂ) * E t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only [Rfun]; rw [tent1D_eq_left hs ht.1 ht.2]; ring_nf
    rw [hL1, hR1, hpiece 1 0 0 1 zero_le_one]; simp
  have h2 : (∫ t in (1 : ℝ)..(s - 1), Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (1 : ℝ)..(s - 1), Rfun t =
      (((0 * (s - 1) + 1) * neumannCos1D s m (s - 1) : ℝ) : ℂ) * E (s - 1) -
        (((0 * 1 + 1) * neumannCos1D s m 1 : ℝ) : ℂ) * E 1 := by
    have hL2 : ∫ t in (1 : ℝ)..(s - 1), Lfun t =
        ∫ t in (1 : ℝ)..(s - 1), (((0 * neumannCos1D s m t + (0 * t + 1) * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      dsimp only [Lfun]
      have hd0 : tent1DDeriv s t = 0 := by
        unfold tent1DDeriv
        have ha : ¬ (0 < t ∧ t < 1) := fun h => by linarith [ht.1, h.2]
        have hb : ¬ (s - 1 < t ∧ t < s) := fun h => by linarith [ht.2, h.1]
        simp [ha, hb]
      rw [tent1D_eq_mid ht.1.le ht.2.le, hd0]; ring_nf
    have hR2 : ∫ t in (1 : ℝ)..(s - 1), Rfun t =
        ∫ t in (1 : ℝ)..(s - 1), (((0 * t + 1) * neumannCos1D s m t : ℝ) : ℂ) * E t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ s - 1)] at ht
      dsimp only [Rfun]; rw [tent1D_eq_mid ht.1 ht.2]; ring_nf
    rw [hL2, hR2, hpiece 0 1 1 (s - 1) (by linarith)]
  have h3 : (∫ t in (s - 1)..s, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (s - 1)..s, Rfun t =
      0 - ((((-1) * (s - 1) + s) * neumannCos1D s m (s - 1) : ℝ) : ℂ) * E (s - 1) := by
    have hL3 : ∫ t in (s - 1)..s, Lfun t =
        ∫ t in (s - 1)..s, ((((-1) * neumannCos1D s m t + ((-1) * t + s) * neumannCos1DDeriv s m t : ℝ) : ℂ) * E t) := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      dsimp only [Lfun]
      have hd : tent1DDeriv s t = -1 := by
        unfold tent1DDeriv
        have ha : ¬ (0 < t ∧ t < 1) := fun h => by linarith [ht.1, h.2]
        simp [ha, ht.1, ht.2]
      rw [tent1D_eq_right hs ht.1.le ht.2.le, hd]; ring_nf
    have hR3 : ∫ t in (s - 1)..s, Rfun t =
        ∫ t in (s - 1)..s, ((((-1) * t + s) * neumannCos1D s m t : ℝ) : ℂ) * E t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
      dsimp only [Rfun]; rw [tent1D_eq_right hs ht.1 ht.2]; ring_nf
    rw [hL3, hR3, hpiece (-1) s (s - 1) s (by linarith)]
    simp
  have hsplitL : ∫ t in (0 : ℝ)..s, Lfun t =
      (∫ t in (0 : ℝ)..1, Lfun t) + (∫ t in (1 : ℝ)..(s - 1), Lfun t) + ∫ t in (s - 1)..s, Lfun t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hL_int 0 1) (hL_int 1 (s - 1)),
      intervalIntegral.integral_add_adjacent_intervals (hL_int 0 (s - 1)) (hL_int (s - 1) s)]
  have hsplitR : ∫ t in (0 : ℝ)..s, Rfun t =
      (∫ t in (0 : ℝ)..1, Rfun t) + (∫ t in (1 : ℝ)..(s - 1), Rfun t) + ∫ t in (s - 1)..s, Rfun t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hR_int 0 1) (hR_int 1 (s - 1)),
      intervalIntegral.integral_add_adjacent_intervals (hR_int 0 (s - 1)) (hR_int (s - 1) s)]
  have htot : (∫ t in (0 : ℝ)..s, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (0 : ℝ)..s, Rfun t = 0 := by
    have hcomb : (∫ t in (0 : ℝ)..s, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (0 : ℝ)..s, Rfun t =
        ((∫ t in (0 : ℝ)..1, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (0 : ℝ)..1, Rfun t) +
        ((∫ t in (1 : ℝ)..(s - 1), Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (1 : ℝ)..(s - 1), Rfun t) +
        ((∫ t in (s - 1)..s, Lfun t) - Complex.I * (θ : ℂ) * ∫ t in (s - 1)..s, Rfun t) := by
      rw [hsplitL, hsplitR]; ring
    rw [hcomb, h1, h2, h3]
    have h1a : (1 : ℝ) * 1 + 0 = 1 := by ring
    have h2a : (0 : ℝ) * (s - 1) + 1 = 1 := by ring
    have h2b : (0 : ℝ) * 1 + 1 = 1 := by ring
    have h3a : (-1 : ℝ) * (s - 1) + s = 1 := by ring
    rw [h1a, h2a, h2b, h3a]; ring
  exact sub_eq_zero.1 htot

/-- Transverse projection annihilates every longitudinal vector `α • k`. -/
lemma transverseProjC_smul_vecToComplex (k : Vec3) (α : ℂ) :
    transverseProjC k (α • vecToComplex 3 k) = 0 := by
  unfold transverseProjC
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, inner_smul_right]
    have hin : ⟪vecToComplex 3 k, vecToComplex 3 k⟫_ℂ = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), (vecToComplex 3).norm_map]; push_cast; rfl
    have hk2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos (norm_pos_iff.2 hk) 2).ne'
    rw [hin, mul_div_cancel_right₀ _ hk2, sub_self]

/-- **Exact gradient annihilation**: `Π' E_{Q_s} (χ ∇φ_n + φ_n ∇χ) = 0` for `s ≥ 2`. -/
private lemma bandProjR3_extZero_tent_grad_eq_zero {s : ℝ} (hs : 2 ≤ s) (n : Fin 3 → ℕ) :
    let F : Vec3 → Vec3C := (openOriginCube s).indicator fun x =>
      (tent3D s x : ℂ) • neumannPhiGrad s n x +
        (neumannPhi s n x : ℂ) • WithLp.toLp 2 fun j : Fin 3 => (gradTent3D s x j : ℂ)
    ∀ hF2 : MemLp F 2 volume, bandProjR3 (hF2.toLp F) = 0 := by
  intro F hF2
  have hs0 : 0 ≤ s := by linarith
  have hQm : MeasurableSet (openOriginCube s) := measurableSet_openBox _ _
  have hF1 : Integrable F volume := by
    have : IsFiniteMeasure (volume.restrict (openOriginCube s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    have h1 : IntegrableOn F (openOriginCube s) volume :=
      memLp_one_iff_integrable.mp ((hF2.restrict _).mono_exponent one_le_two)
    refine ((integrable_indicator_iff hQm).2 h1).congr (Eventually.of_forall fun x => ?_)
    dsimp only [F]
    by_cases hx : x ∈ openOriginCube s <;> simp [hx]
  have hFhat : ∀ k : Vec3,
      vec3PhysFourierInt F k =
        (Complex.I * ∏ i : Fin 3, ∫ t in (0 : ℝ)..s,
          ((tent1D s t * neumannCos1D s (n i) t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((k i * t : ℝ) : ℂ))) • vecToComplex 3 k := fun k => by
    ext j
    rw [vec3PhysFourierInt_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
    unfold physFourierInt
    let f1 : Fin 3 → ℝ → ℂ := fun i t =>
      if i = j then
        ((tent1DDeriv s t * neumannCos1D s (n i) t +
          tent1D s t * neumannCos1DDeriv s (n i) t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k i * t : ℝ) : ℂ))
      else
        ((tent1D s t * neumannCos1D s (n i) t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k i * t : ℝ) : ℂ))
    have hind : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * F x j) =
        (openOriginCube s).indicator fun x => ∏ i : Fin 3, f1 i (x i) := by
      funext x
      by_cases hx : x ∈ openOriginCube s
      · rw [Set.indicator_of_mem hx]
        dsimp only [F]
        rw [Set.indicator_of_mem hx]
        have hexp : Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
            ∏ i : Fin 3, Complex.exp (-Complex.I * ((k i * x i : ℝ) : ℂ)) := by
          rw [← Complex.exp_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          congr 1; simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f1 i (x i)) (Finset.mem_univ j)]
        have hjval : f1 j (x j) =
            ((tent1DDeriv s (x j) * neumannCos1D s (n j) (x j) +
              tent1D s (x j) * neumannCos1DDeriv s (n j) (x j) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((k j * x j : ℝ) : ℂ)) := by
          simp [f1]
        have herase : ∏ i ∈ Finset.univ.erase j, f1 i (x i)
            = (∏ i ∈ Finset.univ.erase j, ((tent1D s (x i) * neumannCos1D s (n i) (x i) : ℝ) : ℂ)) *
              (∏ i ∈ Finset.univ.erase j, Complex.exp (-Complex.I * ((k i * x i : ℝ) : ℂ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [f1, (Finset.mem_erase.1 hi).1]
        rw [hjval, herase, hexp, ← Finset.mul_prod_erase Finset.univ
          (fun i => Complex.exp (-Complex.I * ((k i * x i : ℝ) : ℂ))) (Finset.mem_univ j)]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neumannPhiGrad, neumannPhi,
          tent3D, gradTent3D]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => tent1D s (x i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => neumannCos1D s (n i) (x i)) (Finset.mem_univ j)]
        have hprod_eq : ∏ i ∈ Finset.univ.erase j, ((tent1D s (x i) * neumannCos1D s (n i) (x i) : ℝ) : ℂ) =
            ((∏ i ∈ Finset.univ.erase j, tent1D s (x i) : ℝ) : ℂ) *
              ((∏ i ∈ Finset.univ.erase j, neumannCos1D s (n i) (x i) : ℝ) : ℂ) := by
          simp_rw [Complex.ofReal_mul, Finset.prod_mul_distrib, Complex.ofReal_prod]
        rw [hprod_eq]
        push_cast; ring
      · simp [F, hx]
    rw [hind, integral_indicator hQm,
      setIntegral_openOriginCube_prod_complex hs0 (f := f1),
      ← Finset.mul_prod_erase Finset.univ (fun i => ∫ t in (0 : ℝ)..s, f1 i t) (Finset.mem_univ j)]
    have hjint : ∫ t in (0 : ℝ)..s, f1 j t =
        Complex.I * (k j : ℂ) * ∫ t in (0 : ℝ)..s,
          ((tent1D s t * neumannCos1D s (n j) t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((k j * t : ℝ) : ℂ)) := by
      simp only [f1, ↓reduceIte]
      exact intervalIntegral_tent1D_neumannCos1D_ibp hs (n j) (k j)
    have herase : ∏ i ∈ Finset.univ.erase j, ∫ t in (0 : ℝ)..s, f1 i t =
        ∏ i ∈ Finset.univ.erase j, ∫ t in (0 : ℝ)..s,
          ((tent1D s t * neumannCos1D s (n i) t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((k i * t : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun i hi => by simp [f1, (Finset.mem_erase.1 hi).1]
    rw [hjint, herase, ← Finset.mul_prod_erase Finset.univ
      (fun i => ∫ t in (0 : ℝ)..s, ((tent1D s t * neumannCos1D s (n i) t : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k i * t : ℝ) : ℂ))) (Finset.mem_univ j)]
    ring
  have hnorm0 : ‖bandProjR3 (hF2.toLp F)‖ ^ 2 = 0 := by
    rw [norm_bandProjR3_sq]
    have hae : (fun k : Vec3 => ‖transverseProjC k ((vec3PhysFourierₗᵢ (hF2.toLp F) : Vec3 → Vec3C) k)‖ ^ 2)
        =ᵐ[volume.restrict (Metric.ball (0 : Vec3) π)] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae (vec3PhysFourierₗᵢ_eq_int_ae hF1 hF2)] with k hk
      rw [hk, hFhat k, smul_smul, transverseProjC_smul_vecToComplex, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)

/-- Trivial volume upper bound on `(0, s)³`: `∑'_{n ≠ 0} ‖Π' E_{Q_s} ∇h_n‖² ≤ (π / 3) s³` for all `s > 0`. -/
lemma tsum_norm_bandProjR3_neumannGrad_le_vol {s : ℝ} (hs : 0 < s) :
    ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _)
          (neumannGradLp hs n))‖ ^ 2)
      ≤ ENNReal.ofReal ((π / 3) * s ^ 3) := by
  let Q := openOriginCube s
  have hQm : MeasurableSet Q := measurableSet_openBox _ _
  let w : Vec3 → ℝ := Q.indicator (fun _ => (1 : ℝ))
  have hw_m : AEStronglyMeasurable w volume := aestronglyMeasurable_const.indicator hQm
  have hw_bd : ∀ x, |w x| ≤ (1 : ℝ) := fun x => by dsimp only [w]; by_cases hx : x ∈ Q <;> simp [hx]
  have hw_L2 : MemLp w 2 volume := by
    rw [memLp_indicator_iff_restrict hQm.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    exact memLp_const _
  let v : {n : Fin 3 → ℕ // n ≠ 0} → Lp Vec3C 2 volume := fun n => extZeroLp Vec3C Q hQm (neumannGradLp hs n)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    dsimp only [v]
    rw [inner_extZeroLp hQm]
    exact (orthonormal_iff_ite.1 (orthonormal_neumannGradLp hs)) m n
  have hMw_v : ∀ n, realWeightMulOp (E := Vec3C) hw_m hw_bd (v n) = v n := fun n => by
    apply Lp.ext
    filter_upwards [realWeightMulOp_coeFn_ae hw_m hw_bd (v n), extZeroLp_coeFn_ae hQm (neumannGradLp hs n)] with x h1 h2
    rw [h1, h2]
    dsimp only [w]
    by_cases hx : x ∈ Q <;> simp [hx]
  have hrew : (fun n : {n : Fin 3 → ℕ // n ≠ 0} => ENNReal.ofReal (‖bandProjR3 (v n)‖ ^ 2)) =
      fun n => ENNReal.ofReal (‖bandProjR3 (realWeightMulOp (E := Vec3C) hw_m hw_bd (v n))‖ ^ 2) :=
    funext fun n => by rw [hMw_v n]
  change ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖bandProjR3 (v n)‖ ^ 2) ≤ _
  rw [hrew]
  refine (tsum_norm_bandProjR3_mul_weight_orthonormal_le hw_m hw_bd hw_L2 hv).trans_eq ?_
  congr 2
  have hsq : (fun x : Vec3 => w x ^ 2) = Q.indicator (fun _ => (1 : ℝ)) := by
    funext x; dsimp only [w]; by_cases hx : x ∈ Q <;> simp [hx]
  rw [hsq, integral_indicator hQm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  dsimp only [Q]
  rw [← openCube_originCubeCenter s, volume_openCube _ hs.le, ENNReal.toReal_ofReal (by positivity)]

/-- Helper for `T₂(j)` in Corollary 6.7(a): low/high mode split for a single coordinate `j : Fin 3`. -/
private lemma tsum_norm_scalarBand_gradTent_le {s : ℝ} (hs : 2 ≤ s) (hs0 : 0 < s)
    {N : ℕ} (hsN : s ≤ (N : ℝ)) (j : Fin 3) :
    let Q := openOriginCube s
    let hQm : MeasurableSet Q := measurableSet_openBox _ _
    let g : Vec3 → ℝ := Q.indicator (fun x => gradTent3D s x j)
    let hg_m : AEStronglyMeasurable g volume := (measurable_gradTent3D s j).aestronglyMeasurable.indicator hQm
    let hg_bd : ∀ x, |g x| ≤ (1 : ℝ) := fun x => by
      dsimp only [g]; by_cases hx : x ∈ Q; · rw [Set.indicator_of_mem hx]; exact abs_gradTent3D_le_one s x j
      · simp [hx]
    ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
      ENNReal.ofReal ((neumannEig s n.1)⁻¹ *
        ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd
          (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)))‖ ^ 2)
    ≤ ENNReal.ofReal ((112 / π ^ 2) * s * (N : ℝ) + (1 / (3 * π)) * s ^ 2) := by
  intro Q hQm g hg_m hg_bd
  have hpi := pi_pos
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  have hg_L2 : MemLp g 2 volume := by
    rw [memLp_indicator_iff_restrict hQm.nullMeasurableSet]
    exact MemLp.of_bound (measurable_gradTent3D s j).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_gradTent3D_le_one s x j)
  let phiE : (Fin 3 → ℕ) → Lp ℂ 2 volume := fun n => extZeroLp ℂ Q hQm (neumannPhiLp hs0 n)
  have hphiE_orth : Orthonormal ℂ phiE := by
    rw [orthonormal_iff_ite]; intro m n
    dsimp only [phiE]; rw [inner_extZeroLp hQm]
    exact (orthonormal_iff_ite.1 (orthonormal_neumannPhiLp hs0)) m n
  have hgj_le : ∫ x : Vec3, g x ^ 2 ≤ 2 * s ^ 2 := by
    have hsq : (fun x : Vec3 => g x ^ 2) = Q.indicator fun x => (gradTent3D s x j) ^ 2 := by
      funext x; dsimp only [g]; by_cases hx : x ∈ Q <;> simp [hx]
    rw [hsq, integral_indicator hQm]
    exact integral_gradTent3D_sq_le hs j
  let term : {n : Fin 3 → ℕ // n ≠ 0} → ENNReal := fun n =>
    ENNReal.ofReal ((neumannEig s n.1)⁻¹ *
      ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2)
  have hsplit_sum : ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, term n =
      (∑' n : {n : Fin 3 → ℕ // n ≠ 0}, if n.1 ∈ natBallPos N then term n else 0) +
      (∑' n : {n : Fin 3 → ℕ // n ≠ 0}, if n.1 ∈ natBallPos N then 0 else term n) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun n => by split_ifs <;> simp
  change ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, term n ≤ _
  rw [hsplit_sum]
  -- Low modes (`n.1 ∈ natBallPos N`):
  have hlow : (∑' n : {n : Fin 3 → ℕ // n ≠ 0}, if n.1 ∈ natBallPos N then term n else 0)
      ≤ ENNReal.ofReal ((112 / π ^ 2) * s * (N : ℝ)) := by
    let emb : {x : Fin 3 → ℕ // x ∈ natBallPos N} ↪ {n : Fin 3 → ℕ // n ≠ 0} :=
      ⟨fun m => ⟨m.1, by
        intro h0
        have hm := (Finset.mem_filter.1 m.2).2.1
        rw [h0] at hm; simp [natSqNorm3] at hm⟩,
        fun a b h => Subtype.ext (congrArg (fun x : {n : Fin 3 → ℕ // n ≠ 0} => x.1) h)⟩
    let Sfin : Finset {n : Fin 3 → ℕ // n ≠ 0} := (natBallPos N).attach.map emb
    have hsupp : ∀ n : {n : Fin 3 → ℕ // n ≠ 0}, n ∉ Sfin →
        (if n.1 ∈ natBallPos N then term n else 0) = 0 := fun n hn => by
      have hnot : n.1 ∉ natBallPos N := fun hmem =>
        hn (Finset.mem_map.2 ⟨⟨n.1, hmem⟩, Finset.mem_attach _ _, rfl⟩)
      simp [hnot]
    rw [tsum_eq_sum hsupp]
    have hterm_le : ∀ n ∈ Sfin, (if n.1 ∈ natBallPos N then term n else 0) ≤
        ENNReal.ofReal ((8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) * (2 * s ^ 2)) := fun n _ => by
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have hP_le : ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2 ≤
            ‖realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1)‖ ^ 2 := by
          rw [norm_scalarBandProjR3_sq, ← (physFourierₗᵢ 3).norm_map, lp_norm_sq_eq_integral']
          exact setIntegral_le_integral (Lp.memLp _).norm.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _)
        have hM_le : ‖realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1)‖ ^ 2 ≤ (8 / s ^ 3) * (2 * s ^ 2) := by
          rw [lp_norm_sq_eq_integral']
          have hae : (fun x : Vec3 => ‖(realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1) : Vec3 → ℂ) x‖ ^ 2)
              =ᵐ[volume] fun x => (neumannPhi s n.1 x) ^ 2 * (g x) ^ 2 := by
            filter_upwards [realWeightMulOp_coeFn_ae hg_m hg_bd (phiE n.1),
              extZeroLp_coeFn_ae hQm (neumannPhiLp hs0 n.1),
              (ae_restrict_iff' hQm).1 (neumannPhiLp_coeFn_ae hs0 n.1)] with x h1 h2 h3
            rw [h1, h2]
            by_cases hx : x ∈ Q
            · simp only [g, Set.indicator_of_mem hx, h3 hx, smul_eq_mul, norm_mul, mul_pow,
                Complex.norm_real, Real.norm_eq_abs, sq_abs]
              ring
            · simp [g, hx]
          rw [integral_congr_ae hae]
          have hmono : ∫ x : Vec3, (neumannPhi s n.1 x) ^ 2 * (g x) ^ 2 ≤
              ∫ x : Vec3, (8 / s ^ 3) * (g x) ^ 2 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
              ((hg_L2.norm.integrable_sq.const_mul (8 / s ^ 3)).congr (Eventually.of_forall fun x => by
                simp [Real.norm_eq_abs, sq_abs]))
              (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (neumannPhi_sq_le hs0 n.1 x) (sq_nonneg _))
          rw [integral_const_mul] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_left hgj_le (by positivity))
        have hmu_eq : (neumannEig s n.1)⁻¹ * (8 / s ^ 3) = (8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) := by
          unfold neumannEig
          have hsq_pos : (0 : ℝ) < (natSqNorm3 n.1 : ℝ) := by
            have hpos := neumannEig_pos hs0 n.2
            unfold neumannEig at hpos
            by_contra hle; push Not at hle
            have : (π / s) ^ 2 * (natSqNorm3 n.1 : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
            linarith
          field_simp [hpi.ne', hs0.ne', hsq_pos.ne']
        calc (neumannEig s n.1)⁻¹ * ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2
            ≤ (neumannEig s n.1)⁻¹ * ((8 / s ^ 3) * (2 * s ^ 2)) :=
              mul_le_mul_of_nonneg_left (hP_le.trans hM_le) (inv_nonneg.2 (neumannEig_pos hs0 n.2).le)
          _ = (8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) * (2 * s ^ 2) := by
              rw [← mul_assoc, hmu_eq]
      · exact bot_le
    calc ∑ n ∈ Sfin, (if n.1 ∈ natBallPos N then term n else 0)
        ≤ ∑ n ∈ Sfin, ENNReal.ofReal ((8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) * (2 * s ^ 2)) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal (∑ n ∈ Sfin, (8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) * (2 * s ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ ENNReal.ofReal ((112 / π ^ 2) * s * (N : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hsum_eq : ∑ n ∈ Sfin, (8 / (π ^ 2 * s)) * (1 / (natSqNorm3 n.1 : ℝ)) * (2 * s ^ 2) =
              ((8 / (π ^ 2 * s)) * (2 * s ^ 2)) * latticeSumSN N := by
            unfold latticeSumSN
            rw [Finset.sum_map, Finset.mul_sum, ← Finset.sum_attach (natBallPos N)]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hemb : (emb m).1 = m.1 := rfl
            rw [hemb, one_div]; ring
          rw [hsum_eq]
          have hlat := latticeSumSN_le N
          have hfac : (8 / (π ^ 2 * s)) * (2 * s ^ 2) = 16 * s / π ^ 2 := by
            field_simp [hpi.ne', hs0.ne']; ring
          rw [hfac]
          calc (16 * s / π ^ 2) * latticeSumSN N
              ≤ (16 * s / π ^ 2) * (7 * (N : ℝ)) := mul_le_mul_of_nonneg_left hlat (by positivity)
            _ = (112 / π ^ 2) * s * (N : ℝ) := by ring
  -- High modes (`n.1 ∉ natBallPos N`):
  have hhigh : (∑' n : {n : Fin 3 → ℕ // n ≠ 0}, if n.1 ∈ natBallPos N then 0 else term n)
      ≤ ENNReal.ofReal ((1 / (3 * π)) * s ^ 2) := by
    have hterm_hi : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
        (if n.1 ∈ natBallPos N then 0 else term n) ≤
          ENNReal.ofReal (π ^ 2)⁻¹ *
            ENNReal.ofReal (‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2) := fun n => by
      split_ifs with hmem
      · exact bot_le
      · rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hgt : N ^ 2 < natSqNorm3 n.1 := by
          by_contra hle; push Not at hle
          apply hmem
          unfold natBallPos
          rw [Finset.mem_filter]
          refine ⟨?_, ?_, hle⟩
          · change n.1 ∈ Fintype.piFinset fun _ : Fin 3 => Finset.range (N + 1)
            rw [Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_range]
            have hi_sq : n.1 i ^ 2 ≤ N ^ 2 := by
              have h3 : n.1 i ^ 2 ≤ natSqNorm3 n.1 := by
                unfold natSqNorm3
                fin_cases i
                · change n.1 0 ^ 2 ≤ _; omega
                · change n.1 1 ^ 2 ≤ _; omega
                · change n.1 2 ^ 2 ≤ _; omega
              omega
            have hi : n.1 i ≤ N := by nlinarith
            omega
          · have hpos := neumannEig_pos hs0 n.2
            unfold neumannEig at hpos
            by_contra h0; have : natSqNorm3 n.1 = 0 := by omega
            rw [this] at hpos; simp at hpos
        have hmu_ge : π ^ 2 ≤ neumannEig s n.1 := by
          unfold neumannEig
          have h1 : s ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hs0.le hsN 2
          have h2 : (N : ℝ) ^ 2 ≤ (natSqNorm3 n.1 : ℝ) := by exact_mod_cast hgt.le
          have h3 : s ^ 2 ≤ (natSqNorm3 n.1 : ℝ) := h1.trans h2
          calc π ^ 2 = (π / s) ^ 2 * s ^ 2 := by field_simp [hs0.ne']
            _ ≤ (π / s) ^ 2 * (natSqNorm3 n.1 : ℝ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        exact inv_anti₀ (pow_pos hpi 2) hmu_ge
    calc (∑' n : {n : Fin 3 → ℕ // n ≠ 0}, if n.1 ∈ natBallPos N then 0 else term n)
        ≤ ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
            ENNReal.ofReal (π ^ 2)⁻¹ *
              ENNReal.ofReal (‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2) :=
          ENNReal.tsum_le_tsum hterm_hi
      _ = ENNReal.ofReal (π ^ 2)⁻¹ *
            ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
              ENNReal.ofReal (‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n.1))‖ ^ 2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (π ^ 2)⁻¹ *
            ∑' n : Fin 3 → ℕ,
              ENNReal.ofReal (‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun n : Fin 3 → ℕ => ENNReal.ofReal (‖scalarBandProjR3 (realWeightMulOp (E := ℂ) hg_m hg_bd (phiE n))‖ ^ 2)))
            zero_le
      _ ≤ ENNReal.ofReal (π ^ 2)⁻¹ * ENNReal.ofReal ((π / 6) * ∫ x : Vec3, g x ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_norm_scalarBandProjR3_mul_weight_orthonormal_le hg_m hg_bd hg_L2 hphiE_orth) zero_le
      _ ≤ ENNReal.ofReal ((1 / (3 * π)) * s ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc (π ^ 2)⁻¹ * ((π / 6) * ∫ x : Vec3, g x ^ 2)
              ≤ (π ^ 2)⁻¹ * ((π / 6) * (2 * s ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgj_le (by positivity)) (by positivity)
            _ = (1 / (3 * π)) * s ^ 2 := by field_simp [hpi.ne']; ring
  refine (add_le_add hlow hhigh).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Pointwise splitting of `‖Π' E_{Q_s} ∇h_n‖²` into boundary-collar term `T₁` and tent-gradient term `T₂`. -/
private lemma norm_bandProjR3_neumannGrad_split {s : ℝ} (hs : 2 ≤ s) (hs0 : 0 < s)
    (hw₁_m : AEStronglyMeasurable ((openOriginCube s).indicator (fun x => 1 - tent3D s x)) volume)
    (hw₁_bd : ∀ x, |((openOriginCube s).indicator (fun x => 1 - tent3D s x)) x| ≤ (1 : ℝ))
    (n : {n : Fin 3 → ℕ // n ≠ 0}) (u : Lp Vec3C 2 volume)
    (hu_ae : (u : Vec3 → Vec3C) =ᵐ[volume] (openOriginCube s).indicator fun x =>
      (((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) * neumannPhi s n.1 x : ℝ) : ℂ) •
        WithLp.toLp 2 fun j : Fin 3 => (gradTent3D s x j : ℂ)) :
    let hQm : MeasurableSet (openOriginCube s) := measurableSet_openBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => s)
    let v := extZeroLp Vec3C (openOriginCube s) hQm (neumannGradLp hs0 n)
    ‖bandProjR3 v‖ ^ 2 ≤
      2 * ‖bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v)‖ ^ 2 +
        2 * ‖bandProjR3 u‖ ^ 2 := by
  intro hQm v
  let F : Vec3 → Vec3C := (openOriginCube s).indicator fun x =>
    (tent3D s x : ℂ) • neumannPhiGrad s n.1 x +
      (neumannPhi s n.1 x : ℂ) • WithLp.toLp 2 fun j : Fin 3 => (gradTent3D s x j : ℂ)
  have hF_eq_Lp : ∀ (c : ℂ), c = (((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) →
      ((v - realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v + u : Lp Vec3C 2 volume) : Vec3 → Vec3C)
        =ᵐ[volume] fun x => c • F x := fun c hc => by
    filter_upwards [Lp.coeFn_add (v - realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v) u,
      Lp.coeFn_sub v (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v),
      realWeightMulOp_coeFn_ae hw₁_m hw₁_bd v, extZeroLp_coeFn_ae hQm (neumannGradLp hs0 n),
      (ae_restrict_iff' hQm).1 (neumannGradLp_coeFn_ae hs0 n), hu_ae] with x hadd hsub hMw hvx hng hux
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hMw, hux]
    dsimp only [v]
    rw [hvx]
    by_cases hx : x ∈ openOriginCube s
    · simp only [F, Set.indicator_of_mem hx, hng hx, neumannGradFun, hc]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    · simp [F, hx]
  have hmu_pos : 0 < neumannEig s n.1 := neumannEig_pos hs0 n.2
  have hc_ne : ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hmu_pos _).ne'
  have hF2 : MemLp F 2 volume := by
    refine ((Lp.memLp (v - realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v + u)).const_smul
      ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹).ae_eq ?_
    filter_upwards [hF_eq_Lp _ rfl] with x hx
    simp only [Pi.smul_apply, hx, inv_smul_smul₀ hc_ne]
  have hdiff_eq : v - realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v + u =
      ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) • hF2.toLp F := by
    apply Lp.ext
    filter_upwards [hF_eq_Lp _ rfl, Lp.coeFn_smul ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (hF2.toLp F),
      hF2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
  have hker : bandProjR3 (v - realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v + u) = 0 := by
    rw [hdiff_eq, map_smul, bandProjR3_extZero_tent_grad_eq_zero hs n.1 hF2, smul_zero]
  have heq : bandProjR3 v =
      bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v) - bandProjR3 u := by
    rw [map_add, map_sub] at hker
    rw [← sub_eq_zero]
    convert hker using 1
    abel
  rw [heq]
  set a := bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd v)
  set b := bandProjR3 u
  have htri := norm_sub_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

/-- Surface-area bound on `(0, s)³` for `s ≥ 2` and any integer cutoff `N ≥ s`:
`∑'_{n ≠ 0} ‖Π' E_{Q_s} ∇h_n‖² ≤ 4 π s² + (672 / π²) s N + (2 / π) s²`. -/
lemma tsum_norm_bandProjR3_neumannGrad_le_surface {s : ℝ} (hs : 2 ≤ s) (hs0 : 0 < s)
    {N : ℕ} (hsN : s ≤ (N : ℝ)) :
    ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _)
          (neumannGradLp hs0 n))‖ ^ 2)
      ≤ ENNReal.ofReal (4 * π * s ^ 2 + (672 / π ^ 2) * s * (N : ℝ) + (2 / π) * s ^ 2) := by
  have hpi := pi_pos
  let Q := openOriginCube s
  have hQm : MeasurableSet Q := measurableSet_openBox _ _
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  let w₁ : Vec3 → ℝ := Q.indicator (fun x => 1 - tent3D s x)
  have hw₁_m : AEStronglyMeasurable w₁ volume :=
    (continuous_const.sub (continuous_tent3D s)).aestronglyMeasurable.indicator hQm
  have hw₁_bd : ∀ x, |w₁ x| ≤ (1 : ℝ) := fun x => by
    dsimp only [w₁]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]
      have h := tent3D_nonneg_le_one s x
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [hx]
  have hw₁_L2 : MemLp w₁ 2 volume := by
    rw [memLp_indicator_iff_restrict hQm.nullMeasurableSet]
    exact MemLp.of_bound (continuous_const.sub (continuous_tent3D s)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        have h := tent3D_nonneg_le_one s x
        rw [Real.norm_of_nonneg (by linarith)]; linarith)
  let g : Fin 3 → Vec3 → ℝ := fun j => Q.indicator (fun x => gradTent3D s x j)
  have hg_m : ∀ j, AEStronglyMeasurable (g j) volume := fun j =>
    (measurable_gradTent3D s j).aestronglyMeasurable.indicator hQm
  have hg_bd : ∀ j x, |g j x| ≤ (1 : ℝ) := fun j x => by
    dsimp only [g]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]; exact abs_gradTent3D_le_one s x j
    · simp [hx]
  let v : {n : Fin 3 → ℕ // n ≠ 0} → Lp Vec3C 2 volume :=
    fun n => extZeroLp Vec3C Q hQm (neumannGradLp hs0 n)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro m n
    dsimp only [v]; rw [inner_extZeroLp hQm]
    exact (orthonormal_iff_ite.1 (orthonormal_neumannGradLp hs0)) m n
  have hmem_u : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
      MemLp (Q.indicator fun x =>
        (((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) * neumannPhi s n.1 x : ℝ) : ℂ) •
          WithLp.toLp 2 fun j : Fin 3 => (gradTent3D s x j : ℂ)) 2 volume := fun n => by
    rw [memLp_indicator_iff_restrict hQm.nullMeasurableSet]
    refine MemLp.of_bound ?_ (|(neumannEig s n.1) ^ (-(1 / 2 : ℝ))| * Real.sqrt (8 / s ^ 3) * Real.sqrt 3) ?_
    · exact ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_neumannPhi s n.1))).aestronglyMeasurable).smul
        (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
          (Measurable.of_eval fun j => Complex.continuous_ofReal.measurable.comp (measurable_gradTent3D s j))).aestronglyMeasurable)
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hphi : |neumannPhi s n.1 x| ≤ Real.sqrt (8 / s ^ 3) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (neumannPhi_sq_le hs0 n.1 x)
      have hgt : ‖(WithLp.toLp 2 fun j : Fin 3 => (gradTent3D s x j : ℂ) : Vec3C)‖ ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vecC]
        refine Real.sqrt_le_sqrt ?_
        calc ∑ j : Fin 3, ‖(gradTent3D s x j : ℂ)‖ ^ 2
            ≤ ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              have h := abs_gradTent3D_le_one s x j; nlinarith [abs_nonneg (gradTent3D s x j)]
          _ = 3 := by norm_num
      have h1 : |(neumannEig s n.1) ^ (-(1 / 2 : ℝ))| * |neumannPhi s n.1 x| ≤
          |(neumannEig s n.1) ^ (-(1 / 2 : ℝ))| * Real.sqrt (8 / s ^ 3) :=
        mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      exact mul_le_mul h1 hgt (norm_nonneg _) (by positivity)
  let u : {n : Fin 3 → ℕ // n ≠ 0} → Lp Vec3C 2 volume := fun n => (hmem_u n).toLp _
  have hsplit : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
      ‖bandProjR3 (v n)‖ ^ 2 ≤
        2 * ‖bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd (v n))‖ ^ 2 +
          2 * ‖bandProjR3 (u n)‖ ^ 2 := fun n =>
    norm_bandProjR3_neumannGrad_split hs hs0 hw₁_m hw₁_bd n (u n) (hmem_u n).coeFn_toLp
  have hT1 : ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd (v n))‖ ^ 2)
      ≤ ENNReal.ofReal (2 * π * s ^ 2) := by
    refine (tsum_norm_bandProjR3_mul_weight_orthonormal_le hw₁_m hw₁_bd hw₁_L2 hv).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hint : ∫ x : Vec3, w₁ x ^ 2 = ∫ x in Q, (1 - tent3D s x) ^ 2 := by
      have hsq : (fun x : Vec3 => w₁ x ^ 2) = Q.indicator fun x => (1 - tent3D s x) ^ 2 := by
        funext x; dsimp only [w₁]; by_cases hx : x ∈ Q <;> simp [hx]
      rw [hsq, integral_indicator hQm]
    rw [hint]
    have h6 := integral_one_sub_tent3D_sq_le hs
    nlinarith
  have hu_coord : ∀ (n : {n : Fin 3 → ℕ // n ≠ 0}) (j : Fin 3),
      (vec3CProjCLM j).compLp (u n) =
        ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
          realWeightMulOp (E := ℂ) (hg_m j) (hg_bd j) (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)) := fun n j => by
    apply Lp.ext
    filter_upwards [(vec3CProjCLM j).coeFn_compLp (u n), (hmem_u n).coeFn_toLp,
      Lp.coeFn_smul ((((neumannEig s n.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        (realWeightMulOp (E := ℂ) (hg_m j) (hg_bd j) (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1))),
      realWeightMulOp_coeFn_ae (hg_m j) (hg_bd j) (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)),
      extZeroLp_coeFn_ae hQm (neumannPhiLp hs0 n.1),
      (ae_restrict_iff' hQm).1 (neumannPhiLp_coeFn_ae hs0 n.1)] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.smul_apply, h4, h5]
    by_cases hx : x ∈ Q
    · simp only [vec3CProjCLM, g, Set.indicator_of_mem hx, h6 hx, EuclideanSpace.proj, PiLp.proj_apply,
        PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    · simp [vec3CProjCLM, g, hx]
  have hu_bound : ∀ n : {n : Fin 3 → ℕ // n ≠ 0},
      ‖bandProjR3 (u n)‖ ^ 2 ≤
        ∑ j : Fin 3, (neumannEig s n.1)⁻¹ *
          ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) (hg_m j) (hg_bd j)
            (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)))‖ ^ 2 := fun n => by
    refine (norm_bandProjR3_sq_le_sum_scalar (u n)).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu_coord n j, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg (neumannEig_pos hs0 n.2).le _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (neumannEig_pos hs0 n.2).le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hT2 : ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖bandProjR3 (u n)‖ ^ 2) ≤
      ENNReal.ofReal ((336 / π ^ 2) * s * (N : ℝ) + (1 / π) * s ^ 2) := by
    calc ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖bandProjR3 (u n)‖ ^ 2)
        ≤ ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
            ∑ j : Fin 3, ENNReal.ofReal ((neumannEig s n.1)⁻¹ *
              ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) (hg_m j) (hg_bd j)
                (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)))‖ ^ 2) :=
          ENNReal.tsum_le_tsum fun n => by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (neumannEig_pos hs0 n.2).le) (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hu_bound n)
      _ = ∑ j : Fin 3, ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
            ENNReal.ofReal ((neumannEig s n.1)⁻¹ *
              ‖scalarBandProjR3 (realWeightMulOp (E := ℂ) (hg_m j) (hg_bd j)
                (extZeroLp ℂ Q hQm (neumannPhiLp hs0 n.1)))‖ ^ 2) := by
          simp_rw [Fin.sum_univ_three, ENNReal.tsum_add]
      _ ≤ ∑ _j : Fin 3, ENNReal.ofReal ((112 / π ^ 2) * s * (N : ℝ) + (1 / (3 * π)) * s ^ 2) :=
          Finset.sum_le_sum fun j _ => tsum_norm_scalarBand_gradTent_le hs hs0 hsN j
      _ = ENNReal.ofReal ((336 / π ^ 2) * s * (N : ℝ) + (1 / π) * s ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hpi.ne']; ring
  calc ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖bandProjR3 (v n)‖ ^ 2)
      ≤ ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
          (ENNReal.ofReal 2 * ENNReal.ofReal (‖bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd (v n))‖ ^ 2) +
            ENNReal.ofReal 2 * ENNReal.ofReal (‖bandProjR3 (u n)‖ ^ 2)) :=
        ENNReal.tsum_le_tsum fun n => by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hsplit n)
    _ = ENNReal.ofReal 2 * (∑' n, ENNReal.ofReal (‖bandProjR3 (realWeightMulOp (E := Vec3C) hw₁_m hw₁_bd (v n))‖ ^ 2)) +
        ENNReal.ofReal 2 * (∑' n, ENNReal.ofReal (‖bandProjR3 (u n)‖ ^ 2)) := by
        have hlin : ∀ (c : ENNReal) (a b : {n : Fin 3 → ℕ // n ≠ 0} → ENNReal),
            ∑' n, (c * a n + c * b n) = c * (∑' n, a n) + c * (∑' n, b n) := fun c a b => by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact hlin (ENNReal.ofReal 2) _ _
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * π * s ^ 2) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((336 / π ^ 2) * s * (N : ℝ) + (1 / π) * s ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hT1 zero_le) (mul_le_mul_of_nonneg_left hT2 zero_le)
    _ = ENNReal.ofReal (4 * π * s ^ 2 + (672 / π ^ 2) * s * (N : ℝ) + (2 / π) * s ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Translation `x ↦ x - a` maps `openCube c s` onto `openOriginCube s` when `a = c - originCubeCenter s`. -/
lemma preimage_sub_openOriginCube (c : Vec3) (s : ℝ) :
    (fun x : Vec3 => x - (c - originCubeCenter s)) ⁻¹' openOriginCube s = openCube c s := by
  ext x
  simp only [mem_preimage, openOriginCube, openOriginCubeD, openCube, openCubeD, openBox,
    originCubeCenter, mem_ofPred_eq, PiLp.sub_apply]
  refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Translation `x ↦ x + a` maps `openOriginCube s` onto `openCube c s` when `a = c - originCubeCenter s`. -/
lemma preimage_add_openCube (c : Vec3) (s : ℝ) :
    (fun x : Vec3 => x + (c - originCubeCenter s)) ⁻¹' openCube c s = openOriginCube s := by
  ext x
  simp only [mem_preimage, openOriginCube, openOriginCubeD, openCube, openCubeD, openBox,
    originCubeCenter, mem_ofPred_eq, PiLp.add_apply, PiLp.sub_apply]
  refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

private lemma memLp_translateCube_to (c : Vec3) (s : ℝ) (f : VecFieldL2 (openOriginCube s)) :
    MemLp (fun x : Vec3 => (f : Vec3 → Vec3C) (x - (c - originCubeCenter s))) 2 (volume.restrict (openCube c s)) := by
  have hmp : MeasurePreserving (fun x : Vec3 => x - (c - originCubeCenter s))
      (volume.restrict (openCube c s)) (volume.restrict (openOriginCube s)) := by
    rw [← preimage_sub_openOriginCube c s]
    exact (measurePreserving_sub_right (volume : Measure Vec3) (c - originCubeCenter s)).restrict_preimage
      (measurableSet_openBox _ _)
  exact (Lp.memLp f).comp_measurePreserving hmp

private lemma memLp_translateCube_inv (c : Vec3) (s : ℝ) (g : VecFieldL2 (openCube c s)) :
    MemLp (fun x : Vec3 => (g : Vec3 → Vec3C) (x + (c - originCubeCenter s))) 2 (volume.restrict (openOriginCube s)) := by
  have hmp : MeasurePreserving (fun x : Vec3 => x + (c - originCubeCenter s))
      (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
    rw [← preimage_add_openCube c s]
    exact (measurePreserving_add_right (volume : Measure Vec3) (c - originCubeCenter s)).restrict_preimage
      (measurableSet_openCube c s)
  exact (Lp.memLp g).comp_measurePreserving hmp

/-- Unitary translation `VecFieldL2 (openOriginCube s) ≃ₗᵢ[ℂ] VecFieldL2 (openCube c s)`
mapping `f ↦ (x ↦ f (x - (c - originCubeCenter s)))`. -/
def translateCubeLp (c : Vec3) (s : ℝ) :
    VecFieldL2 (openOriginCube s) ≃ₗᵢ[ℂ] VecFieldL2 (openCube c s) :=
  let a := c - originCubeCenter s
  have hmp_sub : MeasurePreserving (fun x : Vec3 => x - a)
      (volume.restrict (openCube c s)) (volume.restrict (openOriginCube s)) := by
    rw [← preimage_sub_openOriginCube c s]
    exact (measurePreserving_sub_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openBox _ _)
  have hmp_add : MeasurePreserving (fun x : Vec3 => x + a)
      (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
    rw [← preimage_add_openCube c s]
    exact (measurePreserving_add_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openCube c s)
  { toLinearEquiv :=
      { toFun := fun f => (memLp_translateCube_to c s f).toLp _
        invFun := fun g => (memLp_translateCube_inv c s g).toLp _
        map_add' := fun f₁ f₂ => by
          apply Lp.ext
          filter_upwards [(memLp_translateCube_to c s (f₁ + f₂)).coeFn_toLp,
            Lp.coeFn_add ((memLp_translateCube_to c s f₁).toLp _) ((memLp_translateCube_to c s f₂).toLp _),
            (memLp_translateCube_to c s f₁).coeFn_toLp, (memLp_translateCube_to c s f₂).coeFn_toLp,
            hmp_sub.quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
        map_smul' := fun r f => by
          apply Lp.ext
          filter_upwards [(memLp_translateCube_to c s (r • f)).coeFn_toLp,
            Lp.coeFn_smul r ((memLp_translateCube_to c s f).toLp _),
            (memLp_translateCube_to c s f).coeFn_toLp,
            hmp_sub.quasiMeasurePreserving.ae (Lp.coeFn_smul r f)] with x h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; exact h4
        left_inv := fun f => by
          apply Lp.ext
          filter_upwards [(memLp_translateCube_inv c s ((memLp_translateCube_to c s f).toLp _)).coeFn_toLp,
            hmp_add.quasiMeasurePreserving.ae (memLp_translateCube_to c s f).coeFn_toLp] with x h1 h2
          rw [h1, h2]; simp [a]
        right_inv := fun g => by
          apply Lp.ext
          filter_upwards [(memLp_translateCube_to c s ((memLp_translateCube_inv c s g).toLp _)).coeFn_toLp,
            hmp_sub.quasiMeasurePreserving.ae (memLp_translateCube_inv c s g).coeFn_toLp] with x h1 h2
          rw [h1, h2]; simp [a] }
    norm_map' := fun f => by
      change ‖(memLp_translateCube_to c s f).toLp _‖ = ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp_sub }

lemma translateCubeLp_coeFn_ae (c : Vec3) (s : ℝ) (f : VecFieldL2 (openOriginCube s)) :
    ((translateCubeLp c s f : VecFieldL2 (openCube c s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (openCube c s)] fun x => (f : Vec3 → Vec3C) (x - (c - originCubeCenter s)) :=
  (memLp_translateCube_to c s f).coeFn_toLp

lemma translateCubeLp_symm_coeFn_ae (c : Vec3) (s : ℝ) (g : VecFieldL2 (openCube c s)) :
    (((translateCubeLp c s).symm g : VecFieldL2 (openOriginCube s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (openOriginCube s)] fun x => (g : Vec3 → Vec3C) (x + (c - originCubeCenter s)) :=
  (memLp_translateCube_inv c s g).coeFn_toLp

/-- Translation preserves `HasWeakGradOn` between `openOriginCube s` and `openCube c s`. -/
lemma hasWeakGradOn_translate_cube (c : Vec3) (s : ℝ) {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (hu : HasWeakGradOn (openOriginCube s) u g) :
    HasWeakGradOn (openCube c s)
      (fun x => u (x - (c - originCubeCenter s)))
      (fun x => g (x - (c - originCubeCenter s))) := by
  let a := c - originCubeCenter s
  have hmp_sub : MeasurePreserving (fun x : Vec3 => x - a)
      (volume.restrict (openCube c s)) (volume.restrict (openOriginCube s)) := by
    rw [← preimage_sub_openOriginCube c s]
    exact (measurePreserving_sub_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openBox _ _)
  refine ⟨hu.1.comp_measurePreserving hmp_sub, hu.2.1.comp_measurePreserving hmp_sub, ?_⟩
  intro φ hφ_cd hφ_cs hφ_supp i
  let ψ : Vec 3 → ℝ := fun y => φ (y + a)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ_cd.comp (contDiff_id.add contDiff_const)
  have htsupp : tsupport ψ = (fun y : Vec3 => y + a) ⁻¹' tsupport φ := by
    change closure (Function.support (φ ∘ Homeomorph.addRight a)) =
      (Homeomorph.addRight a) ⁻¹' closure (Function.support φ)
    rw [Function.support_comp_eq_preimage, (Homeomorph.addRight a).preimage_closure]
  have hψ_cs : HasCompactSupport ψ := by
    rw [HasCompactSupport, htsupp]
    exact (Homeomorph.addRight a).isCompact_preimage.2 hφ_cs
  have hψ_supp : tsupport ψ ⊆ openOriginCube s := by
    rw [htsupp, ← preimage_add_openCube c s]
    exact Set.preimage_mono hφ_supp
  have hfd : ∀ y : Vec 3, fderiv ℝ ψ y (stdBasis i) = fderiv ℝ φ (y + a) (stdBasis i) := fun y => by
    have h1 : HasFDerivAt (fun x : Vec 3 => x + a) (ContinuousLinearMap.id ℝ (Vec 3)) y :=
      (hasFDerivAt_id y).add_const a
    have h2 := ((hφ_cd.differentiable (by simp) (y + a)).hasFDerivAt).comp y h1
    have h3 : fderiv ℝ ψ y = (fderiv ℝ φ (y + a)).comp (ContinuousLinearMap.id ℝ (Vec 3)) := h2.fderiv
    rw [h3]; rfl
  have hibp := hu.2.2 ψ hψ_cd hψ_cs hψ_supp i
  have hL : ∫ x in openCube c s, (fderiv ℝ φ x (stdBasis i) : ℂ) * u (x - a) =
      ∫ y in openOriginCube s, (fderiv ℝ ψ y (stdBasis i) : ℂ) * u y := by
    rw [← preimage_sub_openOriginCube c s]
    have h := (measurePreserving_sub_right (volume : Measure Vec3) a).setIntegral_preimage_emb
      (measurableEmbedding_subRight a)
      (fun y : Vec3 => (fderiv ℝ φ (y + a) (stdBasis i) : ℂ) * u y) (openOriginCube s)
    simp only [sub_add_cancel] at h
    rw [h]
    exact setIntegral_congr_fun (measurableSet_openBox _ _) fun y _ => by rw [hfd y]
  have hR : ∫ x in openCube c s, (φ x : ℂ) * g (x - a) i =
      ∫ y in openOriginCube s, (ψ y : ℂ) * g y i := by
    rw [← preimage_sub_openOriginCube c s]
    have h := (measurePreserving_sub_right (volume : Measure Vec3) a).setIntegral_preimage_emb
      (measurableEmbedding_subRight a)
      (fun y : Vec3 => (φ (y + a) : ℂ) * g y i) (openOriginCube s)
    simp only [sub_add_cancel] at h
    exact h
  dsimp only
  change ∫ x in openCube c s, (fderiv ℝ φ x (stdBasis i) : ℂ) * u (x - a) =
    -∫ x in openCube c s, (φ x : ℂ) * g (x - a) i
  rw [hL, hR]; exact hibp

/-- Inverse translation preserves `HasWeakGradOn` from `openCube c s` back to `openOriginCube s`. -/
lemma hasWeakGradOn_untranslate_cube (c : Vec3) (s : ℝ) {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (hu : HasWeakGradOn (openCube c s) u g) :
    HasWeakGradOn (openOriginCube s)
      (fun y => u (y + (c - originCubeCenter s)))
      (fun y => g (y + (c - originCubeCenter s))) := by
  let a := c - originCubeCenter s
  have hmp_add : MeasurePreserving (fun y : Vec3 => y + a)
      (volume.restrict (openOriginCube s)) (volume.restrict (openCube c s)) := by
    rw [← preimage_add_openCube c s]
    exact (measurePreserving_add_right (volume : Measure Vec3) a).restrict_preimage (measurableSet_openCube c s)
  refine ⟨hu.1.comp_measurePreserving hmp_add, hu.2.1.comp_measurePreserving hmp_add, ?_⟩
  intro ψ hψ_cd hψ_cs hψ_supp i
  let φ : Vec 3 → ℝ := fun x => ψ (x - a)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.comp (contDiff_id.sub contDiff_const)
  have htsupp : tsupport φ = (fun x : Vec3 => x - a) ⁻¹' tsupport ψ := by
    change closure (Function.support (ψ ∘ Homeomorph.subRight a)) =
      (Homeomorph.subRight a) ⁻¹' closure (Function.support ψ)
    rw [Function.support_comp_eq_preimage, (Homeomorph.subRight a).preimage_closure]
  have hφ_cs : HasCompactSupport φ := by
    rw [HasCompactSupport, htsupp]
    exact (Homeomorph.subRight a).isCompact_preimage.2 hψ_cs
  have hφ_supp : tsupport φ ⊆ openCube c s := by
    rw [htsupp, ← preimage_sub_openOriginCube c s]
    exact Set.preimage_mono hψ_supp
  have hfd : ∀ x : Vec 3, fderiv ℝ φ x (stdBasis i) = fderiv ℝ ψ (x - a) (stdBasis i) := fun x => by
    have h1 : HasFDerivAt (fun z : Vec 3 => z - a) (ContinuousLinearMap.id ℝ (Vec 3)) x :=
      (hasFDerivAt_id x).sub_const a
    have h2 := ((hψ_cd.differentiable (by simp) (x - a)).hasFDerivAt).comp x h1
    have h3 : fderiv ℝ φ x = (fderiv ℝ ψ (x - a)).comp (ContinuousLinearMap.id ℝ (Vec 3)) := h2.fderiv
    rw [h3]; rfl
  have hibp := hu.2.2 φ hφ_cd hφ_cs hφ_supp i
  have hL : ∫ y in openOriginCube s, (fderiv ℝ ψ y (stdBasis i) : ℂ) * u (y + a) =
      ∫ x in openCube c s, (fderiv ℝ φ x (stdBasis i) : ℂ) * u x := by
    rw [← preimage_add_openCube c s]
    have h := (measurePreserving_add_right (volume : Measure Vec3) a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a)
      (fun x : Vec3 => (fderiv ℝ ψ (x - a) (stdBasis i) : ℂ) * u x) (openCube c s)
    simp only [add_sub_cancel_right] at h
    rw [h]
    exact setIntegral_congr_fun (measurableSet_openCube c s) fun x _ => by rw [hfd x]
  have hR : ∫ y in openOriginCube s, (ψ y : ℂ) * g (y + a) i =
      ∫ x in openCube c s, (φ x : ℂ) * g x i := by
    rw [← preimage_add_openCube c s]
    have h := (measurePreserving_add_right (volume : Measure Vec3) a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a)
      (fun x : Vec3 => (ψ (x - a) : ℂ) * g x i) (openCube c s)
    simp only [add_sub_cancel_right] at h
    exact h
  dsimp only
  change ∫ y in openOriginCube s, (fderiv ℝ ψ y (stdBasis i) : ℂ) * u (y + a) =
    -∫ y in openOriginCube s, (ψ y : ℂ) * g (y + a) i
  rw [hL, hR]; exact hibp

lemma translateCubeLp_mem_gradSubspace (c : Vec3) (s : ℝ) {f : VecFieldL2 (openOriginCube s)}
    (hf : f ∈ gradSubspaceOn (openOriginCube s)) :
    translateCubeLp c s f ∈ gradSubspaceOn (openCube c s) := by
  rcases hf with ⟨u, hu⟩
  change u.grad = f at hu
  have htr := hasWeakGradOn_translate_cube c s u.hasWeakGrad
  refine ⟨⟨htr.1.toLp _, translateCubeLp c s f, ?_⟩, rfl⟩
  refine htr.congr_ae htr.1.coeFn_toLp.symm ?_
  filter_upwards [translateCubeLp_coeFn_ae c s f] with x hx
  rw [hx, ← hu]

lemma translateCubeLp_symm_mem_gradSubspace (c : Vec3) (s : ℝ) {g : VecFieldL2 (openCube c s)}
    (hg : g ∈ gradSubspaceOn (openCube c s)) :
    (translateCubeLp c s).symm g ∈ gradSubspaceOn (openOriginCube s) := by
  rcases hg with ⟨u, hu⟩
  change u.grad = g at hu
  have htr := hasWeakGradOn_untranslate_cube c s u.hasWeakGrad
  refine ⟨⟨htr.1.toLp _, (translateCubeLp c s).symm g, ?_⟩, rfl⟩
  refine htr.congr_ae htr.1.coeFn_toLp.symm ?_
  filter_upwards [translateCubeLp_symm_coeFn_ae c s g] with x hx
  rw [hx, ← hu]

private lemma measurableSet_openCubeD (c : Vec3) (s : ℝ) : MeasurableSet (openCubeD c s) :=
  measurableSet_openCube c s

private lemma openCubeD_originCubeCenter (s : ℝ) :
    openCubeD (originCubeCenter s) s = openOriginCube s :=
  openCube_originCubeCenter s

private lemma eqRec_starProjection_cube {Q₁ Q₂ : Set Vec3} (hQ : Q₁ = Q₂)
    [h1 : (gradSubspaceOn Q₁).HasOrthogonalProjection]
    [h2 : (gradSubspaceOn Q₂).HasOrthogonalProjection] :
    (hQ ▸ ((gradSubspaceOn Q₁).starProjection : VecFieldL2 Q₁ →L[ℂ] VecFieldL2 Q₁)) =
      (gradSubspaceOn Q₂).starProjection := by
  subst hQ; rfl

private lemma eqRec_sub_apply {Q₁ Q₂ : Set Vec3} (hQ : Q₁ = Q₂)
    (D P : VecFieldL2 Q₁ →L[ℂ] VecFieldL2 Q₁) (hDP : ∀ g, D g = g - P g) (f : VecFieldL2 Q₂) :
    (hQ ▸ D : VecFieldL2 Q₂ →L[ℂ] VecFieldL2 Q₂) f =
      f - (hQ ▸ P : VecFieldL2 Q₂ →L[ℂ] VecFieldL2 Q₂) f := by
  subst hQ
  exact hDP f

/-- `translateCubeLp c s` intertwines `gradProjCube` and `divFreeProjCube` between `(0, s)³` and `openCube c s`. -/
lemma translateCubeLp_gradProjCube (c : Vec3) {s : ℝ} (hs : 0 < s) (f : VecFieldL2 (openOriginCube s)) :
    let Pgrad0 : VecFieldL2 (openOriginCube s) →L[ℂ] VecFieldL2 (openOriginCube s) :=
      (openCube_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs
    gradProjCube c hs (translateCubeLp c s f) = translateCubeLp c s (Pgrad0 f) := by
  intro Pgrad0
  have : (gradSubspaceOn (openOriginCube s)).HasOrthogonalProjection := by
    rw [← openCube_originCubeCenter s]
    exact hasOrthogonalProjection_gradSubspaceOn_openCubeD (originCubeCenter s) hs
  have : (gradSubspaceOn (openCubeD c s)).HasOrthogonalProjection :=
    hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  have hEq : Pgrad0 = (gradSubspaceOn (openOriginCube s)).starProjection := by
    dsimp only [Pgrad0, gradProjCube]
    exact @eqRec_starProjection_cube (openCube (originCubeCenter s) s) (openOriginCube s)
      (openCube_originCubeCenter s)
      (hasOrthogonalProjection_gradSubspaceOn_openCubeD (originCubeCenter s) hs) inferInstance
  have hP0_mem : Pgrad0 f ∈ gradSubspaceOn (openOriginCube s) := by
    rw [hEq]; exact Submodule.starProjection_apply_mem _ _
  have hP0_orth : ∀ w ∈ gradSubspaceOn (openOriginCube s), ⟪f - Pgrad0 f, w⟫_ℂ = 0 := by
    rw [hEq]; intro w hw; exact Submodule.starProjection_inner_eq_zero f w hw
  unfold gradProjCube
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := gradSubspaceOn (openCubeD c s))
    (translateCubeLp_mem_gradSubspace c s hP0_mem) fun w hw => ?_
  let w' : VecFieldL2 (openCube c s) := w
  change ⟪translateCubeLp c s f - translateCubeLp c s (Pgrad0 f), w'⟫_ℂ = 0
  rw [← map_sub, ← (translateCubeLp c s).apply_symm_apply w', (translateCubeLp c s).inner_map_map]
  exact hP0_orth _ (translateCubeLp_symm_mem_gradSubspace c s hw)

lemma translateCubeLp_divFreeProjCube (c : Vec3) {s : ℝ} (hs : 0 < s) (f : VecFieldL2 (openOriginCube s)) :
    let Pdiv0 : VecFieldL2 (openOriginCube s) →L[ℂ] VecFieldL2 (openOriginCube s) :=
      (openCubeD_originCubeCenter s) ▸ divFreeProjCube (originCubeCenter s) hs
    divFreeProjCube c hs (translateCubeLp c s f) = translateCubeLp c s (Pdiv0 f) := by
  intro Pdiv0
  have hPdiv0 : Pdiv0 f = f -
      ((openCubeD_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs) f :=
    eqRec_sub_apply (openCubeD_originCubeCenter s) _ _ (divFreeProjCube_apply (originCubeCenter s) hs) f
  let g : VecFieldL2 (openCubeD c s) := translateCubeLp c s f
  have hL : divFreeProjCube c hs g = g - gradProjCube c hs g := divFreeProjCube_apply c hs g
  have hG : gradProjCube c hs g =
      translateCubeLp c s (((openCubeD_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs) f) :=
    translateCubeLp_gradProjCube c hs f
  have hmap : (translateCubeLp c s (Pdiv0 f) : VecFieldL2 (openCubeD c s)) =
      g - gradProjCube c hs g := by
    rw [hPdiv0, hG]
    exact map_sub (translateCubeLp c s) f (((openCubeD_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs) f)
  exact hL.trans hmap.symm

/-- `Π'` is translation-invariant in norm on `extZeroLp` of cube fields (`L¹ ∩ L²` Fourier shift). -/
lemma norm_bandProjR3_extZero_translateCubeLp (c : Vec3) {s : ℝ} (f : VecFieldL2 (openOriginCube s)) :
    ‖bandProjR3 (extZeroLp Vec3C (openCube c s) (measurableSet_openCube c s) (translateCubeLp c s f))‖ =
      ‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _) f)‖ := by
  let a := c - originCubeCenter s
  let Q0 := openOriginCube s
  let Q := openCube c s
  have hQ0m : MeasurableSet Q0 := measurableSet_openBox _ _
  have hQm : MeasurableSet Q := measurableSet_openCube c s
  have h1_L1 : Integrable (Q0.indicator (f : Vec3 → Vec3C)) volume := by
    have : IsFiniteMeasure (volume.restrict Q0) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
    exact (integrable_indicator_iff hQ0m).2 (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two))
  have h1_L2 : MemLp (Q0.indicator (f : Vec3 → Vec3C)) 2 volume :=
    (memLp_indicator_iff_restrict hQ0m.nullMeasurableSet).2 (Lp.memLp f)
  have h2_L1 : Integrable (fun x : Vec3 => Q0.indicator (f : Vec3 → Vec3C) (x - a)) volume :=
    h1_L1.comp_sub_right a
  have h2_L2 : MemLp (fun x : Vec3 => Q0.indicator (f : Vec3 → Vec3C) (x - a)) 2 volume :=
    h1_L2.comp_measurePreserving (measurePreserving_sub_right volume a)
  have hE1 : extZeroLp Vec3C Q0 hQ0m f = h1_L2.toLp _ := by
    apply Lp.ext; exact (extZeroLp_coeFn_ae hQ0m f).trans h1_L2.coeFn_toLp.symm
  have hE2 : extZeroLp Vec3C Q hQm (translateCubeLp c s f) = h2_L2.toLp _ := by
    apply Lp.ext
    filter_upwards [extZeroLp_coeFn_ae hQm (translateCubeLp c s f), h2_L2.coeFn_toLp,
      (ae_restrict_iff' hQm).1 (translateCubeLp_coeFn_ae c s f)] with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ Q
    · have hx0 : x - a ∈ Q0 := by
        change x ∈ openCube c s at hx
        rwa [← preimage_sub_openOriginCube c s] at hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0, h3 hx]
    · have hx0 : x - a ∉ Q0 := fun h => hx (by
        change x ∈ openCube c s
        rwa [← preimage_sub_openOriginCube c s])
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx0]
  suffices hsq : ‖bandProjR3 (extZeroLp Vec3C Q hQm (translateCubeLp c s f))‖ ^ 2 =
      ‖bandProjR3 (extZeroLp Vec3C Q0 hQ0m f)‖ ^ 2 by
    nlinarith [norm_nonneg (bandProjR3 (extZeroLp Vec3C Q hQm (translateCubeLp c s f))),
      norm_nonneg (bandProjR3 (extZeroLp Vec3C Q0 hQ0m f))]
  rw [hE1, hE2, norm_bandProjR3_sq, norm_bandProjR3_sq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (vec3PhysFourierₗᵢ_eq_int_ae h2_L1 h2_L2),
    ae_restrict_of_ae (vec3PhysFourierₗᵢ_eq_int_ae h1_L1 h1_L2)] with k hk2 hk1
  rw [hk2, hk1]
  have hshift : vec3PhysFourierInt (fun x : Vec3 => Q0.indicator (f : Vec3 → Vec3C) (x - a)) k =
      Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) • vec3PhysFourierInt (Q0.indicator (f : Vec3 → Vec3C)) k := by
    ext i
    rw [vec3PhysFourierInt_apply, PiLp.smul_apply, smul_eq_mul, vec3PhysFourierInt_apply]
    unfold physFourierInt
    rw [← integral_const_mul]
    have hch := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y + a⟫_ℝ : ℂ)) * Q0.indicator (f : Vec3 → Vec3C) y i) a
    simp only [sub_add_cancel] at hch
    rw [hch]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  rw [hshift, smul_comm, transverseProjC_smul, norm_smul,
    show -Complex.I * (⟪k, a⟫_ℝ : ℂ) = ((-⟪k, a⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Self-adjointness of an abstract orthogonal projection `K.starProjection`. -/
private lemma starProjection_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    K.starProjection.adjoint = K.starProjection := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪K.starProjection y, x - K.starProjection x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem y), map_zero]
  have h2 : ⟪y - K.starProjection y, K.starProjection x⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero y _ (K.starProjection_apply_mem x)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

/-- Abstract operator-trace reduction when `A : H₃ →L[ℂ] H₁` satisfies `A ∘ A^* = 1`. -/
private lemma opTrace_comp_rightIso_eq {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {ι₁ ι₃ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₃ : HilbertBasis ι₃ ℂ H₃)
    (R : H₁ →L[ℂ] H₂) (A : H₃ →L[ℂ] H₁) (hA : A.comp A.adjoint = 1) :
    opTrace b₃ ((R.comp A).adjoint.comp (R.comp A)) =
      ∑' i : ι₁, ENNReal.ofReal (‖R (b₁ i)‖ ^ 2) := by
  obtain ⟨ι₂, ⟨b₂⟩⟩ := exists_hilbertBasis ℂ H₂
  have hSS : (R.comp A).comp (R.comp A).adjoint = R.comp R.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp]
    calc (R.comp A).comp (A.adjoint.comp R.adjoint)
        = R.comp ((A.comp A.adjoint).comp R.adjoint) := by ext1 v; rfl
      _ = R.comp R.adjoint := by rw [hA]; ext1 v; rfl
  rw [opTrace_adjoint_mul_self_eq b₃ b₂ (R.comp A), hSS,
    ← opTrace_adjoint_mul_self_eq b₁ b₂ R, opTrace_adjoint_comp_eq_tsum_norm_sq b₁ R]

/-- Abstract self-adjointness of `E ∘ P ∘ R` when `E^* = R`, `R^* = E`, and `P^* = P`. -/
private lemma sandwich_adjoint_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (E : H₁ →L[ℂ] H₂) (P : H₁ →L[ℂ] H₁) (hP : P.adjoint = P) :
    (E.comp (P.comp E.adjoint)).adjoint = E.comp (P.comp E.adjoint) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hP, ContinuousLinearMap.comp_assoc]

/-- Self-adjointness of `gradProjCube c hs`. -/
lemma gradProjCube_adjoint (c : Vec3) {s : ℝ} (hs : 0 < s) :
    (gradProjCube c hs).adjoint = gradProjCube c hs := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  exact starProjection_adjoint_eq (gradSubspaceOn (openCubeD c s))

/-- Full-space local gradient projection `E_Q ∘ P_{∇,Q} ∘ R_Q` on `L²(ℝ³; ℂ³)`. -/
def extGradProjCube (c : Vec3) {s : ℝ} (hs : 0 < s) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  (extZeroLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)).comp
    ((gradProjCube c hs).comp (restrictLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)))

lemma extGradProjCube_adjoint (c : Vec3) {s : ℝ} (hs : 0 < s) :
    (extGradProjCube c hs).adjoint = extGradProjCube c hs := by
  unfold extGradProjCube
  rw [← extZeroLp_adjoint (E := Vec3C) (measurableSet_openCubeD c s)]
  exact sandwich_adjoint_eq (extZeroLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s))
    (gradProjCube c hs) (gradProjCube_adjoint c hs)

lemma extGradProjCube_comp_self (c : Vec3) {s : ℝ} (hs : 0 < s) :
    (extGradProjCube c hs).comp (extGradProjCube c hs) = extGradProjCube c hs := by
  have := hasOrthogonalProjection_gradSubspaceOn_openCubeD c hs
  ext1 f
  change extZeroLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)
      (gradProjCube c hs (restrictLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)
        (extZeroLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)
          (gradProjCube c hs (restrictLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s) f))))) =
    extZeroLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s)
      (gradProjCube c hs (restrictLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s) f))
  have h1 := congrArg (fun T => T (gradProjCube c hs (restrictLp Vec3C (openCubeD c s) (measurableSet_openCubeD c s) f)))
    (restrictLp_comp_extZeroLp (E := Vec3C) (Q := openCubeD c s) (measurableSet_openCubeD c s))
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1
  rw [h1]
  congr 1
  exact Submodule.starProjection_eq_self_iff.2 (gradProjCube_mem c hs _)

private lemma comp_bandProjR3_adjoint_self (P : Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3))
    (hP : P.adjoint = P) :
    (bandProjR3.comp P).adjoint.comp (bandProjR3.comp P) = P.comp (bandProjR3.comp P) := by
  rw [ContinuousLinearMap.adjoint_comp, bandProjR3_adjoint, hP]
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  have hbp := congrArg (fun T => T (P f)) bandProjR3_comp_self
  simp only [ContinuousLinearMap.comp_apply] at hbp
  rw [hbp]

/-- Exact equality between the `VecFieldL2 (openCube c s)` trace and the full-space `L²(ℝ³; ℂ³)`
trace of `P_{∇,Q} 1_Q Π' 1_Q P_{∇,Q}`, and reduction to the Neumann gradient sum on `(0, s)³`. -/
lemma opTrace_extGradProjCube_eq_tsum_neumannGrad (c : Vec3) {s : ℝ} (hs : 0 < s)
    {ι₁ ι₂ : Type*}
    (bQ : HilbertBasis ι₁ ℂ (VecFieldL2 (openCube c s)))
    (b : HilbertBasis ι₂ ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let hQm := measurableSet_openCube c s
    (∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs (bQ i)))‖ ^ 2) =
      ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal
        (‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _) (neumannGradLp hs n))‖ ^ 2)) ∧
    (opTrace b ((extGradProjCube c hs).comp (bandProjR3.comp (extGradProjCube c hs))) =
      ∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs (bQ i)))‖ ^ 2)) := by
  intro hQm
  let b0 : HilbertBasis ι₁ ℂ (VecFieldL2 (openOriginCube s)) :=
    HilbertBasis.ofRepr ((translateCubeLp c s).trans bQ.repr)
  let Pgrad0 : VecFieldL2 (openOriginCube s) →L[ℂ] VecFieldL2 (openOriginCube s) :=
    (openCube_originCubeCenter s) ▸ gradProjCube (originCubeCenter s) hs
  let T0 : VecFieldL2 (openOriginCube s) →L[ℂ] Lp Vec3C 2 volume :=
    bandProjR3.comp (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _))
  have h1 : ∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs (bQ i)))‖ ^ 2) =
      ∑' n : {n : Fin 3 → ℕ // n ≠ 0}, ENNReal.ofReal (‖T0 (neumannGradLp hs n)‖ ^ 2) := by
    have hstep : ∀ i : ι₁,
        ‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs (bQ i)))‖ =
          ‖T0 (Pgrad0 (b0 i))‖ := fun i => by
      have hbi : bQ i = translateCubeLp c s (b0 i) := by
        classical
        change bQ.repr.symm (lp.single 2 i 1) =
          translateCubeLp c s (((translateCubeLp c s).trans bQ.repr).symm (lp.single 2 i 1))
        simp
      rw [hbi, translateCubeLp_gradProjCube c hs (b0 i), norm_bandProjR3_extZero_translateCubeLp c]
      rfl
    simp_rw [hstep]
    exact opTrace_comp_gradProjCube_eq_tsum_neumannGrad hs b0 T0
  let hQmD : MeasurableSet (openCubeD c s) := measurableSet_openCubeD c s
  let R : VecFieldL2 (openCubeD c s) →L[ℂ] Lp Vec3C 2 volume :=
    bandProjR3.comp ((extZeroLp Vec3C (openCubeD c s) hQmD).comp (gradProjCube c hs))
  let A : Lp Vec3C 2 volume →L[ℂ] VecFieldL2 (openCubeD c s) :=
    restrictLp Vec3C (openCubeD c s) hQmD
  have hA : A.comp A.adjoint = 1 := by
    dsimp only [A]; rw [restrictLp_adjoint]; exact restrictLp_comp_extZeroLp hQmD
  have hSS1 : (R.comp A).adjoint.comp (R.comp A) =
      (extGradProjCube c hs).comp (bandProjR3.comp (extGradProjCube c hs)) := by
    have hRA : R.comp A = bandProjR3.comp (extGradProjCube c hs) := by ext1 f; rfl
    rw [hRA]
    exact comp_bandProjR3_adjoint_self (extGradProjCube c hs) (extGradProjCube_adjoint c hs)
  have h2 : opTrace b ((extGradProjCube c hs).comp (bandProjR3.comp (extGradProjCube c hs))) =
      ∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs (bQ i)))‖ ^ 2) := by
    rw [← hSS1]
    exact opTrace_comp_rightIso_eq bQ b R A hA
  exact ⟨h1, h2⟩

/-- **Corollary 6.7(a) (`cor:hardy`(a)) on `ℝ³`, real `s ≥ 1` (`C_D = 20`)**:
for every cube `Q = openCube c s` with `s ≥ 1`, every Hilbert basis `bQ` of `VecFieldL2 Q`, and
every Hilbert basis `b` of `L²(ℝ³; ℂ³)`:
`Tr(P_{∇,Q} 1_Q Π' 1_Q P_{∇,Q}) ≤ min ((π / 3) s³) (20 * (6 s²))`. -/
theorem paperI_corollary_6_7_a (c : Vec3) {s : ℝ} (hs : 1 ≤ s)
    {ι₁ ι₂ : Type*}
    (bQ : HilbertBasis ι₁ ℂ (VecFieldL2 (openCube c s)))
    (b : HilbertBasis ι₂ ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let hs0 : 0 < s := by linarith
    let hQm := measurableSet_openCube c s
    (∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c s) hQm (gradProjCube c hs0 (bQ i)))‖ ^ 2)
      ≤ ENNReal.ofReal (min ((π / 3) * s ^ 3) (20 * (6 * s ^ 2)))) ∧
    (opTrace b ((extGradProjCube c hs0).comp (bandProjR3.comp (extGradProjCube c hs0)))
      ≤ ENNReal.ofReal (min ((π / 3) * s ^ 3) (20 * (6 * s ^ 2)))) := by
  intro hs0 hQm
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := opTrace_extGradProjCube_eq_tsum_neumannGrad c hs0 bQ b
  have hvol := tsum_norm_bandProjR3_neumannGrad_le_vol hs0
  have hsurf : ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _)
          (neumannGradLp hs0 n))‖ ^ 2)
      ≤ ENNReal.ofReal (20 * (6 * s ^ 2)) := by
    by_cases hs2 : 2 ≤ s
    · let N : ℕ := Nat.ceil s
      have hsN : s ≤ (N : ℝ) := Nat.le_ceil s
      have hN_le : (N : ℝ) ≤ (3 / 2 : ℝ) * s := by
        have hlt : (N : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
        linarith
      refine (tsum_norm_bandProjR3_neumannGrad_le_surface hs2 hs0 hsN).trans (ENNReal.ofReal_le_ofReal ?_)
      have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
      have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
      have hconst : 4 * π + 1008 / π ^ 2 + 2 / π ≤ 120 := by
        have hclear : (4 * π + 1008 / π ^ 2 + 2 / π) * π ^ 2 = 4 * π ^ 3 + 2 * π + 1008 := by
          field_simp [hpi.ne']; ring
        have hle : 4 * π ^ 3 + 2 * π + 1008 ≤ 120 * π ^ 2 := by nlinarith [sq_nonneg π]
        have hmul : (4 * π + 1008 / π ^ 2 + 2 / π) * π ^ 2 ≤ 120 * π ^ 2 := by rw [hclear]; exact hle
        exact le_of_mul_le_mul_right hmul (pow_pos hpi 2)
      calc 4 * π * s ^ 2 + 672 / π ^ 2 * s * (N : ℝ) + 2 / π * s ^ 2
          ≤ 4 * π * s ^ 2 + 672 / π ^ 2 * s * ((3 / 2 : ℝ) * s) + 2 / π * s ^ 2 := by
            have hstep : 672 / π ^ 2 * s * (N : ℝ) ≤ 672 / π ^ 2 * s * ((3 / 2 : ℝ) * s) :=
              mul_le_mul_of_nonneg_left hN_le (by positivity)
            linarith
        _ = (4 * π + 1008 / π ^ 2 + 2 / π) * s ^ 2 := by ring
        _ ≤ 120 * s ^ 2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg s)
        _ = 20 * (6 * s ^ 2) := by ring
    · push Not at hs2
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
      have hcube : s ^ 3 ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg s]
  have hmin : ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube s) (measurableSet_openBox _ _)
          (neumannGradLp hs0 n))‖ ^ 2)
      ≤ ENNReal.ofReal (min ((π / 3) * s ^ 3) (20 * (6 * s ^ 2))) := by
    rcases le_total ((π / 3) * s ^ 3) (20 * (6 * s ^ 2)) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  rw [h2, h1]
  exact ⟨hmin, hmin⟩

/-- **Corollary 6.7(a) (`cor:hardy`(a)) on `ℝ³`, integer `s ≥ 1` (sharper constant `C_D = 14`,
i.e., `84 s²`)**: used directly in Corollary 6.7(c). -/
theorem paperI_corollary_6_7_a_nat (c : Vec3) {s : ℕ} (hs : 1 ≤ s)
    {ι₁ ι₂ : Type*}
    (bQ : HilbertBasis ι₁ ℂ (VecFieldL2 (openCube c (s : ℝ))))
    (b : HilbertBasis ι₂ ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    let hQm := measurableSet_openCube c (s : ℝ)
    (∑' i : ι₁, ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openCube c (s : ℝ)) hQm (gradProjCube c hs0 (bQ i)))‖ ^ 2)
      ≤ ENNReal.ofReal (min ((π / 3) * (s : ℝ) ^ 3) (14 * (6 * (s : ℝ) ^ 2)))) ∧
    (opTrace b ((extGradProjCube c hs0).comp (bandProjR3.comp (extGradProjCube c hs0)))
      ≤ ENNReal.ofReal (min ((π / 3) * (s : ℝ) ^ 3) (14 * (6 * (s : ℝ) ^ 2)))) := by
  intro hs0 hQm
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := opTrace_extGradProjCube_eq_tsum_neumannGrad c hs0 bQ b
  have hvol := tsum_norm_bandProjR3_neumannGrad_le_vol hs0
  have hsurf : ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube (s : ℝ)) (measurableSet_openBox _ _)
          (neumannGradLp hs0 n))‖ ^ 2)
      ≤ ENNReal.ofReal (14 * (6 * (s : ℝ) ^ 2)) := by
    by_cases hs2 : 2 ≤ s
    · have hs2r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      refine (tsum_norm_bandProjR3_neumannGrad_le_surface hs2r hs0 (N := s) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
      have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
      have hconst : 4 * π + 672 / π ^ 2 + 2 / π ≤ 84 := by
        have hclear : (4 * π + 672 / π ^ 2 + 2 / π) * π ^ 2 = 4 * π ^ 3 + 2 * π + 672 := by
          field_simp [hpi.ne']; ring
        have hle : 4 * π ^ 3 + 2 * π + 672 ≤ 84 * π ^ 2 := by nlinarith [sq_nonneg π]
        have hmul : (4 * π + 672 / π ^ 2 + 2 / π) * π ^ 2 ≤ 84 * π ^ 2 := by rw [hclear]; exact hle
        exact le_of_mul_le_mul_right hmul (pow_pos hpi 2)
      calc 4 * π * (s : ℝ) ^ 2 + 672 / π ^ 2 * (s : ℝ) * (s : ℝ) + 2 / π * (s : ℝ) ^ 2
          = (4 * π + 672 / π ^ 2 + 2 / π) * (s : ℝ) ^ 2 := by ring
        _ ≤ 84 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
        _ = 14 * (6 * (s : ℝ) ^ 2) := by ring
    · have hs1 : s = 1 := by omega
      subst hs1
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
      norm_num; linarith
  have hmin : ∑' n : {n : Fin 3 → ℕ // n ≠ 0},
        ENNReal.ofReal (‖bandProjR3 (extZeroLp Vec3C (openOriginCube (s : ℝ)) (measurableSet_openBox _ _)
          (neumannGradLp hs0 n))‖ ^ 2)
      ≤ ENNReal.ofReal (min ((π / 3) * (s : ℝ) ^ 3) (14 * (6 * (s : ℝ) ^ 2))) := by
    rcases le_total ((π / 3) * (s : ℝ) ^ 3) (14 * (6 * (s : ℝ) ^ 2)) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  rw [h2, h1]
  exact ⟨hmin, hmin⟩

end TentCutoffAndPartA

/-! ### Section 3: Corollary 6.7(b) — Torus Projected Field Hardy Inequality -/

section TorusProjectedHardy

/-- Any continuous function on `ℝ³` belongs to `L²(openCube c s)` for every `c : Vec3`, `s : ℝ`. -/
lemma memLp_openCube_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Vec3 → E} (hf : Continuous f) (c : Vec3) (s : ℝ) :
    MemLp f 2 (volume.restrict (openCube c s)) := by
  have : IsFiniteMeasure (volume.restrict (openCube c s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c s⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBox (fun i => c i - s / 2) (fun i => c i + s / 2)).exists_bound_of_continuousOn
      hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_openCube c s)] with x hx
  exact hC x (openBox_subset_closedBox _ _ hx)

/-- Continuous vector-valued physical torus field `B_q(x) ∈ ℂ³`. -/
def torusPhysFieldVec (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) : Vec3C :=
  WithLp.toLp 2 fun i : Fin 3 => torusPhysField L τ q x i

lemma continuous_torusPhysFieldVec (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) :
    Continuous (torusPhysFieldVec L τ q) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
  unfold torusPhysField
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  split_ifs
  · unfold torusPlaneWave
    exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).mul continuous_const
  · exact continuous_const

/-- Physical torus field `B_q` restricted to `blockCube a₀ s` as an element of `VecFieldL2 (blockCube a₀ s)`. -/
def torusPhysFieldL2 (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (q : SincIdx L → ℝ) :
    VecFieldL2 (blockCube a₀ s) :=
  (memLp_openCube_of_continuous (continuous_torusPhysFieldVec L τ q) (blockCenter a₀ s) (s : ℝ)).toLp _

lemma torusPhysFieldL2_coeFn_ae (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (q : SincIdx L → ℝ) :
    ((torusPhysFieldL2 L τ a₀ s q : VecFieldL2 (blockCube a₀ s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (blockCube a₀ s)] torusPhysFieldVec L τ q :=
  MemLp.coeFn_toLp _

lemma conjVecFieldL2_torusPhysFieldL2 (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (q : SincIdx L → ℝ) :
    conjVecFieldL2 (torusPhysFieldL2 L τ a₀ s q) = torusPhysFieldL2 L τ a₀ s q := by
  apply Lp.ext
  filter_upwards [conjVecFieldL2_coeFn (torusPhysFieldL2 L τ a₀ s q),
    torusPhysFieldL2_coeFn_ae L τ a₀ s q] with x h1 h2
  rw [h1, h2]
  ext i
  simp only [conjVecC_apply, torusPhysFieldVec, WithLp.ofLp_toLp]
  exact Complex.conj_eq_iff_im.2 (torusPhysField_im_eq_zero L τ q x i)

/-- Single torus kernel mode `x ↦ K_L(x - blockSincPt a₀ m) e_b` in `VecFieldL2 (blockCube a₀ s)`. -/
def torusKernelModeL2 (L : ℕ) (a₀ : Vec3) (s : ℕ) (m : Fin 3 → Fin s) (b : Fin 3) :
    VecFieldL2 (blockCube a₀ s) :=
  (memLp_openCube_of_continuous
    (f := fun x : Vec3 => WithLp.toLp 2 fun i : Fin 3 => torusTransverseKernel L (x - blockSincPt a₀ m) i b)
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i =>
      (continuous_torusTransverseKernel L i b).comp (continuous_id.sub continuous_const)))
    (blockCenter a₀ s) (s : ℝ)).toLp _

lemma torusKernelModeL2_coeFn_ae (L : ℕ) (a₀ : Vec3) (s : ℕ) (m : Fin 3 → Fin s) (b : Fin 3) :
    ((torusKernelModeL2 L a₀ s m b : VecFieldL2 (blockCube a₀ s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (blockCube a₀ s)] fun x =>
        WithLp.toLp 2 fun i : Fin 3 => torusTransverseKernel L (x - blockSincPt a₀ m) i b :=
  MemLp.coeFn_toLp _

/-- Projected torus Gram trace `tr G'_Q^{(L)} = ∑_{m, b} ‖P'_Q (K_L(· - a_m) e_b)‖²`. -/
def projGramTraceTorus (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) : ℝ :=
  ∑ m : Fin 3 → Fin s, ∑ b : Fin 3,
    ‖divFreeProjCube (blockCenter a₀ s) hs (torusKernelModeL2 L a₀ s m b)‖ ^ 2

/-- Torus Hardy gap `h_Q^{(L)} := max 0 (tr G'_Q^{(L)} - 2)`. -/
def hardyGapTorus (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) : ℝ :=
  max 0 (projGramTraceTorus L a₀ s hs - 2)

lemma projGramTraceTorus_nonneg (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    0 ≤ projGramTraceTorus L a₀ s hs :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hardyGapTorus_nonneg (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    0 ≤ hardyGapTorus L a₀ s hs :=
  le_max_left _ _

private lemma memLp_reVecField_aux {Q : Set Vec3} (f : VecFieldL2 Q) :
    MemLp (fun x : Vec3 => reVecC ((f : Vec3 → Vec3C) x)) 2 (volume.restrict Q) :=
  MemLp.of_le_mul (Lp.memLp f)
    ((continuous_reVecC 3).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (c := 1) (Eventually.of_forall fun x => by simpa using norm_reVecC_le _)

private lemma norm_reVecField_le_aux {Q : Set Vec3} (f : VecFieldL2 Q) :
    ‖(memLp_reVecField_aux f).toLp _‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  exact eLpNorm_mono_ae (memLp_reVecField_aux f).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_reVecC_le _)

private def reVecFieldL2LM (Q : Set Vec3) :
    VecFieldL2 Q →ₗ[ℝ] Lp Vec3 2 (volume.restrict Q) where
  toFun f := (memLp_reVecField_aux f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_reVecField_aux (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_reVecField_aux f).toLp _) ((memLp_reVecField_aux g).toLp _),
      (memLp_reVecField_aux f).coeFn_toLp, (memLp_reVecField_aux g).coeFn_toLp,
      Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
    ext i; simp [reVecC]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(memLp_reVecField_aux (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_reVecField_aux f).toLp _),
      (memLp_reVecField_aux f).coeFn_toLp, Lp.coeFn_smul r f] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
    ext i; simp [reVecC]

/-- Real-part extraction `VecFieldL2 Q →L[ℝ] Lp Vec3 2 (volume.restrict Q)`. -/
def reVecFieldL2 (Q : Set Vec3) :
    VecFieldL2 Q →L[ℝ] Lp Vec3 2 (volume.restrict Q) :=
  (reVecFieldL2LM Q).mkContinuous 1 fun f => by
    change ‖(memLp_reVecField_aux f).toLp _‖ ≤ 1 * ‖f‖
    rw [one_mul]; exact norm_reVecField_le_aux f

lemma reVecFieldL2_coeFn_ae {Q : Set Vec3} (f : VecFieldL2 Q) :
    ((reVecFieldL2 Q f : Lp Vec3 2 (volume.restrict Q)) : Vec3 → Vec3)
      =ᵐ[volume.restrict Q] fun x => reVecC ((f : Vec3 → Vec3C) x) :=
  (memLp_reVecField_aux f).coeFn_toLp

lemma norm_reVecFieldL2_of_conj_eq {Q : Set Vec3} {f : VecFieldL2 Q} (hf : conjVecFieldL2 f = f) :
    ‖reVecFieldL2 Q f‖ = ‖f‖ := by
  have hconj_ae : (fun x : Vec3 => conjVecC ((f : Vec3 → Vec3C) x)) =ᵐ[volume.restrict Q] (f : Vec3 → Vec3C) := by
    have h1 := conjVecFieldL2_coeFn f
    rw [hf] at h1; exact h1.symm
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (reVecFieldL2_coeFn_ae f)]
  refine eLpNorm_congr_norm_ae (memLp_reVecField_aux f).aestronglyMeasurable (Lp.aestronglyMeasurable f) ?_
  filter_upwards [hconj_ae] with x hx
  have hvc := vecToComplex_reVecC_of_conj_eq hx
  conv_rhs => rw [← hvc]
  exact ((vecToComplex 3).norm_map (reVecC ((f : Vec3 → Vec3C) x))).symm

private lemma norm_sq_divFreeProjCube_le (c : Vec3) {s : ℝ} (hs : 0 < s)
    (f : VecFieldL2 (openCubeD c s)) :
    ‖divFreeProjCube c hs f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hP := pythagoras_helmholtzCube c hs f
  have hnn : 0 ≤ ‖gradProjCube c hs f‖ ^ 2 := sq_nonneg _
  linarith

/-- `divFreeProjCube` wrapped at `blockCube a₀ s` transparency. -/
private def divFreeProjBlock (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    VecFieldL2 (blockCube a₀ s) →L[ℂ] VecFieldL2 (blockCube a₀ s) :=
  divFreeProjCube (blockCenter a₀ s) hs

private lemma norm_sq_divFreeProjBlock_le (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ))
    (f : VecFieldL2 (blockCube a₀ s)) :
    ‖divFreeProjCube (blockCenter a₀ s) hs f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  norm_sq_divFreeProjCube_le (blockCenter a₀ s) hs f

private def projFieldMapTorusLM (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    EuclideanSpace ℝ (SincIdx L) →ₗ[ℝ] Lp Vec3 2 (volume.restrict (blockCube a₀ s)) where
  toFun q := reVecFieldL2 (blockCube a₀ s) (divFreeProjBlock a₀ s hs (torusPhysFieldL2 L τ a₀ s q.ofLp))
  map_add' q₁ q₂ := by
    have hlin : torusPhysFieldL2 L τ a₀ s (q₁ + q₂).ofLp =
        torusPhysFieldL2 L τ a₀ s q₁.ofLp + torusPhysFieldL2 L τ a₀ s q₂.ofLp := by
      apply Lp.ext
      filter_upwards [torusPhysFieldL2_coeFn_ae L τ a₀ s (q₁ + q₂).ofLp,
        Lp.coeFn_add (torusPhysFieldL2 L τ a₀ s q₁.ofLp) (torusPhysFieldL2 L τ a₀ s q₂.ofLp),
        torusPhysFieldL2_coeFn_ae L τ a₀ s q₁.ofLp, torusPhysFieldL2_coeFn_ae L τ a₀ s q₂.ofLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      ext i
      simp only [torusPhysFieldVec, WithLp.ofLp_toLp, PiLp.add_apply, torusPhysField, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_add]; congr 1
        simp only [sincToModeVec, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          rw [PiLp.add_apply, Complex.ofReal_add, mul_add]
      · simp
    rw [hlin, map_add, map_add]
  map_smul' r q := by
    have hlin : torusPhysFieldL2 L τ a₀ s (r • q).ofLp =
        (r : ℂ) • torusPhysFieldL2 L τ a₀ s q.ofLp := by
      apply Lp.ext
      filter_upwards [torusPhysFieldL2_coeFn_ae L τ a₀ s (r • q).ofLp,
        Lp.coeFn_smul (r : ℂ) (torusPhysFieldL2 L τ a₀ s q.ofLp),
        torusPhysFieldL2_coeFn_ae L τ a₀ s q.ofLp] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      ext i
      have hsinc : ∀ (k : cubicModes L) (a : Fin 3),
          sincToModeVec L τ (r • q).ofLp (k, a) = (r : ℂ) * sincToModeVec L τ q.ofLp (k, a) := fun k a => by
        simp only [sincToModeVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by
          rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
      simp only [torusPhysFieldVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
        torusPhysField, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · simp_rw [hsinc k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      · simp
    rw [hlin, map_smul, RingHom.id_apply]
    change reVecFieldL2 (blockCube a₀ s) (r • divFreeProjBlock a₀ s hs (torusPhysFieldL2 L τ a₀ s q.ofLp)) = _
    rw [map_smul]

/-- Real continuous linear map `r'_Q : ℝ^{3 L³} →L[ℝ] L²(Q; ℝ³)` mapping sinc coordinates `q` to
the gauge-projected real physical magnetic field `P'_Q (B_q|_Q)`. -/
def projFieldMapTorus (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    EuclideanSpace ℝ (SincIdx L) →L[ℝ] Lp Vec3 2 (volume.restrict (blockCube a₀ s)) :=
  (projFieldMapTorusLM L τ a₀ s hs).toContinuousLinearMap

/-- Exact squared-norm identity: `‖r'_Q q‖² = ‖P'_Q (B_q|_Q)‖² = u'_Q(q)`. -/
lemma norm_sq_projFieldMapTorus_eq (L : ℕ) (τ a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ))
    (q : EuclideanSpace ℝ (SincIdx L)) :
    ‖projFieldMapTorus L τ a₀ s hs q‖ ^ 2 =
      ‖divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)‖ ^ 2 := by
  have hreal : conjVecFieldL2 (divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)) =
      divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp) :=
    isReal_divFreeProjCube_of_conj_eq _ hs (conjVecFieldL2_torusPhysFieldL2 L τ a₀ s q.ofLp)
  have hnorm : ‖projFieldMapTorus L τ a₀ s hs q‖ =
      ‖divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)‖ :=
    norm_reVecFieldL2_of_conj_eq hreal
  rw [hnorm]

/-- Helper: integral of any continuous `L ℤ³`-periodic real function over `openBox b (b + L)`
equals its integral over `openOriginCube L`. -/
private lemma setIntegral_openBox_L_eq_openOriginCube {L : ℕ} (hL : 0 < L)
    {f : Vec3 → ℝ} (hf_cont : Continuous f)
    (hf_per : ∀ (z : Vec3) (r : Fin 3), f (z + (L : ℝ) • stdBasis r) = f z) (b : Vec3) :
    ∫ x in openBox (fun r => b r) (fun r => b r + (L : ℝ)), f x =
      ∫ x in openOriginCube (L : ℝ), f x := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep : ∀ (a : Fin 3 → ℝ) (r : Fin 3) (c : ℝ),
      ∫ x in openBox a (fun j => a j + (L : ℝ)), f x =
        ∫ x in openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ)), f x := by
    intro a r c
    let eVec : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
    have hmp : MeasurePreserving eVec (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin 3)).comp
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm
    let Bperp : Set (Fin 2 → ℝ) :=
      Set.univ.pi fun k : Fin 2 => Ioo (a (r.succAbove k)) (a (r.succAbove k) + (L : ℝ))
    have hpre1 : eVec ⁻¹' openBox a (fun j => a j + (L : ℝ)) = Ioo (a r) (a r + (L : ℝ)) ×ˢ Bperp := by
      ext ⟨t, y⟩
      simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
      constructor
      · intro h
        exact ⟨by simpa [eVec] using h r, fun k => by simpa [eVec] using h (r.succAbove k)⟩
      · rintro ⟨ht, hy⟩ j
        refine r.succAboveCases ?_ ?_ j
        · simpa [eVec] using ht
        · intro k; simpa [eVec] using hy k
    have hpre2 : eVec ⁻¹' openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ)) =
        Ioo c (c + (L : ℝ)) ×ˢ Bperp := by
      ext ⟨t, y⟩
      simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
      constructor
      · intro h
        exact ⟨by simpa [eVec] using h r, fun k => by
          simpa [eVec, Function.update_of_ne (Fin.succAbove_ne r k)] using h (r.succAbove k)⟩
      · rintro ⟨ht, hy⟩ j
        refine r.succAboveCases ?_ ?_ j
        · simpa [eVec] using ht
        · intro k; simpa [eVec, Function.update_of_ne (Fin.succAbove_ne r k)] using hy k
    have hint1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (eVec p))
        ((volume.restrict (Ioo (a r) (a r + (L : ℝ)))).prod (volume.restrict Bperp)) := by
      rw [Measure.prod_restrict, ← hpre1]
      have hbox : IntegrableOn f (openBox a (fun j => a j + (L : ℝ))) volume :=
        (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb eVec.measurableEmbedding).2 hbox
    have hint2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (eVec p))
        ((volume.restrict (Ioo c (c + (L : ℝ)))).prod (volume.restrict Bperp)) := by
      rw [Measure.prod_restrict, ← hpre2]
      have hbox : IntegrableOn f
          (openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ))) volume :=
        (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb eVec.measurableEmbedding).2 hbox
    rw [← hmp.setIntegral_preimage_emb eVec.measurableEmbedding, hpre1,
      ← hmp.setIntegral_preimage_emb eVec.measurableEmbedding, hpre2,
      ← Measure.prod_restrict, ← Measure.prod_restrict,
      integral_prod_symm _ hint1, integral_prod_symm _ hint2]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a r ≤ a r + (L : ℝ)),
      ← intervalIntegral.integral_of_le (by linarith : c ≤ c + (L : ℝ))]
    have hper_s : Function.Periodic (fun t : ℝ => f (eVec (t, y))) (L : ℝ) := fun t => by
      have hvec : eVec (t + (L : ℝ), y) = eVec (t, y) + (L : ℝ) • stdBasis r := by
        ext j
        simp only [eVec, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          stdBasis_apply]
        refine r.succAboveCases ?_ ?_ j
        · simp
        · intro k; simp
      dsimp only; rw [hvec, hf_per]
    exact hper_s.intervalIntegral_add_eq (a r) c
  have h0 := hstep (fun _ => 0) 0 (b 0)
  have h1 := hstep (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)
  have h2 := hstep (Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)) 2 (b 2)
  have hupd : Function.update (Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)) 2 (b 2) = b := by
    ext j; fin_cases j <;> simp
  rw [hupd] at h2
  have h0_eq : openBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (0 : ℝ) + (L : ℝ)) = openOriginCube (L : ℝ) := by
    ext x; simp [openOriginCube, openOriginCubeD, openBox]
  rw [h0_eq] at h0
  exact ((h0.trans h1).trans h2).symm

/-- **Contraction bound (`‖G'_Q‖ ≤ 1`)**: for odd `L` and `0 < s ≤ L`,
`‖projFieldMapTorus L τ a₀ s hs q‖ ≤ ‖q‖` for every `q ∈ ℝ^{3 L³}`. -/
theorem norm_projFieldMapTorus_le_one {L s : ℕ} (hL : Odd L) (hs : 0 < (s : ℝ)) (hsL : s ≤ L)
    (τ a₀ : Vec3) (q : EuclideanSpace ℝ (SincIdx L)) :
    ‖projFieldMapTorus L τ a₀ s hs q‖ ≤ ‖q‖ := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hsrL : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsL
  suffices hsq : ‖projFieldMapTorus L τ a₀ s hs q‖ ^ 2 ≤ ‖q‖ ^ 2 by
    nlinarith [norm_nonneg (projFieldMapTorus L τ a₀ s hs q), norm_nonneg q]
  rw [norm_sq_projFieldMapTorus_eq]
  have hdiv_le : ‖divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)‖ ^ 2 ≤
      ‖torusPhysFieldL2 L τ a₀ s q.ofLp‖ ^ 2 :=
    norm_sq_divFreeProjBlock_le a₀ s hs (torusPhysFieldL2 L τ a₀ s q.ofLp)
  have hL2_eq : ‖torusPhysFieldL2 L τ a₀ s q.ofLp‖ ^ 2 =
      ∫ x in blockCube a₀ s, ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral']
    refine integral_congr_ae ?_
    filter_upwards [torusPhysFieldL2_coeFn_ae L τ a₀ s q.ofLp] with x hx
    rw [hx]
  have hf_cont : Continuous (fun x : Vec3 => ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2) :=
    (continuous_torusPhysFieldVec L τ q.ofLp).norm.pow 2
  have hf_per : ∀ (z : Vec3) (r : Fin 3),
      ‖torusPhysFieldVec L τ q.ofLp (z + (L : ℝ) • stdBasis r)‖ ^ 2 =
        ‖torusPhysFieldVec L τ q.ofLp z‖ ^ 2 := fun z r => by
    congr 2; ext i
    simp only [torusPhysFieldVec, WithLp.ofLp_toLp, torusPhysField]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · congr 1
      unfold torusPlaneWave
      rw [inner_add_right, inner_smul_right, inner_stdBasis_right, Complex.ofReal_add, mul_add,
        Complex.exp_add]
      have h1 : Complex.exp (Complex.I * (((L : ℝ) * torusLatticeWaveVec L k.1 r : ℝ) : ℂ)) = 1 := by
        have hval : (L : ℝ) * torusLatticeWaveVec L k.1 r = ((k.1 r : ℤ) : ℝ) * (2 * π) := by
          simp only [torusLatticeWaveVec, PiLp.smul_apply, smul_eq_mul, intVec_apply]
          field_simp [hLr.ne']
        rw [hval, show Complex.I * ((((k.1 r : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) =
          (k.1 r : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, mul_one]
    · rfl
  have hsub : blockCube a₀ s ⊆ openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)) := by
    intro x hx r
    have hr := (mem_blockCube_iff a₀ s x).1 hx r
    exact ⟨hr.1, lt_of_lt_of_le hr.2 (by linarith)⟩
  have hbox_le : ∫ x in blockCube a₀ s, ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 ≤
      ∫ x in openOriginCube (L : ℝ), ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 := by
    have hbox_int : IntegrableOn (fun x : Vec3 => ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2)
        (openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ))) volume :=
      (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    exact (setIntegral_mono_set hbox_int (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans_eq
      (setIntegral_openBox_L_eq_openOriginCube hLpos hf_cont hf_per a₀)
  -- Evaluate `∫_{(0,L)³} ‖B_q(x)‖² dx` by plane-wave orthonormality:
  let coeff : cubicModes L → Fin 3 → ℂ := fun k i =>
    if k.1 ∈ torusBallModes L then
      ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
        sincToModeVec L τ q.ofLp (k, a)
    else 0
  have hbox_eval : ∫ x in openOriginCube (L : ℝ), ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 =
      ∑ k : cubicModes L, ∑ i : Fin 3, ‖coeff k i‖ ^ 2 := by
    have hC : ((∫ x in openOriginCube (L : ℝ), ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : cubicModes L, ∑ i : Fin 3, ‖coeff k i‖ ^ 2 : ℝ) : ℂ) := by
      have hint_box : IntegrableOn (fun x : Vec3 => ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2)
          (openOriginCube (L : ℝ)) volume :=
        (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_box).symm
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      have hpt : ∀ x : Vec3, ((‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin 3, ∑ k : cubicModes L, ∑ k' : cubicModes L,
            (starRingEnd ℂ (coeff k i) * coeff k' i) *
              (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x) := fun x => by
        rw [norm_sq_vecC, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hBi : torusPhysFieldVec L τ q.ofLp x i = ∑ k : cubicModes L, coeff k i * torusPlaneWave L k.1 x := by
          simp only [torusPhysFieldVec, WithLp.ofLp_toLp, torusPhysField, coeff]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hBi, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [map_mul]; ring
      simp_rw [hpt]
      have hint_term : ∀ (i : Fin 3) (k k' : cubicModes L),
          IntegrableOn (fun x : Vec3 => (starRingEnd ℂ (coeff k i) * coeff k' i) *
            (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x))
            (openOriginCube (L : ℝ)) volume := fun i k k' => by
        have hc : Continuous (fun x : Vec3 => (starRingEnd ℂ (coeff k i) * coeff k' i) *
            (starRingEnd ℂ (torusPlaneWave L k.1 x) * torusPlaneWave L k'.1 x)) := by
          unfold torusPlaneWave; fun_prop
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun k' _ => hint_term i k k']
      simp_rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_term _ k k',
        integral_finsetSum _ fun k' _ => hint_term _ _ k', integral_const_mul,
        torusPlaneWave_orthonormal_box hLpos]
      rw [Complex.ofReal_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one, Complex.conj_mul', Complex.ofReal_pow]
      · intro k' _ hk'k
        have hne : k.1 ≠ k'.1 := fun h => hk'k (Subtype.ext h.symm)
        simp [hne]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    exact Complex.ofReal_inj.1 hC
  -- Transverse projection contraction for each mode `k`:
  have hmode_le : ∀ k : cubicModes L,
      ∑ i : Fin 3, ‖coeff k i‖ ^ 2 ≤ ∑ a : Fin 3, ‖sincToModeVec L τ q.ofLp (k, a)‖ ^ 2 := fun k => by
    dsimp only [coeff]
    split_ifs
    · let v : Vec3C := WithLp.toLp 2 fun a : Fin 3 => sincToModeVec L τ q.ofLp (k, a)
      have hP_eq : ∀ i : Fin 3,
          (∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i a : ℝ) : ℂ) *
            sincToModeVec L τ q.ofLp (k, a)) = (transverseProjC (torusLatticeWaveVec L k.1) v) i := fun i => by
        set κ := torusLatticeWaveVec L k.1
        by_cases hκ : κ = 0
        · simp [transverseProjMat, transverseProjC, hκ]
        · unfold transverseProjMat transverseProjC
          simp only [hκ, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply, Complex.ofReal_sub,
            sub_mul, Finset.sum_sub_distrib]
          have h1 : ∑ a : Fin 3, (((if i = a then (1 : ℝ) else 0) : ℝ) : ℂ) * sincToModeVec L τ q.ofLp (k, a) = v i := by
            rw [Finset.sum_eq_single i]
            · simp [v]
            · intro a _ hai; simp [Ne.symm hai]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          have hin : ⟪vecToComplex 3 κ, v⟫_ℂ = ∑ a : Fin 3, (κ a : ℂ) * sincToModeVec L τ q.ofLp (k, a) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun a _ => by simp [v, mul_comm]
          rw [h1, hin, Finset.sum_div, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      simp_rw [hP_eq]
      rw [← norm_sq_vecC]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le _ v) 2).trans_eq (norm_sq_vecC v)
    · simp only [norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Parseval unitarity of `torusFieldDFT L τ`: `∑_{k, a} ‖(U_τ q)_{k, a}‖² = ‖q‖²`!
  have hdft_norm : ∑ k : cubicModes L, ∑ a : Fin 3, ‖sincToModeVec L τ q.ofLp (k, a)‖ ^ 2 = ‖q‖ ^ 2 := by
    have hC : ((∑ k : cubicModes L, ∑ a : Fin 3, ‖sincToModeVec L τ q.ofLp (k, a)‖ ^ 2 : ℝ) : ℂ) =
        ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((∑ k : cubicModes L, ∑ a : Fin 3, ‖sincToModeVec L τ q.ofLp (k, a)‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star (sincToModeVec L τ q.ofLp)) (sincToModeVec L τ q.ofLp) := by
        rw [dotProduct, Fintype.sum_prod_type, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 : dotProduct (star (sincToModeVec L τ q.ofLp)) (sincToModeVec L τ q.ofLp) =
          dotProduct (star fun p : SincIdx L => (q.ofLp p : ℂ))
            (((torusFieldDFT L τ)ᴴ * torusFieldDFT L τ) *ᵥ fun p : SincIdx L => (q.ofLp p : ℂ)) := by
        unfold sincToModeVec
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      rw [h1, h2, torusFieldDFT_conjTranspose_mul_self hL τ, Matrix.one_mulVec, dotProduct,
        PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Real.norm_eq_abs, sq_abs,
        Complex.ofReal_pow, sq]
    exact Complex.ofReal_inj.1 hC
  calc ‖divFreeProjCube (blockCenter a₀ s) hs (torusPhysFieldL2 L τ a₀ s q.ofLp)‖ ^ 2
      ≤ ‖torusPhysFieldL2 L τ a₀ s q.ofLp‖ ^ 2 := hdiv_le
    _ = ∫ x in blockCube a₀ s, ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 := hL2_eq
    _ ≤ ∫ x in openOriginCube (L : ℝ), ‖torusPhysFieldVec L τ q.ofLp x‖ ^ 2 := hbox_le
    _ = ∑ k : cubicModes L, ∑ i : Fin 3, ‖coeff k i‖ ^ 2 := hbox_eval
    _ ≤ ∑ k : cubicModes L, ∑ a : Fin 3, ‖sincToModeVec L τ q.ofLp (k, a)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => hmode_le k
    _ = ‖q‖ ^ 2 := hdft_norm

/-- **Zero-adjoint frame bound (`‖G'_Q‖ ≤ 1`)**: for any orthonormal family
`e : Fin n → EuclideanSpace ℝ (SincIdx L)` and any `y ∈ L²(blockCube a₀ s; ℝ³)`,
`∑ i, ⟪r'_Q (e i), y⟫² ≤ 1 * ‖y‖²`. -/
theorem frame_bound_projFieldMapTorus {L s n : ℕ} (hL : Odd L) (hs : 0 < (s : ℝ)) (hsL : s ≤ L)
    (τ a₀ : Vec3) {e : Fin n → EuclideanSpace ℝ (SincIdx L)} (he : Orthonormal ℝ e)
    (y : Lp Vec3 2 (volume.restrict (blockCube a₀ s))) :
    ∑ i : Fin n, ⟪projFieldMapTorus L τ a₀ s hs (e i), y⟫_ℝ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by
  let r := projFieldMapTorus L τ a₀ s hs
  let c : Fin n → ℝ := fun i => ⟪r (e i), y⟫_ℝ
  let v : EuclideanSpace ℝ (SincIdx L) := ∑ i : Fin n, c i • e i
  let S : ℝ := ∑ i : Fin n, c i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_sq : ‖v‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
    · have hii : ⟪e i, e i⟫_ℝ = 1 := by simpa using (orthonormal_iff_ite.1 he) i i
      rw [inner_smul_right, hii, mul_one, starRingEnd_apply, star_trivial, sq]
    · intro j _ hji; rw [inner_smul_right, he.2 hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hrv : ⟪r v, y⟫_ℝ = S := by
    dsimp only [v]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, starRingEnd_apply, star_trivial, sq]
  have hcs : S ≤ ‖v‖ * ‖y‖ := by
    calc S = ⟪r v, y⟫_ℝ := hrv.symm
      _ ≤ ‖r v‖ * ‖y‖ := real_inner_le_norm (r v) y
      _ ≤ ‖v‖ * ‖y‖ := mul_le_mul_of_nonneg_right (norm_projFieldMapTorus_le_one hL hs hsL τ a₀ v) (norm_nonneg y)
  have hsq : S ^ 2 ≤ S * ‖y‖ ^ 2 := by
    calc S ^ 2 ≤ (‖v‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ hS_nn hcs 2
      _ = ‖v‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
      _ = S * ‖y‖ ^ 2 := by rw [hv_sq]
  rw [one_mul]
  change S ≤ ‖y‖ ^ 2
  by_cases hS0 : S = 0
  · rw [hS0]; exact sq_nonneg _
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    nlinarith

/-- Canonical equivalence `Fin (3 * s³) ≃ BlockModeIdx s`. -/
def blockModeEquiv (s : ℕ) : Fin (3 * s ^ 3) ≃ BlockModeIdx s :=
  Fintype.equivOfCardEq (by simp [BlockModeIdx, mul_comm])

/-- Orthonormal coordinate basis of the block sinc subspace `S_Q ⊂ ℝ^{3 L³}` induced by an
injection `ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)`. -/
def blockBasisVec (L s : ℕ) (ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)) :
    Fin (3 * s ^ 3) → EuclideanSpace ℝ (SincIdx L) :=
  fun idx => EuclideanSpace.single (ι (blockModeEquiv s idx).1, (blockModeEquiv s idx).2) (1 : ℝ)

lemma orthonormal_blockBasisVec {L s : ℕ} {ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)}
    (hι : Function.Injective ι) :
    Orthonormal ℝ (blockBasisVec L s ι) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold blockBasisVec
  rw [EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_trivial, one_mul, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (ι (blockModeEquiv s i).1, (blockModeEquiv s i).2) ≠
        (ι (blockModeEquiv s j).1, (blockModeEquiv s j).2) := fun h => by
      have hp := Prod.mk.inj h
      exact hij ((blockModeEquiv s).injective (Prod.ext (hι hp.1) hp.2))
    simp [hij, hne]

/-- Torus transverse kernel is `L ℤ³`-periodic. -/
lemma torusTransverseKernel_add_L_intVec {L : ℕ} (hL : 0 < L) (z : Vec3) (n : Fin 3 → ℤ) (i j : Fin 3) :
    torusTransverseKernel L (z + (L : ℝ) • intVec n) i j = torusTransverseKernel L z i j := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold torusTransverseKernel
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [inner_add_right, inner_smul_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * (((L : ℝ) * ⟪torusLatticeWaveVec L m, intVec n⟫_ℝ : ℝ) : ℂ)) = 1 := by
    have hval : (L : ℝ) * ⟪torusLatticeWaveVec L m, intVec n⟫_ℝ =
        (((∑ r : Fin 3, m r * n r : ℤ) : ℝ)) * (2 * π) := by
      simp only [torusLatticeWaveVec, inner_smul_left, starRingEnd_apply, star_trivial,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, intVec_apply, Int.cast_sum,
        Int.cast_mul, Finset.sum_mul]
      rw [← mul_assoc, show (L : ℝ) * (2 * π / (L : ℝ)) = 2 * π by field_simp [hLr.ne'],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hval, show Complex.I * ((((∑ r : Fin 3, m r * n r : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) =
      ((∑ r : Fin 3, m r * n r : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

/-- Exact sum of squared norms over `S_Q`: `∑_{idx} ‖r'_Q (e_Q idx)‖² = projGramTraceTorus L a₀ s hs`. -/
lemma sum_norm_sq_projFieldMapTorus_block_eq {L s : ℕ} (hL : Odd L) (hs : 0 < (s : ℝ))
    (τ a₀ : Vec3) {ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)}
    (halign : ∀ m : Fin 3 → Fin s, ∃ n : Fin 3 → ℤ,
      siteVec (ι m) + τ = blockSincPt a₀ m + (L : ℝ) • intVec n) :
    ∑ idx : Fin (3 * s ^ 3), ‖projFieldMapTorus L τ a₀ s hs (blockBasisVec L s ι idx)‖ ^ 2 =
      projGramTraceTorus L a₀ s hs := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hterm : ∀ idx : Fin (3 * s ^ 3),
      ‖projFieldMapTorus L τ a₀ s hs (blockBasisVec L s ι idx)‖ ^ 2 =
        ‖divFreeProjCube (blockCenter a₀ s) hs
          (torusKernelModeL2 L a₀ s (blockModeEquiv s idx).1 (blockModeEquiv s idx).2)‖ ^ 2 := fun idx => by
    rw [norm_sq_projFieldMapTorus_eq]
    have hmode_eq : torusPhysFieldL2 L τ a₀ s (blockBasisVec L s ι idx).ofLp =
        torusKernelModeL2 L a₀ s (blockModeEquiv s idx).1 (blockModeEquiv s idx).2 := by
      apply Lp.ext
      filter_upwards [torusPhysFieldL2_coeFn_ae L τ a₀ s (blockBasisVec L s ι idx).ofLp,
        torusKernelModeL2_coeFn_ae L a₀ s (blockModeEquiv s idx).1 (blockModeEquiv s idx).2] with x h1 h2
      rw [h1, h2]
      ext i
      simp only [torusPhysFieldVec, WithLp.ofLp_toLp]
      rw [torusPhysField_eq_sum_kernel hL τ (blockBasisVec L s ι idx).ofLp x i]
      set m := (blockModeEquiv s idx).1
      set b := (blockModeEquiv s idx).2
      rw [Finset.sum_eq_single (ι m)]
      · rw [Finset.sum_eq_single b]
        · have h1val : (blockBasisVec L s ι idx).ofLp (ι m, b) = 1 := by
            simp [blockBasisVec, EuclideanSpace.single, m, b]
          rw [h1val, Complex.ofReal_one, one_mul]
          rcases halign m with ⟨n, hn⟩
          have hsub : x - (siteVec (ι m) + τ) = (x - blockSincPt a₀ m) + (L : ℝ) • intVec (-n) := by
            rw [hn, intVec_neg, smul_neg]; abel
          rw [hsub, torusTransverseKernel_add_L_intVec hLpos]
        · intro b' _ hb'
          have h0 : (blockBasisVec L s ι idx).ofLp (ι m, b') = 0 := by
            simp [blockBasisVec, EuclideanSpace.single, hb', m, b]
          rw [h0, Complex.ofReal_zero, zero_mul]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · intro p _ hp
        refine Finset.sum_eq_zero fun b' _ => ?_
        have h0 : (blockBasisVec L s ι idx).ofLp (p, b') = 0 := by
          simp [blockBasisVec, EuclideanSpace.single, hp, m]
        rw [h0, Complex.ofReal_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ (ι m))).elim
    rw [hmode_eq]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (blockModeEquiv s) _
    (fun p : BlockModeIdx s => ‖divFreeProjCube (blockCenter a₀ s) hs (torusKernelModeL2 L a₀ s p.1 p.2)‖ ^ 2)
    (fun _ => rfl), Fintype.sum_prod_type]
  rfl

/-- **Corollary 6.7(b) (`cor:hardy`(b)), `C¹_c` unregularized Hardy inequality on `𝕋_L`**:
holds unconditionally for every `h_Q^{(L)} = max 0 (tr G'_Q^{(L)} - 2) ≥ 0` (including `h_Q = 0`). -/
theorem paperI_corollary_6_7_b_complex {L s : ℕ} (hL : Odd L) (hs : 0 < (s : ℝ)) (hsL : s ≤ L)
    (τ a₀ : Vec3) {ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)}
    (hι : Function.Injective ι)
    (halign : ∀ m : Fin 3 → Fin s, ∃ n : Fin 3 → ℤ,
      siteVec (ι m) + τ = blockSincPt a₀ m + (L : ℝ) • intVec n)
    {μ : Measure (EuclideanSpace ℝ (SincIdx L))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (SincIdx L) → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫⁻ q, ENNReal.ofReal ((hardyGapTorus L a₀ s hs) ^ 2 / 4) *
        (ENNReal.ofReal (‖projFieldMapTorus L τ a₀ s hs q‖ ^ 2))⁻¹ *
        ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (∑ idx : Fin (3 * s ^ 3),
          ∫ q, ‖fderiv ℝ ψ q (blockBasisVec L s ι idx)‖ ^ 2 ∂μ) := by
  by_cases hpos : 0 < hardyGapTorus L a₀ s hs
  · have htr : hardyGapTorus L a₀ s hs =
        ∑ idx : Fin (3 * s ^ 3), ‖projFieldMapTorus L τ a₀ s hs (blockBasisVec L s ι idx)‖ ^ 2 - 2 * 1 := by
      rw [sum_norm_sq_projFieldMapTorus_block_eq hL hs τ a₀ halign, mul_one]
      unfold hardyGapTorus at hpos ⊢
      exact max_eq_right (by linarith [lt_max_iff.1 hpos |>.resolve_left (lt_irrefl 0)])
    have h4 : (hardyGapTorus L a₀ s hs) ^ 2 / 4 = (hardyGapTorus L a₀ s hs) ^ 2 / (4 * 1) := by ring
    rw [h4]
    exact hardy_field_complex_lintegral (blockBasisVec L s ι) (projFieldMapTorus L τ a₀ s hs)
      zero_lt_one (fun y => frame_bound_projFieldMapTorus hL hs hsL τ a₀ (orthonormal_blockBasisVec hι) y)
      hpos htr hψ hc
  · have hzero : hardyGapTorus L a₀ s hs = 0 := le_antisymm (not_lt.1 hpos) (hardyGapTorus_nonneg L a₀ s hs)
    simp only [hzero, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero, zero_mul, lintegral_zero, zero_le]

/-- **Corollary 6.7(b) (`cor:hardy`(b)), form-domain unregularized Hardy inequality on `𝕋_L`**:
holds for any `(ψ, dψ)` approximated in directional `H¹_{S_Q}` graph norm by `C¹_c` states. -/
theorem paperI_corollary_6_7_b_approx {L s : ℕ} (hL : Odd L) (hs : 0 < (s : ℝ)) (hsL : s ≤ L)
    (τ a₀ : Vec3) {ι : (Fin 3 → Fin s) → (Fin 3 → Fin L)}
    (hι : Function.Injective ι)
    (halign : ∀ m : Fin 3 → Fin s, ∃ n : Fin 3 → ℤ,
      siteVec (ι m) + τ = blockSincPt a₀ m + (L : ℝ) • intVec n)
    {μ : Measure (EuclideanSpace ℝ (SincIdx L))} [μ.IsAddHaarMeasure]
    {ψ : EuclideanSpace ℝ (SincIdx L) → ℂ} {dψ : Fin (3 * s ^ 3) → EuclideanSpace ℝ (SincIdx L) → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ μ)
    (hψ_int : Integrable (fun q => ‖ψ q‖ ^ 2) μ)
    (hdψ_meas : ∀ idx, AEStronglyMeasurable (dψ idx) μ)
    (hdψ_int : ∀ idx, Integrable (fun q => ‖dψ idx q‖ ^ 2) μ)
    (ψk : ℕ → EuclideanSpace ℝ (SincIdx L) → ℂ)
    (hψk_cd : ∀ k, ContDiff ℝ 1 (ψk k))
    (hψk_cs : ∀ k, HasCompactSupport (ψk k))
    (hψk_L2 : Tendsto (fun k => ∫ q, ‖ψk k q - ψ q‖ ^ 2 ∂μ) atTop (nhds 0))
    (hψk_grad : ∀ idx, Tendsto (fun k =>
      ∫ q, ‖fderiv ℝ (ψk k) q (blockBasisVec L s ι idx) - dψ idx q‖ ^ 2 ∂μ) atTop (nhds 0)) :
    ∫⁻ q, ENNReal.ofReal ((hardyGapTorus L a₀ s hs) ^ 2 / 4) *
        (ENNReal.ofReal (‖projFieldMapTorus L τ a₀ s hs q‖ ^ 2))⁻¹ *
        ENNReal.ofReal (‖ψ q‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (∑ idx : Fin (3 * s ^ 3), ∫ q, ‖dψ idx q‖ ^ 2 ∂μ) := by
  by_cases hpos : 0 < hardyGapTorus L a₀ s hs
  · have htr : hardyGapTorus L a₀ s hs =
        ∑ idx : Fin (3 * s ^ 3), ‖projFieldMapTorus L τ a₀ s hs (blockBasisVec L s ι idx)‖ ^ 2 - 2 * 1 := by
      rw [sum_norm_sq_projFieldMapTorus_block_eq hL hs τ a₀ halign, mul_one]
      unfold hardyGapTorus at hpos ⊢
      exact max_eq_right (by linarith [lt_max_iff.1 hpos |>.resolve_left (lt_irrefl 0)])
    have h4 : (hardyGapTorus L a₀ s hs) ^ 2 / 4 = (hardyGapTorus L a₀ s hs) ^ 2 / (4 * 1) := by ring
    rw [h4]
    exact hardy_field_of_approx_lintegral (blockBasisVec L s ι) (projFieldMapTorus L τ a₀ s hs)
      zero_lt_one (fun y => frame_bound_projFieldMapTorus hL hs hsL τ a₀ (orthonormal_blockBasisVec hι) y)
      hpos htr hψ_meas hψ_int hdψ_meas hdψ_int ψk hψk_cd hψk_cs hψk_L2 hψk_grad
  · have hzero : hardyGapTorus L a₀ s hs = 0 := le_antisymm (not_lt.1 hpos) (hardyGapTorus_nonneg L a₀ s hs)
    simp only [hzero, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero, zero_mul, lintegral_zero, zero_le]

/-- **Corollary 6.7(b) (`cor:hardy`(b)), upper bound chain**:
`h_Q^{(L)} ≤ tr G'_Q^{(L)} ≤ tr G_Q^{(L)} ≤ ρ_m^{𝕋_L} s³`. -/
theorem paperI_corollary_6_7_b_upper {L s : ℕ} (hL : 0 < L) (hs : 0 < (s : ℝ)) (hsL : s ≤ L)
    (a₀ : Vec3) :
    hardyGapTorus L a₀ s hs ≤ projGramTraceTorus L a₀ s hs ∧
    projGramTraceTorus L a₀ s hs ≤ gramTraceTorus L a₀ s ∧
    gramTraceTorus L a₀ s ≤ rhoMTorus L * (s : ℝ) ^ 3 := by
  have h1 : hardyGapTorus L a₀ s hs ≤ projGramTraceTorus L a₀ s hs :=
    max_le (projGramTraceTorus_nonneg L a₀ s hs) (by linarith)
  have h2 : projGramTraceTorus L a₀ s hs ≤ gramTraceTorus L a₀ s := by
    unfold projGramTraceTorus gramTraceTorus
    refine Finset.sum_le_sum fun m _ => ?_
    have hle_sum : ∑ b : Fin 3, ‖divFreeProjCube (blockCenter a₀ s) hs (torusKernelModeL2 L a₀ s m b)‖ ^ 2 ≤
        ∑ b : Fin 3, ‖torusKernelModeL2 L a₀ s m b‖ ^ 2 :=
      Finset.sum_le_sum fun b _ => norm_sq_divFreeProjBlock_le a₀ s hs (torusKernelModeL2 L a₀ s m b)
    refine hle_sum.trans_eq ?_
    have hnorm_b : ∀ b : Fin 3, ‖torusKernelModeL2 L a₀ s m b‖ ^ 2 =
        ∫ x in blockCube a₀ s, ∑ i : Fin 3, ‖torusTransverseKernel L (x - blockSincPt a₀ m) i b‖ ^ 2 := fun b => by
      rw [lp_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [torusKernelModeL2_coeFn_ae L a₀ s m b] with x hx
      rw [hx, norm_sq_vecC]
    simp_rw [hnorm_b]
    have hint_b : ∀ b : Fin 3,
        IntegrableOn (fun x : Vec3 => ∑ i : Fin 3, ‖torusTransverseKernel L (x - blockSincPt a₀ m) i b‖ ^ 2)
          (blockCube a₀ s) volume := fun b =>
      ((continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_torusTransverseKernel L i b).comp (continuous_id.sub continuous_const)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    rw [← integral_finsetSum Finset.univ fun b _ => hint_b b]
    refine setIntegral_congr_fun (measurableSet_openCube _ _) fun x _ => ?_
    unfold torusTransverseKernelHSSq
    exact Finset.sum_comm
  exact ⟨h1, h2, (paperI_lemma_6_6_b_torus hL hsL a₀).1⟩

end TorusProjectedHardy

/-! ### Section 4: Corollary 6.7(c) — Quantitative Lower Bounds on `ℝ³` and `𝕋_L` -/

section QuantitativeHardyGap

/-- Single `ℝ³` kernel mode `x ↦ K(x - blockSincPt a₀ m) e_b` in `VecFieldL2 (blockCube a₀ s)`. -/
def kernelModeR3 (a₀ : Vec3) (s : ℕ) (m : Fin 3 → Fin s) (b : Fin 3) :
    VecFieldL2 (blockCube a₀ s) :=
  (memLp_openCube_of_continuous
    (f := fun x : Vec3 => WithLp.toLp 2 fun i : Fin 3 => transverseKernelInt (x - blockSincPt a₀ m) i b)
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i =>
      (continuous_transverseKernelInt i b).comp (continuous_id.sub continuous_const)))
    (blockCenter a₀ s) (s : ℝ)).toLp _

lemma kernelModeR3_coeFn_ae (a₀ : Vec3) (s : ℕ) (m : Fin 3 → Fin s) (b : Fin 3) :
    ((kernelModeR3 a₀ s m b : VecFieldL2 (blockCube a₀ s)) : Vec3 → Vec3C)
      =ᵐ[volume.restrict (blockCube a₀ s)] fun x =>
        WithLp.toLp 2 fun i : Fin 3 => transverseKernelInt (x - blockSincPt a₀ m) i b :=
  MemLp.coeFn_toLp _

/-- Projected `ℝ³` Gram trace `tr G'_Q = ∑_{m, b} ‖P'_Q (K(· - a_m) e_b)‖²`. -/
def projGramTraceR3 (a₀ : Vec3) {s : ℕ} (hs : 0 < (s : ℝ)) : ℝ :=
  ∑ m : Fin 3 → Fin s, ∑ b : Fin 3,
    ‖divFreeProjCube (blockCenter a₀ s) hs (kernelModeR3 a₀ s m b)‖ ^ 2

/-- Full-space Hardy gap `h_Q := max 0 (tr G'_Q - 2)`. -/
def hardyGapR3 (a₀ : Vec3) {s : ℕ} (hs : 0 < (s : ℝ)) : ℝ :=
  max 0 (projGramTraceR3 a₀ hs - 2)

/-- 3D complex product-function integral on `(-π, π)³`. -/
private lemma setIntegral_negPi_pi_cube_prod_complex (f : Fin 3 → ℝ → ℂ) :
    ∫ k in openBox (fun _ : Fin 3 => -π) (fun _ => π), ∏ i : Fin 3, f i (k i) =
      ∏ i : Fin 3, ∫ t in (-π)..π, f i t := by
  have hpi := pi_pos
  have heq : ∫ k in openBox (fun _ : Fin 3 => -π) (fun _ => π), ∏ i : Fin 3, f i (k i) =
      ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (-π) π), ∏ i : Fin 3, f i (y i) := by
    have hpre : openBox (fun _ : Fin 3 => -π) (fun _ => π) = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Ioo (-π) π) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Ioo (-π) π)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, f i (y i)) =
      fun y => ∏ i : Fin 3, (Ioo (-π) π).indicator (f i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (-π) π)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_negPi_pi_cexp_int (d : ℤ) :
    ∫ t in (-π)..π, Complex.exp (Complex.I * (((d : ℝ) * t : ℝ) : ℂ)) =
      if d = 0 then (2 * π : ℂ) else 0 := by
  have hpi := pi_pos
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hd, ↓reduceIte]
    have hId : Complex.I * (d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hd)
    have hderiv : ∀ t ∈ uIcc (-π) π,
        HasDerivAt (fun u : ℝ => (Complex.I * (d : ℂ))⁻¹ * Complex.exp (Complex.I * (((d : ℝ) * u : ℝ) : ℂ)))
          (Complex.exp (Complex.I * (((d : ℝ) * t : ℝ) : ℂ))) t := fun t _ => by
      have harg : (fun u : ℝ => Complex.I * (((d : ℝ) * u : ℝ) : ℂ)) =
          fun u : ℝ => (Complex.I * (d : ℂ)) * (u : ℂ) := by funext u; push_cast; ring
      have hlin : HasDerivAt (fun u : ℝ => Complex.I * (((d : ℝ) * u : ℝ) : ℂ)) (Complex.I * (d : ℂ)) t := by
        rw [harg]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (d : ℂ))
      refine (hlin.cexp.const_mul (Complex.I * (d : ℂ))⁻¹).congr_deriv ?_
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hId, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
    have heq : Complex.exp (Complex.I * (((d : ℝ) * π : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((d : ℝ) * (-π) : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (((d : ℝ) * π : ℝ) : ℂ) =
          Complex.I * (((d : ℝ) * (-π) : ℝ) : ℂ) + (d : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

/-- Momentum-space cubic-band sinc function `(2π)^{-3/2} 1_{(-π, π)³}(k) e^{-i ⟪k, a_m⟫} e_b`. -/
private def sincHatR3 (a₀ : Vec3) {s : ℕ} (m : Fin 3 → Fin s) (b : Fin 3) (k : Vec3) : Vec3C :=
  (openBox (fun _ : Fin 3 => -π) (fun _ => π)).indicator
    (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ))) • stdBasisC b) k

private lemma memLp_sincHatR3 (a₀ : Vec3) {s : ℕ} (m : Fin 3 → Fin s) (b : Fin 3) :
    MemLp (sincHatR3 a₀ m b) 2 volume := by
  unfold sincHatR3
  rw [memLp_indicator_iff_restrict (measurableSet_openBox _ _).nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (openBox (fun _ : Fin 3 => -π) (fun _ => π))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openBox_lt_top _ _⟩
  refine MemLp.of_bound ?_ ((2 * π) ^ (-(3 : ℝ) / 2)) (Eventually.of_forall fun k => ?_)
  · exact ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))).smul
      continuous_const).aestronglyMeasurable
  · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show -Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ) =
        ((-⟪k, blockSincPt a₀ m⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_stdBasisC, mul_one, mul_one]

/-- Spatial cubic-band sinc mode `sinc_{a_m} e_b ∈ L²(ℝ³; ℂ³)`. -/
private def sincModeR3 (a₀ : Vec3) (s : ℕ) (p : BlockModeIdx s) :
    Lp Vec3C 2 (volume : Measure Vec3) :=
  vec3PhysFourierₗᵢ.symm ((memLp_sincHatR3 a₀ p.1 p.2).toLp (sincHatR3 a₀ p.1 p.2))

private lemma orthonormal_sincModeR3 (a₀ : Vec3) (s : ℕ) :
    Orthonormal ℂ (sincModeR3 a₀ s) := by
  have hpi := pi_pos
  rw [orthonormal_iff_ite]
  rintro ⟨m, b⟩ ⟨m', b'⟩
  unfold sincModeR3
  rw [vec3PhysFourierₗᵢ.symm.inner_map_map, L2.inner_def]
  have hpow : ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) =
      (((2 * π) ^ 3 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    push_cast; norm_cast
  have hae : (fun k : Vec3 => ⟪((memLp_sincHatR3 a₀ m b).toLp (sincHatR3 a₀ m b) : Vec3 → Vec3C) k,
        ((memLp_sincHatR3 a₀ m' b').toLp (sincHatR3 a₀ m' b') : Vec3 → Vec3C) k⟫_ℂ) =ᵐ[volume]
      (openBox (fun _ : Fin 3 => -π) (fun _ => π)).indicator fun k =>
        ((((2 * π) ^ 3 : ℂ)⁻¹) * ⟪stdBasisC b, stdBasisC b'⟫_ℂ) *
          ∏ r : Fin 3, Complex.exp (Complex.I * (((((m r : ℤ) - (m' r : ℤ) : ℤ) : ℝ) * k r : ℝ) : ℂ)) := by
    filter_upwards [(memLp_sincHatR3 a₀ m b).coeFn_toLp, (memLp_sincHatR3 a₀ m' b').coeFn_toLp] with k h1 h2
    rw [h1, h2]
    by_cases hk : k ∈ openBox (fun _ : Fin 3 => -π) (fun _ => π)
    · simp only [sincHatR3, Set.indicator_of_mem hk, inner_smul_left, inner_smul_right,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg]
      have hexp : Complex.exp (Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m'⟫_ℝ : ℂ)) =
          ∏ r : Fin 3, Complex.exp (Complex.I * (((((m r : ℤ) - (m' r : ℤ) : ℤ) : ℝ) * k r : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_sum]
        congr 1
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, blockSincPt,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      calc (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m'⟫_ℝ : ℂ)) *
              ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)) *
                ⟪stdBasisC b, stdBasisC b'⟫_ℂ)
          = ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) *
              ⟪stdBasisC b, stdBasisC b'⟫_ℂ *
              (Complex.exp (Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)) *
                Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m'⟫_ℝ : ℂ))) := by ring
        _ = _ := by rw [hpow, hexp]
    · simp [sincHatR3, hk]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_openBox _ _), integral_const_mul,
    setIntegral_negPi_pi_cube_prod_complex
      (f := fun r t => Complex.exp (Complex.I * (((((m r : ℤ) - (m' r : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ)))]
  simp_rw [intervalIntegral_negPi_pi_cexp_int]
  have hbb' : ⟪stdBasisC b, stdBasisC b'⟫_ℂ = if b = b' then 1 else 0 := by
    rw [inner_stdBasisC_left]
    by_cases h : b = b'
    · subst h; simp [stdBasisC, stdBasis]
    · simp [stdBasisC, stdBasis, h]
  rw [hbb']
  by_cases hmb : (m, b) = (m', b')
  · rcases Prod.mk.inj hmb with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one, sub_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2pi : ((2 * π : ℂ) ^ 3) ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hpi.ne'))
    exact inv_mul_cancel₀ h2pi
  · simp only [hmb, ↓reduceIte]
    by_cases hbb : b = b'
    · subst hbb
      have hmm : m ≠ m' := fun h => hmb (Prod.ext h rfl)
      have hex : ∃ r : Fin 3, (m r : ℤ) - (m' r : ℤ) ≠ 0 := by
        by_contra hall; push Not at hall; apply hmm; funext r
        have := sub_eq_zero.1 (hall r); exact Fin.ext (by exact_mod_cast this)
      rcases hex with ⟨r₀, hr₀⟩
      have hprod0 : (∏ r : Fin 3, if (m r : ℤ) - (m' r : ℤ) = 0 then (2 * π : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
      rw [hprod0, mul_zero]
    · simp [hbb]

/-- Exact action `R_Q Π' (sinc_{a_m} e_b) = kernelModeR3 a₀ s m b`. -/
private lemma restrictLp_bandProjR3_sincModeR3 (a₀ : Vec3) (s : ℕ) (p : BlockModeIdx s) :
    restrictLp Vec3C (blockCube a₀ s) (measurableSet_openCube _ _) (bandProjR3 (sincModeR3 a₀ s p)) =
      kernelModeR3 a₀ s p.1 p.2 := by
  rcases p with ⟨m, b⟩
  let g : Fin 3 → Vec3 → ℂ := fun i k =>
    if ‖k‖ < π then
      ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ))) *
        (transverseProjC k (stdBasisC b)) i
    else 0
  have hmb : momBandProjR3 (vec3PhysFourierₗᵢ (sincModeR3 a₀ s (m, b))) =
      momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp (sincHatR3 a₀ m b)) := by
    unfold sincModeR3; rw [vec3PhysFourierₗᵢ.apply_symm_apply]
  have hg_L2 : ∀ i : Fin 3, MemLp (g i) 2 volume := fun i => by
    refine ((vec3CProjCLM i).comp_memLp' (Lp.memLp (momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp _)))).ae_eq ?_
    filter_upwards [momBandProjR3_coeFn_ae ((memLp_sincHatR3 a₀ m b).toLp _),
      (memLp_sincHatR3 a₀ m b).coeFn_toLp] with k h1 h2
    simp only [Function.comp_apply, vec3CProjCLM, h1, h2, g]
    split_ifs with hlt
    · have hbox : k ∈ openBox (fun _ : Fin 3 => -π) (fun _ => π) := fun r => by
        have hr : |k r| < π := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r) hlt
        exact abs_lt.1 hr
      simp only [sincHatR3, Set.indicator_of_mem hbox, transverseProjC_smul, EuclideanSpace.proj,
        PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    · simp
  have hg_L1 : ∀ i : Fin 3, Integrable (g i) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) π)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1 : IntegrableOn (g i) (Metric.ball (0 : Vec3) π) volume :=
      memLp_one_iff_integrable.mp (((hg_L2 i).restrict _).mono_exponent one_le_two)
    refine ((integrable_indicator_iff measurableSet_ball).2 h1).congr (Eventually.of_forall fun k => ?_)
    by_cases h : k ∈ Metric.ball (0 : Vec3) π
    · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [g, hlt]
    · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [g, hge]
  have hcoord_eq : ∀ i : Fin 3,
      ((vec3CProjCLM i).compLp (momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp _)) : Lp ℂ 2 volume) =
        (hg_L2 i).toLp (g i) := fun i => by
    apply Lp.ext
    filter_upwards [(vec3CProjCLM i).coeFn_compLp _,
      momBandProjR3_coeFn_ae ((memLp_sincHatR3 a₀ m b).toLp _),
      (memLp_sincHatR3 a₀ m b).coeFn_toLp, (hg_L2 i).coeFn_toLp] with k h1 h2 h3 h4
    rw [h1, h4]
    simp only [vec3CProjCLM, h2, h3, g]
    split_ifs with hlt
    · have hbox : k ∈ openBox (fun _ : Fin 3 => -π) (fun _ => π) := fun r => by
        have hr : |k r| < π := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r) hlt
        exact abs_lt.1 hr
      simp only [sincHatR3, Set.indicator_of_mem hbox, transverseProjC_smul, EuclideanSpace.proj,
        PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    · simp
  have hinv_coord : ∀ i : Fin 3,
      (((physFourierₗᵢ 3).symm ((vec3CProjCLM i).compLp
          (momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp _))) : Lp ℂ 2 volume) : Vec3 → ℂ) =ᵐ[volume]
        fun x => transverseKernelInt (x - blockSincPt a₀ m) i b := fun i => by
    rw [hcoord_eq i]
    refine (physFourierₗᵢ_symm_eq_invInt_ae (hg_L1 i) (hg_L2 i)).trans (Eventually.of_forall fun x => ?_)
    dsimp only
    have hpow : ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) =
        (((2 * π) ^ 3 : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      push_cast; norm_cast
    have hae_k : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g i k) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator fun k =>
          (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ((Fourier.transverseProjMat k i b : ℂ) *
              Complex.exp (Complex.I * (⟪k, x - blockSincPt a₀ m⟫_ℝ : ℂ))) := by
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ k : Vec3 ∂volume, k ≠ 0)] with k hk
      by_cases hb : k ∈ Metric.ball (0 : Vec3) π
      · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hb
        simp only [Set.indicator_of_mem hb, g, hlt, ↓reduceIte]
        have hP : (transverseProjC k (stdBasisC b)) i = (Fourier.transverseProjMat k i b : ℂ) := by
          unfold transverseProjC Fourier.transverseProjMat
          simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecToComplex_apply]
          have hin : ⟪vecToComplex 3 k, stdBasisC b⟫_ℂ = (k b : ℂ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            fin_cases b <;> simp [stdBasisC, stdBasis]
          have hsb : stdBasisC b i = ((if i = b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
            by_cases hib : i = b
            · subst hib; simp [stdBasisC, stdBasis]
            · simp [stdBasisC, stdBasis, hib]
          rw [hin, hsb]; push_cast; ring
        have hexp : Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
              Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)) =
            Complex.exp (Complex.I * (⟪k, x - blockSincPt a₀ m⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; rw [inner_sub_right, Complex.ofReal_sub]; ring
        rw [hP]
        calc Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)) *
                  (Fourier.transverseProjMat k i b : ℂ))
            = (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
                ((Fourier.transverseProjMat k i b : ℂ) *
                  (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                    Complex.exp (-Complex.I * (⟪k, blockSincPt a₀ m⟫_ℝ : ℂ)))) := by ring
          _ = _ := by rw [hexp]
      · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hb
        simp [g, hb, hge]
    rw [integral_congr_ae hae_k, integral_indicator measurableSet_ball, integral_const_mul,
      ← mul_assoc, hpow]
    rfl
  have hband_ae : ((bandProjR3 (sincModeR3 a₀ s (m, b)) : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => WithLp.toLp 2 fun i : Fin 3 => transverseKernelInt (x - blockSincPt a₀ m) i b := by
    have hcoord_band : ∀ i : Fin 3,
        (fun x : Vec3 => ((bandProjR3 (sincModeR3 a₀ s (m, b)) : Vec3 → Vec3C) x) i) =ᵐ[volume]
          fun x => transverseKernelInt (x - blockSincPt a₀ m) i b := fun i => by
      have h1 : (vec3CProjCLM i).compLp (bandProjR3 (sincModeR3 a₀ s (m, b))) =
          (physFourierₗᵢ 3).symm ((vec3CProjCLM i).compLp (momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp _))) := by
        change (vec3CProjCLM i).compLp (vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ (sincModeR3 a₀ s (m, b))))) = _
        rw [hmb]
        have h := congrArg (fun w : WithLp 2 (Fin 3 → Lp ℂ 2 volume) => w.ofLp i)
          (lpVec3CEquiv.apply_symm_apply ((WithLp.equiv 2 _).symm fun j =>
            (physFourierₗᵢ 3).symm ((vec3CProjCLM j).compLp (momBandProjR3 ((memLp_sincHatR3 a₀ m b).toLp _)))))
        exact h
      have h2 := (vec3CProjCLM i).coeFn_compLp (bandProjR3 (sincModeR3 a₀ s (m, b)))
      rw [h1] at h2
      exact (Filter.EventuallyEq.symm h2).trans (hinv_coord i)
    filter_upwards [hcoord_band 0, hcoord_band 1, hcoord_band 2] with x h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  apply Lp.ext
  have hQmB : MeasurableSet (blockCube a₀ s) := measurableSet_openCube _ _
  filter_upwards [restrictLp_coeFn_ae hQmB (bandProjR3 (sincModeR3 a₀ s (m, b))),
    ae_restrict_of_ae hband_ae, kernelModeR3_coeFn_ae a₀ s m b] with x h1 h2 h3
  rw [h1, h2, h3]

private lemma norm_sq_sub_divFreeProjCube (c : Vec3) {s : ℝ} (hs : 0 < s)
    (f : VecFieldL2 (openCubeD c s)) :
    ‖f‖ ^ 2 - ‖divFreeProjCube c hs f‖ ^ 2 = ‖gradProjCube c hs f‖ ^ 2 := by
  have hpyth := pythagoras_helmholtzCube c hs f
  linarith

/-- **Gauge-projection trace defect on `ℝ³`**: for every integer `s ≥ 1` and corner `a₀`,
`gramTraceR3 a₀ s - projGramTraceR3 a₀ hs ≤ 84 * s²`. -/
lemma gramTraceR3_sub_projGramTraceR3_le (a₀ : Vec3) {s : ℕ} (hs : 1 ≤ s) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    gramTraceR3 a₀ s - projGramTraceR3 a₀ hs0 ≤ 84 * (s : ℝ) ^ 2 := by
  intro hs0
  have hgap_eq : gramTraceR3 a₀ s - projGramTraceR3 a₀ hs0 =
      ∑ p : BlockModeIdx s, ‖gradProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2)‖ ^ 2 := by
    have hG : gramTraceR3 a₀ s = ∑ p : BlockModeIdx s, ‖kernelModeR3 a₀ s p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold gramTraceR3
      refine Finset.sum_congr rfl fun m _ => ?_
      have hnb : ∀ b : Fin 3, ‖kernelModeR3 a₀ s m b‖ ^ 2 =
          ∫ x in blockCube a₀ s, ∑ i : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2 := fun b => by
        rw [lp_norm_sq_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [kernelModeR3_coeFn_ae a₀ s m b] with x hx
        rw [hx, norm_sq_vecC]
      simp_rw [hnb]
      have hint_b : ∀ b : Fin 3,
          IntegrableOn (fun x : Vec3 => ∑ i : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2)
            (blockCube a₀ s) volume := fun b =>
        ((continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_transverseKernelInt i b).comp (continuous_id.sub continuous_const)).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      rw [← integral_finsetSum Finset.univ fun b _ => hint_b b]
      refine setIntegral_congr_fun (measurableSet_openCube _ _) fun x _ => ?_
      unfold transverseKernelHSSq
      exact Finset.sum_comm
    have hP : projGramTraceR3 a₀ hs0 =
        ∑ p : BlockModeIdx s, ‖divFreeProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; rfl
    rw [hG, hP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ =>
      norm_sq_sub_divFreeProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2)
  rw [hgap_eq]
  obtain ⟨ιQ, ⟨bQ⟩⟩ := exists_hilbertBasis ℂ (VecFieldL2 (openCubeD (blockCenter a₀ s) (s : ℝ)))
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ (Lp Vec3C 2 (volume : Measure Vec3))
  let hQm := measurableSet_openCubeD (blockCenter a₀ s) (s : ℝ)
  let T : Lp Vec3C 2 volume →L[ℂ] VecFieldL2 (openCubeD (blockCenter a₀ s) (s : ℝ)) :=
    (gradProjCube (blockCenter a₀ s) hs0).comp
      ((restrictLp Vec3C (openCubeD (blockCenter a₀ s) (s : ℝ)) hQm).comp bandProjR3)
  have hT_adj : T.adjoint =
      bandProjR3.comp ((extZeroLp Vec3C (openCubeD (blockCenter a₀ s) (s : ℝ)) hQm).comp
        (gradProjCube (blockCenter a₀ s) hs0)) := by
    simp only [T, ContinuousLinearMap.adjoint_comp, bandProjR3_adjoint, restrictLp_adjoint,
      gradProjCube_adjoint, ContinuousLinearMap.comp_assoc]
  have hT_apply : ∀ p : BlockModeIdx s,
      T (sincModeR3 a₀ s p) = gradProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2) := fun p => by
    change gradProjCube (blockCenter a₀ s) hs0
      (restrictLp Vec3C (blockCube a₀ s) hQm (bandProjR3 (sincModeR3 a₀ s p))) = _
    rw [restrictLp_bandProjR3_sincModeR3]
  have henn : ENNReal.ofReal (∑ p : BlockModeIdx s,
        ‖gradProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2)‖ ^ 2)
      ≤ ENNReal.ofReal (84 * (s : ℝ) ^ 2) := by
    calc ENNReal.ofReal (∑ p : BlockModeIdx s,
            ‖gradProjCube (blockCenter a₀ s) hs0 (kernelModeR3 a₀ s p.1 p.2)‖ ^ 2)
        = ∑ p : BlockModeIdx s, ENNReal.ofReal (‖T (sincModeR3 a₀ s p)‖ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
            exact Finset.sum_congr rfl fun p _ => by rw [hT_apply p]
      _ = ∑' p : BlockModeIdx s, ENNReal.ofReal (‖T (sincModeR3 a₀ s p)‖ ^ 2) := (tsum_fintype _).symm
      _ ≤ ∑' i : ιQ, ENNReal.ofReal (‖T.adjoint (bQ i)‖ ^ 2) :=
            tsum_norm_apply_orthonormal_le_opTrace (orthonormal_sincModeR3 a₀ s) bQ T
      _ ≤ ENNReal.ofReal (min ((π / 3) * (s : ℝ) ^ 3) (14 * (6 * (s : ℝ) ^ 2))) := by
            rw [hT_adj]
            exact (paperI_corollary_6_7_a_nat (blockCenter a₀ s) hs bQ b).1
      _ ≤ ENNReal.ofReal (84 * (s : ℝ) ^ 2) :=
            ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans_eq (by ring))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 henn

/-- **Corollary 6.7(c) (`cor:hardy`(c)) on `ℝ³` (`C₀ = 800`)**:
for every integer `s ≥ 1` and every corner `a₀ : Vec3`,
`hardyGapR3 a₀ hs ≥ max 0 (1 - 800 * log(2 + s) / s) * ((π / 3) * s³)`. -/
theorem paperI_corollary_6_7_c_R3 (a₀ : Vec3) {s : ℕ} (hs : 1 ≤ s) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    max 0 (1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) ≤
      hardyGapR3 a₀ hs0 := by
  intro hs0
  have hpi := pi_pos
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rcases le_total (1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ)) 0 with hneg | hpos
  · rw [max_eq_left hneg, zero_mul]
    exact le_max_left _ _
  · rw [max_eq_right hpos]
    refine le_trans ?_ (le_max_right 0 (projGramTraceR3 a₀ hs0 - 2))
    have h6b := (paperI_lemma_6_6_b_R3 a₀ s).2
    have h6c := paperI_lemma_6_6_c (blockCenter a₀ s) hs0
    have hdef := gramTraceR3_sub_projGramTraceR3_le a₀ hs
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + (s : ℝ)) :=
      hlog3.le.trans (Real.log_le_log (by norm_num) (by linarith))
    have hlog_le : Real.log (1 + (s : ℝ) / 2) ≤ Real.log (2 + (s : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
    have hcoeff : 216 * π + 86 ≤ 800 * (π / 3) := by linarith
    have hs2_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
    have herr : 216 * π * (s : ℝ) ^ 2 * Real.log (1 + (s : ℝ) / 2) + 84 * (s : ℝ) ^ 2 + 2 ≤
        800 * (π / 3) * (s : ℝ) ^ 2 * Real.log (2 + (s : ℝ)) := by
      have h1 : 216 * π * (s : ℝ) ^ 2 * Real.log (1 + (s : ℝ) / 2) ≤
          216 * π * (s : ℝ) ^ 2 * Real.log (2 + (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : 84 * (s : ℝ) ^ 2 + 2 ≤ 86 * (s : ℝ) ^ 2 * Real.log (2 + (s : ℝ)) := by
        have ha : 84 * (s : ℝ) ^ 2 + 2 ≤ 86 * (s : ℝ) ^ 2 := by linarith
        have hb : 86 * (s : ℝ) ^ 2 ≤ 86 * (s : ℝ) ^ 2 * Real.log (2 + (s : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hlog_ge1
        linarith
      have h3 : (216 * π + 86) * ((s : ℝ) ^ 2 * Real.log (2 + (s : ℝ))) ≤
          800 * (π / 3) * ((s : ℝ) ^ 2 * Real.log (2 + (s : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith
    have hrew : (1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) =
        (π / 3) * (s : ℝ) ^ 3 - 800 * (π / 3) * (s : ℝ) ^ 2 * Real.log (2 + (s : ℝ)) := by
      field_simp [hs0.ne']
    rw [hrew]
    linarith

private lemma coeFn_eqRec_vecFieldL2 {Q₁ Q₂ : Set Vec3} (hQ : Q₁ = Q₂)
    (f : VecFieldL2 Q₁) (g : Vec3 → Vec3C)
    (hf : (f : Vec3 → Vec3C) =ᵐ[volume.restrict Q₁] g) :
    ((hQ ▸ f : VecFieldL2 Q₂) : Vec3 → Vec3C) =ᵐ[volume.restrict Q₂] g := by
  subst hQ; exact hf

/-- **Translation invariance of `projGramTraceTorus` and `hardyGapTorus`** for every corner `a₀ : Vec3`. -/
lemma projGramTraceTorus_eq_zero_corner (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    projGramTraceTorus L a₀ s hs = projGramTraceTorus L 0 s hs := by
  unfold projGramTraceTorus
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
  have hc0 : blockCenter (0 : Vec3) s = originCubeCenter (s : ℝ) := by
    ext i; simp [blockCenter, originCubeCenter]
  have hshift_eq : blockCenter a₀ s - originCubeCenter (s : ℝ) = a₀ := by
    ext i; simp [blockCenter, originCubeCenter]
  have hQ0 : openCubeD (blockCenter (0 : Vec3) s) (s : ℝ) = openOriginCube (s : ℝ) := by
    rw [hc0, openCubeD_originCubeCenter]
  let f0 : VecFieldL2 (openOriginCube (s : ℝ)) := hQ0 ▸ (torusKernelModeL2 L 0 s m b : VecFieldL2 (openCubeD (blockCenter 0 s) (s : ℝ)))
  let gmode : VecFieldL2 (openCube (blockCenter a₀ s) (s : ℝ)) := torusKernelModeL2 L a₀ s m b
  have htr_mode : translateCubeLp (blockCenter a₀ s) (s : ℝ) f0 = gmode := by
    apply Lp.ext
    have hf0_ae : ((f0 : VecFieldL2 (openOriginCube (s : ℝ))) : Vec3 → Vec3C)
        =ᵐ[volume.restrict (openOriginCube (s : ℝ))] fun x =>
          WithLp.toLp 2 fun i : Fin 3 => torusTransverseKernel L (x - blockSincPt 0 m) i b :=
      coeFn_eqRec_vecFieldL2 hQ0 (torusKernelModeL2 L 0 s m b) _ (torusKernelModeL2_coeFn_ae L 0 s m b)
    have hmp : MeasurePreserving (fun x : Vec3 => x - (blockCenter a₀ s - originCubeCenter (s : ℝ)))
        (volume.restrict (openCube (blockCenter a₀ s) (s : ℝ))) (volume.restrict (openOriginCube (s : ℝ))) := by
      rw [← preimage_sub_openOriginCube (blockCenter a₀ s) (s : ℝ)]
      exact (measurePreserving_sub_right (volume : Measure Vec3) _).restrict_preimage (measurableSet_openBox _ _)
    have hmode_ae : (gmode : Vec3 → Vec3C)
        =ᵐ[volume.restrict (openCube (blockCenter a₀ s) (s : ℝ))] fun x =>
          WithLp.toLp 2 fun i : Fin 3 => torusTransverseKernel L (x - blockSincPt a₀ m) i b :=
      torusKernelModeL2_coeFn_ae L a₀ s m b
    filter_upwards [translateCubeLp_coeFn_ae (blockCenter a₀ s) (s : ℝ) f0,
      hmp.quasiMeasurePreserving.ae hf0_ae, hmode_ae] with x h1 h2 h3
    rw [h1, h2, h3, hshift_eq]
    ext i
    have hsub : x - a₀ - blockSincPt 0 m = x - blockSincPt a₀ m := by
      ext r; simp [blockSincPt]; ring
    simp [hsub]
  have htr_div : divFreeProjCube (blockCenter a₀ s) hs (torusKernelModeL2 L a₀ s m b) =
      translateCubeLp (blockCenter a₀ s) (s : ℝ)
        (((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs) f0) := by
    change divFreeProjCube (blockCenter a₀ s) hs gmode = _
    rw [← htr_mode]
    exact translateCubeLp_divFreeProjCube (blockCenter a₀ s) hs f0
  have hnorm_eq : ‖divFreeProjCube (blockCenter a₀ s) hs (torusKernelModeL2 L a₀ s m b)‖ =
      ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs) f0‖ := by
    rw [htr_div]
    exact (translateCubeLp (blockCenter a₀ s) (s : ℝ)).norm_map _
  rw [hnorm_eq]
  congr 1
  dsimp only [f0]
  have hrec : ∀ (Q₁ Q₂ : Set Vec3) (hQ : Q₁ = Q₂) (P : VecFieldL2 Q₁ →L[ℂ] VecFieldL2 Q₁) (u : VecFieldL2 Q₁),
      ‖(hQ ▸ P : VecFieldL2 Q₂ →L[ℂ] VecFieldL2 Q₂) (hQ ▸ u)‖ = ‖P u‖ := fun Q₁ Q₂ hQ P u => by
    subst hQ; rfl
  have hpair : ∀ (c : Vec3) (hc : c = originCubeCenter (s : ℝ))
      (hQ : openCubeD c (s : ℝ) = openOriginCube (s : ℝ))
      (u : VecFieldL2 (openCubeD c (s : ℝ))),
      ‖((openCubeD_originCubeCenter (s : ℝ)) ▸ divFreeProjCube (originCubeCenter (s : ℝ)) hs) (hQ ▸ u)‖ =
        ‖divFreeProjCube c hs u‖ := fun c hc hQ u => by
    subst hc
    exact hrec _ _ (openCubeD_originCubeCenter (s : ℝ)) (divFreeProjCube (originCubeCenter (s : ℝ)) hs) u
  exact hpair (blockCenter 0 s) hc0 hQ0 (torusKernelModeL2 L 0 s m b)

lemma hardyGapTorus_eq_zero_corner (L : ℕ) (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    hardyGapTorus L a₀ s hs = hardyGapTorus L 0 s hs := by
  unfold hardyGapTorus; rw [projGramTraceTorus_eq_zero_corner]

/-- Pointwise `L → ∞` `L²`-convergence of each torus kernel mode to the `ℝ³` kernel mode. -/
lemma tendsto_torusKernelModeL2 (a₀ : Vec3) (s : ℕ) (m : Fin 3 → Fin s) (b : Fin 3) :
    Tendsto (fun L : ℕ => torusKernelModeL2 L a₀ s m b) atTop (nhds (kernelModeR3 a₀ s m b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  suffices hsq : Tendsto (fun L : ℕ => ‖torusKernelModeL2 L a₀ s m b - kernelModeR3 a₀ s m b‖ ^ 2)
      atTop (nhds 0) by
    have hrt := hsq.sqrt
    simp only [Real.sqrt_zero] at hrt
    exact hrt.congr fun L => Real.sqrt_sq (norm_nonneg _)
  rw [← tendsto_add_atTop_iff_nat 4]
  have hrew : ∀ n : ℕ, ‖torusKernelModeL2 (n + 4) a₀ s m b - kernelModeR3 a₀ s m b‖ ^ 2 =
      ∫ x in blockCube a₀ s, ∑ i : Fin 3,
        ‖torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b -
          transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2 := fun n => by
    rw [lp_norm_sq_eq_integral']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (torusKernelModeL2 (n + 4) a₀ s m b) (kernelModeR3 a₀ s m b),
      torusKernelModeL2_coeFn_ae (n + 4) a₀ s m b, kernelModeR3_coeFn_ae a₀ s m b] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, norm_sq_vecC]; rfl
  simp_rw [hrew]
  have h0 : ∫ _x in blockCube a₀ s, (0 : ℝ) = 0 := by simp
  rw [← h0]
  have hbound_int : Integrable (fun _ : Vec3 => 3 * (π / 2 + 3) ^ 2) (volume.restrict (blockCube a₀ s)) :=
    integrableOn_const (hs := (volume_openCube_lt_top _ _).ne)
  refine tendsto_integral_of_dominated_convergence (fun _ => 3 * (π / 2 + 3) ^ 2)
    (fun n => (continuous_finsetSum Finset.univ fun i _ =>
      (((continuous_torusTransverseKernel (n + 4) i b).comp (continuous_id.sub continuous_const)).sub
        ((continuous_transverseKernelInt i b).comp (continuous_id.sub continuous_const))).norm.pow 2).aestronglyMeasurable)
    hbound_int (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i : Fin 3, ‖torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b -
            transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2
        ≤ ∑ _i : Fin 3, (π / 2 + 3) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : ‖torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b‖ ≤ π / 2 :=
            norm_torusTransverseKernel_le (by omega) _ _ _
          have h2 : ‖transverseKernelInt (x - blockSincPt a₀ m) i b‖ ≤ 3 := by
            have hhs := transverseKernel_hs_le_three (x - blockSincPt a₀ m)
            have hle1 : (1 + ‖x - blockSincPt a₀ m‖)⁻¹ ≤ 1 :=
              (inv_le_one₀ (by positivity)).2 (by linarith [norm_nonneg (x - blockSincPt a₀ m)])
            have hsq_hs : ∑ r : Fin 3, ∑ c : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) r c‖ ^ 2 ≤ 9 := by
              have h1' : (1 + ‖x - blockSincPt a₀ m‖)⁻¹ ^ 2 ≤ 1 := by
                nlinarith [inv_nonneg.2 (by positivity : 0 ≤ 1 + ‖x - blockSincPt a₀ m‖)]
              have hrt3 : Real.sqrt (∑ r : Fin 3, ∑ c : Fin 3,
                  ‖transverseKernelInt (x - blockSincPt a₀ m) r c‖ ^ 2) ≤ 3 :=
                hhs.trans (by nlinarith)
              have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt3 2
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
            have hsingle : ‖transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2 ≤ 9 := by
              have ha : ‖transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2 ≤
                  ∑ c : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) i c‖ ^ 2 :=
                Finset.single_le_sum (f := fun c : Fin 3 => ‖transverseKernelInt (x - blockSincPt a₀ m) i c‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
              have hb : ∑ c : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) i c‖ ^ 2 ≤
                  ∑ r : Fin 3, ∑ c : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) r c‖ ^ 2 :=
                Finset.single_le_sum
                  (f := fun r : Fin 3 => ∑ c : Fin 3, ‖transverseKernelInt (x - blockSincPt a₀ m) r c‖ ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
              linarith
            nlinarith [norm_nonneg (transverseKernelInt (x - blockSincPt a₀ m) i b)]
          have htri : ‖torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b -
              transverseKernelInt (x - blockSincPt a₀ m) i b‖ ≤ π / 2 + 3 :=
            (norm_sub_le _ _).trans (add_le_add h1 h2)
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 3 * (π / 2 + 3) ^ 2 := by simp
  · have hterm : ∀ i : Fin 3,
        Tendsto (fun n : ℕ => ‖torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b -
          transverseKernelInt (x - blockSincPt a₀ m) i b‖ ^ 2) atTop (nhds 0) := fun i => by
      have hconv : Tendsto (fun n : ℕ => torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b)
          atTop (nhds (transverseKernelInt (x - blockSincPt a₀ m) i b)) :=
        (tendsto_torusTransverseKernel (x - blockSincPt a₀ m) i b).comp (tendsto_add_atTop_nat 4)
      have hsub : Tendsto (fun n : ℕ => torusTransverseKernel (n + 4) (x - blockSincPt a₀ m) i b -
          transverseKernelInt (x - blockSincPt a₀ m) i b) atTop (nhds 0) := by
        simpa using hconv.sub (tendsto_const_nhds (x := transverseKernelInt (x - blockSincPt a₀ m) i b))
      simpa using hsub.norm.pow 2
    simpa using tendsto_finsetSum Finset.univ fun i _ => hterm i

/-- **Convergence of projected Gram trace and Hardy gap as `L → ∞`**:
`projGramTraceTorus L a₀ s hs → projGramTraceR3 a₀ hs` and `hardyGapTorus L a₀ s hs → hardyGapR3 a₀ hs`. -/
theorem tendsto_hardyGapTorus (a₀ : Vec3) (s : ℕ) (hs : 0 < (s : ℝ)) :
    Tendsto (fun L : ℕ => projGramTraceTorus L a₀ s hs) atTop (nhds (projGramTraceR3 a₀ hs)) ∧
    Tendsto (fun L : ℕ => hardyGapTorus L a₀ s hs) atTop (nhds (hardyGapR3 a₀ hs)) := by
  have htr : Tendsto (fun L : ℕ => projGramTraceTorus L a₀ s hs) atTop (nhds (projGramTraceR3 a₀ hs)) := by
    unfold projGramTraceTorus projGramTraceR3
    refine tendsto_finsetSum Finset.univ fun m _ => tendsto_finsetSum Finset.univ fun b _ => ?_
    exact (((divFreeProjCube (blockCenter a₀ s) hs).continuous.tendsto _).comp
      (tendsto_torusKernelModeL2 a₀ s m b)).norm.pow 2
  have hgap : Tendsto (fun L : ℕ => hardyGapTorus L a₀ s hs) atTop (nhds (hardyGapR3 a₀ hs)) := by
    unfold hardyGapTorus hardyGapR3
    exact tendsto_const_nhds.max (htr.sub tendsto_const_nhds)
  exact ⟨htr, hgap⟩

/-- Existence of a translation-independent threshold `L_G(s) ≥ 4` for `C = 801`. -/
private lemma exists_gramThresholdL (s : ℕ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L → ∀ (hs : 1 ≤ s),
      let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
      max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) ≤
        hardyGapTorus L 0 s hs0 := by
  by_cases hs : 1 ≤ s
  · have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    have hpi := pi_pos
    by_cases hneg : 1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) ≤ 0
    · refine ⟨4, le_rfl, fun _ _ => ?_⟩
      rw [max_eq_left hneg, zero_mul]
      exact hardyGapTorus_nonneg _ 0 s hs0
    · push Not at hneg
      have hlog_pos : 0 < Real.log (2 + (s : ℝ)) := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        exact Real.log_pos (by linarith)
      have hlt : max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) <
          hardyGapR3 0 hs0 := by
        rw [max_eq_right hneg.le]
        have hstep : (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) <
            (1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) := by
          have h1 : 1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ) <
              1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ) := by
            have hq : 0 < Real.log (2 + (s : ℝ)) / (s : ℝ) := div_pos hlog_pos hs0
            rw [mul_div_assoc, mul_div_assoc]; linarith
          exact mul_lt_mul_of_pos_right h1 (by positivity)
        have hR3 := paperI_corollary_6_7_c_R3 0 hs
        have hpos800 : 0 ≤ 1 - 800 * Real.log (2 + (s : ℝ)) / (s : ℝ) := by
          have hq : 0 < Real.log (2 + (s : ℝ)) / (s : ℝ) := div_pos hlog_pos hs0
          rw [mul_div_assoc] at hneg ⊢; linarith
        rw [max_eq_right hpos800] at hR3
        exact lt_of_lt_of_le hstep hR3
      have hev := ((tendsto_hardyGapTorus 0 s hs0).2.eventually (Ioi_mem_nhds hlt))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨L₁, hL₁⟩
      refine ⟨max 4 L₁, le_max_left _ _, fun hL _ => (hL₁ _ ((le_max_right 4 L₁).trans hL)).le⟩
  · refine ⟨4, le_rfl, fun _ hs' => (hs hs').elim⟩

/-- Translation-independent torus threshold `L_G(s) ≥ 4` of Corollary 6.7(c). -/
def gramThresholdL (s : ℕ) : ℕ :=
  Classical.choose (exists_gramThresholdL s)

lemma four_le_gramThresholdL (s : ℕ) : 4 ≤ gramThresholdL s :=
  (Classical.choose_spec (exists_gramThresholdL s)).1

/-- **Corollary 6.7(c) (`cor:hardy`(c)) on `𝕋_L` (`C = 801 > 800 = C₀`)**:
for every integer `s ≥ 1`, every corner `a₀ : Vec3`, and every `L ≥ gramThresholdL s`:
1. `hardyGapTorus L a₀ s hs ≥ max 0 (1 - 801 * log(2 + s) / s) * ((π / 3) * s³)`,
2. when `s ≤ L`, `hardyGapTorus L a₀ s hs ≤ π * s³`. -/
theorem paperI_corollary_6_7_c_torus (a₀ : Vec3) {s L : ℕ} (hs : 1 ≤ s)
    (hL : gramThresholdL s ≤ L) :
    let hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
    max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) ≤
      hardyGapTorus L a₀ s hs0 ∧
    (s ≤ L → hardyGapTorus L a₀ s hs0 ≤ π * (s : ℝ) ^ 3) := by
  intro hs0
  have hlo : max 0 (1 - 801 * Real.log (2 + (s : ℝ)) / (s : ℝ)) * ((π / 3) * (s : ℝ) ^ 3) ≤
      hardyGapTorus L a₀ s hs0 := by
    rw [hardyGapTorus_eq_zero_corner]
    exact (Classical.choose_spec (exists_gramThresholdL s)).2 hL hs
  have hhi : s ≤ L → hardyGapTorus L a₀ s hs0 ≤ π * (s : ℝ) ^ 3 := fun hsL => by
    have hL4 : 4 ≤ L := (four_le_gramThresholdL s).trans hL
    have hLpos : 0 < L := by omega
    have hup := paperI_corollary_6_7_b_upper hLpos hs0 hsL a₀
    have hrho := (rhoMTorus_lt_pi hL4).le
    calc hardyGapTorus L a₀ s hs0
        ≤ rhoMTorus L * (s : ℝ) ^ 3 := hup.1.trans (hup.2.1.trans hup.2.2)
      _ ≤ π * (s : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hrho (by positivity)
  exact ⟨hlo, hhi⟩

end QuantitativeHardyGap

end PauliFierzUV.PaperI
