import PauliFierzUV.PaperII.PartII.ExternalSubspace
import PauliFierzUV.PaperII.PartII.HardyLocalized
import PauliFierzUV.Foundations.Analysis.Sobolev.YukawaKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# External-Field Surgery Bounds (Paper II, Lemma 8.7, Theorem 8.8, and Corollary 8.9)

Proves the concrete analytic, kernel, matrix, and operator bounds for the external-field
surgery of Paper II (`arXiv:2610.34125`, Section 8 and Appendix E):

1. **Newton kernel operator bound (`‖1_ℰ ω⁻² 1_ℰ‖ ≤ (diam ℰ)² / 2`)**:
   - Exact pointwise domination `yukawaKernel 3 2 lam x ≤ 1 / (4 π ‖x‖)` (`x ≠ 0`, `lam > 0`),
     proved by exact change of variables `t = ‖x‖² / (4 u²)` and the Gaussian integral.
   - `L²` Fourier-multiplier bound `∫ ‖(vecPhysFourierₗᵢ φ) k‖² / (‖k‖² + lam) ≤ (D² / 2) ‖φ‖²`
     for every `lam > 0` via `physFourierInt_yukawaKernel`, Plancherel unitarity, and Schur's test.
   - Monotone Convergence as `lam ↓ 0` yielding both integrability and
     `∫ ‖(vecPhysFourierₗᵢ φ) k‖² / ‖k‖² ≤ (D² / 2) ‖φ‖²`.
2. **External dispersion matrix and Schur complement (`ω_ee⁻² ≤ P_ext ω⁻² P_ext`)**:
   - Real symmetric positive definiteness of the external dispersion matrix
     `K_{mn} = Re ∫_{|k| < π} ‖k‖² ⟪v̂_m(k), v̂_n(k)⟫ dk` on `W_ext`.
   - Direct Hilbert-space Cauchy–Schwarz proof of `c ⬝ (K⁻¹ *ᵥ c) ≤ ∫_{|k| < π} ‖ĥ(k)‖² / ‖k‖²`
     and `½ c ⬝ (K^{-1/2} *ᵥ c) ≤ ½ ‖h‖ (∫_{|k| < π} ‖ĥ(k)‖² / ‖k‖²)^{1/2}`.
3. **Theorem 8.8 (`thm:gauge`) Parts (0) and (ii)(a)–(c) & Corollary 8.9 (`cor:far`)**:
   - Real-field invariance of `smoothBandOp`, `lerayProj`, and `externalOp`.
   - Real even convolution kernel `schwartzKernelS S w = (2π)⁻³ ∫_{|k| < π} S(‖k‖) cos ⟪k, w⟫ dk`,
     proof that `v_m = Š * f_m` a.e. (`thm:gauge(0)`), tail variance `σ_S(x) = ∫_ℰ |Š(x - z)|² dz`.
   - `thm_gauge_ii_a`: `∑_m ‖r_m(x)‖² ≤ (3 / t₀) σ_S(x)`.
   - `thm_gauge_ii_b`: `∑_l ½ ∫_{|k| < π} ‖ĥ_l(k)‖² / ‖k‖ ≤ (3 N_ℰ / (2 t₀²)) σ_S(x)`.
   - `thm_gauge_ii_c`: `c^{(r)} ≤ (3 c ᾱ D / (4 √2 t₀²)) sup_{x ∈ C_el} σ_S(x)`.
   - `cor_far_bounds`: generalized Corollary 8.9 for bounded measurable `ℰ` and `η ∈ (0, 1)`.
4. **Lemma 8.7 (`lem:trace`), second claim (Appendix E, Steps 1–2)**:
   - Elementary bathtub radial rearrangement inequality on `ℝ³` for decreasing nonnegative kernels,
     plus exact volume domination `vol(closedCube c L) ≤ vol(B(0, √3 L / 2))`.
   - Step 1: `∫_{|k| < π} ‖v̂(k)‖² / ‖k‖ ≤ (2 D / (π t₀²)) ‖v‖²` for `v ∈ W_ext` (and unconditional
     `4 D / (π t₀²)` without a volume hypothesis).
   - Step 2: seam covariance operator-norm bound `‖Γ_Σ‖ ≤ π / 2 + π D / t₀²` and vacuum trace
     bound `⟨T_Σ⟩_vac ≤ (π / 2 + π D / t₀²) (π / (3 t₀)) vol(ℰ)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal Matrix

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.Sobolev
open PauliFierzUV.Foundations.Fock

private lemma memLp_indicator_one_two {s : Set Vec3} (hs : MeasurableSet s) (hs_fin : volume s < ⊤) :
    MemLp (s.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
  have hm : AEStronglyMeasurable (s.indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
    aestronglyMeasurable_const.indicator hs
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have heq : (fun x : Vec3 => ‖s.indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
      s.indicator (fun _ : Vec3 => (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [heq, integrable_indicator_iff hs]
  exact integrableOn_const hs_fin.ne

private lemma rpow_neg_three_halves_mul :
    (2 * π) ^ (-(3 : ℝ) / 2) * (2 * π) ^ (-(3 : ℝ) / 2) = ((2 * π) ^ 3)⁻¹ := by
  rw [← Real.rpow_add Real.two_pi_pos]
  have h1 : -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = (-3 : ℝ) := by norm_num
  rw [h1, Real.rpow_neg Real.two_pi_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

private lemma vecPhysFourierₗᵢ_sum_smul_ae {M : ℕ} (v : Fin M → FieldL2C) (d : Fin M → ℝ) :
    (vecPhysFourierₗᵢ (∑ m : Fin M, (d m : ℂ) • v m) : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ∑ m : Fin M, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k := by
  rw [map_sum]
  have hrec : ∀ s : Finset (Fin M),
      ((∑ m ∈ s, vecPhysFourierₗᵢ ((d m : ℂ) • v m) : FieldL2C) : Vec3 → Vec3C) =ᵐ[volume]
        fun k => ∑ m ∈ s, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero Vec3C 2 volume] with k hk
      simp only [Finset.sum_empty]
      exact hk
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hsm : (vecPhysFourierₗᵢ ((d a : ℂ) • v a) : Vec3 → Vec3C) =ᵐ[volume]
          fun k => (d a : ℂ) • (vecPhysFourierₗᵢ (v a)) k := by
        rw [map_smul]; exact Lp.coeFn_smul (d a : ℂ) (vecPhysFourierₗᵢ (v a))
      filter_upwards [Lp.coeFn_add (vecPhysFourierₗᵢ ((d a : ℂ) • v a))
          (∑ m ∈ s, vecPhysFourierₗᵢ ((d m : ℂ) • v m)), hsm, ih] with k hk1 hk2 hk3
      simp only [Finset.sum_cons]
      rw [hk1, Pi.add_apply, hk2, hk3]
  exact hrec Finset.univ

/-! ### 1. Exact Newton Kernel Domination and `‖1_ℰ ω⁻² 1_ℰ‖ ≤ D² / 2` -/

/-- Exact one-dimensional Gaussian half-line integral `∫_{u > 0} exp(-u²) du = √π / 2`. -/
lemma integral_gaussian_Ioi_one :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) = Real.sqrt π / 2 := by
  have hint : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hfull : ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt π := by
    simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
  have heven : ∫ u in Set.Iic (0 : ℝ), Real.exp (-(u ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hset := hmp.setIntegral_image_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun u : ℝ => Real.exp (-(u ^ 2))) (Set.Ioi (0 : ℝ))
    have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
    have hIic_Iio : Set.Iic (0 : ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hdiff : Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) = {0} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff, not_lt]
          exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
        rw [hdiff]; exact measure_singleton 0
      · rw [Set.sdiff_eq_empty.2 Set.Iio_subset_Iic_self, measure_empty]
    rw [setIntegral_congr_set hIic_Iio, ← himg, hset]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp
  have hsplit : (∫ u in Set.Iic (0 : ℝ), Real.exp (-(u ^ 2))) +
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2))) = ∫ u : ℝ, Real.exp (-(u ^ 2)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  linarith

/-- Exact improper integral of the 3D heat kernel with `c = 2`:
`∫_{t > 0} heatKernel 3 2 t x dt = 1 / (4 π ‖x‖)` for every `x ≠ 0`. -/
lemma integral_heatKernel_three_two {x : Vec3} (hx : x ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), heatKernel 3 2 t x = 1 / (4 * π * ‖x‖) := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.2 hx
  let g : ℝ → ℝ := fun u => r ^ 2 / (4 * u ^ 2)
  let g' : ℝ → ℝ := fun u => -(r ^ 2 / (2 * u ^ 3))
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, g]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht
      refine ⟨r / (2 * Real.sqrt t), by positivity, ?_⟩
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      field_simp [ht.ne', (Real.sqrt_pos.2 ht).ne']
      rw [hst]; ring
  have hg_inj : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only [g] at heq
    have h1 : 0 < u₁ := hu₁
    have h2 : 0 < u₂ := hu₂
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by
      have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
      have h41 : 4 * u₁ ^ 2 ≠ 0 := by positivity
      have h42 : 4 * u₂ ^ 2 ≠ 0 := by positivity
      have hcross : r ^ 2 * (4 * u₂ ^ 2) = r ^ 2 * (4 * u₁ ^ 2) := by
        rw [div_eq_div_iff h41 h42] at heq; linarith
      nlinarith [sq_pos_of_pos hr]
    nlinarith
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Set.Ioi (0 : ℝ)) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hd1 : HasDerivAt (fun s : ℝ => (4 : ℝ) * s ^ 2) (4 * (2 * u)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (4 : ℝ))
    have hd2 : HasDerivAt (fun s : ℝ => r ^ 2 / (4 * s ^ 2))
        ((0 * (4 * u ^ 2) - r ^ 2 * (4 * (2 * u))) / (4 * u ^ 2) ^ 2) u :=
      (hasDerivAt_const u (r ^ 2)).div hd1 (by positivity)
    have hval : (0 * (4 * u ^ 2) - r ^ 2 * (4 * (2 * u))) / (4 * u ^ 2) ^ 2 = g' u := by
      dsimp only [g']
      field_simp [hu_pos.ne']
      ring
    rw [hval] at hd2
    exact hd2.hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hg_deriv hg_inj (fun t => heatKernel 3 2 t x)
  rw [hg_img] at hchg
  rw [hchg]
  have hsimp : ∀ u ∈ Set.Ioi (0 : ℝ),
      |g' u| • heatKernel 3 2 (g u) x = (1 / (2 * π * Real.sqrt π * r)) * Real.exp (-(u ^ 2)) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have habs : |g' u| = r ^ 2 / (2 * u ^ 3) := by
      dsimp only [g']
      rw [abs_neg, abs_of_pos (by positivity)]
    have h2pi2g : 2 * π * 2 * g u = π * r ^ 2 / u ^ 2 := by
      dsimp only [g]; field_simp [hu_pos.ne']; ring
    have hexp_arg : -‖x‖ ^ 2 / (2 * 2 * g u) = -(u ^ 2) := by
      dsimp only [g, r]; field_simp [hr.ne', hu_pos.ne']; ring
    have hrpow : (π * r ^ 2 / u ^ 2) ^ (-(3 : ℝ) / 2) = u ^ 3 / (π * Real.sqrt π * r ^ 3) := by
      have hbase_pos : 0 < π * r ^ 2 / u ^ 2 := by positivity
      have hrew : π * r ^ 2 / u ^ 2 = (Real.sqrt π * r / u) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      have hsq_pos : 0 < Real.sqrt π * r / u := by positivity
      rw [hrew, ← Real.rpow_natCast (Real.sqrt π * r / u) 2,
        ← Real.rpow_mul hsq_pos.le]
      have hexp : (2 : ℕ) * (-(3 : ℝ) / 2) = (-3 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hsq_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, mul_pow, inv_div]
      have hsq3 : (Real.sqrt π) ^ 3 = π * Real.sqrt π := by
        rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
      rw [hsq3]
    rw [smul_eq_mul, habs]
    unfold heatKernel
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, h2pi2g, hexp_arg, hrpow]
    have hsqrt_pi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hu_pos.ne', hr.ne', Real.pi_pos.ne', hsqrt_pi_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi hsimp, integral_const_mul, integral_gaussian_Ioi_one]
  have hsqrt_pi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hr.ne', Real.pi_pos.ne', hsqrt_pi_ne]
  ring

/-- Pointwise domination of the 3D Yukawa kernel (`c = 2`, `lam > 0`) by the Newton kernel
`1 / (4 π ‖x‖)` for every `x ≠ 0`. -/
lemma yukawaKernel_three_two_le_newton {lam : ℝ} (hlam : 0 < lam) {x : Vec3} (hx : x ≠ 0) :
    yukawaKernel 3 2 lam x ≤ 1 / (4 * π * ‖x‖) := by
  have hint_heat : IntegrableOn (fun t : ℝ => heatKernel 3 2 t x) (Set.Ioi (0 : ℝ)) volume := by
    have hval := integral_heatKernel_three_two hx
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < 1 / (4 * π * ‖x‖) := by
      have : 0 < ‖x‖ := norm_pos_iff.2 hx; positivity
    linarith
  have hmeas_y : AEStronglyMeasurable (fun t : ℝ => Real.exp (-lam * t) * heatKernel 3 2 t x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul ?_
    exact hint_heat.aestronglyMeasurable
  have hint_y : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * heatKernel 3 2 t x)
      (Set.Ioi (0 : ℝ)) volume := by
    refine hint_heat.mono' hmeas_y ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg two_pos ht_pos x))]
    calc Real.exp (-lam * t) * heatKernel 3 2 t x
        ≤ 1 * heatKernel 3 2 t x :=
          mul_le_mul_of_nonneg_right hexp_le (heatKernel_nonneg two_pos ht_pos x)
      _ = heatKernel 3 2 t x := one_mul _
  unfold yukawaKernel
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * heatKernel 3 2 t x
      ≤ ∫ t in Set.Ioi (0 : ℝ), heatKernel 3 2 t x := by
        refine setIntegral_mono_on hint_y hint_heat measurableSet_Ioi fun t ht => ?_
        have ht_pos : 0 < t := ht
        have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        calc Real.exp (-lam * t) * heatKernel 3 2 t x
            ≤ 1 * heatKernel 3 2 t x :=
              mul_le_mul_of_nonneg_right hexp_le (heatKernel_nonneg two_pos ht_pos x)
          _ = heatKernel 3 2 t x := one_mul _
    _ = 1 / (4 * π * ‖x‖) := integral_heatKernel_three_two hx

/-- Exact 3D ball integral of the Newton kernel: `∫_{‖w‖ < D} (4 π ‖w‖)⁻¹ dw = D² / 2`. -/
lemma integral_ball_newton {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) D, 1 / (4 * π * ‖w‖) = D ^ 2 / 2 := by
  have hrew : (fun w : Vec3 => 1 / (4 * π * ‖w‖)) = fun w => (1 / (4 * π)) * (1 / ‖w‖) := by
    ext w; ring
  rw [hrew, integral_const_mul, integral_ball_inv_norm hD]
  field_simp [Real.pi_pos.ne']
  ring

/-- Convolution of two `L¹` functions on `Vec3` is in `L¹` and its physics Fourier integral is
the product of their physics Fourier integrals. -/
lemma physFourierInt_conv_L1 {K f : Vec3 → ℂ} (hK : Integrable K volume) (hf : Integrable f volume) :
    Integrable (fun x : Vec3 => ∫ y : Vec3, K (x - y) * f y) volume ∧
    ∀ k : Vec3, physFourierInt (fun x : Vec3 => ∫ y : Vec3, K (x - y) * f y) k =
      physFourierInt K k * physFourierInt f k := by
  have hprod : Integrable (fun p : Vec3 × Vec3 => K (p.1 - p.2) * f p.2) (volume.prod volume) := by
    have hbase : Integrable (fun p : Vec3 × Vec3 => K p.1 * f p.2) (volume.prod volume) :=
      hK.mul_prod hf
    -- Shear `(x, y) ↦ (x - y, y)` is measure-preserving on `Vec3 × Vec3`.
    have hmp : MeasurePreserving (fun p : Vec3 × Vec3 => (p.1 - p.2, p.2))
        ((volume : Measure Vec3).prod (volume : Measure Vec3))
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
      have h1 := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3)
      refine ⟨(continuous_fst.sub continuous_snd).measurable.prodMk continuous_snd.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      have hmeas_f : Measurable (fun p : Vec3 × Vec3 => (p.1 - p.2, p.2)) :=
        (continuous_fst.sub continuous_snd).measurable.prodMk continuous_snd.measurable
      have hmeas_pre : MeasurableSet ((fun p : Vec3 × Vec3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) :=
        hmeas_f (hs.prod ht)
      rw [Measure.map_apply hmeas_f (hs.prod ht), Measure.prod_apply_symm hmeas_pre]
      have hslice : ∀ y : Vec3,
          volume ((fun x : Vec3 => (x, y)) ⁻¹' ((fun p : Vec3 × Vec3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ => volume s) y := fun y => by
        by_cases hy : y ∈ t
        · rw [Set.indicator_of_mem hy]
          have hpre : (fun x : Vec3 => (x, y)) ⁻¹' ((fun p : Vec3 × Vec3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) =
              (fun x : Vec3 => x - y) ⁻¹' s := by
            ext x; simp [hy]
          rw [hpre]
          exact (h1 y).measure_preimage hs.nullMeasurableSet
        · rw [Set.indicator_of_notMem hy]
          have hpre : (fun x : Vec3 => (x, y)) ⁻¹' ((fun p : Vec3 × Vec3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
            ext x; simp [hy]
          rw [hpre, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
    let shearHomeo : Vec3 × Vec3 ≃ₜ Vec3 × Vec3 :=
      { toFun := fun p => (p.1 - p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
    exact (hmp.integrable_comp_emb shearHomeo.measurableEmbedding).2 hbase
  have hconv_int : Integrable (fun x : Vec3 => ∫ y : Vec3, K (x - y) * f y) volume :=
    hprod.integral_prod_left
  refine ⟨hconv_int, fun k => ?_⟩
  unfold physFourierInt
  have hprod_k : Integrable (fun p : Vec3 × Vec3 =>
      Complex.exp (-Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) * (K (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
    refine hprod.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))).aestronglyMeasurable.mul
        hprod.aestronglyMeasurable
    · rw [norm_mul]
      have hexp : ‖Complex.exp (-Complex.I * (⟪k, p.1⟫_ℝ : ℂ))‖ = 1 := by
        have harg : -Complex.I * (⟪k, p.1⟫_ℝ : ℂ) = (((-⟪k, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
  have h1 : ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (∫ y : Vec3, K (x - y) * f y) =
      ∫ x : Vec3, ∫ y : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (K (x - y) * f y) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (integral_const_mul _ _).symm
  rw [h1, integral_integral_swap hprod_k]
  have hinner : ∀ y : Vec3,
      ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (K (x - y) * f y) =
      (∫ z : Vec3, Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * K z) *
        (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y) := fun y => by
    have hrew : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (K (x - y) * f y)) =
        fun x => (Complex.exp (-Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) * K (x - y)) *
          (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y) := by
      ext x
      have hexp : Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
          Complex.exp (-Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hlin : ⟪k, x - y⟫_ℝ + ⟪k, y⟫_ℝ = ⟪k, x⟫_ℝ := by
          rw [← inner_add_right, sub_add_cancel]
        rw [← mul_add, ← Complex.ofReal_add, hlin]
      rw [hexp]; ring
    rw [hrew, integral_mul_const]
    congr 1
    exact integral_sub_right_eq_self (fun z => Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * K z) y
  simp_rw [hinner]
  rw [integral_const_mul]

/-- Scalar regularized Yukawa quadratic-form bound: for `lam > 0` and `fc ∈ L²(ℰ; ℂ)`
supported in a bounded measurable set `ℰ` of diameter `≤ D`,
`∫ k, ‖(physFourierₗᵢ 3 fc) k‖² / (‖k‖² + lam) ≤ (D² / 2) ‖fc‖²`. -/
lemma yukawa_fourier_bound_scalar {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ ℰ, ∀ y ∈ ℰ, ‖x - y‖ ≤ D)
    {lam : ℝ} (hlam : 0 < lam)
    {fc : Lp ℂ 2 volume} (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → fc x = 0) :
    ∫ k : Vec3, ‖(physFourierₗᵢ 3 fc) k‖ ^ 2 / (‖k‖ ^ 2 + lam) ≤
      (D ^ 2 / 2) * ‖fc‖ ^ 2 := by
  have hfc_mem : MemLp (fc : Vec3 → ℂ) 2 volume := Lp.memLp fc
  have hfc_int : Integrable (fc : Vec3 → ℂ) volume := by
    have h1 : MemLp (ℰ.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
      memLp_indicator_one_two hℰ hℰ_fin
    refine (h1.integrable_mul hfc_mem.norm).mono' hfc_mem.aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    by_cases hm : x ∈ ℰ
    · simp [Set.indicator_of_mem hm]
    · simp [hx hm, Set.indicator_of_notMem hm]
  let K : Vec3 → ℂ := fun z => (yukawaKernel 3 2 lam z : ℂ)
  have hK_int : Integrable K volume :=
    Complex.ofRealCLM.integrable_comp (integrable_yukawaKernel two_pos hlam)
  let conv_fn : Vec3 → ℂ := fun x => ∫ y : Vec3, K (x - y) * fc y
  have hconv_L1_pf := physFourierInt_conv_L1 hK_int hfc_int
  have hconv_L2 : MemLp conv_fn 2 volume :=
    (yukawa_conv_memLp_and_norm_sq_le (d := 3) two_pos hlam hfc_mem).1
  let conv_lp : Lp ℂ 2 volume := hconv_L2.toLp conv_fn
  -- Fourier transform of `conv_lp` equals `(‖k‖² + lam)⁻¹ • (physFourierₗᵢ 3 fc) k` a.e.
  have hF_conv : (physFourierₗᵢ 3 conv_lp : Vec3 → ℂ) =ᵐ[volume]
      fun k => (((‖k‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ) * (physFourierₗᵢ 3 fc) k := by
    have h1 : (physFourierₗᵢ 3 conv_lp : Vec3 → ℂ) =ᵐ[volume]
        fun k => (((2 * π) ^ (-(3 : ℕ) / 2 : ℝ) : ℝ) : ℂ) * physFourierInt conv_fn k := by
      exact physFourierₗᵢ_eq_physFourierInt_ae (d := 3) hconv_L1_pf.1 hconv_L2
    have h2 : (physFourierₗᵢ 3 fc : Vec3 → ℂ) =ᵐ[volume]
        fun k => (((2 * π) ^ (-(3 : ℕ) / 2 : ℝ) : ℝ) : ℂ) * physFourierInt (fc : Vec3 → ℂ) k := by
      have h := physFourierₗᵢ_eq_physFourierInt_ae (d := 3) hfc_int hfc_mem
      rwa [Lp.toLp_coeFn] at h
    filter_upwards [h1, h2] with k hk1 hk2
    rw [hk1, hconv_L1_pf.2 k, physFourierInt_yukawaKernel two_pos hlam k, hk2]
    have hdiv : (2 : ℝ) / 2 * ‖k‖ ^ 2 + lam = ‖k‖ ^ 2 + lam := by ring
    rw [hdiv]
    ring
  -- Plancherel identity: `∫ ‖f̂(k)‖² / (‖k‖² + lam) = Re ⟪fc, conv_lp⟫_ℂ`.
  have hplanch : ((∫ k : Vec3, ‖(physFourierₗᵢ 3 fc) k‖ ^ 2 / (‖k‖ ^ 2 + lam) : ℝ) : ℂ) =
      ⟪fc, conv_lp⟫_ℂ := by
    rw [← (physFourierₗᵢ 3).inner_map_map fc conv_lp, L2.inner_def]
    have hof : ((∫ k : Vec3, ‖(physFourierₗᵢ 3 fc) k‖ ^ 2 / (‖k‖ ^ 2 + lam) : ℝ) : ℂ) =
        ∫ k : Vec3, ((‖(physFourierₗᵢ 3 fc) k‖ ^ 2 / (‖k‖ ^ 2 + lam) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hof]
    refine integral_congr_ae ?_
    filter_upwards [hF_conv] with k hk
    rw [hk, RCLike.inner_apply, mul_assoc, Complex.mul_conj', div_eq_mul_inv]
    push_cast; ring
  have hre_eq : ∫ k : Vec3, ‖(physFourierₗᵢ 3 fc) k‖ ^ 2 / (‖k‖ ^ 2 + lam) =
      (∫ y in ℰ, starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y').re := by
    have hre := congrArg Complex.re hplanch
    rw [Complex.ofReal_re] at hre
    rw [hre, L2.inner_def]
    congr 1
    have hind : (fun y : Vec3 => ⟪(fc : Vec3 → ℂ) y, (conv_lp : Vec3 → ℂ) y⟫_ℂ) =ᵐ[volume]
        ℰ.indicator (fun y => starRingEnd ℂ (fc y) *
          ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') := by
      filter_upwards [hsupp, hconv_L2.coeFn_toLp] with y hy hcy
      by_cases hm : y ∈ ℰ
      · rw [Set.indicator_of_mem hm, hcy, RCLike.inner_apply]
        have hinner_E : conv_fn y = ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y' := by
          dsimp only [conv_fn, K]
          have hind' : (fun y' : Vec3 => (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') =ᵐ[volume]
              ℰ.indicator (fun y' => (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') := by
            filter_upwards [hsupp] with y' hy'
            by_cases hm' : y' ∈ ℰ
            · rw [Set.indicator_of_mem hm']
            · rw [Set.indicator_of_notMem hm', hy' hm', mul_zero]
          rw [integral_congr_ae hind', integral_indicator hℰ]
        rw [hinner_E]; ring
      · rw [Set.indicator_of_notMem hm, hy hm, inner_zero_left]
    rw [integral_congr_ae hind, integral_indicator hℰ]
  -- Bound the kernel `yukawaKernel 3 2 lam (y - y') ≤ 1 / (4 π ‖y - y'‖)` and apply Schur's test.
  let μE := volume.restrict ℰ
  let Nker : Vec3 → ℝ := fun w => 1 / (4 * π * ‖w‖)
  have hNker_meas : Measurable Nker :=
    measurable_const.div (measurable_const.mul continuous_norm.measurable)
  have hNker_bound : ∀ y ∈ ℰ, ∫ y' in ℰ, Nker (y - y') ≤ D ^ 2 / 2 := fun y hy => by
    have hmp_sub : MeasurePreserving (fun y' : Vec3 => y - y') volume volume := by
      have hcomp := (MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (-y)).comp
        (Measure.measurePreserving_neg (volume : Measure Vec3))
      have hfun : ((fun w : Vec3 => w - -y) ∘ fun y' : Vec3 => -y') = fun y' => y - y' := by
        funext y'; simp only [Function.comp_apply, sub_neg_eq_add]; abel
      rwa [hfun] at hcomp
    have hemb : MeasurableEmbedding (fun y' : Vec3 => y - y') :=
      (Homeomorph.subLeft y).measurableEmbedding
    have hset := hmp_sub.setIntegral_image_emb hemb Nker ℰ
    rw [← hset]
    have hint_ball : IntegrableOn Nker (Metric.ball (0 : Vec3) D) volume := by
      have hval := integral_ball_newton hD
      by_contra hnot
      have h0 := integral_undef hnot
      rw [h0] at hval
      have hpos : 0 < D ^ 2 / 2 := by positivity
      linarith
    have hae_ball : Metric.closedBall (0 : Vec3) D =ᵐ[volume] Metric.ball (0 : Vec3) D :=
      MeasureTheory.ae_eq_set.2 ⟨
        by rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 D,
        by rw [Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall, measure_empty]⟩
    calc ∫ w in (fun y' : Vec3 => y - y') '' ℰ, Nker w
        ≤ ∫ w in Metric.closedBall (0 : Vec3) D, Nker w := by
          refine setIntegral_mono_set (hint_ball.congr_set_ae hae_ball)
            (ae_of_all _ fun w => by dsimp only [Nker]; positivity) ?_
          exact Eventually.of_forall (by
            rintro _ ⟨y', hy', rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hdiam y hy y' hy')
      _ = ∫ w in Metric.ball (0 : Vec3) D, Nker w := setIntegral_congr_set hae_ball
      _ = D ^ 2 / 2 := integral_ball_newton hD
  have hfc2_int : Integrable (fun y : Vec3 => ‖(fc : Vec3 → ℂ) y‖ ^ 2) μE :=
    hfc_mem.norm.integrable_sq.integrableOn
  have hsq1 : Integrable (fun p : Vec3 × Vec3 => ‖(fc : Vec3 → ℂ) p.1‖ ^ 2 * Nker (p.1 - p.2))
      (μE.prod μE) := by
    have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 => ‖(fc : Vec3 → ℂ) p.1‖ ^ 2 * Nker (p.1 - p.2))
        (μE.prod μE) :=
      hfc2_int.aestronglyMeasurable.comp_fst.mul
        (hNker_meas.comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff hm]
    constructor
    · filter_upwards [ae_restrict_mem hℰ] with y hy
      have hmp_sub : MeasurePreserving (fun y' : Vec3 => y - y') volume volume := by
        have hcomp := (MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (-y)).comp
          (Measure.measurePreserving_neg (volume : Measure Vec3))
        have hfun : ((fun w : Vec3 => w - -y) ∘ fun y' : Vec3 => -y') = fun y' => y - y' := by
          funext y'; simp only [Function.comp_apply, sub_neg_eq_add]; abel
        rwa [hfun] at hcomp
      have hemb : MeasurableEmbedding (fun y' : Vec3 => y - y') :=
        (Homeomorph.subLeft y).measurableEmbedding
      have hint_b : IntegrableOn Nker (Metric.ball (0 : Vec3) (D + 1)) volume := by
        have hval := integral_ball_newton (show 0 < D + 1 by linarith)
        by_contra hnot
        have h0 := integral_undef hnot
        rw [h0] at hval
        have hpos : 0 < (D + 1) ^ 2 / 2 := by positivity
        linarith
      have hpre := (hmp_sub.integrableOn_comp_preimage hemb).2 hint_b
      have hsub : ℰ ⊆ (fun y' : Vec3 => y - y') ⁻¹' Metric.ball (0 : Vec3) (D + 1) := fun y' hy' => by
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt (hdiam y hy y' hy') (by linarith)
      exact (hpre.mono_set hsub).const_mul _
    · refine (hfc2_int.const_mul (D ^ 2 / 2)).mono' hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem hℰ] with y hy
      have hnn : ∀ y', ‖‖(fc : Vec3 → ℂ) y‖ ^ 2 * Nker (y - y')‖ =
          ‖(fc : Vec3 → ℂ) y‖ ^ 2 * Nker (y - y') := fun _ =>
        Real.norm_of_nonneg (by dsimp only [Nker]; positivity)
      simp_rw [hnn, integral_const_mul]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by dsimp only [Nker]; positivity))]
      have := mul_le_mul_of_nonneg_left (hNker_bound y hy) (sq_nonneg ‖(fc : Vec3 → ℂ) y‖)
      linarith
  have hsq2 : Integrable (fun p : Vec3 × Vec3 => ‖(fc : Vec3 → ℂ) p.2‖ ^ 2 * Nker (p.1 - p.2))
      (μE.prod μE) := by
    have hswap := ((Measure.measurePreserving_swap (μ := μE) (ν := μE)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).2 hsq1
    refine hswap.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, Prod.swap, Nker, norm_sub_rev]
  have hprod_am : Integrable (fun p : Vec3 × Vec3 => ‖(fc : Vec3 → ℂ) p.1‖ * ‖(fc : Vec3 → ℂ) p.2‖ * Nker (p.1 - p.2))
      (μE.prod μE) := by
    refine ((hsq1.add hsq2).div_const 2).mono'
      ((hfc_int.integrableOn.norm.aestronglyMeasurable.comp_fst.mul
        hfc_int.integrableOn.norm.aestronglyMeasurable.comp_snd).mul
        (hNker_meas.comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (by dsimp only [Nker]; positivity)]
    simp only [Pi.add_apply]
    have ham : ‖(fc : Vec3 → ℂ) p.1‖ * ‖(fc : Vec3 → ℂ) p.2‖ ≤
        (‖(fc : Vec3 → ℂ) p.1‖ ^ 2 + ‖(fc : Vec3 → ℂ) p.2‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖(fc : Vec3 → ℂ) p.1‖ - ‖(fc : Vec3 → ℂ) p.2‖)]
    have := mul_le_mul_of_nonneg_right ham (show 0 ≤ Nker (p.1 - p.2) by dsimp only [Nker]; positivity)
    linarith
  -- Step A: `Re ∫_ℰ conj(fc y) * ∫_ℰ G_lam(y - y') fc y' ≤ ∫_{ℰ × ℰ} ‖fc y‖ ‖fc y'‖ Nker(y - y')`.
  have hre_le : (∫ y in ℰ, starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y').re ≤
      ∫ p : Vec3 × Vec3, ‖(fc : Vec3 → ℂ) p.1‖ * ‖(fc : Vec3 → ℂ) p.2‖ * Nker (p.1 - p.2) ∂(μE.prod μE) := by
    rw [integral_prod _ hprod_am]
    have h1 := Complex.re_le_norm
      (∫ y in ℰ, starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y')
    have h2 := norm_integral_le_integral_norm
      (fun y : Vec3 => starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y')
        (μ := μE)
    have hmeas_lhs : AEStronglyMeasurable
        (fun y : Vec3 => ‖starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖) μE := by
      have hae : (fun y : Vec3 => starRingEnd ℂ (fc y) *
            ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') =ᵐ[μE]
          fun y => starRingEnd ℂ (fc y) * conv_fn y := by
        refine ae_of_all _ fun y => ?_
        dsimp only [conv_fn, K]
        congr 1
        have hind' : (fun y' : Vec3 => (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') =ᵐ[volume]
            ℰ.indicator (fun y' => (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y') := by
          filter_upwards [hsupp] with y' hy'
          by_cases hm' : y' ∈ ℰ
          · rw [Set.indicator_of_mem hm']
          · rw [Set.indicator_of_notMem hm', hy' hm', mul_zero]
        rw [integral_congr_ae hind', integral_indicator hℰ]
      exact ((Complex.continuous_conj.comp_aestronglyMeasurable hfc_mem.aestronglyMeasurable).mul
        hconv_L2.aestronglyMeasurable).restrict.congr hae.symm |>.norm
    have hpt_y : ∀ᵐ y : Vec3 ∂μE,
        ‖starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖ ≤
        ∫ y' : Vec3, ‖(fc : Vec3 → ℂ) y‖ * ‖(fc : Vec3 → ℂ) y'‖ * Nker (y - y') ∂μE := by
      have hslice_int : ∀ᵐ y : Vec3 ∂μE,
          Integrable (fun y' : Vec3 => ‖(fc : Vec3 → ℂ) y‖ * ‖(fc : Vec3 → ℂ) y'‖ * Nker (y - y')) μE :=
        (MeasureTheory.integrable_prod_iff hprod_am.aestronglyMeasurable).1 hprod_am |>.1
      filter_upwards [hslice_int] with y hy_int
      rw [norm_mul, Complex.norm_conj]
      calc ‖(fc : Vec3 → ℂ) y‖ * ‖∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖
          ≤ ‖(fc : Vec3 → ℂ) y‖ * ∫ y' in ℰ, ‖(yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
        _ = ∫ y' in ℰ, ‖(fc : Vec3 → ℂ) y‖ * ‖(yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ y' in ℰ, ‖(fc : Vec3 → ℂ) y‖ * ‖(fc : Vec3 → ℂ) y'‖ * Nker (y - y') := by
            have h0 : ∀ᵐ y' : Vec3 ∂μE, y' ≠ y :=
              ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton y)
            have hm_inner : AEStronglyMeasurable
                (fun y' : Vec3 => ‖(fc : Vec3 → ℂ) y‖ * ‖(yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖) μE := by
              have hKm : AEStronglyMeasurable (fun y' : Vec3 => K (y - y')) μE := by
                have hmp_sub : MeasurePreserving (fun y' : Vec3 => y - y') volume volume := by
                  have hcomp := (MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (-y)).comp
                    (Measure.measurePreserving_neg (volume : Measure Vec3))
                  have hfun : ((fun w : Vec3 => w - -y) ∘ fun y' : Vec3 => -y') = fun y' => y - y' := by
                    funext y'; simp only [Function.comp_apply, sub_neg_eq_add]; abel
                  rwa [hfun] at hcomp
                exact (hK_int.aestronglyMeasurable.comp_measurePreserving hmp_sub).restrict
              exact ((hKm.mul hfc_mem.aestronglyMeasurable.restrict).norm).const_mul _
            have hint_inner : Integrable
                (fun y' : Vec3 => ‖(fc : Vec3 → ℂ) y‖ * ‖(yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖) μE := by
              refine hy_int.mono' hm_inner ?_
              filter_upwards [h0] with y' hy'
              rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (yukawaKernel_nonneg two_pos lam _)]
              have hle := yukawaKernel_three_two_le_newton hlam (sub_ne_zero.2 hy'.symm)
              have : ‖(fc : Vec3 → ℂ) y‖ * (yukawaKernel 3 2 lam (y - y') * ‖(fc : Vec3 → ℂ) y'‖) ≤
                  ‖(fc : Vec3 → ℂ) y‖ * (Nker (y - y') * ‖(fc : Vec3 → ℂ) y'‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)
              linarith
            refine integral_mono_ae hint_inner hy_int ?_
            filter_upwards [h0] with y' hy'
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (yukawaKernel_nonneg two_pos lam _)]
            have hle := yukawaKernel_three_two_le_newton hlam (sub_ne_zero.2 hy'.symm)
            have : ‖(fc : Vec3 → ℂ) y‖ * (yukawaKernel 3 2 lam (y - y') * ‖(fc : Vec3 → ℂ) y'‖) ≤
                ‖(fc : Vec3 → ℂ) y‖ * (Nker (y - y') * ‖(fc : Vec3 → ℂ) y'‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)
            linarith
    have hint_lhs : Integrable
        (fun y : Vec3 => ‖starRingEnd ℂ (fc y) * ∫ y' in ℰ, (yukawaKernel 3 2 lam (y - y') : ℂ) * fc y'‖) μE :=
      hprod_am.integral_prod_left.mono' hmeas_lhs (by
        filter_upwards [hpt_y] with y hy; rwa [Real.norm_of_nonneg (norm_nonneg _)])
    exact (h1.trans h2).trans (integral_mono_ae hint_lhs hprod_am.integral_prod_left hpt_y)
  -- Step B: Finish symmetric Schur's test `∫_{ℰ × ℰ} ‖fc y‖ ‖fc y'‖ Nker(y - y') ≤ (D² / 2) ‖fc‖²`.
  have hbound_sq1 : ∫ p : Vec3 × Vec3, ‖(fc : Vec3 → ℂ) p.1‖ ^ 2 * Nker (p.1 - p.2) ∂(μE.prod μE) ≤
      (D ^ 2 / 2) * ‖fc‖ ^ 2 := by
    rw [integral_prod _ hsq1]
    have hle_y : ∫ y, ∫ y', ‖(fc : Vec3 → ℂ) y‖ ^ 2 * Nker (y - y') ∂μE ∂μE ≤
        ∫ y, (D ^ 2 / 2) * ‖(fc : Vec3 → ℂ) y‖ ^ 2 ∂μE := by
      refine integral_mono_ae hsq1.integral_prod_left (hfc2_int.const_mul (D ^ 2 / 2)) ?_
      filter_upwards [ae_restrict_mem hℰ] with y hy
      rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hNker_bound y hy) (sq_nonneg ‖(fc : Vec3 → ℂ) y‖)
      linarith
    rw [integral_const_mul] at hle_y
    have hL2_fc : ∫ y in ℰ, ‖(fc : Vec3 → ℂ) y‖ ^ 2 ≤ ‖fc‖ ^ 2 := by
      have hfull : ‖fc‖ ^ 2 = ∫ y : Vec3, ‖(fc : Vec3 → ℂ) y‖ ^ 2 := by
        have hin : ((‖fc‖ ^ 2 : ℝ) : ℂ) = ⟪fc, fc⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) fc).symm
        have hL2 : ⟪fc, fc⟫_ℂ = ((∫ y : Vec3, ‖(fc : Vec3 → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
          rw [L2.inner_def]
          have hae : (fun y : Vec3 => ⟪(fc : Vec3 → ℂ) y, (fc : Vec3 → ℂ) y⟫_ℂ) =ᵐ[volume]
              fun y => ((‖(fc : Vec3 → ℂ) y‖ ^ 2 : ℝ) : ℂ) :=
            ae_of_all _ fun y => by dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [integral_congr_ae hae]; exact integral_ofReal
        exact Complex.ofReal_injective (hin.trans hL2)
      rw [hfull]
      exact setIntegral_le_integral hfc_mem.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    exact hle_y.trans (mul_le_mul_of_nonneg_left hL2_fc (by positivity))
  have hbound_sq2 : ∫ p : Vec3 × Vec3, ‖(fc : Vec3 → ℂ) p.2‖ ^ 2 * Nker (p.1 - p.2) ∂(μE.prod μE) =
      ∫ p : Vec3 × Vec3, ‖(fc : Vec3 → ℂ) p.1‖ ^ 2 * Nker (p.1 - p.2) ∂(μE.prod μE) := by
    rw [integral_prod_symm _ hsq2, integral_prod _ hsq1]
    refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun y' => ?_))
    dsimp only [Nker]; rw [norm_sub_rev]
  have hschur : ∫ p : Vec3 × Vec3, ‖(fc : Vec3 → ℂ) p.1‖ * ‖(fc : Vec3 → ℂ) p.2‖ * Nker (p.1 - p.2)
      ∂(μE.prod μE) ≤ (D ^ 2 / 2) * ‖fc‖ ^ 2 := by
    have hle := integral_mono hprod_am ((hsq1.add hsq2).div_const 2) fun p => by
      simp only [Pi.add_apply]
      have ham : ‖(fc : Vec3 → ℂ) p.1‖ * ‖(fc : Vec3 → ℂ) p.2‖ ≤
          (‖(fc : Vec3 → ℂ) p.1‖ ^ 2 + ‖(fc : Vec3 → ℂ) p.2‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖(fc : Vec3 → ℂ) p.1‖ - ‖(fc : Vec3 → ℂ) p.2‖)]
      have := mul_le_mul_of_nonneg_right ham (show 0 ≤ Nker (p.1 - p.2) by dsimp only [Nker]; positivity)
      linarith
    simp only [Pi.add_apply] at hle
    rw [integral_div, integral_add hsq1 hsq2, hbound_sq2] at hle
    linarith
  rw [hre_eq]
  exact hre_le.trans hschur

/-- **Paper II, Theorem 8.8(ii)(c) (`thm:gauge`) Step 5, Newton kernel operator bound
`‖1_ℰ ω⁻² 1_ℰ‖ ≤ (diam ℰ)² / 2`**:
for any measurable bounded region `ℰ` (`volume ℰ < ∞`) of diameter `≤ D` (`D > 0`) and any
`φ ∈ FieldL2C` supported in `ℰ`, `k ↦ ‖(vecPhysFourierₗᵢ φ) k‖² / ‖k‖²` is integrable on `ℝ³`
and satisfies `∫ k, ‖(vecPhysFourierₗᵢ φ) k‖² / ‖k‖² ≤ (D² / 2) ‖φ‖²`. -/
theorem newton_kernel_operator_bound {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ ℰ, ∀ y ∈ ℰ, ‖x - y‖ ≤ D)
    {φ : FieldL2C} (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → φ x = 0) :
    Integrable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / ‖k‖ ^ 2) volume ∧
    ∫ k : Vec3, ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / ‖k‖ ^ 2 ≤ (D ^ 2 / 2) * ‖φ‖ ^ 2 := by
  -- First prove the regularized bound for every `lam > 0` by summing over `c : Fin 3`.
  have hreg : ∀ lam : ℝ, 0 < lam →
      ∫ k : Vec3, ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / (‖k‖ ^ 2 + lam) ≤ (D ^ 2 / 2) * ‖φ‖ ^ 2 := fun lam hlam => by
    have hcomp : ∀ c : Fin 3,
        ∫ k : Vec3, ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam) ≤
          (D ^ 2 / 2) * ‖fieldCompLp c φ‖ ^ 2 := fun c => by
      have hsupp_c : ∀ᵐ x : Vec3, x ∉ ℰ → (fieldCompLp c φ : Vec3 → ℂ) x = 0 := by
        filter_upwards [hsupp, fieldCompLp_coeFn_ae c φ] with x hx hc hnot
        rw [hc, hx hnot]; rfl
      have hb := yukawa_fourier_bound_scalar hℰ hℰ_fin hD hdiam hlam hsupp_c
      have hae : (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam)) =ᵐ[volume]
          fun k => ‖(physFourierₗᵢ 3 (fieldCompLp c φ)) k‖ ^ 2 / (‖k‖ ^ 2 + lam) := by
        filter_upwards [vecPhysFourierₗᵢ_comp_ae φ c] with k hk
        rw [hk]
      rw [integral_congr_ae hae]
      exact hb
    have hint_c : ∀ c : Fin 3,
        Integrable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam)) volume := fun c => by
      have hm : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam)) volume :=
        ((((Lp.memLp (fieldCompLp c (vecPhysFourierₗᵢ φ))).ae_eq
          (fieldCompLp_coeFn_ae c (vecPhysFourierₗᵢ φ))).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
          ((continuous_norm.pow 2).add continuous_const).measurable.aemeasurable).aestronglyMeasurable
      have hbase : Integrable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2) volume :=
        ((Lp.memLp (fieldCompLp c (vecPhysFourierₗᵢ φ))).ae_eq
          (fieldCompLp_coeFn_ae c (vecPhysFourierₗᵢ φ))).norm.integrable_sq
      refine (hbase.div_const lam).mono' hm (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hlam (by linarith [sq_nonneg ‖k‖])
    have hsum_eq : (fun k : Vec3 => ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / (‖k‖ ^ 2 + lam)) =
        fun k => ∑ c : Fin 3, ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam) := by
      ext k; rw [norm_sq_vecC, Finset.sum_div]
    rw [hsum_eq, integral_finsetSum Finset.univ fun c _ => hint_c c]
    calc ∑ c : Fin 3, ∫ k : Vec3, ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 / (‖k‖ ^ 2 + lam)
        ≤ ∑ c : Fin 3, (D ^ 2 / 2) * ‖fieldCompLp c φ‖ ^ 2 :=
          Finset.sum_le_sum fun c _ => hcomp c
      _ = (D ^ 2 / 2) * ∑ c : Fin 3, ‖fieldCompLp c φ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (D ^ 2 / 2) * ‖φ‖ ^ 2 := by rw [norm_sq_fieldL2C_eq_sum_comp]
  -- Take `lam_n = 1 / (n + 1) ↓ 0` via Monotone Convergence (`lintegral_iSup`).
  let f : ℕ → Vec3 → ℝ := fun n k => ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / (‖k‖ ^ 2 + 1 / ((n : ℝ) + 1))
  let F : Vec3 → ℝ := fun k => ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 / ‖k‖ ^ 2
  have hF_meas : AEStronglyMeasurable F volume :=
    (((Lp.memLp (vecPhysFourierₗᵢ φ)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
      (continuous_norm.measurable.pow_const 2).aemeasurable).aestronglyMeasurable
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := fun n =>
    (((Lp.memLp (vecPhysFourierₗᵢ φ)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
      ((continuous_norm.pow 2).add continuous_const).measurable.aemeasurable).aestronglyMeasurable
  have hf_int : ∀ n : ℕ, Integrable (f n) volume := fun n => by
    have hlam : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ((Lp.memLp (vecPhysFourierₗᵢ φ)).norm.integrable_sq.div_const (1 / ((n : ℝ) + 1))).mono'
      (hf_meas n) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hlam (by linarith [sq_nonneg ‖k‖])
  have hmono : ∀ n m : ℕ, n ≤ m → ∀ k : Vec3, ENNReal.ofReal (f n k) ≤ ENNReal.ofReal (f m k) :=
    fun n m hnm k => ENNReal.ofReal_le_ofReal (by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have hsup_ae : (fun k : Vec3 => ENNReal.ofReal (F k)) =ᵐ[volume]
      fun k => ⨆ n : ℕ, ENNReal.ofReal (f n k) := by
    have h0 : ∀ᵐ k : Vec3, k ≠ 0 := by
      rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0
    filter_upwards [h0] with k hk
    have hk_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
    have htend : Tendsto (fun n : ℕ => f n k) atTop (𝓝 (F k)) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Tendsto (fun n : ℕ => ‖k‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖k‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hden
      exact tendsto_const_nhds.div hden hk_pos.ne'
    have htend_e : Tendsto (fun n : ℕ => ENNReal.ofReal (f n k)) atTop (𝓝 (ENNReal.ofReal (F k))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp htend
    have hmono_k : Monotone (fun n : ℕ => ENNReal.ofReal (f n k)) := fun a b hab => hmono a b hab k
    exact (tendsto_nhds_unique htend_e (tendsto_atTop_iSup hmono_k))
  have hlint_le : ∫⁻ k : Vec3, ENNReal.ofReal (F k) ≤ ENNReal.ofReal ((D ^ 2 / 2) * ‖φ‖ ^ 2) := by
    rw [lintegral_congr_ae hsup_ae,
      lintegral_iSup' (fun n => (hf_meas n).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun k a b hab => hmono a b hab k)]
    refine iSup_le fun n => ?_
    have hlam : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (ae_of_all _ fun k => div_nonneg (sq_nonneg _) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hreg _ hlam)
  have hF_int : Integrable F volume := by
    refine ⟨hF_meas, ?_⟩
    have hnorm_eq : (fun k : Vec3 => (‖F k‖ₑ : ℝ≥0∞)) = fun k => ENNReal.ofReal (F k) := by
      ext k
      rw [Real.enorm_eq_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    change ∫⁻ k : Vec3, ‖F k‖ₑ < ⊤
    rw [hnorm_eq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hF_int
    (ae_of_all _ fun k => div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← hof] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint_le

/-! ### 2. External Dispersion Matrix `ω_ee²` and Schur Complement `ω_ee⁻² ≤ P_ext ω⁻² P_ext` -/

/-- The `M × M` real symmetric external dispersion matrix `K_{mn} = Re ∫_{|k| < π} ‖k‖² ⟪v̂_m(k), v̂_n(k)⟫ dk`
representing `ω_ee² = P_ext ω² P_ext|_{W_ext}` in an orthonormal basis `{v_m}` of `W_ext`. -/
def externalDispMatrix {M : ℕ} (v : Fin M → FieldL2C) : Matrix (Fin M) (Fin M) ℝ :=
  fun m n => (∫ k in Metric.ball (0 : Vec3) π,
    ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ).re

lemma externalDispMatrix_isHermitian {M : ℕ} (v : Fin M → FieldL2C) :
    (externalDispMatrix v).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, star_trivial, externalDispMatrix]
  have hconj : (∫ k in Metric.ball (0 : Vec3) π,
      ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v n)) k, (vecPhysFourierₗᵢ (v m)) k⟫_ℂ) =
      starRingEnd ℂ (∫ k in Metric.ball (0 : Vec3) π,
        ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [hconj, Complex.conj_re]

/-- Exact quadratic form of `externalDispMatrix v`: for any real vector `d : Fin M → ℝ`,
`d ⬝ (K *ᵥ d) = ∫_{|k| < π} ‖k‖² ‖(vecPhysFourierₗᵢ (∑ m, (d m : ℂ) • v m)) k‖²`. -/
lemma externalDispMatrix_quad {M : ℕ} (v : Fin M → FieldL2C) (d : Fin M → ℝ) :
    dotProduct d ((externalDispMatrix v) *ᵥ d) =
      ∫ k in Metric.ball (0 : Vec3) π,
        ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ (∑ m : Fin M, (d m : ℂ) • v m)) k‖ ^ 2 := by
  have hint_mn : ∀ m n : Fin M,
      IntegrableOn (fun k : Vec3 =>
        ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ)
        (Metric.ball (0 : Vec3) π) volume := fun m n => by
    have hprod := (Lp.memLp (vecPhysFourierₗᵢ (v m))).norm.integrable_mul
      (Lp.memLp (vecPhysFourierₗᵢ (v n))).norm
    refine (hprod.const_mul (π ^ 2)).integrableOn.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.restrict.mul
        ((Lp.memLp (vecPhysFourierₗᵢ (v m))).aestronglyMeasurable.restrict.inner
          (Lp.memLp (vecPhysFourierₗᵢ (v n))).aestronglyMeasurable.restrict)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : ‖k‖ ^ 2 ≤ π ^ 2 := sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le
      calc ‖k‖ ^ 2 * ‖⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ‖
          ≤ ‖k‖ ^ 2 * (‖(vecPhysFourierₗᵢ (v m)) k‖ * ‖(vecPhysFourierₗᵢ (v n)) k‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg _)
        _ ≤ π ^ 2 * (‖(vecPhysFourierₗᵢ (v m)) k‖ * ‖(vecPhysFourierₗᵢ (v n)) k‖) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
  -- Expand LHS into a double sum over `m, n` and pull the sum inside the integral.
  have hLHS : dotProduct d ((externalDispMatrix v) *ᵥ d) =
      (∫ k in Metric.ball (0 : Vec3) π,
        ∑ m : Fin M, ∑ n : Fin M,
          ((d m : ℂ) * (d n : ℂ)) *
            (((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ)).re := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, externalDispMatrix]
    have hre_sum : ∀ (f : Fin M → Fin M → ℂ),
        ∑ m : Fin M, ∑ n : Fin M, d m * (f m n).re * d n =
        (∑ m : Fin M, ∑ n : Fin M, ((d m : ℂ) * (d n : ℂ)) * f m n).re := fun f => by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hmul : (((d m : ℂ) * (d n : ℂ)) * f m n).re = d m * d n * (f m n).re := by
        rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [hmul]; ring
    have hr1 : ∑ m : Fin M, ∑ n : Fin M, d m *
        ((∫ k in Metric.ball (0 : Vec3) π,
          ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ).re * d n) =
        ∑ m : Fin M, ∑ n : Fin M, d m *
          (∫ k in Metric.ball (0 : Vec3) π,
            ((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ).re * d n :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hr1, hre_sum]
    congr 1
    rw [integral_finsetSum Finset.univ fun m _ =>
      integrable_finsetSum Finset.univ fun n _ => (hint_mn m n).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum Finset.univ fun n _ => (hint_mn m n).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
  -- Identify the integrand with `((‖k‖² * ‖(vecPhysFourierₗᵢ (∑ d_m v_m)) k‖² : ℝ) : ℂ)` a.e.
  have hlin_ae := vecPhysFourierₗᵢ_sum_smul_ae v d
  have hint_eq : (fun k : Vec3 =>
      ∑ m : Fin M, ∑ n : Fin M,
        ((d m : ℂ) * (d n : ℂ)) *
          (((‖k‖ ^ 2 : ℝ) : ℂ) * ⟪(vecPhysFourierₗᵢ (v m)) k, (vecPhysFourierₗᵢ (v n)) k⟫_ℂ)) =ᵐ[volume.restrict (Metric.ball 0 π)]
      fun k => ((‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ (∑ m : Fin M, (d m : ℂ) • v m)) k‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_of_ae hlin_ae] with k hk
    have hnorm_sq : ((‖∑ m : Fin M, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ m : Fin M, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k,
          ∑ m : Fin M, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ m : Fin M, (d m : ℂ) • (vecPhysFourierₗᵢ (v m)) k)).symm
    rw [hk, Complex.ofReal_mul, hnorm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hof : ∫ k in Metric.ball (0 : Vec3) π,
        ((‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ (∑ m : Fin M, (d m : ℂ) • v m)) k‖ ^ 2 : ℝ) : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) π,
        ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ (∑ m : Fin M, (d m : ℂ) • v m)) k‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hLHS, integral_congr_ae hint_eq, hof, Complex.ofReal_re]

/-- If `{v_m}` is orthonormal in `FieldL2C` and band-limited in Fourier space
(`(vecPhysFourierₗᵢ (v m)) k = 0` a.e. for `‖k‖ ≥ π`), then `externalDispMatrix v` is positive definite. -/
lemma externalDispMatrix_posDef {M : ℕ} {v : Fin M → FieldL2C}
    (hv : Orthonormal ℂ v)
    (hband : ∀ m : Fin M, ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (v m)) k = 0) :
    (externalDispMatrix v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (externalDispMatrix_isHermitian v) fun d hd => ?_
  simp only [star_trivial]
  rw [externalDispMatrix_quad]
  let u : FieldL2C := ∑ m : Fin M, (d m : ℂ) • v m
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ ^ 2 = ∑ m : Fin M, (d m) ^ 2 := by
      have hsq : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
      have hin : ⟪u, u⟫_ℂ = ((∑ m : Fin M, (d m) ^ 2 : ℝ) : ℂ) := by
        dsimp only [u]
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          orthonormal_iff_ite.1 hv]
        simp [sq]
      exact Complex.ofReal_injective (hsq.trans hin)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    apply hd
    ext m
    have hle : (d m) ^ 2 ≤ ∑ j : Fin M, (d j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ m)
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (d m)]
  have hu_band : ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ u) k = 0 := by
    have hall : ∀ᵐ k : Vec3, ∀ m : Fin M, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (v m)) k = 0 :=
      ae_all_iff.2 hband
    have hlin := vecPhysFourierₗᵢ_sum_smul_ae v d
    filter_upwards [hall, hlin] with k hk1 hk2 hnot
    rw [hk2]
    exact Finset.sum_eq_zero fun m _ => by rw [hk1 m hnot, smul_zero]
  have hint_pos : IntegrableOn (fun k : Vec3 => ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2)
      (Metric.ball (0 : Vec3) π) volume := by
    refine ((Lp.memLp (vecPhysFourierₗᵢ u)).norm.integrable_sq.const_mul (π ^ 2)).integrableOn.mono' ?_ ?_
    · exact ((continuous_norm.pow 2).aestronglyMeasurable.restrict).mul
        ((Lp.memLp (vecPhysFourierₗᵢ u)).aestronglyMeasurable.restrict.norm.pow 2)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le) (sq_nonneg _)
  -- If the integral were 0, then `‖k‖² ‖û(k)‖² = 0` a.e. on `ball 0 π`, hence `û = 0` a.e., contradicting `u ≠ 0`.
  have hnn : 0 ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun k => by positivity) hint_pos).1 h0.symm
    have hk0 : ∀ᵐ k : Vec3, k ≠ 0 := by
      rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0
    have hu_hat0 : (vecPhysFourierₗᵢ u : Vec3 → Vec3C) =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq] at hae0
      rw [ae_restrict_iff' measurableSet_ball] at hae0
      filter_upwards [hae0, hu_band, hk0] with k h1 h2 h3
      by_cases hm : k ∈ Metric.ball (0 : Vec3) π
      · have hmul0 : ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 = 0 := h1 hm
        have hsq0 : ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 = 0 :=
          (mul_eq_zero.1 hmul0).resolve_left (sq_pos_of_pos (norm_pos_iff.2 h3)).ne'
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      · exact h2 hm
    have hFu0 : vecPhysFourierₗᵢ u = 0 := by
      apply Lp.ext
      exact hu_hat0.trans (Lp.coeFn_zero Vec3C 2 volume).symm
    have : ‖u‖ = 0 := by rw [← vecPhysFourierₗᵢ.norm_map u, hFu0, norm_zero]
    exact hu_ne (norm_eq_zero.1 this)
  · exact hpos

/-- **Paper II, Theorem 8.8(ii)(c) (`thm:gauge`) Step 5, Schur complement inequality
`ω_ee⁻² ≤ P_ext ω⁻² P_ext` on `W_ext`**:
proved directly by Cauchy–Schwarz in momentum space (`⟨u, h⟩ = ⟨ω u, ω⁻¹ h⟩ ≤ ‖ω u‖ ‖ω⁻¹ h‖`).
For any orthonormal band-limited `{v_m}` and real vector `c : Fin M → ℝ`, setting
`h := ∑ m, (c m : ℂ) • v m` and `K := externalDispMatrix v`,
`c ⬝ (K⁻¹ *ᵥ c) ≤ ∫_{|k| < π} ‖(vecPhysFourierₗᵢ h) k‖² / ‖k‖²`
and `½ c ⬝ (posDefInvSqrt hK *ᵥ c) ≤ ½ ‖h‖ (∫_{|k| < π} ‖(vecPhysFourierₗᵢ h) k‖² / ‖k‖²)^{1/2}`. -/
theorem schur_complement_external_inv_sq {M : ℕ} {v : Fin M → FieldL2C}
    (hv : Orthonormal ℂ v)
    (hband : ∀ m : Fin M, ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (v m)) k = 0)
    (c : Fin M → ℝ)
    (hinv_int : IntegrableOn (fun k : Vec3 =>
        ‖(vecPhysFourierₗᵢ (∑ m : Fin M, (c m : ℂ) • v m)) k‖ ^ 2 / ‖k‖ ^ 2)
      (Metric.ball (0 : Vec3) π) volume) :
    let hK := externalDispMatrix_posDef hv hband
    let Pinv := posDefInvSqrt hK
    let h : FieldL2C := ∑ m : Fin M, (c m : ℂ) • v m
    dotProduct c ((Pinv * Pinv) *ᵥ c) ≤
      ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h) k‖ ^ 2 / ‖k‖ ^ 2 ∧
    (1 / 2 : ℝ) * dotProduct c (Pinv *ᵥ c) ≤
      (1 / 2 : ℝ) * ‖h‖ *
        Real.sqrt (∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h) k‖ ^ 2 / ‖k‖ ^ 2) := by
  intro hK Pinv h
  set K : Matrix (Fin M) (Fin M) ℝ := externalDispMatrix v
  have hPinvT : Pinvᵀ = Pinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDefInvSqrt_posDef hK).1
  have hKP2 : K * (Pinv * Pinv) = 1 := by
    have hPP : posDefSqrt hK * posDefSqrt hK = K := posDefSqrt_mul_self hK
    have h1 : posDefSqrt hK * Pinv = 1 := posDefSqrt_mul_invSqrt hK
    calc K * (Pinv * Pinv)
        = (posDefSqrt hK * posDefSqrt hK) * (Pinv * Pinv) := by rw [hPP]
      _ = posDefSqrt hK * ((posDefSqrt hK * Pinv) * Pinv) := by simp only [Matrix.mul_assoc]
      _ = posDefSqrt hK * (1 * Pinv) := by rw [h1]
      _ = posDefSqrt hK * Pinv := by rw [Matrix.one_mul]
      _ = 1 := h1
  let d : Fin M → ℝ := (Pinv * Pinv) *ᵥ c
  let u : FieldL2C := ∑ m : Fin M, (d m : ℂ) • v m
  -- Identity 1: `d ⬝ (K *ᵥ d) = c ⬝ d`.
  have hKd : K *ᵥ d = c := by
    dsimp only [d]; rw [Matrix.mulVec_mulVec, hKP2, Matrix.one_mulVec]
  have hcd_eq_quad : dotProduct c d =
      ∫ k in Metric.ball (0 : Vec3) π, ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 := by
    rw [← externalDispMatrix_quad v d, hKd, dotProduct_comm]
  -- Identity 2: `c ⬝ d = (⟪u, h⟫_ℂ).re = (∫_{|k| < π} ⟪û(k), ĥ(k)⟫_ℂ).re`.
  have hcd_eq_inner : dotProduct c d =
      (∫ k in Metric.ball (0 : Vec3) π, ⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ).re := by
    have hin_uh : ⟪u, h⟫_ℂ = ((dotProduct c d : ℝ) : ℂ) := by
      dsimp only [u, h]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        orthonormal_iff_ite.1 hv]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        dotProduct]
      push_cast
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hpl : ⟪u, h⟫_ℂ =
        ∫ k in Metric.ball (0 : Vec3) π, ⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ := by
      rw [← vecPhysFourierₗᵢ.inner_map_map u h, L2.inner_def]
      have hu_band : ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ u) k = 0 := by
        have hall := ae_all_iff.2 hband
        have hlin := vecPhysFourierₗᵢ_sum_smul_ae v d
        filter_upwards [hall, hlin] with k hk1 hk2 hnot
        rw [hk2]
        exact Finset.sum_eq_zero fun m _ => by rw [hk1 m hnot, smul_zero]
      have hind : (fun k : Vec3 => ⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ) =ᵐ[volume]
          (Metric.ball (0 : Vec3) π).indicator
            (fun k => ⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ) := by
        filter_upwards [hu_band] with k hk
        by_cases hm : k ∈ Metric.ball (0 : Vec3) π
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hk hm, inner_zero_left]
      rw [integral_congr_ae hind, integral_indicator measurableSet_ball]
    have hre := congrArg Complex.re (hin_uh.symm.trans hpl)
    simpa using hre
  -- Step 3: Cauchy–Schwarz `c ⬝ d ≤ (c ⬝ d)^{1/2} * (∫ ‖ĥ‖² / ‖k‖²)^{1/2}`, hence `c ⬝ d ≤ ∫ ‖ĥ‖² / ‖k‖²`.
  set A : ℝ := dotProduct c d
  set B : ℝ := ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h) k‖ ^ 2 / ‖k‖ ^ 2
  have hA_nn : 0 ≤ A := by
    rw [hcd_eq_quad]; exact setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hA_le_B : A ≤ B := by
    by_cases hA0 : A = 0
    · linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      -- Pointwise AM-GM with optimal weight `t > 0`: for every `t > 0`,
      -- `‖⟪û(k), ĥ(k)⟫‖ ≤ (t/2) ‖k‖² ‖û(k)‖² + (1/(2t)) ‖ĥ(k)‖² / ‖k‖²` for `k ≠ 0`.
      have hquad_int : IntegrableOn (fun k : Vec3 => ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2)
          (Metric.ball (0 : Vec3) π) volume := by
        refine ((Lp.memLp (vecPhysFourierₗᵢ u)).norm.integrable_sq.const_mul (π ^ 2)).integrableOn.mono' ?_ ?_
        · exact ((continuous_norm.pow 2).aestronglyMeasurable.restrict).mul
            ((Lp.memLp (vecPhysFourierₗᵢ u)).aestronglyMeasurable.restrict.norm.pow 2)
        · filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
          have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le) (sq_nonneg _)
      have hAMGM : A ≤ (1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B := by
        have h1 : A ≤ ∫ k in Metric.ball (0 : Vec3) π,
            ‖⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ‖ := by
          rw [hcd_eq_inner]
          exact (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
        have hinner_int : IntegrableOn (fun k : Vec3 =>
            ‖⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ‖) (Metric.ball (0 : Vec3) π) volume := by
          refine ((Lp.memLp (vecPhysFourierₗᵢ u)).norm.integrable_mul
            (Lp.memLp (vecPhysFourierₗᵢ h)).norm).integrableOn.mono' ?_ (ae_of_all _ fun k => ?_)
          · exact ((Lp.memLp (vecPhysFourierₗᵢ u)).aestronglyMeasurable.restrict.inner
              (Lp.memLp (vecPhysFourierₗᵢ h)).aestronglyMeasurable.restrict).norm
          · rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_inner_le_norm _ _
        have h0 : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
          ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0)
        have h2 : ∫ k in Metric.ball (0 : Vec3) π,
            ‖⟪(vecPhysFourierₗᵢ u) k, (vecPhysFourierₗᵢ h) k⟫_ℂ‖ ≤
            ∫ k in Metric.ball (0 : Vec3) π,
              ((1 / 2 : ℝ) * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) +
                (1 / 2 : ℝ) * (‖(vecPhysFourierₗᵢ h) k‖ ^ 2 / ‖k‖ ^ 2)) := by
          refine integral_mono_ae hinner_int ((hquad_int.const_mul (1 / 2 : ℝ)).add (hinv_int.const_mul (1 / 2 : ℝ))) ?_
          filter_upwards [h0] with k hk
          have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
          have hcs := norm_inner_le_norm (𝕜 := ℂ) ((vecPhysFourierₗᵢ u) k) ((vecPhysFourierₗᵢ h) k)
          have hsq := sq_nonneg (‖k‖ * ‖(vecPhysFourierₗᵢ u) k‖ - ‖(vecPhysFourierₗᵢ h) k‖ / ‖k‖)
          have hcross : (‖k‖ * ‖(vecPhysFourierₗᵢ u) k‖) * (‖(vecPhysFourierₗᵢ h) k‖ / ‖k‖) =
              ‖(vecPhysFourierₗᵢ u) k‖ * ‖(vecPhysFourierₗᵢ h) k‖ := by
            field_simp [hk_pos.ne']
          have hsq_exp : (‖k‖ * ‖(vecPhysFourierₗᵢ u) k‖) ^ 2 = ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 := mul_pow _ _ 2
          have hdiv_exp : (‖(vecPhysFourierₗᵢ h) k‖ / ‖k‖) ^ 2 = ‖(vecPhysFourierₗᵢ h) k‖ ^ 2 / ‖k‖ ^ 2 := div_pow _ _ 2
          nlinarith
        rw [integral_add (hquad_int.const_mul (1 / 2 : ℝ)) (hinv_int.const_mul (1 / 2 : ℝ)),
          integral_const_mul, integral_const_mul, ← hcd_eq_quad] at h2
        exact h1.trans h2
      linarith
  -- Step 4: Cauchy–Schwarz `c ⬝ (Pinv *ᵥ c) ≤ ‖c‖ * ‖Pinv *ᵥ c‖ = ‖h‖ * √A ≤ ‖h‖ * √B`.
  have hnorm_h : ‖h‖ ^ 2 = dotProduct c c := by
    have hsq : ((‖h‖ ^ 2 : ℝ) : ℂ) = ⟪h, h⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm
    have hin : ⟪h, h⟫_ℂ = ((dotProduct c c : ℝ) : ℂ) := by
      dsimp only [h]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        orthonormal_iff_ite.1 hv]
      simp [dotProduct]
    exact Complex.ofReal_injective (hsq.trans hin)
  have hPinv_norm : dotProduct (Pinv *ᵥ c) (Pinv *ᵥ c) = A := by
    dsimp only [A, d]
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec Pinv, hPinvT, Matrix.mulVec_mulVec]
  have hcs_real : dotProduct c (Pinv *ᵥ c) ≤ ‖h‖ * Real.sqrt A := by
    have hsq_le : (dotProduct c (Pinv *ᵥ c)) ^ 2 ≤ dotProduct c c * dotProduct (Pinv *ᵥ c) (Pinv *ᵥ c) := by
      have hvec := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (Pinv *ᵥ c)
      simpa [dotProduct, sq] using hvec
    rw [← hnorm_h, hPinv_norm] at hsq_le
    have hrhs_sq : (‖h‖ * Real.sqrt A) ^ 2 = ‖h‖ ^ 2 * A := by
      rw [mul_pow, Real.sq_sqrt hA_nn]
    have hrhs_nn : 0 ≤ ‖h‖ * Real.sqrt A := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  refine ⟨hA_le_B, ?_⟩
  have hsqrt_mono : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hA_le_B
  have h1 : ‖h‖ * Real.sqrt A ≤ ‖h‖ * Real.sqrt B :=
    mul_le_mul_of_nonneg_left hsqrt_mono (norm_nonneg _)
  linarith

/-! ### 3. Real-Field Invariance, Convolution Kernel `Š`, and Theorem 8.8 (`thm:gauge`) -/

/-- Real, even smooth band convolution kernel `Š(w) = (2π)⁻³ ∫_{|k| < π} S(‖k‖) cos ⟪k, w⟫ dk`
(`Setting 8.1`). -/
def schwartzKernelS (S : ℝ → ℝ) (w : Vec3) : ℝ :=
  ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.cos ⟪k, w⟫_ℝ

lemma schwartzKernelS_even (S : ℝ → ℝ) (w : Vec3) :
    schwartzKernelS S (-w) = schwartzKernelS S w := by
  unfold schwartzKernelS
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
  rw [inner_neg_right, Real.cos_neg]

lemma continuous_schwartzKernelS {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) : Continuous (schwartzKernelS S) := by
  unfold schwartzKernelS
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ : Vec3 => (1 : ℝ)) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · exact fun w => ((hS_m.comp continuous_norm.measurable).mul
      (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  · intro w
    filter_upwards [ae_restrict_mem measurableSet_ball] with k _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS_bd ‖k‖).1]
    calc S ‖k‖ * |Real.cos ⟪k, w⟫_ℝ|
        ≤ 1 * 1 := mul_le_mul (hS_bd ‖k‖).2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact ae_of_all _ fun k => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.inner continuous_id))

/-- Complex Fourier integral identity for `schwartzKernelS`:
`(2π)⁻³ ∫_{|k| < π} (S ‖k‖ : ℂ) e^{i ⟪k, w⟫} dk = (schwartzKernelS S w : ℂ)`. -/
lemma complex_integral_eq_schwartzKernelS {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (w : Vec3) :
    (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ k in Metric.ball (0 : Vec3) π, (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ)) =
    (schwartzKernelS S w : ℂ) := by
  have hint_cos : IntegrableOn (fun k : Vec3 => S ‖k‖ * Real.cos ⟪k, w⟫_ℝ) (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact ((hS_m.comp continuous_norm.measurable).mul
        (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS_bd ‖k‖).1]
      calc S ‖k‖ * |Real.cos ⟪k, w⟫_ℝ|
          ≤ 1 * 1 := mul_le_mul (hS_bd ‖k‖).2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hint_sin : IntegrableOn (fun k : Vec3 => S ‖k‖ * Real.sin ⟪k, w⟫_ℝ) (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact ((hS_m.comp continuous_norm.measurable).mul
        (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS_bd ‖k‖).1]
      calc S ‖k‖ * |Real.sin ⟪k, w⟫_ℝ|
          ≤ 1 * 1 := mul_le_mul (hS_bd ‖k‖).2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hsin_zero : ∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.sin ⟪k, w⟫_ℝ = 0 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure Vec3)
    have hset := hmp.setIntegral_image_emb (Homeomorph.neg Vec3).measurableEmbedding
      (fun k : Vec3 => S ‖k‖ * Real.sin ⟪k, w⟫_ℝ) (Metric.ball (0 : Vec3) π)
    have himg : Neg.neg '' Metric.ball (0 : Vec3) π = Metric.ball (0 : Vec3) π := by
      ext k; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨z, hz, hzk⟩ => by rw [← hzk, norm_neg]; exact hz,
        fun hk => ⟨-k, by rwa [norm_neg], neg_neg k⟩⟩
    rw [himg] at hset
    have hneg_eq : ∫ k in Metric.ball (0 : Vec3) π, S ‖-k‖ * Real.sin ⟪-k, w⟫_ℝ =
        -(∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.sin ⟪k, w⟫_ℝ) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
      rw [norm_neg, inner_neg_left, Real.sin_neg, mul_neg]
    rw [hneg_eq] at hset
    linarith
  have hsplit : (fun k : Vec3 => (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ))) =
      fun k => ((S ‖k‖ * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((S ‖k‖ * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) := by
    ext k
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hcos_C : IntegrableOn (fun k : Vec3 => ((S ‖k‖ * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ)) (Metric.ball 0 π) volume :=
    Complex.ofRealCLM.integrable_comp hint_cos
  have hsin_C : IntegrableOn (fun k : Vec3 => Complex.I * ((S ‖k‖ * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ)) (Metric.ball 0 π) volume :=
    (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
  have hof1 : ∫ k in Metric.ball (0 : Vec3) π, ((S ‖k‖ * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) := integral_ofReal
  have hof2 : ∫ k in Metric.ball (0 : Vec3) π, ((S ‖k‖ * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) := integral_ofReal
  rw [hsplit, integral_add hcos_C hsin_C, hof1, integral_const_mul, hof2, hsin_zero,
    Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rfl

/-- **Paper II, Theorem 8.8(0) (`thm:gauge(0)`)**:
for any `f ∈ FieldL2C` supported in a measurable set `ℰ` of finite volume, `smoothBandOp f`
equals the convolution `x ↦ (∫ y in ℰ, Š(x - y) f(y)_l)_l` almost everywhere. -/
theorem smoothBandOp_eq_conv_schwartzKernelS_ae {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {f : FieldL2C} (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → f x = 0) (l : Fin 3) :
    ∀ᵐ x : Vec3, (smoothBandOp hS_m hS_bd f) x l =
      ∫ y in ℰ, (schwartzKernelS S (x - y) : ℂ) * f y l := by
  have hf_fb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hsupp
  have hf_int : Integrable (fun y : Vec3 => f y) volume := hf_fb.1
  have hfl_int : Integrable (fun y : Vec3 => f y l) volume :=
    (EuclideanSpace.proj (𝕜 := ℂ) l).integrable_comp hf_int
  let ψ : FieldL2C := smoothBandOp hS_m hS_bd f
  have hψ_hat : ∀ᵐ k : Vec3, (vecPhysFourierₗᵢ ψ) k =
      (Metric.ball (0 : Vec3) π).indicator (fun k => (S ‖k‖ : ℂ) • (vecPhysFourierₗᵢ f) k) k := by
    have hψ_eq : vecPhysFourierₗᵢ ψ = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f) := by
      simp only [ψ, smoothBandOp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    have hsphere : (Metric.sphere (0 : Vec3) π)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact Measure.addHaar_sphere volume (0 : Vec3) π
    filter_upwards [hsphere, momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f)] with k hk_sph h1
    rw [hψ_eq, h1]
    by_cases hlt : ‖k‖ < π
    · have hm : k ∈ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [Set.indicator_of_mem hm]
    · have hne : ‖k‖ ≠ π := fun heq => hk_sph (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
      have hgt : π < ‖k‖ := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      have hm : k ∉ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [Set.indicator_of_notMem hm, hS_supp ‖k‖ hgt, Complex.ofReal_zero, zero_smul]
  have hcomp_int : Integrable (fun k : Vec3 => (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) k) volume := by
    have hae_l : (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator (fun k => (vecPhysFourierₗᵢ ψ) k l) := by
      filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat] with k h1 h2
      rw [h1]
      by_cases hm : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, h2, Set.indicator_of_notMem hm]; rfl
    have h1_ball : MemLp ((Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
      memLp_indicator_one_two measurableSet_ball measure_ball_lt_top
    refine (h1_ball.integrable_mul (Lp.memLp (fieldCompLp l (vecPhysFourierₗᵢ ψ))).norm).mono'
      (Lp.memLp _).aestronglyMeasurable ?_
    filter_upwards [hae_l] with k h1
    by_cases hm : k ∈ Metric.ball (0 : Vec3) π
    · simp [Set.indicator_of_mem hm]
    · simp [h1, Set.indicator_of_notMem hm]
  have hinv := physFourierₗᵢ_symm_eq_ae (d := 3) hcomp_int
  have hψ_comp : (fun x : Vec3 => ψ x l) =ᵐ[volume]
      (((physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) : Lp ℂ 2 volume) : Vec3 → ℂ) := by
    have heq : (physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) = fieldCompLp l ψ := by
      have hc : fieldCompLp l (vecPhysFourierₗᵢ ψ) = physFourierₗᵢ 3 (fieldCompLp l ψ) := by
        apply Lp.ext
        filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ),
          vecPhysFourierₗᵢ_comp_ae ψ l] with k h1 h2
        exact h1.trans h2
      rw [hc, (physFourierₗᵢ 3).symm_apply_apply]
    rw [heq]; exact (fieldCompLp_coeFn_ae l ψ).symm
  filter_upwards [hψ_comp, hinv] with x h1 h2
  rw [h1, h2]
  have hf_pf := vecPhysFourierₗᵢ_eq_physFourierInt_ae hf_int l
  have hstep1 : ∫ k : Vec3, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
      (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) k =
      (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ k in Metric.ball (0 : Vec3) π,
          (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            (∫ y in ℰ, Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l) := by
    have hae : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) k) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator (fun k =>
          (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ((S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
              (∫ y in ℰ, Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l))) := by
      filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat, hf_pf] with k hk1 hk2 hk3
      rw [hk1, hk2]
      by_cases hm : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        have hfl_E : physFourierInt (fun y : Vec3 => f y l) k =
            ∫ y in ℰ, Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l := by
          unfold physFourierInt
          have hind : (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l) =ᵐ[volume]
              ℰ.indicator (fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l) := by
            filter_upwards [hsupp] with y hy
            by_cases hmy : y ∈ ℰ
            · rw [Set.indicator_of_mem hmy]
            · rw [Set.indicator_of_notMem hmy, hy hmy]; simp
          rw [integral_congr_ae hind, integral_indicator hℰ]
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [hk3, hfl_E]; ring
      · simp [Set.indicator_of_notMem hm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_ball, integral_const_mul]
  rw [hstep1, ← mul_assoc, ← Complex.ofReal_mul]
  have hpref : (2 * π) ^ (-(3 : ℕ) / 2 : ℝ) * (2 * π) ^ (-(3 : ℝ) / 2) = ((2 * π) ^ 3)⁻¹ := by
    rw [show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
    exact rpow_neg_three_halves_mul
  rw [hpref]
  -- Swap `∫_{k ∈ ball 0 π}` and `∫_{y ∈ ℰ}` via Fubini.
  let μB := volume.restrict (Metric.ball (0 : Vec3) π)
  let μE := volume.restrict ℰ
  have hF_int : Integrable (fun p : Vec3 × Vec3 =>
      (S ‖p.1‖ : ℂ) * Complex.exp (Complex.I * (⟪p.1, x - p.2⟫_ℝ : ℂ)) * f p.2 l) (μB.prod μE) := by
    have hdom : Integrable (fun p : Vec3 × Vec3 => (1 : ℝ) * ‖f p.2 l‖) (μB.prod μE) :=
      (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mul_prod
        (hfl_int.integrableOn (s := ℰ)).norm
    have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        (S ‖p.1‖ : ℂ) * Complex.exp (Complex.I * (⟪p.1, x - p.2⟫_ℝ : ℂ)) * f p.2 l) (μB.prod μE) :=
      ((Complex.continuous_ofReal.measurable.comp (hS_m.comp continuous_norm.measurable)).aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.inner (continuous_const.sub continuous_snd))))).aestronglyMeasurable).mul
        (hfl_int.integrableOn (s := ℰ)).aestronglyMeasurable.comp_snd
    refine hdom.mono' hm (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖p.1‖).1,
      Complex.norm_exp_I_mul_ofReal, mul_one, one_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hS_bd ‖p.1‖).2 (norm_nonneg (f p.2 l))
  have hpull : ∫ k in Metric.ball (0 : Vec3) π,
      (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        (∫ y in ℰ, Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l) =
      ∫ k in Metric.ball (0 : Vec3) π, ∫ y in ℰ,
        (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) * f y l := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hexp : Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
    calc (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y l)
        = (S ‖k‖ : ℂ) * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) * f y l := by ring
      _ = (S ‖k‖ : ℂ) * Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) * f y l := by rw [hexp]
  rw [hpull, integral_integral_swap hF_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_mul_const, ← mul_assoc, Complex.ofReal_inv,
    complex_integral_eq_schwartzKernelS hS_m hS_bd (x - y)]

/-- Squared tail norm `σ_S(x) := ∫_ℰ |Š(x - z)|² dz` (`Setting 8.1` & `Theorem 8.8`). -/
def schwartzTailSigma (S : ℝ → ℝ) (ℰ : Set Vec3) (x : Vec3) : ℝ :=
  ∫ z in ℰ, (schwartzKernelS S (x - z)) ^ 2

lemma schwartzTailSigma_nonneg (S : ℝ → ℝ) (ℰ : Set Vec3) (x : Vec3) :
    0 ≤ schwartzTailSigma S ℰ x :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)

/-- Smooth external mode `r_m(x) := (Š * f_m)(x) ∈ ℂ³` evaluated at `x ∈ ℝ³`
(`Theorem 8.8(0)`). -/
def externalModeEval (S : ℝ → ℝ) (ℰ : Set Vec3) (f : FieldL2C) (x : Vec3) : Vec3C :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun l =>
    ∫ z in ℰ, (schwartzKernelS S (x - z) : ℂ) * f z l

/-- The position-space test vector `g_{x, l}(z) := 1_ℰ(z) Š(x - z) e_l ∈ FieldL2C`
representing `r_m(x)_l = ⟪g_{x, l}, f_m⟫_ℂ`. -/
private lemma tailTestVec_memLp {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    (hℰ_fin : volume ℰ < ⊤) (x : Vec3) (l : Fin 3) :
    MemLp (ℰ.indicator (fun z : Vec3 => (schwartzKernelS S (x - z) : ℂ) • stdBasisC l)) 2 volume := by
  have hcont : Continuous (fun z : Vec3 => (schwartzKernelS S (x - z) : ℂ) • stdBasisC l) :=
    (Complex.continuous_ofReal.comp ((continuous_schwartzKernelS hS_m hS_bd).comp
      (continuous_const.sub continuous_id))).smul continuous_const
  have hbd : ∀ z : Vec3, ‖(schwartzKernelS S (x - z) : ℂ) • stdBasisC l‖ ≤ π / 6 := fun z => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, show ‖stdBasisC l‖ = 1 by simp [stdBasisC], mul_one]
    unfold schwartzKernelS
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hint_le : |∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.cos ⟪k, x - z⟫_ℝ| ≤
        (volume (Metric.ball (0 : Vec3) π)).toReal := by
      calc |∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.cos ⟪k, x - z⟫_ℝ|
          ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖S ‖k‖ * Real.cos ⟪k, x - z⟫_ℝ‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _k in Metric.ball (0 : Vec3) π, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun k _ => ?_
            · refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
              · exact ((hS_m.comp continuous_norm.measurable).mul
                  (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable.norm
              · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (hS_bd ‖k‖).1]
                calc S ‖k‖ * |Real.cos ⟪k, x - z⟫_ℝ|
                    ≤ 1 * 1 := mul_le_mul (hS_bd ‖k‖).2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS_bd ‖k‖).1]
              calc S ‖k‖ * |Real.cos ⟪k, x - z⟫_ℝ|
                  ≤ 1 * 1 := mul_le_mul (hS_bd ‖k‖).2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
        _ = (volume (Metric.ball (0 : Vec3) π)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [volume_ball_vec3 Real.pi_pos] at hint_le
    have hcalc : ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3) = π / 6 := by
      field_simp [Real.pi_pos.ne']; ring
    calc ((2 * π) ^ 3)⁻¹ * |∫ k in Metric.ball (0 : Vec3) π, S ‖k‖ * Real.cos ⟪k, x - z⟫_ℝ|
        ≤ ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = π / 6 := hcalc
  have hm : AEStronglyMeasurable
      (ℰ.indicator (fun z : Vec3 => (schwartzKernelS S (x - z) : ℂ) • stdBasisC l)) volume :=
    hcont.aestronglyMeasurable.indicator hℰ
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdom : Integrable (ℰ.indicator (fun _ : Vec3 => (π / 6) ^ 2)) volume := by
    rw [integrable_indicator_iff hℰ]
    exact integrableOn_const hℰ_fin.ne
  refine hdom.mono' (hm.norm.pow 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : z ∈ ℰ
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd z) 2
  · simp [Set.indicator_of_notMem hz]

/-- `L²` tail test vector `g_{x, l}(z) = 1_ℰ(z) Š(x - z) e_l`. -/
def tailTestVec {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    (x : Vec3) (l : Fin 3) : FieldL2C :=
  (tailTestVec_memLp hS_m hS_bd hℰ hℰ_fin x l).toLp _

lemma tailTestVec_norm_sq {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    (x : Vec3) (l : Fin 3) :
    ‖tailTestVec hS_m hS_bd hℰ hℰ_fin x l‖ ^ 2 = schwartzTailSigma S ℰ x := by
  have hsq : ((‖tailTestVec hS_m hS_bd hℰ hℰ_fin x l‖ ^ 2 : ℝ) : ℂ) =
      ⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tailTestVec hS_m hS_bd hℰ hℰ_fin x l)).symm
  have hL2 : ⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ =
      ((schwartzTailSigma S ℰ x : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun z : Vec3 => ⟪(tailTestVec hS_m hS_bd hℰ hℰ_fin x l : Vec3 → Vec3C) z,
        (tailTestVec hS_m hS_bd hℰ hℰ_fin x l : Vec3 → Vec3C) z⟫_ℂ) =ᵐ[volume]
        fun z => ((ℰ.indicator (fun z => (schwartzKernelS S (x - z)) ^ 2) z : ℝ) : ℂ) := by
      filter_upwards [(tailTestVec_memLp hS_m hS_bd hℰ hℰ_fin x l).coeFn_toLp] with z hz
      dsimp only [tailTestVec]
      rw [hz]
      by_cases hm : z ∈ ℰ
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          norm_smul, Complex.norm_real, Real.norm_eq_abs,
          show ‖stdBasisC l‖ = 1 by simp [stdBasisC], mul_one]
        change ((|schwartzKernelS S (x - z)| : ℝ) : ℂ) ^ 2 = ((schwartzKernelS S (x - z) ^ 2 : ℝ) : ℂ)
        rw [← Complex.ofReal_pow, sq_abs]
      · simp [Set.indicator_of_notMem hm]
    rw [integral_congr_ae hae]
    have hof : ∫ z : Vec3, ((ℰ.indicator (fun z => (schwartzKernelS S (x - z)) ^ 2) z : ℝ) : ℂ) =
        ((∫ z : Vec3, ℰ.indicator (fun z => (schwartzKernelS S (x - z)) ^ 2) z : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, integral_indicator hℰ]
    rfl
  exact Complex.ofReal_injective (hsq.trans hL2)

lemma inner_tailTestVec_eq {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    (f : FieldL2C) (x : Vec3) (l : Fin 3) :
    ⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, f⟫_ℂ = externalModeEval S ℰ f x l := by
  rw [L2.inner_def]
  have hae : (fun z : Vec3 => ⟪(tailTestVec hS_m hS_bd hℰ hℰ_fin x l : Vec3 → Vec3C) z, f z⟫_ℂ) =ᵐ[volume]
      ℰ.indicator (fun z => (schwartzKernelS S (x - z) : ℂ) * f z l) := by
    filter_upwards [(tailTestVec_memLp hS_m hS_bd hℰ hℰ_fin x l).coeFn_toLp] with z hz
    dsimp only [tailTestVec]
    rw [hz]
    by_cases hm : z ∈ ℰ
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left, Complex.conj_ofReal]
      have hstd : ⟪stdBasisC l, f z⟫_ℂ = f z l := by simp [stdBasisC, PiLp.inner_apply]
      rw [hstd]
    · simp [Set.indicator_of_notMem hm]
  rw [integral_congr_ae hae, integral_indicator hℰ]
  rfl

/-- Band-limitation of `smoothBandOp`: if `S r = 0` for `r > π`, then
`(vecPhysFourierₗᵢ (smoothBandOp f)) k = 0` a.e. outside `Metric.ball 0 π`. -/
lemma smoothBandOp_bandLimited_ae {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0) (f : FieldL2C) :
    ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (smoothBandOp hS_m hS_bd f)) k = 0 := by
  have heq : vecPhysFourierₗᵢ (smoothBandOp hS_m hS_bd f) =
      momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f) := by
    simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
  have hsphere : (Metric.sphere (0 : Vec3) π)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact Measure.addHaar_sphere volume (0 : Vec3) π
  filter_upwards [hsphere, momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f)] with k hk_sph h1 hnot
  rw [heq, h1]
  have hge : π ≤ ‖k‖ := by
    simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnot
  have hne : ‖k‖ ≠ π := fun h => hk_sph (by simpa [Metric.mem_sphere, dist_zero_right] using h)
  have hgt : π < ‖k‖ := lt_of_le_of_ne hge hne.symm
  rw [hS_supp ‖k‖ hgt, Complex.ofReal_zero, zero_smul]

/-- **Paper II, Theorem 8.8(ii)(a) (`thm:gauge`)**:
for any orthonormal eigenvectors `{v_m}` of `X = S P_σ S` with eigenvalues `μ_m ≥ t₀ > 0`
and Leray preimages `f_m = μ_m⁻¹ P_σ S v_m`, the smooth external modes `r_m = Š * f_m` satisfy
`∑_m ‖r_m(x)‖² ≤ (3 / t₀) σ_S(x)` for every `x ∈ ℝ³`. -/
theorem thm_gauge_ii_a {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m) (x : Vec3) :
    let f : Fin M → FieldL2C := fun m =>
      (((μ m)⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
    ∑ m : Fin M, ‖externalModeEval S ℰ (f m) x‖ ^ 2 ≤
      (3 / t₀) * schwartzTailSigma S ℰ x := by
  intro f
  have hμ_pos : ∀ m, 0 < μ m := fun m => lt_of_lt_of_le ht₀ (hμ m)
  let e : Fin M → FieldL2C := fun m =>
    (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
  have he : Orthonormal ℂ e := externalOp_preimages_orthonormal hS_m hS_bd hℰ hv hμ_pos heig
  have hfe : ∀ m, f m = (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ) • e m := fun m => by
    dsimp only [f, e]
    rw [smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hμ_pos m).le]
  have hsplit : ∑ m : Fin M, ‖externalModeEval S ℰ (f m) x‖ ^ 2 =
      ∑ l : Fin 3, ∑ m : Fin M, ‖⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, f m⟫_ℂ‖ ^ 2 := by
    simp_rw [norm_sq_vecC, inner_tailTestVec_eq]
    rw [Finset.sum_comm]
  rw [hsplit]
  have hcomp : ∀ l : Fin 3,
      ∑ m : Fin M, ‖⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, f m⟫_ℂ‖ ^ 2 ≤
        t₀⁻¹ * schwartzTailSigma S ℰ x := fun l => by
    calc ∑ m : Fin M, ‖⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, f m⟫_ℂ‖ ^ 2
        = ∑ m : Fin M, (μ m)⁻¹ * ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hfe m, inner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, inv_pow,
            Real.sq_sqrt (hμ_pos m).le, ← inner_conj_symm (e m), Complex.norm_conj]
      _ ≤ ∑ m : Fin M, t₀⁻¹ * ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (inv_anti₀ ht₀ (hμ m)) (sq_nonneg _)
      _ = t₀⁻¹ * ∑ m : Fin M, ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ t₀⁻¹ * ‖tailTestVec hS_m hS_bd hℰ hℰ_fin x l‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (he.sum_inner_products_le _) (inv_nonneg.2 ht₀.le)
      _ = t₀⁻¹ * schwartzTailSigma S ℰ x := by rw [tailTestVec_norm_sq]
  calc ∑ l : Fin 3, ∑ m : Fin M, ‖⟪tailTestVec hS_m hS_bd hℰ hℰ_fin x l, f m⟫_ℂ‖ ^ 2
      ≤ ∑ _l : Fin 3, t₀⁻¹ * schwartzTailSigma S ℰ x := Finset.sum_le_sum fun l _ => hcomp l
    _ = (3 / t₀) * schwartzTailSigma S ℰ x := by simp [div_eq_mul_inv]; ring

/-- Representation of the component mode vector `h_l = ∑ m, r_m(x)_l • v_m` as `S u_l` with
`u_l ∈ leraySubspace ℰ` and `‖u_l‖² ≤ t₀⁻² σ_S(x)` (`Theorem 8.8`, Step 4). -/
lemma thm_gauge_mode_preimage {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m) (x : Vec3) (l : Fin 3) :
    let f : Fin M → FieldL2C := fun m =>
      (((μ m)⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
    let h_l : FieldL2C := ∑ m : Fin M, (externalModeEval S ℰ (f m) x l) • v m
    ∃ u_l : FieldL2C, u_l ∈ leraySubspace ℰ ∧
      smoothBandOp hS_m hS_bd u_l = h_l ∧
      ‖u_l‖ ^ 2 ≤ schwartzTailSigma S ℰ x / t₀ ^ 2 := by
  intro f h_l
  have hμ_pos : ∀ m, 0 < μ m := fun m => lt_of_lt_of_le ht₀ (hμ m)
  let e : Fin M → FieldL2C := fun m =>
    (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
  have he : Orthonormal ℂ e := externalOp_preimages_orthonormal hS_m hS_bd hℰ hv hμ_pos heig
  have hfe : ∀ m, f m = (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ) • e m := fun m => by
    dsimp only [f, e]
    rw [smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hμ_pos m).le]
  let u_l : FieldL2C := ∑ m : Fin M, (externalModeEval S ℰ (f m) x l) • f m
  refine ⟨u_l, ?_, ?_, ?_⟩
  · refine (leraySubspace ℰ).sum_mem fun m _ => (leraySubspace ℰ).smul_mem _ ?_
    exact (thm_gauge_part0_and_infrared hS_m hS_bd hℰ hℰ_fin ht₀ (hμ m) (heig m)).1
  · dsimp only [u_l, h_l]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, (thm_gauge_part0_and_infrared hS_m hS_bd hℰ hℰ_fin ht₀ (hμ m) (heig m)).2.1]
  · -- Expand `u_l` in the orthonormal system `{e_m}` and apply Bessel's inequality.
    let coeff : Fin M → ℂ := fun m =>
      externalModeEval S ℰ (f m) x l * (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ)
    have hu_eq : u_l = ∑ m : Fin M, coeff m • e m := by
      dsimp only [u_l, coeff]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hfe m, smul_smul]
    have hnorm_u : ‖u_l‖ ^ 2 = ∑ m : Fin M, ‖coeff m‖ ^ 2 := by
      have hsq : ((‖u_l‖ ^ 2 : ℝ) : ℂ) = ⟪u_l, u_l⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u_l).symm
      have hin : ⟪u_l, u_l⟫_ℂ = ((∑ m : Fin M, ‖coeff m‖ ^ 2 : ℝ) : ℂ) := by
        rw [hu_eq, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 he]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
      exact Complex.ofReal_injective (hsq.trans hin)
    rw [hnorm_u]
    calc ∑ m : Fin M, ‖coeff m‖ ^ 2
        = ∑ m : Fin M, (μ m)⁻¹ ^ 2 * ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [coeff]
          rw [← inner_tailTestVec_eq hS_m hS_bd hℰ hℰ_fin (f m) x l, hfe m, inner_smul_right,
            norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, mul_pow, inv_pow,
            Real.sq_sqrt (hμ_pos m).le, ← inner_conj_symm (e m), Complex.norm_conj]
          ring
      _ ≤ ∑ m : Fin M, t₀⁻¹ ^ 2 * ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.2 (hμ_pos m).le) (inv_anti₀ ht₀ (hμ m)) 2) (sq_nonneg _)
      _ = t₀⁻¹ ^ 2 * ∑ m : Fin M, ‖⟪e m, tailTestVec hS_m hS_bd hℰ hℰ_fin x l⟫_ℂ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ t₀⁻¹ ^ 2 * ‖tailTestVec hS_m hS_bd hℰ hℰ_fin x l‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (he.sum_inner_products_le _) (sq_nonneg _)
      _ = schwartzTailSigma S ℰ x / t₀ ^ 2 := by
          rw [tailTestVec_norm_sq, inv_pow, div_eq_inv_mul]

/-- **Paper II, Theorem 8.8(ii)(b) (`thm:gauge`)**:
free-vacuum covariance trace bound
`∑_{l=1}^3 ½ ‖ω^{-1/2} h_l‖² ≤ (3 N_ℰ / (2 t₀²)) σ_S(x)`, where `h_l = ∑_m r_m(x)_l v_m`
and `N_ℰ = (2 (1 + V_S) / π) D`. -/
theorem thm_gauge_ii_b {S S2' : ℝ → ℝ}
    (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (hS_cont : ContinuousOn S (Icc 0 π)) (hS0 : S 0 = 1) (hSπ : S π = 0)
    (hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun t => S t ^ 2) (S2' k) k)
    (hS2'_int : IntervalIntegrable S2' volume 0 π)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ ℰ, ∀ y ∈ ℰ, ‖x - y‖ ≤ D)
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m) (x : Vec3) :
    let f : Fin M → FieldL2C := fun m =>
      (((μ m)⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
    let h_l : Fin 3 → FieldL2C := fun l => ∑ m : Fin M, (externalModeEval S ℰ (f m) x l) • v m
    let N_ℰ : ℝ := (2 * (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / π) * D
    ∑ l : Fin 3, (1 / 2 : ℝ) *
        ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ (h_l l)) k‖ ^ 2 / ‖k‖ ≤
      (3 * N_ℰ / (2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by
  intro f h_l N_ℰ
  have hS_le : ∀ k ∈ Icc (0 : ℝ) π, |S k| ≤ 1 := fun k _ => by
    rw [abs_of_nonneg (hS_bd k).1]; exact (hS_bd k).2
  have hVS_nn : 0 ≤ ∫ k in (0 : ℝ)..π, |S2' k| :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  have hN_nn : 0 ≤ N_ℰ := by dsimp only [N_ℰ]; positivity
  have hcomp : ∀ l : Fin 3,
      (1 / 2 : ℝ) * ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ (h_l l)) k‖ ^ 2 / ‖k‖ ≤
        (N_ℰ / (2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := fun l => by
    obtain ⟨u_l, hu_mem, hSu, hu_norm⟩ :=
      thm_gauge_mode_preimage hS_m hS_bd hℰ hℰ_fin ht₀ hμ hv heig x l
    -- Since `u_l ∈ leraySubspace ℰ`, `vecPhysFourierₗᵢ (h_l l) = (S ‖k‖) • Π(k) (vecPhysFourierₗᵢ u_l)` a.e.
    have htr_ae : ∀ᵐ k : Vec3, transverseProjC k ((vecPhysFourierₗᵢ u_l) k) = (vecPhysFourierₗᵢ u_l) k := by
      have hfix : transverseProjInf u_l = u_l := mem_transverseSubspaceInf_iff.1 hu_mem.1
      have hmom : momTransverseProjInf (vecPhysFourierₗᵢ u_l) = vecPhysFourierₗᵢ u_l := by
        have h1 := congrArg vecPhysFourierₗᵢ hfix
        simpa [transverseProjInf] using h1
      filter_upwards [momTransverseProjInf_coeFn_ae (vecPhysFourierₗᵢ u_l)] with k hk
      rw [← hk, hmom]
    have hhl_ae : (fun k : Vec3 => ‖(vecPhysFourierₗᵢ (h_l l)) k‖ ^ 2 / ‖k‖) =ᵐ[volume.restrict (Metric.ball 0 π)]
        fun k => (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ u_l) k)‖ ^ 2 := by
      have hhl_eq : vecPhysFourierₗᵢ (h_l l) = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ u_l) := by
        dsimp only [h_l]
        rw [← hSu]
        simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [ae_restrict_of_ae (momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ u_l)),
        ae_restrict_of_ae htr_ae] with k h1 h2
      rw [hhl_eq, h1, h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1, mul_pow]
      ring
    rw [integral_congr_ae hhl_ae]
    have hb := lemma_607N_operator_bound hS_cont hS0 hSπ hS_le hderiv hS2'_int hℰ hℰ_fin hD hdiam hu_mem.2
    have h1 : (1 / 2 : ℝ) * (N_ℰ * ‖u_l‖ ^ 2) ≤ (1 / 2 : ℝ) * (N_ℰ * (schwartzTailSigma S ℰ x / t₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hN_nn) (by norm_num)
    have h2 : (1 / 2 : ℝ) * (N_ℰ * (schwartzTailSigma S ℰ x / t₀ ^ 2)) =
        (N_ℰ / (2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by ring
    linarith
  calc ∑ l : Fin 3, (1 / 2 : ℝ) *
        ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ (h_l l)) k‖ ^ 2 / ‖k‖
      ≤ ∑ _l : Fin 3, (N_ℰ / (2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x :=
        Finset.sum_le_sum fun l _ => hcomp l
    _ = (3 * N_ℰ / (2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by simp; ring

/-- **Paper II, Theorem 8.8(ii)(c) (`thm:gauge`)**:
external-ground-state variance bound
`(c ᾱ / 2) ∑_{l=1}^3 ½ ⟨c_l, ω_ee⁻¹ c_l⟩ ≤ (3 c ᾱ D / (4 √2 t₀²)) σ_S(x)`,
when the real coefficients `c_l m := (r_m(x)_l).re` satisfy `r_m(x)_l = (c_l m : ℂ)`. -/
theorem thm_gauge_ii_c {S : ℝ → ℝ}
    (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ ℰ, ∀ y ∈ ℰ, ‖x - y‖ ≤ D)
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ c_kin α_bar : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hc_nn : 0 ≤ c_kin) (hα_nn : 0 ≤ α_bar)
    (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m)
    (x : Vec3)
    (hreal : ∀ (m : Fin M) (l : Fin 3),
      let f_m : FieldL2C := (((μ m)⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
      (externalModeEval S ℰ f_m x l).im = 0) :
    let hband : ∀ m : Fin M, ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (v m)) k = 0 :=
      fun m => by
        have hSf := (thm_gauge_part0_and_infrared hS_m hS_bd hℰ hℰ_fin ht₀ (hμ m) (heig m)).2.1
        rw [← hSf]
        exact smoothBandOp_bandLimited_ae hS_m hS_bd hS_supp _
    let hK := externalDispMatrix_posDef hv hband
    let f : Fin M → FieldL2C := fun m =>
      (((μ m)⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))
    let coeffR : Fin 3 → Fin M → ℝ := fun l m => (externalModeEval S ℰ (f m) x l).re
    (c_kin * α_bar / 2) * ∑ l : Fin 3, (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l) ≤
      (3 * c_kin * α_bar * D / (4 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by
  intro hband hK f coeffR
  have hσ_nn : 0 ≤ schwartzTailSigma S ℰ x := schwartzTailSigma_nonneg S ℰ x
  have hcomp : ∀ l : Fin 3,
      (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l) ≤
        (D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := fun l => by
    obtain ⟨u_l, hu_mem, hSu, hu_norm⟩ :=
      thm_gauge_mode_preimage hS_m hS_bd hℰ hℰ_fin ht₀ hμ hv heig x l
    have hcoeff_eq : ∀ m, ((coeffR l m : ℝ) : ℂ) = externalModeEval S ℰ (f m) x l := fun m => by
      apply Complex.ext
      · simp [coeffR]
      · exact (hreal m l).symm
    let h_l : FieldL2C := ∑ m : Fin M, (coeffR l m : ℂ) • v m
    have hhl_eq_Su : smoothBandOp hS_m hS_bd u_l = h_l := by
      rw [hSu]; dsimp only [h_l]; exact Finset.sum_congr rfl fun m _ => by rw [hcoeff_eq m]
    have hnewt := newton_kernel_operator_bound hℰ hℰ_fin hD hdiam hu_mem.2
    have hhl_fourier : ∀ᵐ k : Vec3, ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2 ≤
        ‖(vecPhysFourierₗᵢ u_l) k‖ ^ 2 / ‖k‖ ^ 2 := by
      have h1 : vecPhysFourierₗᵢ h_l = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ u_l) := by
        rw [← hhl_eq_Su]
        simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ u_l)] with k hk
      rw [h1, hk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1, mul_pow]
      have hS2 : S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖(vecPhysFourierₗᵢ u_l) k‖]) (sq_nonneg _)
    have hinv_int : IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := by
      refine hnewt.1.integrableOn.mono' ?_ ?_
      · exact (((Lp.memLp (vecPhysFourierₗᵢ h_l)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
          (continuous_norm.measurable.pow_const 2).aemeasurable).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_of_ae hhl_fourier] with k hk
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hk
    have hschur := (schur_complement_external_inv_sq hv hband (coeffR l) hinv_int).2
    have hnorm_h_le : ‖h_l‖ ≤ Real.sqrt (schwartzTailSigma S ℰ x) / t₀ := by
      have h1 : ‖h_l‖ ≤ ‖u_l‖ := by rw [← hhl_eq_Su]; exact smoothBandOp_norm_le hS_m hS_bd u_l
      have h2 : ‖u_l‖ ≤ Real.sqrt (schwartzTailSigma S ℰ x) / t₀ := by
        have hsq : ‖u_l‖ ^ 2 ≤ (Real.sqrt (schwartzTailSigma S ℰ x) / t₀) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hσ_nn]; exact hu_norm
        have hrhs_nn : 0 ≤ Real.sqrt (schwartzTailSigma S ℰ x) / t₀ := by positivity
        nlinarith [norm_nonneg u_l]
      exact h1.trans h2
    have hint_le : ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2 ≤
        (D ^ 2 / 2) * (schwartzTailSigma S ℰ x / t₀ ^ 2) := by
      calc ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2
          ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ u_l) k‖ ^ 2 / ‖k‖ ^ 2 :=
            integral_mono_ae hinv_int hnewt.1.integrableOn (ae_restrict_of_ae hhl_fourier)
        _ ≤ ∫ k : Vec3, ‖(vecPhysFourierₗᵢ u_l) k‖ ^ 2 / ‖k‖ ^ 2 :=
            setIntegral_le_integral hnewt.1 (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        _ ≤ (D ^ 2 / 2) * ‖u_l‖ ^ 2 := hnewt.2
        _ ≤ (D ^ 2 / 2) * (schwartzTailSigma S ℰ x / t₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_norm (by positivity)
    have hsqrt_le : Real.sqrt (∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2) ≤
        D * Real.sqrt (schwartzTailSigma S ℰ x) / (Real.sqrt 2 * t₀) := by
      have h1 := Real.sqrt_le_sqrt hint_le
      have hrhs : Real.sqrt ((D ^ 2 / 2) * (schwartzTailSigma S ℰ x / t₀ ^ 2)) =
          D * Real.sqrt (schwartzTailSigma S ℰ x) / (Real.sqrt 2 * t₀) := by
        have hrew : (D ^ 2 / 2) * (schwartzTailSigma S ℰ x / t₀ ^ 2) =
            (D / (Real.sqrt 2 * t₀)) ^ 2 * schwartzTailSigma S ℰ x := by
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rwa [hrhs] at h1
    calc (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l)
        ≤ (1 / 2 : ℝ) * ‖h_l‖ *
            Real.sqrt (∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ h_l) k‖ ^ 2 / ‖k‖ ^ 2) := hschur
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt (schwartzTailSigma S ℰ x) / t₀) *
            (D * Real.sqrt (schwartzTailSigma S ℰ x) / (Real.sqrt 2 * t₀)) := by
          have h1 := mul_le_mul hnorm_h_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          linarith
      _ = (D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by
          have hsq := Real.mul_self_sqrt hσ_nn
          have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
          field_simp [ht₀.ne', hsqrt2_ne]
          nlinarith [hsq]
  have hsum : ∑ l : Fin 3, (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l) ≤
      (3 * D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by
    calc ∑ l : Fin 3, (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l)
        ≤ ∑ _l : Fin 3, (D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x :=
          Finset.sum_le_sum fun l _ => hcomp l
      _ = (3 * D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by simp; ring
  calc (c_kin * α_bar / 2) * ∑ l : Fin 3, (1 / 2 : ℝ) * dotProduct (coeffR l) (posDefInvSqrt hK *ᵥ coeffR l)
      ≤ (c_kin * α_bar / 2) * ((3 * D / (2 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 * c_kin * α_bar * D / (4 * Real.sqrt 2 * t₀ ^ 2)) * schwartzTailSigma S ℰ x := by ring

/-- **Paper II, Corollary 8.9 (`cor:far`)** (generalized to any bounded measurable `ℰ` and `η ∈ (0, 1)`):
1. At `η = μ / (16 E_box)` (`0 < μ ≤ E_box`), `0 < η < 1` and
   `κ_η = (c ᾱ / 2) (η⁻¹ - 1) ≤ (8 c ᾱ E_box) / μ`.
2. If `dist(x, ℰ) ≥ D_sep` and `|Š(w)| ≤ M_S` for `‖w‖ ≥ D_sep`, then
   `σ_S(x) ≤ vol(ℰ) M_S²`. -/
theorem cor_far_kappa_and_sigma {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {c_kin α_bar μ E_box D_sep M_S : ℝ}
    (hc_nn : 0 ≤ c_kin) (hα_nn : 0 ≤ α_bar) (hμ : 0 < μ) (hμE : μ ≤ E_box) (_hMS : 0 ≤ M_S)
    {x : Vec3} (hdist : ∀ z ∈ ℰ, D_sep ≤ ‖x - z‖)
    (htail : ∀ w : Vec3, D_sep ≤ ‖w‖ → |schwartzKernelS S w| ≤ M_S) :
    let η : ℝ := μ / (16 * E_box)
    0 < η ∧ η < 1 ∧
    (c_kin * α_bar / 2) * (η⁻¹ - 1) ≤ 8 * c_kin * α_bar * E_box / μ ∧
    schwartzTailSigma S ℰ x ≤ (volume ℰ).toReal * M_S ^ 2 := by
  intro η
  have hE : 0 < E_box := lt_of_lt_of_le hμ hμE
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lt1 : η < 1 := by
    dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  have hκ : (c_kin * α_bar / 2) * (η⁻¹ - 1) ≤ 8 * c_kin * α_bar * E_box / μ := by
    have hinv : η⁻¹ = 16 * E_box / μ := by dsimp only [η]; rw [inv_div]
    rw [hinv]
    have hle : (16 * E_box / μ - 1) ≤ 16 * E_box / μ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ c_kin * α_bar / 2 by positivity)
    calc (c_kin * α_bar / 2) * (16 * E_box / μ - 1)
        ≤ (c_kin * α_bar / 2) * (16 * E_box / μ) := h1
      _ = 8 * c_kin * α_bar * E_box / μ := by ring
  have hσ : schwartzTailSigma S ℰ x ≤ (volume ℰ).toReal * M_S ^ 2 := by
    unfold schwartzTailSigma
    have hcont : Continuous (fun z : Vec3 => (schwartzKernelS S (x - z)) ^ 2) :=
      ((continuous_schwartzKernelS hS_m hS_bd).comp (continuous_const.sub continuous_id)).pow 2
    have hint : IntegrableOn (fun z : Vec3 => (schwartzKernelS S (x - z)) ^ 2) ℰ volume := by
      refine (integrableOn_const (C := M_S ^ 2) hℰ_fin.ne).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hℰ] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (htail (x - z) (hdist z hz)) 2
    calc ∫ z in ℰ, (schwartzKernelS S (x - z)) ^ 2
        ≤ ∫ _z in ℰ, M_S ^ 2 := by
          refine setIntegral_mono_on hint (integrableOn_const hℰ_fin.ne) hℰ fun z hz => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (htail (x - z) (hdist z hz)) 2
      _ = (volume ℰ).toReal * M_S ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
  exact ⟨hη_pos, hη_lt1, hκ, hσ⟩

/-! ### 4. Bathtub Rearrangement and Lemma 8.7 (`lem:trace`), Second Claim -/

/-- **Elementary Bathtub Radial Rearrangement on `ℝ³`**:
for any measurable set `ℰ ⊆ Vec3` with `volume ℰ ≤ volume (Metric.ball 0 R)` (`R > 0`) and any
nonnegative measurable function `f : ℝ → ℝ` that is antitone on `[0, ∞)` and integrable on
`Metric.ball 0 R` (as `w ↦ f ‖w‖`),
`∫ y' in ℰ, f ‖y - y'‖ ≤ ∫ w in Metric.ball (0 : Vec3) R, f ‖w‖` for every `y ∈ ℝ³`. -/
theorem bathtub_radial_rearrangement {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {R : ℝ} (hR : 0 < R) (hvol : volume ℰ ≤ volume (Metric.ball (0 : Vec3) R))
    {f : ℝ → ℝ} (hf_m : Measurable f) (hf_nn : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_anti : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → f r₂ ≤ f r₁)
    (hf_intB : IntegrableOn (fun w : Vec3 => f ‖w‖) (Metric.ball (0 : Vec3) R) volume)
    (y : Vec3) :
    ∫ y' in ℰ, f ‖y - y'‖ ≤ ∫ w in Metric.ball (0 : Vec3) R, f ‖w‖ := by
  let B : Set Vec3 := Metric.ball (0 : Vec3) R
  let A : Set Vec3 := (fun y' : Vec3 => y - y') '' ℰ
  have hmp_sub : MeasurePreserving (fun y' : Vec3 => y - y') volume volume := by
    have hcomp := (MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (-y)).comp
      (Measure.measurePreserving_neg (volume : Measure Vec3))
    have hfun : ((fun w : Vec3 => w - -y) ∘ fun y' : Vec3 => -y') = fun y' => y - y' := by
      funext y'; simp only [Function.comp_apply, sub_neg_eq_add]; abel
    rwa [hfun] at hcomp
  have hemb : MeasurableEmbedding (fun y' : Vec3 => y - y') :=
    (Homeomorph.subLeft y).measurableEmbedding
  have hA_meas : MeasurableSet A := hemb.measurableSet_image.2 hℰ
  have hA_pre : A = (fun w : Vec3 => y - w) ⁻¹' ℰ := by
    ext w; simp only [A, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y', hy', h⟩ => by rw [← h, sub_sub_cancel]; exact hy',
      fun hw => ⟨y - w, hw, sub_sub_cancel y w⟩⟩
  have hA_vol : volume A = volume ℰ := by
    rw [hA_pre]; exact hmp_sub.measure_preimage hℰ.nullMeasurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hA_fin : volume A < ⊤ := lt_of_le_of_lt (hA_vol ▸ hvol) hB_fin
  have hrew : ∫ y' in ℰ, f ‖y - y'‖ = ∫ w in A, f ‖w‖ :=
    (hmp_sub.setIntegral_image_emb hemb (fun w : Vec3 => f ‖w‖) ℰ).symm
  rw [hrew]
  -- Split `A = (A ∩ B) ∪ (A \ B)` and `B = (A ∩ B) ∪ (B \ A)`.
  have hA_split : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
  have hB_split : B = (A ∩ B) ∪ (B \ A) := by
    rw [Set.inter_comm]; exact (Set.inter_union_sdiff B A).symm
  have hint_AB : IntegrableOn (fun w : Vec3 => f ‖w‖) (A ∩ B) volume :=
    hf_intB.mono_set Set.inter_subset_right
  have hint_BA : IntegrableOn (fun w : Vec3 => f ‖w‖) (B \ A) volume :=
    hf_intB.mono_set Set.sdiff_subset
  have hint_AdB : IntegrableOn (fun w : Vec3 => f ‖w‖) (A \ B) volume := by
    have hfin : volume (A \ B) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hA_fin
    refine (integrableOn_const (C := f R) hfin.ne).mono'
      (hf_m.comp continuous_norm.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hA_meas.diff measurableSet_ball)] with w hw
    have hge : R ≤ ‖w‖ := by simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hw.2
    rw [Real.norm_of_nonneg (hf_nn ‖w‖ (norm_nonneg w))]
    exact hf_anti R ‖w‖ hR.le hge
  have hIntA : ∫ w in A, f ‖w‖ = (∫ w in A ∩ B, f ‖w‖) + ∫ w in A \ B, f ‖w‖ := by
    conv_lhs => rw [hA_split]
    exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2)
      (hA_meas.diff measurableSet_ball) hint_AB hint_AdB
  have hIntB : ∫ w in B, f ‖w‖ = (∫ w in A ∩ B, f ‖w‖) + ∫ w in B \ A, f ‖w‖ := by
    conv_lhs => rw [hB_split]
    exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.1)
      (measurableSet_ball.diff hA_meas) hint_AB hint_BA
  -- Compare `∫_{A \ B} f ≤ f R * vol(A \ B) ≤ f R * vol(B \ A) ≤ ∫_{B \ A} f`.
  have hvol_diff : (volume (A \ B)).toReal ≤ (volume (B \ A)).toReal := by
    have hvolA : volume A = volume (A ∩ B) + volume (A \ B) := by
      conv_lhs => rw [hA_split]
      exact measure_union (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2) (hA_meas.diff measurableSet_ball)
    have hvolB : volume B = volume (A ∩ B) + volume (B \ A) := by
      conv_lhs => rw [hB_split]
      exact measure_union (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.1)
        (measurableSet_ball.diff hA_meas)
    have hle : volume (A \ B) ≤ volume (B \ A) := by
      have h1 : volume (A ∩ B) + volume (A \ B) ≤ volume (A ∩ B) + volume (B \ A) := by
        rw [← hvolA, ← hvolB, hA_vol]; exact hvol
      have hfin_int : volume (A ∩ B) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hB_fin).ne
      exact (ENNReal.add_le_add_iff_left hfin_int).1 h1
    exact ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_fin).ne hle
  have hupper : ∫ w in A \ B, f ‖w‖ ≤ f R * (volume (A \ B)).toReal := by
    have hfin : volume (A \ B) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hA_fin
    calc ∫ w in A \ B, f ‖w‖
        ≤ ∫ _w in A \ B, f R := by
          refine setIntegral_mono_on hint_AdB (integrableOn_const hfin.ne)
            (hA_meas.diff measurableSet_ball) fun w hw => ?_
          have hge : R ≤ ‖w‖ := by simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hw.2
          exact hf_anti R ‖w‖ hR.le hge
      _ = f R * (volume (A \ B)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hlower : f R * (volume (B \ A)).toReal ≤ ∫ w in B \ A, f ‖w‖ := by
    have hfin : volume (B \ A) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_fin
    calc f R * (volume (B \ A)).toReal
        = ∫ _w in B \ A, f R := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ w in B \ A, f ‖w‖ := by
          refine setIntegral_mono_on (integrableOn_const hfin.ne) hint_BA
            (measurableSet_ball.diff hA_meas) fun w hw => ?_
          have hlt : ‖w‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hw.1
          exact hf_anti ‖w‖ R (norm_nonneg w) hlt.le
  have hmid : f R * (volume (A \ B)).toReal ≤ f R * (volume (B \ A)).toReal :=
    mul_le_mul_of_nonneg_left hvol_diff (hf_nn R hR.le)
  linarith

/-- Closed axis-aligned cube of center `c` and side `L > 0` has volume `L³ ≤ vol(B(0, √3 L / 2))`
(elementary isodiametric bound for cubes without geometric measure theory). -/
lemma volume_cube_le_ball_half_diam (c : Vec3) {L : ℝ} (hL : 0 < L) :
    let Q : Set Vec3 := {x | ∀ i : Fin 3, x i ∈ Set.Icc (c i - L / 2) (c i + L / 2)}
    volume Q ≤ volume (Metric.ball (0 : Vec3) (Real.sqrt 3 * L / 2)) := by
  intro Q
  have hR_pos : 0 < Real.sqrt 3 * L / 2 := by positivity
  -- Compute `volume Q = ENNReal.ofReal (L ^ 3)` via `volume_closedBox`.
  have hQ_vol : volume Q = ENNReal.ofReal (L ^ 3) := by
    have hbox : Q = closedBox (fun i => c i - L / 2) (fun i => c i + L / 2) := by
      ext x; simp [Q, mem_closedBox]
    rw [hbox, volume_closedBox]
    have hlen : ∀ i : Fin 3, ENNReal.ofReal ((c i + L / 2) - (c i - L / 2)) = ENNReal.ofReal L :=
      fun i => by congr 1; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hL.le]
  have hB_vol : volume (Metric.ball (0 : Vec3) (Real.sqrt 3 * L / 2)) =
      ENNReal.ofReal (4 / 3 * π * (Real.sqrt 3 * L / 2) ^ 3) := by
    rw [← volume_ball_vec3 hR_pos, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [hQ_vol, hB_vol]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hcube : 4 / 3 * π * (Real.sqrt 3 * L / 2) ^ 3 = (Real.sqrt 3 * π / 2) * L ^ 3 := by
    have h3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [div_pow, mul_pow, h3]
    ring
  rw [hcube]
  have hcoef : 1 ≤ Real.sqrt 3 * π / 2 := by nlinarith
  nlinarith [pow_pos hL 3]

/-- Globally antitone nonnegative majorant `min(1/4, 1/(π² r²))` for the `ω_π⁻¹` kernel
`(1 - cos(π r)) / (2 π² r²)`, defined piecewise at `r = 2 / π` to avoid `0⁻¹ = 0`. -/
def omegaInvMajorant (r : ℝ) : ℝ :=
  if r ≤ 2 / π then 1 / 4 else 1 / (π ^ 2 * r ^ 2)

lemma omegaInvMajorant_nonneg (r : ℝ) : 0 ≤ omegaInvMajorant r := by
  unfold omegaInvMajorant; split_ifs <;> positivity

lemma omegaInvMajorant_measurable : Measurable omegaInvMajorant := by
  unfold omegaInvMajorant
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))

lemma omegaInvMajorant_antitone {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    omegaInvMajorant r₂ ≤ omegaInvMajorant r₁ := by
  unfold omegaInvMajorant
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exfalso; linarith
  · have hr2_gt : 2 / π < r₂ := not_le.1 h2
    have hr2_pos : 0 < r₂ := lt_trans (by positivity) hr2_gt
    have hpi2 : 4 ≤ π ^ 2 * r₂ ^ 2 := by
      have h1' : 2 < π * r₂ := by
        have := mul_lt_mul_of_pos_left hr2_gt Real.pi_pos
        field_simp [Real.pi_pos.ne'] at this; linarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hr1_pos : 0 < r₁ := lt_trans (by positivity) (not_le.1 h1)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle 2) (sq_nonneg _))

lemma omegaInvMajorant_le_quarter (r : ℝ) : omegaInvMajorant r ≤ 1 / 4 := by
  unfold omegaInvMajorant
  split_ifs with h
  · exact le_rfl
  · have hgt : 2 / π < r := not_le.1 h
    have hr_pos : 0 < r := lt_trans (by positivity) hgt
    have h1 : 2 < π * r := by
      have := mul_lt_mul_of_pos_left hgt Real.pi_pos
      field_simp [Real.pi_pos.ne'] at this; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

lemma omegaInvMajorant_le_inv_pi_sq {r : ℝ} (hr : 0 < r) :
    omegaInvMajorant r ≤ 1 / (π ^ 2 * r ^ 2) := by
  unfold omegaInvMajorant
  split_ifs with h
  · have h1 : π * r ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
      field_simp [Real.pi_pos.ne'] at this; linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_pos Real.pi_pos hr]
  · exact le_rfl

/-- Exact evaluation and domination of `kappaS (fun _ => 1) r` (`appB_cited.tex`, Step 1 of `lem:trace`):
for `r > 0`, `0 ≤ kappaS (fun _ => 1) r ≤ omegaInvMajorant r`. -/
lemma kappaS_one_bounds {r : ℝ} (hr : 0 < r) :
    0 ≤ kappaS (fun _ => 1) r ∧ kappaS (fun _ => 1) r ≤ omegaInvMajorant r := by
  have hint_sin : ∫ k in (0 : ℝ)..π, (1 : ℝ) ^ 2 * Real.sin (k * r) = (1 - Real.cos (r * π)) / r := by
    simp only [one_pow, one_mul]
    have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t : ℝ => (-Real.cos (t * r)) / r) (Real.sin (k * r)) k := fun k _ => by
      have h1 : HasDerivAt (fun t : ℝ => t * r) r k := by simpa using (hasDerivAt_id k).mul_const r
      have h2 := (Real.hasDerivAt_cos (k * r)).comp k h1
      have h3 := h2.neg.div_const r
      convert h3 using 1
      · funext t; simp
      · field_simp [hr.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 π)
    rw [hftc]
    simp only [zero_mul, Real.cos_zero, mul_comm π r]
    ring
  have hval : kappaS (fun _ => 1) r = (1 - Real.cos (r * π)) / (2 * π ^ 2 * r ^ 2) := by
    unfold kappaS
    change (1 / (2 * π ^ 2 * r)) * ∫ k in (0 : ℝ)..π, (1 : ℝ) ^ 2 * Real.sin (k * r) = _
    rw [hint_sin]
    field_simp [hr.ne', Real.pi_pos.ne']
  have hnn : 0 ≤ kappaS (fun _ => 1) r := by
    rw [hval]
    exact div_nonneg (by linarith [Real.cos_le_one (r * π)]) (by positivity)
  have hle_q : kappaS (fun _ => 1) r ≤ 1 / 4 := by
    have h := abs_kappaS_le_quarter (S := fun _ => 1) continuousOn_const (fun _ _ => by norm_num) hr
    rwa [abs_of_nonneg hnn] at h
  have hle_inv : kappaS (fun _ => 1) r ≤ 1 / (π ^ 2 * r ^ 2) := by
    rw [hval]
    have hcos : 1 - Real.cos (r * π) ≤ 2 := by linarith [Real.neg_one_le_cos (r * π)]
    calc (1 - Real.cos (r * π)) / (2 * π ^ 2 * r ^ 2)
        ≤ 2 / (2 * π ^ 2 * r ^ 2) := div_le_div_of_nonneg_right hcos (by positivity)
      _ = 1 / (π ^ 2 * r ^ 2) := by field_simp [hr.ne', Real.pi_pos.ne']
  refine ⟨hnn, ?_⟩
  unfold omegaInvMajorant
  split_ifs
  · exact hle_q
  · exact hle_inv

/-- **Paper II, Appendix E, Step 1 of Lemma 8.7 (`lem:trace`) — region bound**:
for any `y ∈ FieldL2C` supported in a measurable set `ℰ` with `volume ℰ ≤ volume (Metric.ball 0 (D / 2))`
(`D > 0`),
`∫_{|k| < π} ‖(vecPhysFourierₗᵢ y) k‖² / ‖k‖ ≤ (2 D / π) ‖y‖²`. -/
theorem omega_inv_region_bound {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {D : ℝ} (hD : 0 < D) (hvol : volume ℰ ≤ volume (Metric.ball (0 : Vec3) (D / 2)))
    {y : FieldL2C} (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → y x = 0) :
    ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖ ≤
      (2 * D / π) * ‖y‖ ^ 2 := by
  have hℰ_fin : volume ℰ < ⊤ := lt_of_le_of_lt hvol measure_ball_lt_top
  have hy_fb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hsupp
  have hy_int : Integrable (fun x : Vec3 => y x) volume := hy_fb.1
  have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball (0 : Vec3) π) volume := by
    have hval := integral_ball_inv_norm Real.pi_pos
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < 2 * π * π ^ 2 := by positivity
    linarith
  have hκ_meas : Measurable (fun r : ℝ => kappaS (fun _ => 1) r) := by
    have hc : Continuous (fun r : ℝ => ∫ k in (0 : ℝ)..π, (1 : ℝ) ^ 2 * Real.sin (k * r)) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
      · exact fun r => (continuous_const.mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
      · intro r; filter_upwards [ae_restrict_mem measurableSet_Ioc] with k _
        simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (k * r)
      · exact ae_of_all _ fun k => continuous_const.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    unfold kappaS
    exact (measurable_const.div (measurable_const.mul measurable_id)).mul hc.measurable
  have hκC_meas : Measurable (fun r : ℝ => (kappaS (fun _ => 1) r : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hκ_meas
  -- Integral of `omegaInvMajorant ‖w‖` over `B(0, D/2)` is at most `2 D / π`.
  have hmaj_intB : IntegrableOn (fun w : Vec3 => omegaInvMajorant ‖w‖)
      (Metric.ball (0 : Vec3) (D / 2)) volume := by
    refine (integrableOn_const (C := (1 / 4 : ℝ)) measure_ball_lt_top.ne).mono'
      (omegaInvMajorant_measurable.comp continuous_norm.measurable).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (omegaInvMajorant_nonneg _)]
    exact omegaInvMajorant_le_quarter _
  have hmaj_ball_le : ∫ w in Metric.ball (0 : Vec3) (D / 2), omegaInvMajorant ‖w‖ ≤ 2 * D / π := by
    have hint_sq : IntegrableOn (fun w : Vec3 => 1 / (π ^ 2 * ‖w‖ ^ 2))
        (Metric.ball (0 : Vec3) (D / 2)) volume := by
      have hval := integral_ball_inv_norm_sq (show 0 < D / 2 by positivity)
      have h1 : IntegrableOn (fun w : Vec3 => 1 / ‖w‖ ^ 2) (Metric.ball (0 : Vec3) (D / 2)) volume := by
        by_contra hnot
        have h0 := integral_undef hnot
        rw [h0] at hval
        have hpos : 0 < 4 * π * (D / 2) := by positivity
        linarith
      have hrew : (fun w : Vec3 => 1 / (π ^ 2 * ‖w‖ ^ 2)) = fun w => (1 / π ^ 2) * (1 / ‖w‖ ^ 2) := by
        ext w; ring
      rw [hrew]; exact h1.const_mul _
    have h0 : ∀ᵐ w : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) (D / 2))), w ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0)
    calc ∫ w in Metric.ball (0 : Vec3) (D / 2), omegaInvMajorant ‖w‖
        ≤ ∫ w in Metric.ball (0 : Vec3) (D / 2), 1 / (π ^ 2 * ‖w‖ ^ 2) := by
          refine integral_mono_ae hmaj_intB hint_sq ?_
          filter_upwards [h0] with w hw
          exact omegaInvMajorant_le_inv_pi_sq (norm_pos_iff.2 hw)
      _ = (1 / π ^ 2) * ∫ w in Metric.ball (0 : Vec3) (D / 2), 1 / ‖w‖ ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_ball fun w _ => by ring
      _ = (1 / π ^ 2) * (4 * π * (D / 2)) := by
          rw [integral_ball_inv_norm_sq (show 0 < D / 2 by positivity)]
      _ = 2 * D / π := by field_simp [Real.pi_pos.ne']; ring
  -- Bathtub rearrangement gives `∫_{y' ∈ ℰ} omegaInvMajorant ‖x - y'‖ ≤ 2 D / π` for every `x`.
  have hK_bound : ∀ x : Vec3, ∫ y' in ℰ, omegaInvMajorant ‖x - y'‖ ≤ 2 * D / π := fun x =>
    (bathtub_radial_rearrangement hℰ (by positivity) hvol omegaInvMajorant_measurable
      (fun r _ => omegaInvMajorant_nonneg r)
      (fun r₁ r₂ hr₁ hle => omegaInvMajorant_antitone hr₁ hle) hmaj_intB x).trans hmaj_ball_le
  -- Split into 3 components `c : Fin 3`, apply Fubini + `radialFourier3D_kappaS` + Schur's test.
  have hcomp_int_ball : ∀ c : Fin 3,
      IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖)
        (Metric.ball (0 : Vec3) π) volume := fun c => by
    have hm : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖)
        (volume.restrict (Metric.ball 0 π)) :=
      ((((Lp.memLp (fieldCompLp c (vecPhysFourierₗᵢ y))).ae_eq
        (fieldCompLp_coeFn_ae c (vecPhysFourierₗᵢ y))).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
        continuous_norm.measurable.aemeasurable).aestronglyMeasurable.restrict
    refine (hint_inv.const_mul (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖y‖ ^ 2)).mono' hm ?_
    filter_upwards [ae_restrict_of_ae hy_fb.2] with k hkb
    have hc_le : ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 ≤ ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ c) 2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)), mul_one_div]
    exact div_le_div_of_nonneg_right (hc_le.trans hkb) (norm_nonneg k)
  have hsum_eq : (fun k : Vec3 => ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖) =
      fun k => ∑ c : Fin 3, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ := by
    ext k; rw [norm_sq_vecC, Finset.sum_div]
  rw [hsum_eq, integral_finsetSum Finset.univ fun c _ => hcomp_int_ball c]
  have hcomp_bound : ∀ c : Fin 3,
      ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ ≤
        (2 * D / π) * ‖fieldCompLp c y‖ ^ 2 := fun c => by
    let fc : Vec3 → ℂ := fun x => y x c
    have hfc_int : Integrable fc volume := (EuclideanSpace.proj (𝕜 := ℂ) c).integrable_comp hy_int
    have hfc_mem : MemLp fc 2 volume :=
      (Lp.memLp (fieldCompLp c y)).ae_eq (fieldCompLp_coeFn_ae c y)
    have hfc_supp : ∀ᵐ x : Vec3, x ∉ ℰ → fc x = 0 := by
      filter_upwards [hsupp] with x hx hnot; simp [fc, hx hnot]
    let μB := volume.restrict (Metric.ball (0 : Vec3) π)
    let μE := volume.restrict ℰ
    -- Complex Fubini identity: `∫_{ball 0 π} ‖ŷ_c(k)‖² / ‖k‖ = ∫_{ℰ × ℰ} conj(fc x) fc x' kappaS 1 ‖x - x'‖`.
    have hC_eq : ((∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ : ℝ) : ℂ) =
        ∫ p : Vec3 × Vec3, (starRingEnd ℂ (fc p.1)) * fc p.2 *
          (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ) ∂(μE.prod μE) := by
      have hae_k := vecPhysFourierₗᵢ_eq_physFourierInt_ae hy_int c
      have hL : ((∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ : ℝ) : ℂ) =
          (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ k in Metric.ball (0 : Vec3) π,
              (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
                ((starRingEnd ℂ (physFourierInt fc k)) * physFourierInt fc k) := by
        have hof : ∫ k in Metric.ball (0 : Vec3) π, ((‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ : ℝ) : ℂ) =
            ((∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ : ℝ) : ℂ) :=
          integral_ofReal
        rw [← hof, ← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_ball ?_
        filter_upwards [hae_k] with k hk _
        rw [hk, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), mul_pow,
          Complex.conj_mul']
        have hpow : ((2 * π) ^ (-(3 : ℝ) / 2)) ^ 2 = ((2 * π) ^ 3)⁻¹ := by
          rw [sq]; exact rpow_neg_three_halves_mul
        rw [hpow]; push_cast; ring
      rw [hL]
      have hpf_prod : ∀ k : Vec3,
          (starRingEnd ℂ (physFourierInt fc k)) * physFourierInt fc k =
          ∫ p : Vec3 × Vec3,
            (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂(μE.prod μE) := fun k => by
        have hpf_E : physFourierInt fc k =
            ∫ z in ℰ, Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * fc z := by
          unfold physFourierInt
          have hind : (fun z : Vec3 => Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * fc z) =ᵐ[volume]
              ℰ.indicator (fun z => Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * fc z) := by
            filter_upwards [hfc_supp] with z hz
            by_cases hm : z ∈ ℰ
            · rw [Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, hz hm, mul_zero]
          rw [integral_congr_ae hind, integral_indicator hℰ]
        have hconj_E : starRingEnd ℂ (physFourierInt fc k) =
            ∫ z in ℰ, Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) * starRingEnd ℂ (fc z) := by
          rw [hpf_E, ← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
          simp
        rw [hconj_E, hpf_E, ← integral_prod_mul]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        have hexp : Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) =
            Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
        calc (Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) * (starRingEnd ℂ) (fc p.1)) *
              (Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) * fc p.2)
            = (starRingEnd ℂ) (fc p.1) * fc p.2 *
                (Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) *
                  Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ))) := by ring
          _ = (starRingEnd ℂ) (fc p.1) * fc p.2 *
                Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) := by rw [hexp]
      simp_rw [hpf_prod]
      have hF_int : Integrable (fun q : Vec3 × (Vec3 × Vec3) =>
          (((1 : ℝ) ^ 2 / ‖q.1‖ : ℝ) : ℂ) *
            ((starRingEnd ℂ (fc q.2.1)) * fc q.2.2 *
              Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))))
          (μB.prod (μE.prod μE)) := by
        have hdom2 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ * ‖fc p.2‖) (μE.prod μE) :=
          hfc_int.integrableOn.norm.mul_prod hfc_int.integrableOn.norm
        have hmeas : AEStronglyMeasurable (fun q : Vec3 × (Vec3 × Vec3) =>
            (((1 : ℝ) ^ 2 / ‖q.1‖ : ℝ) : ℂ) *
              ((starRingEnd ℂ (fc q.2.1)) * fc q.2.2 *
                Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))))
            (μB.prod (μE.prod μE)) := by
          have hm1 : AEStronglyMeasurable (fun k : Vec3 => (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ)) μB :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable
              (measurable_const.div continuous_norm.measurable).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (starRingEnd ℂ (fc p.1)) * fc p.2) (μE.prod μE) :=
            (Complex.continuous_conj.comp_aestronglyMeasurable hfc_int.integrableOn.aestronglyMeasurable).comp_fst.mul
              hfc_int.integrableOn.aestronglyMeasurable.comp_snd
          have hm3 : Continuous (fun q : Vec3 × (Vec3 × Vec3) =>
              Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub
                (continuous_snd.comp continuous_snd)))))
          exact hm1.comp_fst.mul (hm2.comp_snd.mul hm3.aestronglyMeasurable)
        refine (hint_inv.mul_prod hdom2).mono' hmeas (ae_of_all _ fun q => ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
          Complex.norm_exp_I_mul_ofReal, mul_one, one_pow,
          Real.norm_of_nonneg (div_nonneg zero_le_one (norm_nonneg _))]
      have hswap : ∫ k, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
            (∫ p, (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂(μE.prod μE)) ∂μB =
          ∫ p, ((starRingEnd ℂ (fc p.1)) * fc p.2) *
            (∫ k, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB) ∂(μE.prod μE) := by
        have h1 : ∀ k, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
            (∫ p, (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂(μE.prod μE)) =
            ∫ p, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              ((starRingEnd ℂ (fc p.1)) * fc p.2 *
                Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ))) ∂(μE.prod μE) := fun k =>
          (integral_const_mul _ _).symm
        simp_rw [h1]
        rw [integral_integral_swap hF_int]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun k => by ring)
      rw [hswap, ← integral_const_mul]
      have hdiag_null : ∀ᵐ p : Vec3 × Vec3 ∂(μE.prod μE), p.1 ≠ p.2 := by
        have h0 : ∀ x : Vec3, ∀ᵐ x' : Vec3 ∂μE, x ≠ x' := fun x =>
          ae_restrict_of_ae (by
            have hs : ∀ᵐ x' : Vec3, x' ≠ x := by
              rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton x
            filter_upwards [hs] with x' hx'; exact hx'.symm)
        exact (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
          (ae_of_all _ h0)
      refine integral_congr_ae ?_
      filter_upwards [hdiag_null] with p hp
      have hr := radialFourier3D_kappaS (S := fun _ => 1) continuousOn_const (sub_ne_zero.2 hp)
      calc (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) * (((starRingEnd ℂ (fc p.1)) * fc p.2) *
            ∫ k, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB)
          = (starRingEnd ℂ (fc p.1)) * fc p.2 *
              ((((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
                ∫ k, (((1 : ℝ) ^ 2 / ‖k‖ : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB) := by ring
        _ = (starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ) := by rw [hr]
    -- Symmetric Schur's test with `omegaInvMajorant` and `hK_bound`.
    have hfc2_int : Integrable (fun z : Vec3 => ‖fc z‖ ^ 2) μE :=
      hfc_mem.norm.integrable_sq.integrableOn
    have hsq1 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ ^ 2 * omegaInvMajorant ‖p.1 - p.2‖) (μE.prod μE) := by
      have hdom : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ ^ 2 * (1 / 4 : ℝ)) (μE.prod μE) :=
        hfc2_int.mul_prod (integrableOn_const hℰ_fin.ne)
      refine hdom.mono' (hfc2_int.aestronglyMeasurable.comp_fst.mul
          (omegaInvMajorant_measurable.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (omegaInvMajorant_nonneg _))]
      exact mul_le_mul_of_nonneg_left (omegaInvMajorant_le_quarter _) (sq_nonneg _)
    have hsq2 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.2‖ ^ 2 * omegaInvMajorant ‖p.1 - p.2‖) (μE.prod μE) := by
      have hswap := ((Measure.measurePreserving_swap (μ := μE) (ν := μE)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).2 hsq1
      refine hswap.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, Prod.swap, norm_sub_rev]
    have hprod_am : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ * ‖fc p.2‖ * omegaInvMajorant ‖p.1 - p.2‖) (μE.prod μE) := by
      refine ((hsq1.add hsq2).div_const 2).mono'
        ((hfc_int.integrableOn.norm.aestronglyMeasurable.comp_fst.mul
          hfc_int.integrableOn.norm.aestronglyMeasurable.comp_snd).mul
          (omegaInvMajorant_measurable.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (omegaInvMajorant_nonneg _))]
      simp only [Pi.add_apply]
      have ham : ‖fc p.1‖ * ‖fc p.2‖ ≤ (‖fc p.1‖ ^ 2 + ‖fc p.2‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖fc p.1‖ - ‖fc p.2‖)]
      have := mul_le_mul_of_nonneg_right ham (omegaInvMajorant_nonneg ‖p.1 - p.2‖)
      linarith
    have hre_le : ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖ ≤
        ∫ p : Vec3 × Vec3, ‖fc p.1‖ * ‖fc p.2‖ * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) := by
      have hre := congrArg Complex.re hC_eq
      rw [Complex.ofReal_re] at hre
      rw [hre]
      have h1 : (∫ p : Vec3 × Vec3, (starRingEnd ℂ (fc p.1)) * fc p.2 *
            (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ) ∂(μE.prod μE)).re ≤
          ∫ p : Vec3 × Vec3,
            ‖(starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ)‖ ∂(μE.prod μE) :=
        (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
      have hdiag_null : ∀ᵐ p : Vec3 × Vec3 ∂(μE.prod μE), p.1 ≠ p.2 := by
        have h0 : ∀ x : Vec3, ∀ᵐ x' : Vec3 ∂μE, x ≠ x' := fun x =>
          ae_restrict_of_ae (by
            have hs : ∀ᵐ x' : Vec3, x' ≠ x := by
              rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton x
            filter_upwards [hs] with x' hx'; exact hx'.symm)
        exact (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
          (ae_of_all _ h0)
      have hint_lhs : Integrable (fun p : Vec3 × Vec3 =>
          ‖(starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ)‖) (μE.prod μE) := by
        refine hprod_am.mono' ?_ ?_
        · exact (((Complex.continuous_conj.comp_aestronglyMeasurable hfc_int.integrableOn.aestronglyMeasurable).comp_fst.mul
            hfc_int.integrableOn.aestronglyMeasurable.comp_snd).mul
            (hκC_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable).norm
        · filter_upwards [hdiag_null] with p hp
          have hkb := kappaS_one_bounds (norm_pos_iff.2 (sub_ne_zero.2 hp))
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_conj,
            Complex.norm_real, Real.norm_of_nonneg hkb.1]
          exact mul_le_mul_of_nonneg_left hkb.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 : ∫ p : Vec3 × Vec3,
          ‖(starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS (fun _ => 1) ‖p.1 - p.2‖ : ℂ)‖ ∂(μE.prod μE) ≤
          ∫ p : Vec3 × Vec3, ‖fc p.1‖ * ‖fc p.2‖ * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) := by
        refine integral_mono_ae hint_lhs hprod_am ?_
        filter_upwards [hdiag_null] with p hp
        have hkb := kappaS_one_bounds (norm_pos_iff.2 (sub_ne_zero.2 hp))
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hkb.1]
        exact mul_le_mul_of_nonneg_left hkb.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact h1.trans h2
    have hbound_sq1 : ∫ p : Vec3 × Vec3, ‖fc p.1‖ ^ 2 * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) ≤
        (2 * D / π) * ‖fieldCompLp c y‖ ^ 2 := by
      rw [integral_prod _ hsq1]
      have hle_z : ∫ z, ∫ z', ‖fc z‖ ^ 2 * omegaInvMajorant ‖z - z'‖ ∂μE ∂μE ≤
          ∫ z, (2 * D / π) * ‖fc z‖ ^ 2 ∂μE := by
        refine integral_mono hsq1.integral_prod_left (hfc2_int.const_mul (2 * D / π)) fun z => ?_
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left (hK_bound z) (sq_nonneg ‖fc z‖)
        linarith
      rw [integral_const_mul] at hle_z
      have hL2_c : ∫ z in ℰ, ‖fc z‖ ^ 2 ≤ ‖fieldCompLp c y‖ ^ 2 := by
        have hfull : ‖fieldCompLp c y‖ ^ 2 = ∫ z : Vec3, ‖fc z‖ ^ 2 := by
          have hin : ((‖fieldCompLp c y‖ ^ 2 : ℝ) : ℂ) = ⟪fieldCompLp c y, fieldCompLp c y⟫_ℂ := by
            rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fieldCompLp c y)).symm
          have hL2 : ⟪fieldCompLp c y, fieldCompLp c y⟫_ℂ = ((∫ z : Vec3, ‖fc z‖ ^ 2 : ℝ) : ℂ) := by
            rw [L2.inner_def]
            have hae : (fun z : Vec3 => ⟪(fieldCompLp c y : Vec3 → ℂ) z, (fieldCompLp c y : Vec3 → ℂ) z⟫_ℂ) =ᵐ[volume]
                fun z => ((‖fc z‖ ^ 2 : ℝ) : ℂ) := by
              filter_upwards [fieldCompLp_coeFn_ae c y] with z hz
              rw [hz, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
            rw [integral_congr_ae hae]; exact integral_ofReal
          exact Complex.ofReal_injective (hin.trans hL2)
        rw [hfull]
        exact setIntegral_le_integral hfc_mem.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      exact hle_z.trans (mul_le_mul_of_nonneg_left hL2_c (by positivity))
    have hbound_sq2 : ∫ p : Vec3 × Vec3, ‖fc p.2‖ ^ 2 * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) =
        ∫ p : Vec3 × Vec3, ‖fc p.1‖ ^ 2 * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) := by
      rw [integral_prod_symm _ hsq2, integral_prod _ hsq1]
      refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun z' => ?_))
      dsimp only; rw [norm_sub_rev]
    have hschur : ∫ p : Vec3 × Vec3, ‖fc p.1‖ * ‖fc p.2‖ * omegaInvMajorant ‖p.1 - p.2‖ ∂(μE.prod μE) ≤
        (2 * D / π) * ‖fieldCompLp c y‖ ^ 2 := by
      have hle := integral_mono hprod_am ((hsq1.add hsq2).div_const 2) fun p => by
        simp only [Pi.add_apply]
        have ham : ‖fc p.1‖ * ‖fc p.2‖ ≤ (‖fc p.1‖ ^ 2 + ‖fc p.2‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖fc p.1‖ - ‖fc p.2‖)]
        have := mul_le_mul_of_nonneg_right ham (omegaInvMajorant_nonneg ‖p.1 - p.2‖)
        linarith
      simp only [Pi.add_apply] at hle
      rw [integral_div, integral_add hsq1 hsq2, hbound_sq2] at hle
      linarith
    exact hre_le.trans hschur
  calc ∑ c : Fin 3, ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k c‖ ^ 2 / ‖k‖
      ≤ ∑ c : Fin 3, (2 * D / π) * ‖fieldCompLp c y‖ ^ 2 := Finset.sum_le_sum fun c _ => hcomp_bound c
    _ = (2 * D / π) * ∑ c : Fin 3, ‖fieldCompLp c y‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (2 * D / π) * ‖y‖ ^ 2 := by rw [norm_sq_fieldL2C_eq_sum_comp]

/-- **Paper II, Appendix E, Step 1 of Lemma 8.7 (`lem:trace`) — external subspace bound**:
for any vector `w = ∑ m, a_m • v_m` in the span of orthonormal eigenvectors `{v_m}` of `X = S P_σ S`
with eigenvalues `μ_m ≥ t₀ > 0`, when `volume ℰ ≤ volume (Metric.ball 0 (D / 2))`,
`∫_{|k| < π} ‖(vecPhysFourierₗᵢ w) k‖² / ‖k‖ ≤ (2 D / (π t₀²)) ‖w‖²`. -/
theorem lemma_trace_step1_external_inv_omega {S : ℝ → ℝ}
    (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {D : ℝ} (hD : 0 < D) (hvol : volume ℰ ≤ volume (Metric.ball (0 : Vec3) (D / 2)))
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m)
    (a : Fin M → ℂ) :
    let w : FieldL2C := ∑ m : Fin M, a m • v m
    ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ w) k‖ ^ 2 / ‖k‖ ≤
      (2 * D / (π * t₀ ^ 2)) * ‖w‖ ^ 2 := by
  intro w
  have hℰ_fin : volume ℰ < ⊤ := lt_of_le_of_lt hvol measure_ball_lt_top
  have hμ_pos : ∀ m, 0 < μ m := fun m => lt_of_lt_of_le ht₀ (hμ m)
  let u : FieldL2C := ∑ m : Fin M, (a m * (((μ m)⁻¹ : ℝ) : ℂ)) • v m
  let y : FieldL2C := lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd u)
  have hSy : smoothBandOp hS_m hS_bd y = w := by
    change externalOp hS_m hS_bd ℰ hℰ u = w
    dsimp only [u, w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, heig m, smul_smul]
    congr 1
    have hμc : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ_pos m).ne'
    push_cast; field_simp [hμc]
  have hy_mem : y ∈ leraySubspace ℰ := by
    let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
    exact projCLM_mem (leraySubspace ℰ) _
  have hu_norm : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 / t₀ ^ 2 := by
    have hnorm_sum : ∀ c : Fin M → ℂ, ‖∑ m : Fin M, c m • v m‖ ^ 2 = ∑ m : Fin M, ‖c m‖ ^ 2 := fun c => by
      have hsq : ((‖∑ m : Fin M, c m • v m‖ ^ 2 : ℝ) : ℂ) = ⟪∑ m : Fin M, c m • v m, ∑ m : Fin M, c m • v m⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ m : Fin M, c m • v m)).symm
      have hin : ⟪∑ m : Fin M, c m • v m, ∑ m : Fin M, c m • v m⟫_ℂ = ((∑ m : Fin M, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
      exact Complex.ofReal_injective (hsq.trans hin)
    rw [hnorm_sum, hnorm_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hμ_pos m).le), mul_pow,
      inv_pow, mul_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos ht₀) (pow_le_pow_left₀ ht₀.le (hμ m) 2)) (sq_nonneg _)
  have hy_norm : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 / t₀ ^ 2 := by
    let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
    have h1 : ‖y‖ ≤ ‖smoothBandOp hS_m hS_bd u‖ := projCLM_norm_le (leraySubspace ℰ) _
    have h2 : ‖smoothBandOp hS_m hS_bd u‖ ≤ ‖u‖ := smoothBandOp_norm_le hS_m hS_bd u
    exact (pow_le_pow_left₀ (norm_nonneg y) (h1.trans h2) 2).trans hu_norm
  -- `‖ŵ(k)‖² / ‖k‖ = S(‖k‖)² ‖ŷ(k)‖² / ‖k‖ ≤ ‖ŷ(k)‖² / ‖k‖` a.e.
  have hw_le_y : ∀ᵐ k : Vec3, ‖(vecPhysFourierₗᵢ w) k‖ ^ 2 / ‖k‖ ≤ ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖ := by
    have h1 : vecPhysFourierₗᵢ w = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ y) := by
      rw [← hSy]
      simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ y)] with k hk
    rw [h1, hk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1, mul_pow]
    have hS2 : S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖(vecPhysFourierₗᵢ y) k‖]) (norm_nonneg k)
  have hint_y : IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖)
      (Metric.ball (0 : Vec3) π) volume := by
    have hy_fb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hy_mem.2
    have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball (0 : Vec3) π) volume := by
      have hval := integral_ball_inv_norm Real.pi_pos
      by_contra hnot
      have h0 := integral_undef hnot
      rw [h0] at hval
      have hpos : 0 < 2 * π * π ^ 2 := by positivity
      linarith
    have hm : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖)
        (volume.restrict (Metric.ball 0 π)) :=
      (((Lp.memLp (vecPhysFourierₗᵢ y)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
        continuous_norm.measurable.aemeasurable).aestronglyMeasurable.restrict
    refine (hint_inv.const_mul (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖y‖ ^ 2)).mono' hm ?_
    filter_upwards [ae_restrict_of_ae hy_fb.2] with k hkb
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)), mul_one_div]
    exact div_le_div_of_nonneg_right hkb (norm_nonneg k)
  have hint_w : IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ w) k‖ ^ 2 / ‖k‖)
      (Metric.ball (0 : Vec3) π) volume := by
    have hm : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ w) k‖ ^ 2 / ‖k‖)
        (volume.restrict (Metric.ball 0 π)) :=
      (((Lp.memLp (vecPhysFourierₗᵢ w)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
        continuous_norm.measurable.aemeasurable).aestronglyMeasurable.restrict
    refine hint_y.mono' hm ?_
    filter_upwards [ae_restrict_of_ae hw_le_y] with k hk
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _))]
    exact hk
  calc ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ w) k‖ ^ 2 / ‖k‖
      ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ y) k‖ ^ 2 / ‖k‖ :=
        integral_mono_ae hint_w hint_y (ae_restrict_of_ae hw_le_y)
    _ ≤ (2 * D / π) * ‖y‖ ^ 2 := omega_inv_region_bound hℰ hD hvol hy_mem.2
    _ ≤ (2 * D / π) * (‖w‖ ^ 2 / t₀ ^ 2) := mul_le_mul_of_nonneg_left hy_norm (by positivity)
    _ = (2 * D / (π * t₀ ^ 2)) * ‖w‖ ^ 2 := by ring

/-- **Paper II, Lemma 8.7 (`lem:trace`), second claim — seam covariance norm & vacuum trace**:
for orthonormal eigenvectors `{v_m}_{m=1}^M` of `X = S P_σ S` with eigenvalues `μ_m ≥ t₀ > 0`
on a region `ℰ` with `volume ℰ ≤ volume (Metric.ball 0 (D / 2))` (`D > 0`):
1. For every unit vector `w ∈ ℝ^M` (`dotProduct w w = 1`), setting `u_c = ω_ee⁻¹ w`,
   `u = ∑ (u_c m) v_m`, `z = ∑ ((ω_ee² u_c) m) v_m`, the seam covariance quadratic form
   `¼ ⟨K_ie ω_ee⁻¹ w, ω⁻¹ K_ie ω_ee⁻¹ w⟩` is bounded by `π / 2 + π D / t₀²` (operator norm bound `‖Γ_Σ‖`).
2. Summing over an orthonormal basis `e_1, ..., e_M` of `ℝ^M` gives the full vacuum trace bound
   `⟨T_Σ⟩_vac ≤ (π / 2 + π D / t₀²) (π / (3 t₀)) vol(ℰ)`. -/
theorem lemma_trace_seam_cov_and_trace {S : ℝ → ℝ}
    (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {D : ℝ} (hD : 0 < D) (hvol : volume ℰ ≤ volume (Metric.ball (0 : Vec3) (D / 2)))
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hμ : ∀ m, t₀ ≤ μ m) (hv : Orthonormal ℂ v)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m) :
    let hℰ_fin : volume ℰ < ⊤ := lt_of_le_of_lt hvol measure_ball_lt_top
    let hband : ∀ m : Fin M, ∀ᵐ k : Vec3, k ∉ Metric.ball (0 : Vec3) π → (vecPhysFourierₗᵢ (v m)) k = 0 :=
      fun m => by
        have hSf := (thm_gauge_part0_and_infrared hS_m hS_bd hℰ hℰ_fin ht₀ (hμ m) (heig m)).2.1
        rw [← hSf]
        exact smoothBandOp_bandLimited_ae hS_m hS_bd hS_supp _
    let hK := externalDispMatrix_posDef hv hband
    let seamForm (w : Fin M → ℝ) : ℝ :=
      let u_c := posDefInvSqrt hK *ᵥ w
      let u : FieldL2C := ∑ m : Fin M, (u_c m : ℂ) • v m
      let z : FieldL2C := ∑ m : Fin M, ((externalDispMatrix v *ᵥ u_c) m : ℂ) • v m
      (1 / 4 : ℝ) * ∫ k in Metric.ball (0 : Vec3) π,
        ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖
    (∀ w : Fin M → ℝ, dotProduct w w = 1 → seamForm w ≤ π / 2 + π * D / t₀ ^ 2) ∧
    ∑ i : Fin M, seamForm (Pi.single i 1) ≤
      (π / 2 + π * D / t₀ ^ 2) * ((π / (3 * t₀)) * (volume ℰ).toReal) := by
  intro hℰ_fin hband hK seamForm
  have hnorm_bound : ∀ w : Fin M → ℝ, dotProduct w w = 1 → seamForm w ≤ π / 2 + π * D / t₀ ^ 2 := by
    intro w hw1
    let P := posDefSqrt hK
    let Pinv := posDefInvSqrt hK
    set K := externalDispMatrix v
    let u_c : Fin M → ℝ := Pinv *ᵥ w
    let z_c : Fin M → ℝ := K *ᵥ u_c
    let u : FieldL2C := ∑ m : Fin M, (u_c m : ℂ) • v m
    let z : FieldL2C := ∑ m : Fin M, (z_c m : ℂ) • v m
    have hPinvT : Pinvᵀ = Pinv := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posDefInvSqrt_posDef hK).1
    have hPT : Pᵀ = P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posDefSqrt_posDef hK).1
    have hKT : Kᵀ = K := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1
    -- Identity 1: `∫_{ball 0 π} ‖k‖² ‖û(k)‖² = u_c ⬝ (K u_c) = w ⬝ w = 1`.
    have hKu_quad : ∫ k in Metric.ball (0 : Vec3) π, ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 = 1 := by
      rw [← externalDispMatrix_quad v u_c]
      dsimp only [u_c]
      have hPinvKPinv : Pinv * K * Pinv = 1 := by
        have hPP : P * P = K := posDefSqrt_mul_self hK
        have hL : Pinv * P = 1 := posDefInvSqrt_mul_sqrt hK
        have hR : P * Pinv = 1 := posDefSqrt_mul_invSqrt hK
        calc Pinv * K * Pinv = Pinv * (P * P) * Pinv := by rw [hPP]
          _ = (Pinv * P) * (P * Pinv) := by simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [hL, hR]
          _ = 1 := Matrix.one_mul 1
      rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec Pinv, hPinvT,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPinvKPinv, Matrix.one_mulVec, hw1]
    -- Identity 2: `‖z‖² = z_c ⬝ z_c = w ⬝ (K w) ≤ π²`.
    have hz_norm_le : ‖z‖ ^ 2 ≤ π ^ 2 := by
      have hz_sq : ‖z‖ ^ 2 = dotProduct z_c z_c := by
        have hsq : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z).symm
        have hin : ⟪z, z⟫_ℂ = ((dotProduct z_c z_c : ℝ) : ℂ) := by
          dsimp only [z]
          rw [sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            orthonormal_iff_ite.1 hv]
          simp [dotProduct]
        exact Complex.ofReal_injective (hsq.trans hin)
      have hz_eq_wKw : dotProduct z_c z_c = dotProduct w (K *ᵥ w) := by
        have hzc_eq : z_c = P *ᵥ w := by
          dsimp only [z_c, u_c]
          rw [Matrix.mulVec_mulVec, ← posDefSqrt_mul_self hK, Matrix.mul_assoc,
            posDefSqrt_mul_invSqrt hK, Matrix.mul_one]
        rw [hzc_eq, mulVec_dotProduct_eq_dotProduct_transpose_mulVec P, hPT,
          Matrix.mulVec_mulVec, posDefSqrt_mul_self hK]
      rw [hz_sq, hz_eq_wKw, externalDispMatrix_quad v w]
      let w_vec : FieldL2C := ∑ m : Fin M, (w m : ℂ) • v m
      have hw_norm : ‖w_vec‖ ^ 2 = 1 := by
        have hsq : ((‖w_vec‖ ^ 2 : ℝ) : ℂ) = ⟪w_vec, w_vec⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w_vec).symm
        have hin : ⟪w_vec, w_vec⟫_ℂ = ((dotProduct w w : ℝ) : ℂ) := by
          dsimp only [w_vec]
          rw [sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            orthonormal_iff_ite.1 hv]
          simp [dotProduct]
        rw [hw1] at hin
        exact Complex.ofReal_injective (hsq.trans hin)
      have hint_w : IntegrableOn (fun k : Vec3 => ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2)
          (Metric.ball (0 : Vec3) π) volume := by
        refine ((Lp.memLp (vecPhysFourierₗᵢ w_vec)).norm.integrable_sq.const_mul (π ^ 2)).integrableOn.mono' ?_ ?_
        · exact ((continuous_norm.pow 2).aestronglyMeasurable.restrict).mul
            ((Lp.memLp (vecPhysFourierₗᵢ w_vec)).aestronglyMeasurable.restrict.norm.pow 2)
        · filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
          have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le) (sq_nonneg _)
      calc ∫ k in Metric.ball (0 : Vec3) π, ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2
          ≤ ∫ k in Metric.ball (0 : Vec3) π, π ^ 2 * ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 := by
            refine integral_mono_ae hint_w
              ((Lp.memLp (vecPhysFourierₗᵢ w_vec)).norm.integrable_sq.const_mul (π ^ 2)).integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
            have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le) (sq_nonneg _)
        _ = π ^ 2 * ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 :=
            integral_const_mul _ _
        _ ≤ π ^ 2 * ∫ k : Vec3, ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (Lp.memLp _).norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _))
              (sq_nonneg _)
        _ = π ^ 2 * ‖w_vec‖ ^ 2 := by
            congr 1
            have hfull : ‖vecPhysFourierₗᵢ w_vec‖ ^ 2 = ∫ k : Vec3, ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 := by
              have hin : ((‖vecPhysFourierₗᵢ w_vec‖ ^ 2 : ℝ) : ℂ) =
                  ⟪vecPhysFourierₗᵢ w_vec, vecPhysFourierₗᵢ w_vec⟫_ℂ := by
                rw [Complex.ofReal_pow]
                exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vecPhysFourierₗᵢ w_vec)).symm
              have hL2 : ⟪vecPhysFourierₗᵢ w_vec, vecPhysFourierₗᵢ w_vec⟫_ℂ =
                  ((∫ k : Vec3, ‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 : ℝ) : ℂ) := by
                rw [L2.inner_def]
                have hae : (fun k : Vec3 => ⟪(vecPhysFourierₗᵢ w_vec) k, (vecPhysFourierₗᵢ w_vec) k⟫_ℂ) =ᵐ[volume]
                    fun k => ((‖(vecPhysFourierₗᵢ w_vec) k‖ ^ 2 : ℝ) : ℂ) :=
                  ae_of_all _ fun k => by dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
                rw [integral_congr_ae hae]; exact integral_ofReal
              exact Complex.ofReal_injective (hin.trans hL2)
            rw [← hfull, vecPhysFourierₗᵢ.norm_map]
        _ = π ^ 2 := by rw [hw_norm, mul_one]
    -- Pointwise triangle bound: `‖‖k‖² û - ẑ‖² / ‖k‖ ≤ 2 ‖k‖³ ‖û‖² + 2 ‖ẑ‖² / ‖k‖ ≤ 2 π ‖k‖² ‖û‖² + 2 ‖ẑ‖² / ‖k‖`.
    have hint_t1 : IntegrableOn (fun k : Vec3 => 2 * π * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2))
        (Metric.ball (0 : Vec3) π) volume := by
      refine (((Lp.memLp (vecPhysFourierₗᵢ u)).norm.integrable_sq.const_mul (π ^ 2)).const_mul (2 * π)).integrableOn.mono' ?_ ?_
      · exact ((continuous_norm.pow 2).aestronglyMeasurable.restrict.mul
          ((Lp.memLp (vecPhysFourierₗᵢ u)).aestronglyMeasurable.restrict.norm.pow 2)).const_mul (2 * π)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
        have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : ‖k‖ ^ 2 ≤ π ^ 2 := sq_le_sq' (by linarith [norm_nonneg k, Real.pi_pos]) hk_lt.le
        have : 2 * π * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) ≤
            2 * π * (π ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
        exact this
    have hint_z_inv : IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖)
        (Metric.ball (0 : Vec3) π) volume := by
      have hz_sum : ∃ yz : FieldL2C, yz ∈ leraySubspace ℰ ∧ smoothBandOp hS_m hS_bd yz = z := by
        let uz : FieldL2C := ∑ m : Fin M, ((z_c m : ℂ) * (((μ m)⁻¹ : ℝ) : ℂ)) • v m
        refine ⟨lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd uz), ?_, ?_⟩
        · let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
          exact projCLM_mem (leraySubspace ℰ) _
        · change externalOp hS_m hS_bd ℰ hℰ uz = z
          dsimp only [uz, z]; rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_smul, heig m, smul_smul]; congr 1
          have hμc : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_of_lt_of_le ht₀ (hμ m)).ne'
          push_cast; field_simp [hμc]
      obtain ⟨yz, hyz_mem, hSyz⟩ := hz_sum
      have hyz_fb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hyz_mem.2
      have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball (0 : Vec3) π) volume := by
        have hval := integral_ball_inv_norm Real.pi_pos
        by_contra hnot
        have h0 := integral_undef hnot
        rw [h0] at hval
        have hpos : 0 < 2 * π * π ^ 2 := by positivity
        linarith
      have hze : vecPhysFourierₗᵢ z = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ yz) := by
        rw [← hSyz]
        simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometryEquiv.apply_symm_apply]
      have hm : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖)
          (volume.restrict (Metric.ball 0 π)) :=
        (((Lp.memLp (vecPhysFourierₗᵢ z)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
          continuous_norm.measurable.aemeasurable).aestronglyMeasurable.restrict
      refine (hint_inv.const_mul (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖yz‖ ^ 2)).mono' hm ?_
      filter_upwards [ae_restrict_of_ae (momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ yz)),
        ae_restrict_of_ae hyz_fb.2] with k hk1 hk2
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)), hze, hk1, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1, mul_pow, mul_one_div]
      have hS2 : S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖(vecPhysFourierₗᵢ yz) k‖]) (norm_nonneg k)
    have hpt_le : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)),
        ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖ ≤
        2 * π * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) +
          2 * (‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖) := by
      have h0 : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0)
      filter_upwards [ae_restrict_mem measurableSet_ball, h0] with k hk hk0
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      have htri : ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 ≤
          2 * (‖k‖ ^ 4 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) + 2 * ‖(vecPhysFourierₗᵢ z) k‖ ^ 2 := by
        have h1 : ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ≤
            ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ + ‖(vecPhysFourierₗᵢ z) k‖ := by
          calc ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖
              ≤ ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k‖ + ‖(vecPhysFourierₗᵢ z) k‖ :=
                norm_sub_le _ _
            _ = ‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ + ‖(vecPhysFourierₗᵢ z) k‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ - ‖(vecPhysFourierₗᵢ z) k‖)]
      have hdiv := div_le_div_of_nonneg_right htri hk_pos.le
      have hdiv' : (2 * (‖k‖ ^ 4 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) + 2 * ‖(vecPhysFourierₗᵢ z) k‖ ^ 2) / ‖k‖ =
          2 * (‖k‖ ^ 4 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 / ‖k‖) + 2 * (‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖) := by
        ring
      rw [hdiv'] at hdiv
      have hk3 : ‖k‖ ^ 4 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 / ‖k‖ ≤ π * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) := by
        have heq : ‖k‖ ^ 4 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2 / ‖k‖ =
            ‖k‖ * (‖k‖ ^ 2 * ‖(vecPhysFourierₗᵢ u) k‖ ^ 2) := by
          field_simp [hk_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
      linarith
    have hint_lhs : IntegrableOn (fun k : Vec3 =>
        ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖)
        (Metric.ball (0 : Vec3) π) volume := by
      have hm : AEStronglyMeasurable (fun k : Vec3 =>
          ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖)
          (volume.restrict (Metric.ball 0 π)) :=
        (((((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.restrict.smul
          (Lp.memLp (vecPhysFourierₗᵢ u)).aestronglyMeasurable.restrict).sub
          (Lp.memLp (vecPhysFourierₗᵢ z)).aestronglyMeasurable.restrict).aemeasurable.norm.pow_const 2).div
          continuous_norm.measurable.aemeasurable).aestronglyMeasurable
      refine (hint_t1.add (hint_z_inv.const_mul 2)).mono' hm ?_
      filter_upwards [hpt_le] with k hk
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _))]
      exact hk
    have hint_bound : ∫ k in Metric.ball (0 : Vec3) π,
        ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖ ≤
        2 * π + 4 * π * D / t₀ ^ 2 := by
      have h1 := integral_mono_ae hint_lhs (hint_t1.add (hint_z_inv.const_mul 2)) hpt_le
      simp only [Pi.add_apply] at h1
      rw [integral_add hint_t1 (hint_z_inv.const_mul 2), integral_const_mul, integral_const_mul,
        hKu_quad, mul_one] at h1
      have hstep1 := lemma_trace_step1_external_inv_omega hS_m hS_bd hℰ hD hvol ht₀ hμ hv heig
        (fun m => (z_c m : ℂ))
      have hz_bound : ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖ ≤
          2 * π * D / t₀ ^ 2 := by
        calc ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖
            ≤ (2 * D / (π * t₀ ^ 2)) * ‖z‖ ^ 2 := hstep1
          _ ≤ (2 * D / (π * t₀ ^ 2)) * π ^ 2 := mul_le_mul_of_nonneg_left hz_norm_le (by positivity)
          _ = 2 * π * D / t₀ ^ 2 := by field_simp [Real.pi_pos.ne', ht₀.ne']
      have h2z : 2 * (2 * π * D / t₀ ^ 2) = 4 * π * D / t₀ ^ 2 := by ring
      linarith
    change (1 / 4 : ℝ) * ∫ k in Metric.ball (0 : Vec3) π,
      ‖((‖k‖ ^ 2 : ℝ) : ℂ) • (vecPhysFourierₗᵢ u) k - (vecPhysFourierₗᵢ z) k‖ ^ 2 / ‖k‖ ≤
      π / 2 + π * D / t₀ ^ 2
    have h4 : (1 / 4 : ℝ) * (2 * π + 4 * π * D / t₀ ^ 2) = π / 2 + π * D / t₀ ^ 2 := by ring
    linarith
  refine ⟨hnorm_bound, ?_⟩
  have hdim : (M : ℝ) ≤ (π / (3 * t₀)) * (volume ℰ).toReal := by
    refine lemma_trace_dim_bound hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ hv fun m => ?_
    rw [heig m, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv.1 m]
    simp [hμ m]
  have hsum_le : ∑ i : Fin M, seamForm (Pi.single i 1) ≤ (M : ℝ) * (π / 2 + π * D / t₀ ^ 2) := by
    calc ∑ i : Fin M, seamForm (Pi.single i 1)
        ≤ ∑ _i : Fin M, (π / 2 + π * D / t₀ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => hnorm_bound (Pi.single i 1) ?_
          simp [dotProduct_single]
      _ = (M : ℝ) * (π / 2 + π * D / t₀ ^ 2) := by simp; ring
  calc ∑ i : Fin M, seamForm (Pi.single i 1)
      ≤ (M : ℝ) * (π / 2 + π * D / t₀ ^ 2) := hsum_le
    _ ≤ ((π / (3 * t₀)) * (volume ℰ).toReal) * (π / 2 + π * D / t₀ ^ 2) :=
        mul_le_mul_of_nonneg_right hdim (by positivity)
    _ = (π / 2 + π * D / t₀ ^ 2) * ((π / (3 * t₀)) * (volume ℰ).toReal) := mul_comm _ _

end PauliFierzUV.PaperII.PartII

