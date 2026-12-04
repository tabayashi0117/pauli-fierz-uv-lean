import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.Foundations.Operators.QuadraticForm
import PauliFierzUV.Foundations.Operators.HilbertTensor
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-Mode Schrödinger Representation and Born–Oppenheimer / Factor Form Bounds

This file develops the finite-dimensional ground-state (Schrödinger) representation of bosonic
oscillators together with abstract quadratic-form comparison tools:

1. **Finite-dimensional Gaussian density**: `qMeasure (Fin d)` equals Lebesgue measure `volume` on
   `Fin d → ℝ` weighted by the product of 1D standard Gaussian densities, establishing mutual
   absolute continuity between `qMeasure (Fin d)` and `volume`.
2. **Diagonal Schrödinger representation (`diagSchrodingerEquiv`)**: the ground-state unitary
   `Lp ℂ 2 (qMeasure (Fin d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ))` for positive mode
   frequencies `ω : Fin d → ℝ`, intertwining coordinate multiplication `x_j` (i.e. `Φ(e_j)`) with
   `√(2 ω_j) q_j`, preserving positivity, and mapping product Hermite states to multi-dimensional
   harmonic-oscillator eigenfunctions.
3. **General positive-definite matrix representation (`finiteSchrodingerEquiv`)**: for any
   positive-definite real symmetric matrix `ω : Matrix (Fin d) (Fin d) ℝ`, the unitary equivalence
   `Lp ℂ 2 (qMeasure (Fin d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`,
   together with explicit ground-state normalization, centering (`∫ q_j |Ω_ω(q)|² dq = 0`), and
   exact covariance (`∫ ⟨u, q⟩ ⟨v, q⟩ |Ω_ω(q)|² dq = ½ ⟨u, ω⁻¹ v⟩`).
4. **Born–Oppenheimer fiberwise form comparison**: `scalarMulForm`, `bornOppenheimer_form_le`,
   and `bornOppenheimer_formInf_le` on Bochner `L²` spaces `Lp 𝔎 2 μ`.
5. **Factor-form lower bound**: `factor_form_lower_bound` on `HilbertTensor L₁ L₂` for any
   form-bounded Hermitian sesquilinear form acting solely on the second factor on an algebraic
   tensor core.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix

namespace PauliFierzUV.Foundations.Gaussian

open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

/-! ### 1. Finite-Dimensional Gaussian Measure vs. Lebesgue Measure -/

/-- Product of `d` standard 1D Gaussian densities on `Fin d → ℝ`. -/
def stdGaussProdPDFReal (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 1 (x i)

lemma stdGaussProdPDFReal_pos (d : ℕ) (x : Fin d → ℝ) :
    0 < stdGaussProdPDFReal d x :=
  Finset.prod_pos fun i _ => gaussianPDFReal_pos 0 1 (x i) one_ne_zero

lemma stdGaussProdPDFReal_nonneg (d : ℕ) (x : Fin d → ℝ) :
    0 ≤ stdGaussProdPDFReal d x :=
  (stdGaussProdPDFReal_pos d x).le

lemma measurable_stdGaussProdPDFReal (d : ℕ) :
    Measurable (stdGaussProdPDFReal d) :=
  Finset.measurable_prod Finset.univ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

/-- `qMeasure (Fin d)` is Lebesgue measure on `Fin d → ℝ` with density `stdGaussProdPDFReal d`. -/
theorem qMeasure_fin_eq_withDensity_volume (d : ℕ) :
    qMeasure (Fin d) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ENNReal.ofReal (stdGaussProdPDFReal d x)) := by
  rw [qMeasure_eq_pi]
  refine Measure.pi_eq (μ := fun _ : Fin d => stdGauss1D) fun s hs => ?_
  have hmeas_box : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hmeas_box]
  have hint_coord : ∀ i : Fin d, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := by
    intro i
    exact (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint_prod : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i))
      volume :=
    Integrable.fin_nat_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) hint_coord
  have hind_eq : (Set.univ.pi s).indicator (stdGaussProdPDFReal d) =
      fun x : Fin d → ℝ => ∏ i : Fin d, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, stdGaussProdPDFReal]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hint_on : IntegrableOn (stdGaussProdPDFReal d) (Set.univ.pi s) volume := by
    rw [← integrable_indicator_iff hmeas_box, hind_eq]
    exact hint_prod
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun x => stdGaussProdPDFReal_nonneg d x)]
  rw [← integral_indicator hmeas_box, hind_eq, integral_fin_nat_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun t =>
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 1).integrableOn)
      (ae_of_all _ fun _ => gaussianPDFReal_nonneg 0 1 _),
    ← withDensity_apply _ (hs i)]
  have h1 : stdGauss1D = volume.withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) := by
    rw [stdGauss1D, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  rw [h1]

/-- `qMeasure (Fin d)` is absolutely continuous with respect to Lebesgue measure on `Fin d → ℝ`. -/
theorem qMeasure_fin_absolutelyContinuous_volume (d : ℕ) :
    qMeasure (Fin d) ≪ (volume : Measure (Fin d → ℝ)) := by
  rw [qMeasure_fin_eq_withDensity_volume]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on `Fin d → ℝ` is absolutely continuous with respect to `qMeasure (Fin d)`. -/
theorem volume_absolutelyContinuous_qMeasure_fin (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) ≪ qMeasure (Fin d) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hqs => ?_
  rw [qMeasure_fin_eq_withDensity_volume, withDensity_apply _ hs] at hqs
  have hzero := (lintegral_eq_zero_iff
    ((measurable_stdGaussProdPDFReal d).ennreal_ofReal)).mp hqs
  have hpos : ∀ᵐ x ∂(volume.restrict s), (0 : ℝ≥0∞) < ENNReal.ofReal (stdGaussProdPDFReal d x) :=
    ae_of_all _ fun x => ENNReal.ofReal_pos.mpr (stdGaussProdPDFReal_pos d x)
  have hfalse : ∀ᵐ x ∂(volume.restrict s), False := by
    filter_upwards [hzero, hpos] with x hx1 hx2
    rw [Pi.zero_apply] at hx1
    exact (hx1 ▸ hx2).false
  simpa [ae_iff, Measure.restrict_apply_univ] using hfalse

/-- Helper: diagonal linear scaling map `q ↦ (i ↦ c i * q i)` on `Fin d → ℝ`. -/
private def diagScaleLin {d : ℕ} (c : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.toLin' (Matrix.diagonal c)

private lemma diagScaleLin_apply {d : ℕ} (c : Fin d → ℝ) (q : Fin d → ℝ) (i : Fin d) :
    diagScaleLin c q i = c i * q i := by
  simp [diagScaleLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

private lemma measurable_diagScaleLin {d : ℕ} (c : Fin d → ℝ) :
    Measurable (diagScaleLin c) :=
  (LinearMap.continuous_on_pi (diagScaleLin c)).measurable

private lemma map_diagScaleLin_volume {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    Measure.map (diagScaleLin c) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal ((∏ i : Fin d, c i)⁻¹) • (volume : Measure (Fin d → ℝ)) := by
  have hdet : (Matrix.diagonal c).det = ∏ i : Fin d, c i := Matrix.det_diagonal
  have hpos : 0 < ∏ i : Fin d, c i := Finset.prod_pos fun i _ => hc i
  have hne : (Matrix.diagonal c).det ≠ 0 := by rw [hdet]; exact hpos.ne'
  rw [diagScaleLin, Real.map_matrix_volume_pi_eq_smul_volume_pi hne, hdet,
    abs_of_pos (inv_pos.mpr hpos)]

private lemma quasiMeasurePreserving_diagScaleLin {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    QuasiMeasurePreserving (diagScaleLin c) (volume : Measure (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) := by
  refine ⟨measurable_diagScaleLin c, ?_⟩
  rw [map_diagScaleLin_volume hc]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

/-! ### 2. Diagonal Multi-Mode Ground-State Schrödinger Equivalence -/

/-- Pointwise forward ground-state transformation `L²(ℝ^d, γ_d) → L²(ℝ^d, dq)` for diagonal
frequencies `ω : Fin d → ℝ`. -/
def diagSchrodingerFun {d : ℕ} (ω : Fin d → ℝ) (F : (Fin d → ℝ) → ℂ) (q : Fin d → ℝ) : ℂ :=
  ((∏ i : Fin d, Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2)) : ℝ) : ℂ) *
    F (fun i => Real.sqrt (2 * ω i) * q i)

/-- Pointwise inverse ground-state transformation `L²(ℝ^d, dq) → L²(ℝ^d, γ_d)` for diagonal
frequencies `ω : Fin d → ℝ`. -/
def diagSchrodingerInvFun {d : ℕ} (ω : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((∏ i : Fin d, (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4) : ℝ) : ℂ) *
    g (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i)

private lemma aesm_diagSchrodingerFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {F : (Fin d → ℝ) → ℂ} (hF : AEStronglyMeasurable F (qMeasure (Fin d))) :
    AEStronglyMeasurable (diagSchrodingerFun ω F) (volume : Measure (Fin d → ℝ)) := by
  let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
  have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
  have hmeas_w : AEStronglyMeasurable
      (fun q : Fin d → ℝ => ((∏ i : Fin d,
        Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2)) : ℝ) : ℂ))
      (volume : Measure (Fin d → ℝ)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hmeas_F : AEStronglyMeasurable (fun q : Fin d → ℝ => F (fun i => Real.sqrt (2 * ω i) * q i))
      (volume : Measure (Fin d → ℝ)) := by
    have hfun : (fun q : Fin d → ℝ => F (fun i => Real.sqrt (2 * ω i) * q i)) =
        F ∘ diagScaleLin c := by
      ext q; congr 1; ext i; exact (diagScaleLin_apply c q i).symm
    rw [hfun]
    exact (hF.mono_ac (volume_absolutelyContinuous_qMeasure_fin d)).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_diagScaleLin hc)
  exact hmeas_w.mul hmeas_F

private lemma eLpNorm_diagSchrodingerFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {F : (Fin d → ℝ) → ℂ} (hF : AEStronglyMeasurable F (qMeasure (Fin d))) :
    eLpNorm (diagSchrodingerFun ω F) 2 (volume : Measure (Fin d → ℝ)) =
      eLpNorm F 2 (qMeasure (Fin d)) := by
  let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
  have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
  have hF_vol : AEStronglyMeasurable F (volume : Measure (Fin d → ℝ)) :=
    hF.mono_ac (volume_absolutelyContinuous_qMeasure_fin d)
  have hF_meas : AEMeasurable (fun x : Fin d → ℝ => ‖F x‖ₑ ^ (2 : ℝ)) (volume : Measure (Fin d → ℝ)) :=
    (hF_vol.enorm.pow_const (2 : ℝ))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aesm_diagSchrodingerFun hω hF),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hF]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  let w : (Fin d → ℝ) → ℝ := fun x =>
    ∏ i : Fin d, Real.sqrt (ω i / Real.pi) * Real.exp (-((x i) ^ 2 / 2))
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x =>
    Finset.prod_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hw_meas : Measurable w :=
    Finset.measurable_prod Finset.univ fun i _ =>
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply i).pow_const 2).div_const 2).neg)
  have hpt : ∀ q : Fin d → ℝ,
      ‖diagSchrodingerFun ω F q‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (w (diagScaleLin c q)) * ‖F (diagScaleLin c q)‖ₑ ^ (2 : ℝ) := by
    intro q
    have hcoeff_nonneg : 0 ≤ ∏ i : Fin d,
        Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2)) :=
      Finset.prod_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    have hsq : (∏ i : Fin d,
        Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2))) ^ 2 =
        w (diagScaleLin c q) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul, diagScaleLin_apply]
      congr 2
      have hsqc : (c i) ^ 2 = 2 * ω i := Real.sq_sqrt (by linarith [hω i])
      rw [mul_pow, hsqc]
      ring
    have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
      ext i; exact (diagScaleLin_apply c q i).symm
    rw [diagSchrodingerFun, hfun, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg,
      ENNReal.ofReal_rpow_of_nonneg hcoeff_nonneg (by positivity), Real.rpow_two, hsq]
  simp_rw [hpt]
  have hcomp_eq :
      ∫⁻ q : Fin d → ℝ, ENNReal.ofReal (w (diagScaleLin c q)) * ‖F (diagScaleLin c q)‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure (Fin d → ℝ)) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (w x) * ‖F x‖ₑ ^ (2 : ℝ)
        ∂(Measure.map (diagScaleLin c) (volume : Measure (Fin d → ℝ))) := by
    have h1 := lintegral_map' (μ := (volume : Measure (Fin d → ℝ)))
      (f := fun x : Fin d → ℝ => ENNReal.ofReal (w x) * ‖F x‖ₑ ^ (2 : ℝ))
      (g := diagScaleLin c)
      (by
        rw [map_diagScaleLin_volume hc]
        exact (hw_meas.ennreal_ofReal.aemeasurable.mul hF_meas).mono_ac
          (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _))
      (measurable_diagScaleLin c).aemeasurable
    exact h1.symm
  rw [hcomp_eq, map_diagScaleLin_volume hc, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  rw [qMeasure_fin_eq_withDensity_volume,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_stdGaussProdPDFReal d).ennreal_ofReal.aemeasurable
      hF_meas]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (hc i).le))]
  congr 2
  rw [stdGaussProdPDFReal, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [stdGauss1D_pdf]
  have hωi := hω i
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (c i)⁻¹ * Real.sqrt (ω i / Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_div hωi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqω : Real.sqrt (ω i) ≠ 0 := (Real.sqrt_pos.mpr hωi).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hsqω, hsq2, hsqpi]
  calc (c i)⁻¹ * (Real.sqrt (ω i / Real.pi) * Real.exp (-((x i) ^ 2 / 2)))
      = ((c i)⁻¹ * Real.sqrt (ω i / Real.pi)) * Real.exp (-((x i) ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x i) ^ 2 / 2)) := by rw [h1]

private lemma memLp_diagSchrodingerFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {F : (Fin d → ℝ) → ℂ} (hF : MemLp F 2 (qMeasure (Fin d))) :
    MemLp (diagSchrodingerFun ω F) 2 (volume : Measure (Fin d → ℝ)) := by
  rw [MemLp, eLpNorm_diagSchrodingerFun hω hF.aestronglyMeasurable]
  exact hF

private lemma aesm_diagSchrodingerInvFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {g : (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g (volume : Measure (Fin d → ℝ))) :
    AEStronglyMeasurable (diagSchrodingerInvFun ω g) (qMeasure (Fin d)) := by
  let cinv : Fin d → ℝ := fun i => (Real.sqrt (2 * ω i))⁻¹
  have hcinv : ∀ i, 0 < cinv i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hω i]))
  have hm1 : AEStronglyMeasurable (fun x : Fin d → ℝ =>
      ((∏ i : Fin d, (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4) : ℝ) : ℂ))
      (qMeasure (Fin d)) := (by fun_prop : Continuous _).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : Fin d → ℝ => g (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i))
      (qMeasure (Fin d)) := by
    have hfun : (fun x : Fin d → ℝ => g (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i)) =
        g ∘ diagScaleLin cinv := by
      ext x; congr 1; ext i; exact (diagScaleLin_apply cinv x i).symm
    rw [hfun]
    exact (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_diagScaleLin hcinv)).mono_ac
      (qMeasure_fin_absolutelyContinuous_volume d)
  exact hm1.mul hm2

private lemma eLpNorm_diagSchrodingerInvFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {g : (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g (volume : Measure (Fin d → ℝ))) :
    eLpNorm (diagSchrodingerInvFun ω g) 2 (qMeasure (Fin d)) =
      eLpNorm g 2 (volume : Measure (Fin d → ℝ)) := by
  let cinv : Fin d → ℝ := fun i => (Real.sqrt (2 * ω i))⁻¹
  have hcinv : ∀ i, 0 < cinv i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hω i]))
  have hg_meas : AEMeasurable (fun q : Fin d → ℝ => ‖g q‖ₑ ^ (2 : ℝ)) (volume : Measure (Fin d → ℝ)) :=
    hg.enorm.pow_const (2 : ℝ)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aesm_diagSchrodingerInvFun hω hg),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  rw [qMeasure_fin_eq_withDensity_volume]
  have hinv_meas : AEMeasurable (fun x : Fin d → ℝ => ‖diagSchrodingerInvFun ω g x‖ₑ ^ (2 : ℝ))
      (volume : Measure (Fin d → ℝ)) := by
    have hfun : (fun x : Fin d → ℝ => g (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i)) =
        g ∘ diagScaleLin cinv := by
      ext x; congr 1; ext i; exact (diagScaleLin_apply cinv x i).symm
    have hm1 : AEStronglyMeasurable (fun x : Fin d → ℝ =>
        ((∏ i : Fin d, (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4) : ℝ) : ℂ))
        (volume : Measure (Fin d → ℝ)) := (by fun_prop : Continuous _).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x : Fin d → ℝ => g (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i))
        (volume : Measure (Fin d → ℝ)) := by
      rw [hfun]
      exact hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_diagScaleLin hcinv)
    exact (hm1.mul hm2).enorm.pow_const (2 : ℝ)
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_stdGaussProdPDFReal d).ennreal_ofReal.aemeasurable
    hinv_meas]
  have hpt : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (stdGaussProdPDFReal d x) * ‖diagSchrodingerInvFun ω g x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∏ i : Fin d, cinv i) * ‖g (diagScaleLin cinv x)‖ₑ ^ (2 : ℝ) := by
    intro x
    have hcoeff_nonneg : 0 ≤ ∏ i : Fin d,
        (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4) :=
      Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    have hfun : (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i) = diagScaleLin cinv x := by
      ext i; exact (diagScaleLin_apply cinv x i).symm
    rw [diagSchrodingerInvFun, hfun, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg,
      ENNReal.ofReal_rpow_of_nonneg hcoeff_nonneg (by positivity), Real.rpow_two,
      ← mul_assoc, ← ENNReal.ofReal_mul (stdGaussProdPDFReal_nonneg d x)]
    congr 2
    rw [stdGaussProdPDFReal, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [stdGauss1D_pdf, mul_pow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
    have hωi := hω i
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp : Real.exp (-((x i) ^ 2 / 2)) * Real.exp ((2 : ℕ) * ((x i) ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add]
      have harg : -((x i) ^ 2 / 2) + (2 : ℕ) * ((x i) ^ 2 / 4) = 0 := by push_cast; ring
      rw [harg, Real.exp_zero]
    have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (ω i / Real.pi))⁻¹ = cinv i := by
      dsimp only [cinv]
      rw [Real.sqrt_div hωi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqω : Real.sqrt (ω i) ≠ 0 := (Real.sqrt_pos.mpr hωi).ne'
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      field_simp [hsqω, hsq2, hsqpi]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x i) ^ 2 / 2)) *
          ((Real.sqrt (ω i / Real.pi))⁻¹ * Real.exp ((2 : ℕ) * ((x i) ^ 2 / 4)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (ω i / Real.pi))⁻¹) *
          (Real.exp (-((x i) ^ 2 / 2)) * Real.exp ((2 : ℕ) * ((x i) ^ 2 / 4))) := by ring
      _ = cinv i * 1 := by rw [hconst, hexp]
      _ = cinv i := mul_one _
  have hcongr_inv : ∫⁻ x : Fin d → ℝ,
      ((fun x => ENNReal.ofReal (stdGaussProdPDFReal d x)) *
        fun x => ‖diagSchrodingerInvFun ω g x‖ₑ ^ (2 : ℝ)) x ∂(volume : Measure (Fin d → ℝ)) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∏ i : Fin d, cinv i) * ‖g (diagScaleLin cinv x)‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure (Fin d → ℝ)) :=
    lintegral_congr fun x => by simpa only [Pi.mul_apply] using hpt x
  rw [hcongr_inv, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcomp_eq :
      ∫⁻ x : Fin d → ℝ, ‖g (diagScaleLin cinv x)‖ₑ ^ (2 : ℝ) ∂(volume : Measure (Fin d → ℝ)) =
      ∫⁻ q : Fin d → ℝ, ‖g q‖ₑ ^ (2 : ℝ)
        ∂(Measure.map (diagScaleLin cinv) (volume : Measure (Fin d → ℝ))) := by
    have h1 := lintegral_map' (μ := (volume : Measure (Fin d → ℝ)))
      (f := fun q : Fin d → ℝ => ‖g q‖ₑ ^ (2 : ℝ))
      (g := diagScaleLin cinv)
      (by
        rw [map_diagScaleLin_volume hcinv]
        exact hg_meas.mono_ac
          (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _))
      (measurable_diagScaleLin cinv).aemeasurable
    exact h1.symm
  rw [hcomp_eq, map_diagScaleLin_volume hcinv, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hcinv i).le),
    mul_inv_cancel₀ (Finset.prod_pos fun i _ => hcinv i).ne', ENNReal.ofReal_one, one_mul]

private lemma memLp_diagSchrodingerInvFun {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    {g : (Fin d → ℝ) → ℂ} (hg : MemLp g 2 (volume : Measure (Fin d → ℝ))) :
    MemLp (diagSchrodingerInvFun ω g) 2 (qMeasure (Fin d)) := by
  rw [MemLp, eLpNorm_diagSchrodingerInvFun hω hg.aestronglyMeasurable]
  exact hg

/-- Forward linear isometry `L²(ℝ^d, qMeasure (Fin d)) →ₗᵢ[ℂ] L²(ℝ^d, volume)` for diagonal
positive frequencies `ω : Fin d → ℝ`. -/
def diagSchrodingerMap {d : ℕ} (ω : Fin d → ℝ) (hω : ∀ i, 0 < ω i) :
    Lp ℂ 2 (qMeasure (Fin d)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)) where
  toFun F := (memLp_diagSchrodingerFun hω (Lp.memLp F)).toLp (diagSchrodingerFun ω F)
  map_add' F G := by
    apply Lp.ext
    let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
    have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
    have hae : (fun q : Fin d → ℝ => (F + G : Lp ℂ 2 (qMeasure (Fin d))) (diagScaleLin c q)) =ᵐ[volume]
        fun q => (F : (Fin d → ℝ) → ℂ) (diagScaleLin c q) + (G : (Fin d → ℝ) → ℂ) (diagScaleLin c q) :=
      (quasiMeasurePreserving_diagScaleLin hc).ae
        ((Lp.coeFn_add F G).filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
    filter_upwards [MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp (F + G))),
      Lp.coeFn_add ((memLp_diagSchrodingerFun hω (Lp.memLp F)).toLp _)
        ((memLp_diagSchrodingerFun hω (Lp.memLp G)).toLp _),
      MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp F)),
      MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp G)), hae] with q h1 h2 h3 h4 h5
    have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
      ext i; exact (diagScaleLin_apply c q i).symm
    rw [h1, h2, Pi.add_apply, h3, h4, diagSchrodingerFun, diagSchrodingerFun, diagSchrodingerFun,
      hfun, h5, mul_add]
  map_smul' α F := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
    have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
    have hae : (fun q : Fin d → ℝ => (α • F : Lp ℂ 2 (qMeasure (Fin d))) (diagScaleLin c q)) =ᵐ[volume]
        fun q => α * (F : (Fin d → ℝ) → ℂ) (diagScaleLin c q) :=
      (quasiMeasurePreserving_diagScaleLin hc).ae
        ((Lp.coeFn_smul α F).filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
    filter_upwards [MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp (α • F))),
      Lp.coeFn_smul α ((memLp_diagSchrodingerFun hω (Lp.memLp F)).toLp _),
      MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp F)), hae] with q h1 h2 h3 h4
    have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
      ext i; exact (diagScaleLin_apply c q i).symm
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, diagSchrodingerFun, diagSchrodingerFun, hfun, h4]
    ring
  norm_map' F := by
    change ‖(memLp_diagSchrodingerFun hω (Lp.memLp F)).toLp (diagSchrodingerFun ω F)‖ = ‖F‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp F))),
      eLpNorm_diagSchrodingerFun hω (Lp.aestronglyMeasurable F)]

/-- Inverse linear isometry `L²(ℝ^d, volume) →ₗᵢ[ℂ] L²(ℝ^d, qMeasure (Fin d))` for diagonal
positive frequencies `ω : Fin d → ℝ`. -/
def diagSchrodingerInvMap {d : ℕ} (ω : Fin d → ℝ) (hω : ∀ i, 0 < ω i) :
    Lp ℂ 2 (volume : Measure (Fin d → ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure (Fin d)) where
  toFun g := (memLp_diagSchrodingerInvFun hω (Lp.memLp g)).toLp (diagSchrodingerInvFun ω g)
  map_add' g h := by
    apply Lp.ext
    let cinv : Fin d → ℝ := fun i => (Real.sqrt (2 * ω i))⁻¹
    have hcinv : ∀ i, 0 < cinv i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hω i]))
    have hae : (fun x : Fin d → ℝ => (g + h : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) (diagScaleLin cinv x))
        =ᵐ[qMeasure (Fin d)]
        fun x => (g : (Fin d → ℝ) → ℂ) (diagScaleLin cinv x) + (h : (Fin d → ℝ) → ℂ) (diagScaleLin cinv x) :=
      ((quasiMeasurePreserving_diagScaleLin hcinv).ae (Lp.coeFn_add g h)).filter_mono
        (qMeasure_fin_absolutelyContinuous_volume d).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp (g + h))),
      Lp.coeFn_add ((memLp_diagSchrodingerInvFun hω (Lp.memLp g)).toLp _)
        ((memLp_diagSchrodingerInvFun hω (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp g)),
      MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp h)), hae] with x h1 h2 h3 h4 h5
    have hfun : (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i) = diagScaleLin cinv x := by
      ext i; exact (diagScaleLin_apply cinv x i).symm
    rw [h1, h2, Pi.add_apply, h3, h4, diagSchrodingerInvFun, diagSchrodingerInvFun,
      diagSchrodingerInvFun, hfun, h5, mul_add]
  map_smul' α g := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    let cinv : Fin d → ℝ := fun i => (Real.sqrt (2 * ω i))⁻¹
    have hcinv : ∀ i, 0 < cinv i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hω i]))
    have hae : (fun x : Fin d → ℝ => (α • g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) (diagScaleLin cinv x))
        =ᵐ[qMeasure (Fin d)]
        fun x => α * (g : (Fin d → ℝ) → ℂ) (diagScaleLin cinv x) :=
      ((quasiMeasurePreserving_diagScaleLin hcinv).ae (Lp.coeFn_smul α g)).filter_mono
        (qMeasure_fin_absolutelyContinuous_volume d).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp (α • g))),
      Lp.coeFn_smul α ((memLp_diagSchrodingerInvFun hω (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp g)), hae] with x h1 h2 h3 h4
    have hfun : (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i) = diagScaleLin cinv x := by
      ext i; exact (diagScaleLin_apply cinv x i).symm
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, diagSchrodingerInvFun, diagSchrodingerInvFun,
      hfun, h4]
    ring
  norm_map' g := by
    change ‖(memLp_diagSchrodingerInvFun hω (Lp.memLp g)).toLp (diagSchrodingerInvFun ω g)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp g))),
      eLpNorm_diagSchrodingerInvFun hω (Lp.aestronglyMeasurable g)]

lemma diagSchrodingerMap_coeFn {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (F : Lp ℂ 2 (qMeasure (Fin d))) :
    (diagSchrodingerMap ω hω F : (Fin d → ℝ) → ℂ) =ᵐ[volume] diagSchrodingerFun ω F :=
  MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp F))

lemma diagSchrodingerInvMap_coeFn {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    (diagSchrodingerInvMap ω hω g : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)]
      diagSchrodingerInvFun ω g :=
  MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp g))

/-- Diagonal multi-mode ground-state unitary equivalence
`L²(ℝ^d, qMeasure (Fin d)) ≃ₗᵢ[ℂ] L²(ℝ^d, volume)` for positive frequencies `ω : Fin d → ℝ`. -/
def diagSchrodingerEquiv {d : ℕ} (ω : Fin d → ℝ) (hω : ∀ i, 0 < ω i) :
    Lp ℂ 2 (qMeasure (Fin d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
  LinearIsometryEquiv.ofLinearIsometry (diagSchrodingerMap ω hω) (diagSchrodingerInvMap ω hω).toLinearMap
    (LinearMap.ext fun g => by
      change diagSchrodingerMap ω hω (diagSchrodingerInvMap ω hω g) = g
      apply Lp.ext
      let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
      have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
      have hae : (fun q : Fin d → ℝ => (diagSchrodingerInvMap ω hω g : (Fin d → ℝ) → ℂ) (diagScaleLin c q))
          =ᵐ[volume] fun q => diagSchrodingerInvFun ω g (diagScaleLin c q) :=
        (quasiMeasurePreserving_diagScaleLin hc).ae
          ((diagSchrodingerInvMap_coeFn hω g).filter_mono
            (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
      filter_upwards [diagSchrodingerMap_coeFn hω (diagSchrodingerInvMap ω hω g),
        hae] with q h1 h2
      have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
        ext i; exact (diagScaleLin_apply c q i).symm
      rw [h1, diagSchrodingerFun, hfun, h2, diagSchrodingerInvFun, ← mul_assoc]
      have harg : (fun i => (Real.sqrt (2 * ω i))⁻¹ * diagScaleLin c q i) = q := by
        ext i
        rw [diagScaleLin_apply, ← mul_assoc, inv_mul_cancel₀ (hc i).ne', one_mul]
      rw [harg, ← Complex.ofReal_mul]
      have hcoef : (∏ i : Fin d, Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2))) *
          (∏ i : Fin d, (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ *
            Real.exp ((diagScaleLin c q i) ^ 2 / 4)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        have hpos : 0 < Real.sqrt (Real.sqrt (ω i / Real.pi)) := by
          have := hω i; have := Real.pi_pos; positivity
        rw [diagScaleLin_apply]
        have hsq : (c i * q i) ^ 2 / 4 = ω i * (q i) ^ 2 / 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith [hω i])]; ring
        rw [hsq]
        calc Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-(ω i * (q i) ^ 2 / 2)) *
              ((Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp (ω i * (q i) ^ 2 / 2))
            = (Real.sqrt (Real.sqrt (ω i / Real.pi)) * (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹) *
              (Real.exp (-(ω i * (q i) ^ 2 / 2)) * Real.exp (ω i * (q i) ^ 2 / 2)) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hpos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ = 1 := mul_one 1
      rw [hcoef, Complex.ofReal_one, one_mul])
    (LinearMap.ext fun F => by
      change diagSchrodingerInvMap ω hω (diagSchrodingerMap ω hω F) = F
      apply Lp.ext
      let cinv : Fin d → ℝ := fun i => (Real.sqrt (2 * ω i))⁻¹
      have hcinv : ∀ i, 0 < cinv i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hω i]))
      have hae : (fun x : Fin d → ℝ => (diagSchrodingerMap ω hω F : (Fin d → ℝ) → ℂ) (diagScaleLin cinv x))
          =ᵐ[qMeasure (Fin d)] fun x => diagSchrodingerFun ω F (diagScaleLin cinv x) :=
        ((quasiMeasurePreserving_diagScaleLin hcinv).ae
          (diagSchrodingerMap_coeFn hω F)).filter_mono
            (qMeasure_fin_absolutelyContinuous_volume d).ae_le
      filter_upwards [diagSchrodingerInvMap_coeFn hω (diagSchrodingerMap ω hω F),
        hae] with x h1 h2
      have hfun : (fun i => (Real.sqrt (2 * ω i))⁻¹ * x i) = diagScaleLin cinv x := by
        ext i; exact (diagScaleLin_apply cinv x i).symm
      rw [h1, diagSchrodingerInvFun, hfun, h2, diagSchrodingerFun, ← mul_assoc]
      have harg : (fun i => Real.sqrt (2 * ω i) * diagScaleLin cinv x i) = x := by
        ext i
        rw [diagScaleLin_apply, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith [hω i])).ne', one_mul]
      rw [harg, ← Complex.ofReal_mul]
      have hcoef : (∏ i : Fin d, (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4)) *
          (∏ i : Fin d, Real.sqrt (Real.sqrt (ω i / Real.pi)) *
            Real.exp (-(ω i * (diagScaleLin cinv x i) ^ 2 / 2))) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        have hpos : 0 < Real.sqrt (Real.sqrt (ω i / Real.pi)) := by
          have := hω i; have := Real.pi_pos; positivity
        rw [diagScaleLin_apply]
        have hsq : ω i * (cinv i * x i) ^ 2 / 2 = (x i) ^ 2 / 4 := by
          dsimp only [cinv]
          rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith [hω i])]
          have hωi := (hω i).ne'
          field_simp [hωi]
          ring
        rw [hsq]
        calc (Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.exp ((x i) ^ 2 / 4) *
              (Real.sqrt (Real.sqrt (ω i / Real.pi)) * Real.exp (-((x i) ^ 2 / 4)))
            = ((Real.sqrt (Real.sqrt (ω i / Real.pi)))⁻¹ * Real.sqrt (Real.sqrt (ω i / Real.pi))) *
              (Real.exp ((x i) ^ 2 / 4) * Real.exp (-((x i) ^ 2 / 4))) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hpos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ = 1 := mul_one 1
      rw [hcoef, Complex.ofReal_one, one_mul])

lemma diagSchrodingerEquiv_coeFn {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (F : Lp ℂ 2 (qMeasure (Fin d))) :
    (diagSchrodingerEquiv ω hω F : (Fin d → ℝ) → ℂ) =ᵐ[volume] diagSchrodingerFun ω F :=
  MemLp.coeFn_toLp (memLp_diagSchrodingerFun hω (Lp.memLp F))

lemma diagSchrodingerEquiv_symm_coeFn {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    ((diagSchrodingerEquiv ω hω).symm g : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)]
      diagSchrodingerInvFun ω g :=
  MemLp.coeFn_toLp (memLp_diagSchrodingerInvFun hω (Lp.memLp g))

/-- Coordinate multiplication intertwining: multiplication by the Gaussian coordinate `x_j` on
`L²(ℝ^d, qMeasure (Fin d))` corresponds under `diagSchrodingerEquiv ω hω` to multiplication by
`√(2 ω_j) q_j` on `L²(ℝ^d, volume)`. -/
theorem diagSchrodingerEquiv_coord_mul {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i) (j : Fin d)
    {F G : Lp ℂ 2 (qMeasure (Fin d))}
    (hG : (G : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)]
      fun x => (x j : ℂ) * (F : (Fin d → ℝ) → ℂ) x) :
    (diagSchrodingerEquiv ω hω G : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun q => ((Real.sqrt (2 * ω j) * q j : ℝ) : ℂ) *
        (diagSchrodingerEquiv ω hω F : (Fin d → ℝ) → ℂ) q := by
  let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
  have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
  have hae : (fun q : Fin d → ℝ => (G : (Fin d → ℝ) → ℂ) (diagScaleLin c q)) =ᵐ[volume]
      fun q => ((diagScaleLin c q j : ℝ) : ℂ) * (F : (Fin d → ℝ) → ℂ) (diagScaleLin c q) :=
    (quasiMeasurePreserving_diagScaleLin hc).ae
      (hG.filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
  filter_upwards [diagSchrodingerEquiv_coeFn hω G, diagSchrodingerEquiv_coeFn hω F, hae]
    with q h1 h2 h3
  have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
    ext i; exact (diagScaleLin_apply c q i).symm
  rw [h1, h2, diagSchrodingerFun, diagSchrodingerFun, hfun, h3, diagScaleLin_apply]
  ring

/-- Field-operator intertwining in the diagonal Schrödinger representation: for a `J`-real
Hilbert basis `b : HilbertBasis (Fin d) ℂ ℌ`, the bosonic field operator `Φ(b j)` on
`createDomain (b j)` acts on `L²(ℝ^d, volume)` as pointwise multiplication by `√(2 ω_j) q_j`. -/
theorem diagSchrodingerEquiv_wisEquiv_fieldOp_basis {d : ℕ} {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis (Fin d) ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i) (j : Fin d) (ψ : createDomain (b j)) :
    (diagSchrodingerEquiv ω hω (wisEquiv J b hb (fieldOp (b j) ψ)) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun q => ((Real.sqrt (2 * ω j) * q j : ℝ) : ℂ) *
        (diagSchrodingerEquiv ω hω (wisEquiv J b hb ψ.1) : (Fin d → ℝ) → ℂ) q := by
  refine diagSchrodingerEquiv_coord_mul hω j ?_
  have hreal : J.IsReal (b j) := hb j
  have hfield := wisEquiv_fieldOp_real_coeFn J b hb hreal ψ
  have hq : (qField b (b j) : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)] fun x => (x j : ℂ) := by
    have hrep : b.repr (b j) = lp.single 2 j (1 : ℂ) := b.repr_self j
    rw [qField, hrep, gaussField_single]
    exact coordLp_coeFn j
  filter_upwards [hfield, hq] with x hx1 hx2
  rw [hx1, hx2]

/-- Product Hermite function mapped under `diagSchrodingerEquiv`: equals the tensor product of
1D harmonic-oscillator eigenfunctions. -/
theorem diagSchrodingerEquiv_prodHermite_coeFn {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (n : Fin d → ℕ) :
    (diagSchrodingerEquiv ω hω (prodLp (Finset.univ : Finset (Fin d)) (fun i => hermiteBasis (n i))) :
        (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun q => ∏ i : Fin d, groundState1DFun (ω i) (hermiteFun (n i)) (q i) := by
  let c : Fin d → ℝ := fun i => Real.sqrt (2 * ω i)
  have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω i])
  have hprod : (prodLp (Finset.univ : Finset (Fin d)) (fun i => hermiteBasis (n i)) : (Fin d → ℝ) → ℂ)
      =ᵐ[qMeasure (Fin d)] fun x => ∏ i : Fin d, hermiteFun (n i) (x i) := by
    have hcoord : ∀ i : Fin d, ∀ᵐ x : Fin d → ℝ ∂qMeasure (Fin d),
        (hermiteBasis (n i) : ℝ → ℂ) (x i) = hermiteFun (n i) (x i) := fun i => by
      have h1 : (hermiteBasis (n i) : ℝ → ℂ) =ᵐ[stdGauss1D] hermiteFun (n i) := by
        rw [coe_hermiteBasis]; exact hermiteVec_coeFn (n i)
      exact (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae h1
    filter_upwards [prodLp_coeFn (Finset.univ : Finset (Fin d)) (fun i => hermiteBasis (n i)),
      ae_all_iff.mpr hcoord] with x hx1 hx2
    rw [hx1]
    exact Finset.prod_congr rfl fun i _ => hx2 i
  have hcomp : (fun q : Fin d → ℝ =>
      (prodLp (Finset.univ : Finset (Fin d)) (fun i => hermiteBasis (n i)) : (Fin d → ℝ) → ℂ)
        (diagScaleLin c q)) =ᵐ[volume]
      fun q => ∏ i : Fin d, hermiteFun (n i) (Real.sqrt (2 * ω i) * q i) := by
    filter_upwards [(quasiMeasurePreserving_diagScaleLin hc).ae
      (hprod.filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)] with q hq
    rw [hq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [diagScaleLin_apply]
  filter_upwards [diagSchrodingerEquiv_coeFn hω _, hcomp] with q h1 h2
  have hfun : (fun i => Real.sqrt (2 * ω i) * q i) = diagScaleLin c q := by
    ext i; exact (diagScaleLin_apply c q i).symm
  rw [h1, diagSchrodingerFun, hfun, h2, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => rfl

/-- Multi-dimensional harmonic-oscillator eigenvalue PDE for the product eigenfunction
`g(q) = ∏ i, groundState1DFun (ω i) (hermiteFun (n i)) (q i)`:
`½ ∑ i, (-∂_i² g(q) + (ω_i² q_i² - ω_i) g(q)) = (∑ i, n_i ω_i) g(q)`. -/
theorem multiHarmonicOscillator_eigenfunction_eq {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 < ω i)
    (n : Fin d → ℕ) (q : Fin d → ℝ) :
    let g : (Fin d → ℝ) → ℂ := fun y => ∏ i : Fin d, groundState1DFun (ω i) (hermiteFun (n i)) (y i)
    (1 / 2 : ℂ) * ∑ i : Fin d,
        (-deriv (deriv (fun t : ℝ => g (Function.update q i t))) (q i) +
          ((ω i ^ 2 * (q i) ^ 2 - ω i : ℝ) : ℂ) * g q) =
      ((∑ i : Fin d, (n i : ℝ) * ω i : ℝ) : ℂ) * g q := by
  intro g
  let φ : (i : Fin d) → ℝ → ℂ := fun i t => groundState1DFun (ω i) (hermiteFun (n i)) t
  have hterm : ∀ i : Fin d,
      (1 / 2 : ℂ) * (-deriv (deriv (fun t : ℝ => g (Function.update q i t))) (q i) +
        ((ω i ^ 2 * (q i) ^ 2 - ω i : ℝ) : ℂ) * g q) =
      (((n i : ℝ) * ω i : ℝ) : ℂ) * g q := by
    intro i
    let C : ℂ := ∏ j ∈ Finset.univ.erase i, φ j (q j)
    have hg_upd : (fun t : ℝ => g (Function.update q i t)) = fun t : ℝ => C * φ i t := by
      ext t
      dsimp only [g, C, φ]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => groundState1DFun (ω j) (hermiteFun (n j))
        (Function.update q i t j)) (Finset.mem_univ i), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hg_q : g q = C * φ i (q i) := by
      have := congrFun hg_upd (q i)
      simpa [Function.update_eq_self] using this
    have hd1 : deriv (fun t : ℝ => C * φ i t) = fun t : ℝ => C * deriv (φ i) t := by
      ext t; exact deriv_const_mul_field C
    have hd2 : deriv (deriv (fun t : ℝ => g (Function.update q i t))) (q i) =
        C * deriv (deriv (φ i)) (q i) := by
      rw [hg_upd, hd1, deriv_const_mul_field]
    rw [hd2, hg_q]
    have h1d := harmonicOscillator_eigenfunction_eq (ω i) (hω i) (n i) (q i)
    dsimp only at h1d
    calc (1 / 2 : ℂ) * (-(C * deriv (deriv (φ i)) (q i)) +
            ((ω i ^ 2 * (q i) ^ 2 - ω i : ℝ) : ℂ) * (C * φ i (q i)))
        = C * ((1 / 2 : ℂ) * (-deriv (deriv (φ i)) (q i) +
            ((ω i ^ 2 * (q i) ^ 2 - ω i : ℝ) : ℂ) * φ i (q i))) := by ring
      _ = C * ((((n i : ℝ) * ω i : ℝ) : ℂ) * φ i (q i)) := by rw [h1d]
      _ = (((n i : ℝ) * ω i : ℝ) : ℂ) * (C * φ i (q i)) := by ring
  rw [Finset.mul_sum]
  calc ∑ i : Fin d, (1 / 2 : ℂ) *
          (-deriv (deriv (fun t : ℝ => g (Function.update q i t))) (q i) +
            ((ω i ^ 2 * (q i) ^ 2 - ω i : ℝ) : ℂ) * g q)
      = ∑ i : Fin d, (((n i : ℝ) * ω i : ℝ) : ℂ) * g q := Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin d, (((n i : ℝ) * ω i : ℝ) : ℂ)) * g q := (Finset.sum_mul _ _ _).symm
    _ = ((∑ i : Fin d, (n i : ℝ) * ω i : ℝ) : ℂ) * g q := by rw [Complex.ofReal_sum]

/-! ### 3. General Positive-Definite Matrix Schrödinger Representation -/

/-- Unitary `L²` composition equivalence induced by a measure-preserving measurable equivalence
`e : α ≃ᵐ β`. -/
def compMeasurePreservingEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ e hmp)
    (Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp.symm).toLinearMap
    (LinearMap.ext fun f => by
      change Lp.compMeasurePreserving e hmp (Lp.compMeasurePreserving e.symm hmp.symm f) = f
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hmp.symm f) hmp,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hmp.symm)] with x h1 h2
      rw [h1, Function.comp_apply, h2, Function.comp_apply, e.symm_apply_apply])
    (LinearMap.ext fun g => by
      change Lp.compMeasurePreserving e.symm hmp.symm (Lp.compMeasurePreserving e hmp g) = g
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e hmp g) hmp.symm,
        hmp.symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hmp)] with y h1 h2
      rw [h1, Function.comp_apply, h2, Function.comp_apply, e.apply_symm_apply])

lemma compMeasurePreservingEquiv_coeFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) (g : Lp ℂ 2 ν) :
    (compMeasurePreservingEquiv e hmp g : α → ℂ) =ᵐ[μ] (g : β → ℂ) ∘ e := by
  change ((Lp.compMeasurePreserving e hmp g : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] (g : β → ℂ) ∘ e
  exact Lp.coeFn_compMeasurePreserving g hmp

/-- Volume-preserving eigen-coordinate measurable equivalence
`EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ)` for a positive-definite real symmetric matrix `ω`. -/
def eigMeasurableEquiv {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
  hω.1.eigenvectorBasis.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

lemma eigMeasurableEquiv_apply {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigMeasurableEquiv hω q i = ⟪hω.1.eigenvectorBasis i, q⟫_ℝ := by
  simp [eigMeasurableEquiv, OrthonormalBasis.measurableEquiv, OrthonormalBasis.repr_apply_apply]

lemma measurePreserving_eigMeasurableEquiv {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef) :
    MeasurePreserving (eigMeasurableEquiv hω)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (Fin d → ℝ)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).comp
    hω.1.eigenvectorBasis.measurePreserving_measurableEquiv

/-- Ground-state Schrödinger unitary equivalence
`L²(ℝ^d, qMeasure (Fin d)) ≃ₗᵢ[ℂ] L²(EuclideanSpace ℝ (Fin d), volume)` for any
positive-definite real symmetric matrix `ω : Matrix (Fin d) (Fin d) ℝ`. -/
def finiteSchrodingerEquiv {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) :
    Lp ℂ 2 (qMeasure (Fin d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos).trans
    (compMeasurePreservingEquiv (eigMeasurableEquiv hω) (measurePreserving_eigMeasurableEquiv hω))

/-- The normalized ground-state Gaussian vector `Ω_ω ∈ L²(EuclideanSpace ℝ (Fin d), volume)`
corresponding to the vacuum `wickExp 0` under `finiteSchrodingerEquiv ω hω`. -/
def finiteSchrodingerVacuum {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  finiteSchrodingerEquiv ω hω (wickExp 0)

@[simp]
theorem norm_finiteSchrodingerVacuum {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) :
    ‖finiteSchrodingerVacuum ω hω‖ = 1 := by
  rw [finiteSchrodingerVacuum, LinearIsometryEquiv.norm_map]
  have h1 : ‖(wickExp (0 : lp (fun _ : Fin d => ℂ) 2))‖ ^ 2 = 1 := by
    have hin : ⟪wickExp (0 : lp (fun _ : Fin d => ℂ) 2), wickExp 0⟫_ℂ = 1 := by
      rw [inner_wickExp, inner_zero_left, Complex.exp_zero]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
    exact Complex.ofReal_injective (by simpa using hin)
  nlinarith [norm_nonneg (wickExp (0 : lp (fun _ : Fin d => ℂ) 2))]

lemma eig_quad_eq_dotProduct {d : ℕ} {ω : Matrix (Fin d) (Fin d) ℝ} (hω : ω.PosDef)
    (q : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, hω.1.eigenvalues i * (eigMeasurableEquiv hω q i) ^ 2 =
      dotProduct q.ofLp (ω *ᵥ q.ofLp) := by
  let b := hω.1.eigenvectorBasis
  have hq : q = ∑ i : Fin d, (eigMeasurableEquiv hω q i) • b i := by
    dsimp only [b]
    simp_rw [eigMeasurableEquiv_apply hω]
    exact (hω.1.eigenvectorBasis.sum_repr' q).symm
  have hωq : ω *ᵥ q.ofLp = (∑ i : Fin d, (hω.1.eigenvalues i * eigMeasurableEquiv hω q i) • b i).ofLp := by
    conv_lhs => rw [hq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig := hω.1.mulVec_eigenvectorBasis i
    change eigMeasurableEquiv hω q i • (ω *ᵥ (b i).ofLp) = _
    rw [heig, smul_smul, mul_comm]
  have hinner : dotProduct q.ofLp (ω *ᵥ q.ofLp) =
      ⟪q, ∑ i : Fin d, (hω.1.eigenvalues i * eigMeasurableEquiv hω q i) • b i⟫_ℝ := by
    rw [hωq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm, ← eigMeasurableEquiv_apply hω q i]
  ring

/-- Explicit pointwise formula for the ground-state Gaussian `finiteSchrodingerVacuum ω hω`:
`Ω_ω(q) = (det ω / π^d)^{1/4} exp(-½ ⟨q, ω q⟩)` a.e. -/
theorem finiteSchrodingerVacuum_coeFn {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) :
    (finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun q => ((Real.sqrt (Real.sqrt (ω.det / Real.pi ^ d)) *
        Real.exp (-(dotProduct q.ofLp (ω *ᵥ q.ofLp) / 2)) : ℝ) : ℂ) := by
  have hwick0 : (wickExp (0 : lp (fun _ : Fin d => ℂ) 2) : (Fin d → ℝ) → ℂ) =ᵐ[qMeasure (Fin d)]
      fun _ => (1 : ℂ) := by
    have h0 : (0 : lp (fun _ : Fin d => ℂ) 2) = ofFinsuppLp (0 : Fin d →₀ ℂ) := by
      ext i; simp [ofFinsuppLp_apply]
    rw [h0, wickExp_ofFinsuppLp]
    filter_upwards [wickExpFin_coeFn (0 : Fin d →₀ ℂ)] with x hx
    rw [hx, wickExpFinFun]
    simp
  have hdiag0 : (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos (wickExp 0) :
      (Fin d → ℝ) → ℂ) =ᵐ[volume]
      fun y => ((∏ i : Fin d, Real.sqrt (Real.sqrt (hω.1.eigenvalues i / Real.pi)) *
        Real.exp (-(hω.1.eigenvalues i * (y i) ^ 2 / 2)) : ℝ) : ℂ) := by
    let c : Fin d → ℝ := fun i => Real.sqrt (2 * hω.1.eigenvalues i)
    have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (by linarith [hω.eigenvalues_pos i])
    have hae : (fun y : Fin d → ℝ => (wickExp (0 : lp (fun _ : Fin d => ℂ) 2) : (Fin d → ℝ) → ℂ)
        (diagScaleLin c y)) =ᵐ[volume] fun _ => (1 : ℂ) :=
      (quasiMeasurePreserving_diagScaleLin hc).ae
        (hwick0.filter_mono (volume_absolutelyContinuous_qMeasure_fin d).ae_le)
    filter_upwards [diagSchrodingerEquiv_coeFn hω.eigenvalues_pos (wickExp 0), hae] with y h1 h2
    have hfun : (fun i => Real.sqrt (2 * hω.1.eigenvalues i) * y i) = diagScaleLin c y := by
      ext i; exact (diagScaleLin_apply c y i).symm
    rw [h1, diagSchrodingerFun, hfun, h2, mul_one]
  have hmp := measurePreserving_eigMeasurableEquiv hω
  filter_upwards [compMeasurePreservingEquiv_coeFn (eigMeasurableEquiv hω) hmp
      (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos (wickExp 0)),
    hmp.quasiMeasurePreserving.ae hdiag0] with q h1 h2
  change (compMeasurePreservingEquiv (eigMeasurableEquiv hω) hmp
      (diagSchrodingerEquiv hω.1.eigenvalues hω.eigenvalues_pos (wickExp 0)) :
        EuclideanSpace ℝ (Fin d) → ℂ) q = _
  rw [h1, Function.comp_apply, h2]
  congr 1
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
    eig_quad_eq_dotProduct hω q]
  congr 1
  have hprod_sqrt : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i) →
      ∏ i : Fin d, Real.sqrt (f i) = Real.sqrt (∏ i : Fin d, f i) := fun f hf => by
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih, Real.sqrt_mul (hf a)]
  rw [hprod_sqrt _ (fun i => Real.sqrt_nonneg _),
    hprod_sqrt _ (fun i => div_nonneg (hω.eigenvalues_pos i).le Real.pi_pos.le),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet : ω.det = ∏ i : Fin d, hω.1.eigenvalues i := by
    simpa using hω.1.det_eq_prod_eigenvalues
  rw [hdet]

/-- Centering of the harmonic-oscillator ground state: every linear functional has zero
expectation in `finiteSchrodingerVacuum ω hω` (`⟨Ω_ω, ⟨u, q⟩ Ω_ω⟩ = 0`). -/
theorem integral_inner_mul_norm_sq_finiteSchrodingerVacuum {d : ℕ}
    (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ q : EuclideanSpace ℝ (Fin d),
        ⟪u, q⟫_ℝ * ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 = 0 := by
  have heven : ∫ q : EuclideanSpace ℝ (Fin d),
      ⟪u, q⟫_ℝ * ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 =
      ∫ q : EuclideanSpace ℝ (Fin d),
        ⟪u, q⟫_ℝ * (Real.sqrt (ω.det / Real.pi ^ d) *
          Real.exp (-(dotProduct q.ofLp (ω *ᵥ q.ofLp)))) := by
    refine integral_congr_ae ?_
    filter_upwards [finiteSchrodingerVacuum_coeFn ω hω] with q hq
    rw [hq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)),
      mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
    congr 2; congr 1; push_cast; ring
  rw [heven]
  have hneg : ∫ q : EuclideanSpace ℝ (Fin d),
      ⟪u, q⟫_ℝ * (Real.sqrt (ω.det / Real.pi ^ d) * Real.exp (-(dotProduct q.ofLp (ω *ᵥ q.ofLp)))) =
      -(∫ q : EuclideanSpace ℝ (Fin d),
        ⟪u, q⟫_ℝ * (Real.sqrt (ω.det / Real.pi ^ d) * Real.exp (-(dotProduct q.ofLp (ω *ᵥ q.ofLp))))) := by
    have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        volume volume := Measure.measurePreserving_neg volume
    conv_lhs => rw [← hmp.integral_comp' (f := MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change ⟪u, -q⟫_ℝ * (Real.sqrt (ω.det / Real.pi ^ d) *
        Real.exp (-(dotProduct (-q).ofLp (ω *ᵥ (-q).ofLp)))) = _
    rw [inner_neg_right, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    ring
  linarith

/-- Exact covariance of the harmonic-oscillator ground state:
`∫ ⟨u, q⟩ ⟨v, q⟩ |Ω_ω(q)|² dq = ½ ⟨u, ω⁻¹ v⟩`. -/
theorem integral_inner_mul_inner_norm_sq_finiteSchrodingerVacuum {d : ℕ}
    (ω : Matrix (Fin d) (Fin d) ℝ) (hω : ω.PosDef) (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ q : EuclideanSpace ℝ (Fin d),
        (⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ) *
          ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 =
      (1 / 2 : ℝ) * dotProduct u.ofLp (ω⁻¹ *ᵥ v.ofLp) := by
  let b := hω.1.eigenvectorBasis
  let lam : Fin d → ℝ := hω.1.eigenvalues
  let p : Fin d → ℝ → ℝ := fun i t =>
    Real.sqrt (lam i / Real.pi) * Real.exp (-lam i * t ^ 2)
  have hp_nonneg : ∀ i t, 0 ≤ p i t := fun i t =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hp_int : ∀ i, Integrable (p i) volume := fun i =>
    (integrable_exp_neg_mul_sq (hω.eigenvalues_pos i)).const_mul _
  have hp_integral : ∀ i, ∫ t : ℝ, p i t = 1 := fun i => by
    dsimp only [p, lam]
    rw [integral_const_mul, integral_gaussian (hω.1.eigenvalues i),
      Real.sqrt_div (hω.eigenvalues_pos i).le, Real.sqrt_div Real.pi_pos.le]
    have h1 : Real.sqrt (hω.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne'
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h1, h2]
  have ht2p_int : ∀ i, Integrable (fun t : ℝ => t ^ 2 * p i t) volume := fun i => by
    have h1 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-lam i * t ^ 2)) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (hω.eigenvalues_pos i) (s := 2) (by norm_num)
      refine h.congr (ae_of_all _ fun t => ?_)
      dsimp only [lam]
      rw [Real.rpow_two]
    exact (h1.const_mul (Real.sqrt (lam i / Real.pi))).congr (ae_of_all _ fun t => by dsimp [p]; ring)
  have htp_int : ∀ i, Integrable (fun t : ℝ => t * p i t) volume := fun i => by
    refine ((hp_int i).add (ht2p_int i)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg i t)]
    have h1 : |t| ≤ 1 + t ^ 2 := by
      nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
    nlinarith [hp_nonneg i t]
  have htp_integral : ∀ i, ∫ t : ℝ, t * p i t = 0 := fun i => by
    have hneg : ∫ t : ℝ, t * p i t = -(∫ t : ℝ, t * p i t) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      congr 1; ext t; dsimp only [p]; rw [neg_sq]; ring
    linarith
  have ht2p_integral : ∀ i, ∫ t : ℝ, t ^ 2 * p i t = (2 * lam i)⁻¹ := fun i => by
    dsimp only [p]
    rw [show (fun t : ℝ => t ^ 2 * (Real.sqrt (lam i / Real.pi) * Real.exp (-lam i * t ^ 2))) =
        fun t => Real.sqrt (lam i / Real.pi) * (t ^ 2 * Real.exp (-lam i * t ^ 2)) by ext t; ring,
      integral_const_mul]
    have h1 : ∫ t : ℝ, t ^ 2 * Real.exp (-lam i * t ^ 2) =
        Real.sqrt Real.pi / (2 * lam i * Real.sqrt (lam i)) := by
      have hc_pos : 0 < Real.sqrt (2 * lam i) := Real.sqrt_pos.mpr (by linarith [hω.eigenvalues_pos i])
      have hvar : ∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 1 x = 1 := by
        have h1 : ⟪hermiteVec 1, hermiteVec 1⟫_ℂ = 1 := by rw [inner_hermiteVec]; simp
        rw [L2.inner_def] at h1
        have h1d : ∫ x : ℝ, (x : ℂ) ^ 2 ∂stdGauss1D = 1 := by
          rw [← h1]
          refine integral_congr_ae ?_
          filter_upwards [hermiteVec_coeFn 1] with x hx
          rw [hx, RCLike.inner_apply, hermiteFun, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
            inv_one, one_mul, Polynomial.hermite_one, Polynomial.aeval_X, Complex.conj_ofReal, sq]
        have hre := congrArg Complex.re h1d
        have hreal : ∫ x : ℝ, x ^ 2 ∂stdGauss1D = 1 := by
          rw [← Complex.ofReal_re (∫ x : ℝ, x ^ 2 ∂stdGauss1D), ← integral_complex_ofReal]
          simpa [Complex.ofReal_pow] using hre
        rw [integral_stdGauss1D_eq_integral_pdf] at hreal
        simpa [smul_eq_mul, mul_comm] using hreal
      have hsc := Measure.integral_comp_mul_left (g := fun x : ℝ => x ^ 2 * gaussianPDFReal 0 1 x)
        (Real.sqrt (2 * lam i))
      rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hc_pos), hvar, mul_one] at hsc
      have hEq : ∫ t : ℝ, (Real.sqrt (2 * lam i) * t) ^ 2 * gaussianPDFReal 0 1 (Real.sqrt (2 * lam i) * t) =
          (2 * lam i * (Real.sqrt (2 * Real.pi))⁻¹) * ∫ t : ℝ, t ^ 2 * Real.exp (-lam i * t ^ 2) := by
        rw [← integral_const_mul]
        congr 1; ext t
        rw [stdGauss1D_pdf, mul_pow, Real.sq_sqrt (by linarith [hω.eigenvalues_pos i])]
        have harg : -((2 * lam i * t ^ 2) / 2) = -lam i * t ^ 2 := by ring
        rw [harg]
        ring
      rw [hEq] at hsc
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsql : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne'
      have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hlam_ne : lam i ≠ 0 := (hω.eigenvalues_pos i).ne'
      have hsq2l : Real.sqrt (2 * lam i) = Real.sqrt 2 * Real.sqrt (lam i) :=
        Real.sqrt_mul (by norm_num) _
      have hsq2p : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) _
      rw [hsq2l, hsq2p] at hsc
      have hcoef_ne : 2 * lam i * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ ≠ 0 := by
        have hli : 0 < lam i := hω.eigenvalues_pos i; positivity
      have hsolve : ∫ t : ℝ, t ^ 2 * Real.exp (-lam i * t ^ 2) =
          (Real.sqrt 2 * Real.sqrt (lam i))⁻¹ / (2 * lam i * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹) :=
        eq_div_of_mul_eq hcoef_ne (by linarith)
      rw [hsolve]
      field_simp [hsq2, hsql, hsqp, hlam_ne]
    dsimp only [lam] at h1 ⊢
    rw [h1, Real.sqrt_div (hω.eigenvalues_pos i).le]
    have hsql : Real.sqrt (hω.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hω.eigenvalues_pos i)).ne'
    have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hlam_ne : hω.1.eigenvalues i ≠ 0 := (hω.eigenvalues_pos i).ne'
    field_simp [hsql, hsqp, hlam_ne]
  -- Pull back the integral to eigen-coordinates `y : Fin d → ℝ`
  have hmp := measurePreserving_eigMeasurableEquiv hω
  have hpull : ∫ q : EuclideanSpace ℝ (Fin d),
      (⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ) *
        ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 =
      ∫ y : Fin d → ℝ,
        ((∑ i : Fin d, eigMeasurableEquiv hω u i * y i) *
          (∑ j : Fin d, eigMeasurableEquiv hω v j * y j)) *
          ∏ k : Fin d, p k (y k) := by
    have h1 : ∫ q : EuclideanSpace ℝ (Fin d),
        (⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ) *
          ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 =
        ∫ q : EuclideanSpace ℝ (Fin d),
          ((∑ i : Fin d, eigMeasurableEquiv hω u i * eigMeasurableEquiv hω q i) *
            (∑ j : Fin d, eigMeasurableEquiv hω v j * eigMeasurableEquiv hω q j)) *
            ∏ k : Fin d, p k (eigMeasurableEquiv hω q k) := by
      refine integral_congr_ae ?_
      filter_upwards [finiteSchrodingerVacuum_coeFn ω hω] with q hq
      have huq : ⟪u, q⟫_ℝ = ∑ i : Fin d, eigMeasurableEquiv hω u i * eigMeasurableEquiv hω q i := by
        rw [← b.repr.inner_map_map u q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b]
        rw [star_trivial, eigMeasurableEquiv_apply, eigMeasurableEquiv_apply,
          ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply, mul_comm]
      have hvq : ⟪v, q⟫_ℝ = ∑ j : Fin d, eigMeasurableEquiv hω v j * eigMeasurableEquiv hω q j := by
        rw [← b.repr.inner_map_map v q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [b]
        rw [star_trivial, eigMeasurableEquiv_apply, eigMeasurableEquiv_apply,
          ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply, mul_comm]
      have hnorm : ‖(finiteSchrodingerVacuum ω hω : EuclideanSpace ℝ (Fin d) → ℂ) q‖ ^ 2 =
          ∏ k : Fin d, p k (eigMeasurableEquiv hω q k) := by
        rw [hq, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)),
          mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
        have hdet : ω.det = ∏ k : Fin d, lam k := by simpa using hω.1.det_eq_prod_eigenvalues
        have hprod_sqrt : ∏ k : Fin d, Real.sqrt (lam k / Real.pi) =
            Real.sqrt (ω.det / Real.pi ^ d) := by
          rw [hdet]
          have hps : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i) →
              ∏ i : Fin d, Real.sqrt (f i) = Real.sqrt (∏ i : Fin d, f i) := fun f hf => by
            induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons, ih, Real.sqrt_mul (hf a)]
          rw [hps _ (fun k => div_nonneg (hω.eigenvalues_pos k).le Real.pi_pos.le),
            Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [p]
        rw [Finset.prod_mul_distrib, hprod_sqrt, ← Real.exp_sum]
        congr 2
        have hsum_neg : ∑ k : Fin d, -lam k * (eigMeasurableEquiv hω q k) ^ 2 =
            -(∑ k : Fin d, lam k * (eigMeasurableEquiv hω q k) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_neg, eig_quad_eq_dotProduct hω q]
        push_cast; ring
      rw [huq, hvq, hnorm]
    rw [h1]
    exact hmp.integral_comp' (f := eigMeasurableEquiv hω)
      (g := fun y : Fin d → ℝ =>
        ((∑ i : Fin d, eigMeasurableEquiv hω u i * y i) *
          (∑ j : Fin d, eigMeasurableEquiv hω v j * y j)) * ∏ k : Fin d, p k (y k))
  rw [hpull]
  -- Expand the double sum and integrate term-by-term via Fubini (`integral_fin_nat_prod_volume_eq_prod`)
  have hterm_int : ∀ i j : Fin d,
      Integrable (fun y : Fin d → ℝ => (y i * y j) * ∏ k : Fin d, p k (y k)) volume := by
    intro i j
    by_cases hij : i = j
    · subst hij
      let f : Fin d → ℝ → ℝ := fun k t => if k = i then t ^ 2 * p k t else p k t
      have heq : (fun y : Fin d → ℝ => (y i * y i) * ∏ k : Fin d, p k (y k)) =
          fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        dsimp only [f]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k => if k = i then (y k) ^ 2 * p k (y k) else p k (y k))
            (Finset.mem_univ i), ite_eq_left rfl, ← mul_assoc]
        congr 1
        · ring
        · refine Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [heq]
      refine Integrable.fin_nat_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) fun k => ?_
      dsimp only [f]
      by_cases hki : k = i
      · subst hki; simpa using ht2p_int k
      · simpa [hki] using hp_int k
    · let f : Fin d → ℝ → ℝ := fun k t =>
        if k = i then t * p k t else if k = j then t * p k t else p k t
      have heq : (fun y : Fin d → ℝ => (y i * y j) * ∏ k : Fin d, p k (y k)) =
          fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        dsimp only [f]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p k (y k)) hj_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k => if k = i then y k * p k (y k) else
            if k = j then y k * p k (y k) else p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => if k = i then y k * p k (y k) else
            if k = j then y k * p k (y k) else p k (y k)) hj_mem,
          ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, p k (y k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, (if k = i then y k * p k (y k) else
              if k = j then y k * p k (y k) else p k (y k)) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [ite_eq_right hki, ite_eq_right hkj]
        rw [hrest]; ring
      rw [heq]
      refine Integrable.fin_nat_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) fun k => ?_
      dsimp only [f]
      by_cases hki : k = i
      · subst hki; simpa using htp_int k
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using htp_int k
        · simpa [hki, hkj] using hp_int k
  have hterm_val : ∀ i j : Fin d,
      ∫ y : Fin d → ℝ, (y i * y j) * ∏ k : Fin d, p k (y k) =
        if i = j then (2 * lam i)⁻¹ else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      let f : Fin d → ℝ → ℝ := fun k t => if k = i then t ^ 2 * p k t else p k t
      have heq : (fun y : Fin d → ℝ => (y i * y i) * ∏ k : Fin d, p k (y k)) =
          fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        dsimp only [f]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k => if k = i then (y k) ^ 2 * p k (y k) else p k (y k))
            (Finset.mem_univ i), ite_eq_left rfl, ← mul_assoc]
        congr 1
        · ring
        · refine Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [heq, integral_fin_nat_prod_volume_eq_prod f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : ∫ t : ℝ, f i t = (2 * lam i)⁻¹ := by
        simpa [f] using ht2p_integral i
      have h1 : ∏ k ∈ Finset.univ.erase i, ∫ t : ℝ, f k t = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simpa [f, Finset.ne_of_mem_erase hk] using hp_integral k
      rw [hi_val, h1, mul_one]
    · rw [ite_eq_right hij]
      let f : Fin d → ℝ → ℝ := fun k t =>
        if k = i then t * p k t else if k = j then t * p k t else p k t
      have heq : (fun y : Fin d → ℝ => (y i * y j) * ∏ k : Fin d, p k (y k)) =
          fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        dsimp only [f]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p k (y k)) hj_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k => if k = i then y k * p k (y k) else
            if k = j then y k * p k (y k) else p k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => if k = i then y k * p k (y k) else
            if k = j then y k * p k (y k) else p k (y k)) hj_mem,
          ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, p k (y k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, (if k = i then y k * p k (y k) else
              if k = j then y k * p k (y k) else p k (y k)) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [ite_eq_right hki, ite_eq_right hkj]
        rw [hrest]; ring
      rw [heq, integral_fin_nat_prod_volume_eq_prod f]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [f] using htp_integral i
  have hexpand : (fun y : Fin d → ℝ =>
      ((∑ i : Fin d, eigMeasurableEquiv hω u i * y i) *
        (∑ j : Fin d, eigMeasurableEquiv hω v j * y j)) * ∏ k : Fin d, p k (y k)) =
      fun y => ∑ i : Fin d, ∑ j : Fin d,
        (eigMeasurableEquiv hω u i * eigMeasurableEquiv hω v j) *
          ((y i * y j) * ∏ k : Fin d, p k (y k)) := by
    ext y
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexpand, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (hterm_int i j).const_mul _)]
  have hsum_eval : ∑ i : Fin d, ∫ y : Fin d → ℝ,
      ∑ j : Fin d, (eigMeasurableEquiv hω u i * eigMeasurableEquiv hω v j) *
        ((y i * y j) * ∏ k : Fin d, p k (y k)) =
      (1 / 2 : ℝ) * ∑ i : Fin d, (lam i)⁻¹ * eigMeasurableEquiv hω u i * eigMeasurableEquiv hω v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hterm_int i j).const_mul _)]
    simp_rw [integral_const_mul, hterm_val, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
    ring
  rw [hsum_eval]
  congr 1
  -- Identify the spectral sum with `dotProduct u.ofLp (ω⁻¹ *ᵥ v.ofLp)`
  have hdet_pos : 0 < ω.det := by
    have hdet : ω.det = ∏ i : Fin d, lam i := by simpa using hω.1.det_eq_prod_eigenvalues
    rw [hdet]; exact Finset.prod_pos fun i _ => hω.eigenvalues_pos i
  have hinv_eig : ∀ i : Fin d, ω⁻¹ *ᵥ (b i).ofLp = (lam i)⁻¹ • (b i).ofLp := fun i => by
    have hmul : ω⁻¹ * ω = 1 := Matrix.nonsing_inv_mul ω (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    have h1 : ω⁻¹ *ᵥ (lam i • (b i).ofLp) = (b i).ofLp := by
      rw [← hω.1.mulVec_eigenvectorBasis i, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at h1
    have h2 := congrArg ((lam i)⁻¹ • ·) h1
    dsimp only [lam] at h2 ⊢
    simpa [smul_smul, inv_mul_cancel₀ (hω.eigenvalues_pos i).ne'] using h2
  have hv_exp : v = ∑ i : Fin d, (eigMeasurableEquiv hω v i) • b i := by
    dsimp only [b]
    simp_rw [eigMeasurableEquiv_apply hω]
    exact (hω.1.eigenvectorBasis.sum_repr' v).symm
  have hωinv_v : ω⁻¹ *ᵥ v.ofLp =
      (∑ i : Fin d, ((lam i)⁻¹ * eigMeasurableEquiv hω v i) • b i).ofLp := by
    conv_lhs => rw [hv_exp]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinv_eig i, smul_smul, mul_comm]
  rw [hωinv_v, show dotProduct u.ofLp (∑ i : Fin d, ((lam i)⁻¹ * eigMeasurableEquiv hω v i) • b i).ofLp =
      ⟪u, ∑ i : Fin d, ((lam i)⁻¹ * eigMeasurableEquiv hω v i) • b i⟫_ℝ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm, ← eigMeasurableEquiv_apply hω u i]
  ring

/-! ### 4. Born–Oppenheimer Fiberwise Form Comparison -/

private lemma integrable_norm_sq_of_lp {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] (Ψ : Lp 𝔎 2 μ) :
    Integrable (fun ω => ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) μ := by
  have h := (Lp.memLp Ψ).integrable_norm_rpow (by norm_num) (by norm_num)
  exact h.congr (ae_of_all _ fun ω => by simp)

/-- Domain submodule of the scalar potential multiplication form `scalarMulForm`. -/
def scalarMulDomain {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω) :
    Submodule ℂ (Lp 𝔎 2 μ) where
  carrier := {Ψ : Lp 𝔎 2 μ | Integrable (fun ω => W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) μ}
  zero_mem' := by
    change Integrable (fun ω => W ω * ‖((0 : Lp 𝔎 2 μ) : Ω → 𝔎) ω‖ ^ 2) μ
    refine (integrable_zero Ω ℝ μ).congr ?_
    filter_upwards [Lp.coeFn_zero 𝔎 2 μ] with ω hω
    rw [hω]; simp
  add_mem' := by
    intro Ψ Φ hΨ hΦ
    change Integrable (fun ω => W ω * ‖((Ψ + Φ : Lp 𝔎 2 μ) : Ω → 𝔎) ω‖ ^ 2) μ
    obtain ⟨m, hm⟩ := hW_bdd
    have hW_pos_Ψ : Integrable (fun ω => (W ω - m) * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) μ :=
      (hΨ.sub ((integrable_norm_sq_of_lp Ψ).const_mul m)).congr (ae_of_all _ fun ω => by
        dsimp only [Pi.sub_apply]; ring)
    have hW_pos_Φ : Integrable (fun ω => (W ω - m) * ‖(Φ : Ω → 𝔎) ω‖ ^ 2) μ :=
      (hΦ.sub ((integrable_norm_sq_of_lp Φ).const_mul m)).congr (ae_of_all _ fun ω => by
        dsimp only [Pi.sub_apply]; ring)
    have hW_pos_sum : Integrable (fun ω => (W ω - m) * ‖((Ψ + Φ : Lp 𝔎 2 μ) : Ω → 𝔎) ω‖ ^ 2) μ := by
      refine ((hW_pos_Ψ.add hW_pos_Φ).const_mul 2).mono' ?_ ?_
      · exact (hW_meas.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
          ((Lp.aestronglyMeasurable (Ψ + Φ)).norm.pow 2)
      · filter_upwards [hm, Lp.coeFn_add Ψ Φ] with ω hωm hadd
        dsimp only [Pi.add_apply]
        rw [hadd, Pi.add_apply, Real.norm_of_nonneg
          (mul_nonneg (sub_nonneg.mpr hωm) (sq_nonneg _))]
        have htr : ‖(Ψ : Ω → 𝔎) ω + (Φ : Ω → 𝔎) ω‖ ^ 2 ≤
            2 * (‖(Ψ : Ω → 𝔎) ω‖ ^ 2 + ‖(Φ : Ω → 𝔎) ω‖ ^ 2) := by
          have hle := norm_add_le ((Ψ : Ω → 𝔎) ω) ((Φ : Ω → 𝔎) ω)
          nlinarith [norm_nonneg ((Ψ : Ω → 𝔎) ω), norm_nonneg ((Φ : Ω → 𝔎) ω),
            norm_nonneg ((Ψ : Ω → 𝔎) ω + (Φ : Ω → 𝔎) ω),
            sq_nonneg (‖(Ψ : Ω → 𝔎) ω‖ - ‖(Φ : Ω → 𝔎) ω‖)]
        calc (W ω - m) * ‖(Ψ : Ω → 𝔎) ω + (Φ : Ω → 𝔎) ω‖ ^ 2
            ≤ (W ω - m) * (2 * (‖(Ψ : Ω → 𝔎) ω‖ ^ 2 + ‖(Φ : Ω → 𝔎) ω‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left htr (sub_nonneg.mpr hωm)
          _ = 2 * ((W ω - m) * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 + (W ω - m) * ‖(Φ : Ω → 𝔎) ω‖ ^ 2) := by ring
    exact (hW_pos_sum.add ((integrable_norm_sq_of_lp (Ψ + Φ)).const_mul m)).congr
      (ae_of_all _ fun ω => by dsimp only [Pi.add_apply]; ring)
  smul_mem' := by
    intro c Ψ hΨ
    change Integrable (fun ω => W ω * ‖((c • Ψ : Lp 𝔎 2 μ) : Ω → 𝔎) ω‖ ^ 2) μ
    refine (hΨ.const_mul (‖c‖ ^ 2)).congr ?_
    filter_upwards [Lp.coeFn_smul c Ψ] with ω hω
    rw [hω, Pi.smul_apply, norm_smul, mul_pow]
    ring

private lemma scalarMul_integrable_pair {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    {W : Ω → ℝ} (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω)
    (Ψ Φ : scalarMulDomain (𝔎 := 𝔎) W hW_meas hW_bdd) :
    Integrable (fun ω => (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ) μ := by
  obtain ⟨m, hm⟩ := hW_bdd
  have hsqΨ := integrable_norm_sq_of_lp Ψ.1
  have hsqΦ := integrable_norm_sq_of_lp Φ.1
  have h1 : Integrable (fun ω => (W ω - m) * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2) μ :=
    (Ψ.2.sub (hsqΨ.const_mul m)).congr (ae_of_all _ fun ω => by dsimp only [Pi.sub_apply]; ring)
  have h2 : Integrable (fun ω => (W ω - m) * ‖(Φ.1 : Ω → 𝔎) ω‖ ^ 2) μ :=
    (Φ.2.sub (hsqΦ.const_mul m)).congr (ae_of_all _ fun ω => by dsimp only [Pi.sub_apply]; ring)
  have h3 : Integrable (fun ω => |m| * (‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 + ‖(Φ.1 : Ω → 𝔎) ω‖ ^ 2)) μ :=
    (hsqΨ.add hsqΦ).const_mul |m|
  have hdom : Integrable (fun ω =>
      ((W ω - m) + |m|) * (‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 + ‖(Φ.1 : Ω → 𝔎) ω‖ ^ 2)) μ :=
    ((h1.add h2).add h3).congr (ae_of_all _ fun ω => by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hW_meas.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable Ψ.1).inner (Lp.aestronglyMeasurable Φ.1))) ?_
  filter_upwards [hm] with ω hωm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hWabs : |W ω| ≤ (W ω - m) + |m| := by
    have hsplit : W ω = (W ω - m) + m := by ring
    calc |W ω| = |(W ω - m) + m| := by rw [← hsplit]
      _ ≤ |W ω - m| + |m| := abs_add_le _ _
      _ = (W ω - m) + |m| := by rw [abs_of_nonneg (sub_nonneg.mpr hωm)]
  have hcs : ‖⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ‖ ≤
      ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 + ‖(Φ.1 : Ω → 𝔎) ω‖ ^ 2 := by
    have hle := norm_inner_le_norm (𝕜 := ℂ) ((Ψ.1 : Ω → 𝔎) ω) ((Φ.1 : Ω → 𝔎) ω)
    nlinarith [norm_nonneg ((Ψ.1 : Ω → 𝔎) ω), norm_nonneg ((Φ.1 : Ω → 𝔎) ω),
      sq_nonneg (‖(Ψ.1 : Ω → 𝔎) ω‖ - ‖(Φ.1 : Ω → 𝔎) ω‖)]
  exact mul_le_mul hWabs hcs (norm_nonneg _)
    (add_nonneg (sub_nonneg.mpr hωm) (abs_nonneg m))

/-- The quadratic form of multiplication by a measurable scalar potential `W : Ω → ℝ` bounded
below a.e. by `m_W`, acting on vector-valued `Lp 𝔎 2 μ`. -/
def scalarMulForm {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω) :
    SemiboundedForm (Lp 𝔎 2 μ) where
  domain := scalarMulDomain W hW_meas hW_bdd
  toSesq :=
    { toFun := fun Ψ =>
        { toFun := fun Φ => ∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ
          map_add' := fun Φ₁ Φ₂ => by
            rw [← integral_add (scalarMul_integrable_pair hW_meas hW_bdd Ψ Φ₁)
              (scalarMul_integrable_pair hW_meas hW_bdd Ψ Φ₂)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add Φ₁.1 Φ₂.1] with ω hω
            change (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, ((Φ₁.1 + Φ₂.1 : Lp 𝔎 2 μ) : Ω → 𝔎) ω⟫_ℂ = _
            rw [hω, Pi.add_apply, inner_add_right, mul_add]
          map_smul' := fun c Φ => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c Φ.1] with ω hω
            change (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, ((c • Φ.1 : Lp 𝔎 2 μ) : Ω → 𝔎) ω⟫_ℂ = _
            rw [hω, Pi.smul_apply, inner_smul_right]; ring }
      map_add' := fun Ψ₁ Ψ₂ => by
        ext Φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add (scalarMul_integrable_pair hW_meas hW_bdd Ψ₁ Φ)
          (scalarMul_integrable_pair hW_meas hW_bdd Ψ₂ Φ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add Ψ₁.1 Ψ₂.1] with ω hω
        change (W ω : ℂ) * ⟪((Ψ₁.1 + Ψ₂.1 : Lp 𝔎 2 μ) : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ = _
        rw [hω, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := fun c Ψ => by
        ext Φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c Ψ.1] with ω hω
        change (W ω : ℂ) * ⟪((c • Ψ.1 : Lp 𝔎 2 μ) : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ = _
        rw [hω, Pi.smul_apply, inner_smul_left]; ring }
  isHermitian := fun Ψ Φ => by
    change starRingEnd ℂ (∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ) =
      ∫ ω, (W ω : ℂ) * ⟪(Φ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ
    have hcomm := (Complex.conjCLE.integral_comp_comm
      (φ := fun ω => (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ) (μ := μ)).symm
    rw [show starRingEnd ℂ (∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ) =
        ∫ ω, starRingEnd ℂ ((W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Φ.1 : Ω → 𝔎) ω⟫_ℂ) ∂μ by
      simpa [Complex.conjCLE_apply] using hcomm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  bddBelow := by
    obtain ⟨m, hm⟩ := hW_bdd
    refine ⟨m, fun Ψ => ?_⟩
    have hre : (∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ).re =
        ∫ ω, W ω * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 ∂μ := by
      have heq : (fun ω => (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ) =
          fun ω => ((W ω * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        push_cast; rfl
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
    change m * ‖Ψ.1‖ ^ 2 ≤ (∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ).re
    rw [hre]
    have hsq := integrable_norm_sq_of_lp Ψ.1
    have hnorm_eq : ‖Ψ.1‖ ^ 2 = ∫ ω, ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 ∂μ := by
      have hin := L2.inner_def (𝕜 := ℂ) Ψ.1 Ψ.1
      have hcongr : ∫ ω, ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ =
          ((∫ ω, ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hcongr] at hin
      exact Complex.ofReal_injective (by simpa using hin)
    rw [hnorm_eq, ← integral_const_mul]
    exact integral_mono_ae (hsq.const_mul m) Ψ.2 (by
      filter_upwards [hm] with ω hωm
      exact mul_le_mul_of_nonneg_right hωm (sq_nonneg _))

@[simp]
theorem scalarMulForm_eval {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω)
    (Ψ : (scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd).domain) :
    (scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd).eval Ψ =
      ∫ ω, W ω * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 ∂μ := by
  change (∫ ω, (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ ∂μ).re = _
  have heq : (fun ω => (W ω : ℂ) * ⟪(Ψ.1 : Ω → 𝔎) ω, (Ψ.1 : Ω → 𝔎) ω⟫_ℂ) =
      fun ω => ((W ω * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]

/-- Fiberwise lower-bound criterion for `scalarMulForm W ≤ q_el`: if every `Ψ ∈ q_el.domain`
has an integrable energy density `f` dominating `W(ω) ‖Ψ(ω)‖²` a.e. with `∫ f ≤ q_el[Ψ]`,
then `scalarMulForm W ≤ q_el` as `SemiboundedForm`s. -/
theorem scalarMulForm_le_of_fiberwise_bound {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω)
    (q_el : SemiboundedForm (Lp 𝔎 2 μ))
    (hfiber : ∀ Ψ : q_el.domain, ∃ f : Ω → ℝ, Integrable f μ ∧
      (∀ᵐ ω ∂μ, W ω * ‖(Ψ.1 : Ω → 𝔎) ω‖ ^ 2 ≤ f ω) ∧ ∫ ω, f ω ∂μ ≤ q_el.eval Ψ) :
    scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd ≤ q_el := by
  have hdom : q_el.domain ≤ (scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd).domain := by
    intro Ψ hΨ
    obtain ⟨m, hm⟩ := hW_bdd
    obtain ⟨f, hf_int, hf_ge, _⟩ := hfiber ⟨Ψ, hΨ⟩
    have hsq := integrable_norm_sq_of_lp Ψ
    have hdom_int : Integrable (fun ω => (f ω - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) +
        |m| * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) μ :=
      (hf_int.sub (hsq.const_mul m)).add (hsq.const_mul |m|)
    refine hdom_int.mono'
      (hW_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable Ψ).norm.pow 2)) ?_
    filter_upwards [hm, hf_ge] with ω hωm hωf
    rw [Real.norm_eq_abs]
    have h1 : m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 ≤ W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hωm (sq_nonneg _)
    have h2 : |W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2| ≤
        (W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) + |m| * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 := by
      have hsplit : W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 =
          (W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) + m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 := by ring
      calc |W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2|
          = |(W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) + m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2| := by
              rw [← hsplit]
        _ ≤ |W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2| + |m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2| :=
              abs_add_le _ _
        _ = (W ω * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 - m * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2) + |m| * ‖(Ψ : Ω → 𝔎) ω‖ ^ 2 := by
              rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_mul,
                abs_of_nonneg (sq_nonneg ‖(Ψ : Ω → 𝔎) ω‖)]
    linarith
  refine ⟨hdom, fun Ψ => ?_⟩
  obtain ⟨f, hf_int, hf_ge, hf_le⟩ := hfiber Ψ
  rw [scalarMulForm_eval]
  exact (integral_mono_ae (hdom Ψ.2) hf_int hf_ge).trans hf_le

/-- **Born–Oppenheimer form comparison**: adding a field form `q_field` preserves the fiberwise
order `q_field + scalarMulForm W ≤ q_field + q_el`. -/
theorem bornOppenheimer_form_le {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎]
    (q_field q_el : SemiboundedForm (Lp 𝔎 2 μ))
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω)
    (hle : scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd ≤ q_el) :
    q_field + scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd ≤ q_field + q_el := by
  obtain ⟨hdom, hval⟩ := hle
  refine ⟨inf_le_inf_left q_field.domain hdom, fun Ψ => ?_⟩
  rw [SemiboundedForm.add_eval, SemiboundedForm.add_eval]
  exact add_le_add le_rfl (hval ⟨Ψ.1, Ψ.2.2⟩)

/-- **Born–Oppenheimer spectral infimum comparison**:
`formInf (q_field + scalarMulForm W) ≤ formInf (q_field + q_el)`. -/
theorem bornOppenheimer_formInf_le {Ω 𝔎 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎] [Nontrivial (Lp 𝔎 2 μ)]
    (q_field q_el : SemiboundedForm (Lp 𝔎 2 μ))
    (W : Ω → ℝ) (hW_meas : AEMeasurable W μ) (hW_bdd : ∃ m : ℝ, ∀ᵐ ω ∂μ, m ≤ W ω)
    (hle : scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd ≤ q_el)
    (hD : Dense ((q_field + q_el).domain : Set (Lp 𝔎 2 μ))) :
    (q_field + scalarMulForm (𝔎 := 𝔎) W hW_meas hW_bdd).formInf ≤ (q_field + q_el).formInf :=
  SemiboundedForm.formInf_le_formInf_of_le (bornOppenheimer_form_le q_field q_el W hW_meas hW_bdd hle) hD

/-! ### 5. Abstract Factor-Form Lower Bound on `HilbertTensor L₁ L₂` -/

/-- Algebraic tensor span `𝒟₁ ⊗_alg 𝒟₂` inside `HilbertTensor L₁ L₂`. -/
def algTensorSpan {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (D₁ : Submodule ℂ L₁) (D₂ : Submodule ℂ L₂) :
    Submodule ℂ (HilbertTensor L₁ L₂) :=
  Submodule.span ℂ {z : HilbertTensor L₁ L₂ | ∃ (e : D₁) (ξ : D₂), z = tmulHilbert e.1 ξ.1}

/-- **Factor-form lower bound**: let `q_tot` be a semibounded form on `HilbertTensor L₁ L₂` with
form core `algTensorSpan D₁ D₂`, and let `X` be a Hermitian sesquilinear form on `q_tot.domain`
that is form-bounded relative to `q_tot` and acts purely in the second factor on `D₁ ⊗_alg D₂`
(`X(e₁ ⊗̂ ξ₁, e₂ ⊗̂ ξ₂) = ⟪e₁, e₂⟫ * X̃(ξ₁, ξ₂)`). If there is a normalized vector `Ω₁ ∈ D₁`
with `c ‖ξ‖² ≤ Re X(Ω₁ ⊗̂ ξ, Ω₁ ⊗̂ ξ)` for all `ξ ∈ D₂`, then `c ‖Ψ‖² ≤ Re X(Ψ, Ψ)` for every
`Ψ ∈ q_tot.domain`. -/
theorem factor_form_lower_bound {L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    {q_tot : SemiboundedForm (HilbertTensor L₁ L₂)}
    {D₁ : Submodule ℂ L₁} {D₂ : Submodule ℂ L₂}
    (hcore : q_tot.HasFormCore (algTensorSpan D₁ D₂))
    (X : q_tot.domain →ₗ⋆[ℂ] q_tot.domain →ₗ[ℂ] ℂ)
    {γ : ℝ} (hγ : q_tot.IsCoerciveShift γ)
    (hX_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : q_tot.domain,
      ‖X u v‖ ≤ C * ‖(⟨u⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖ *
        ‖(⟨v⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖)
    (X_tilde : D₂ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ)
    (hfactor : ∀ (e₁ e₂ : D₁) (ξ₁ ξ₂ : D₂)
      (h₁ : tmulHilbert e₁.1 ξ₁.1 ∈ q_tot.domain) (h₂ : tmulHilbert e₂.1 ξ₂.1 ∈ q_tot.domain),
      X ⟨tmulHilbert e₁.1 ξ₁.1, h₁⟩ ⟨tmulHilbert e₂.1 ξ₂.1, h₂⟩ =
        ⟪e₁.1, e₂.1⟫_ℂ * X_tilde ξ₁ ξ₂)
    {Ω₁ : D₁} (hΩ₁ : ‖Ω₁.1‖ = 1) {c : ℝ}
    (hlower : ∀ (ξ : D₂) (hξ : tmulHilbert Ω₁.1 ξ.1 ∈ q_tot.domain),
      c * ‖ξ.1‖ ^ 2 ≤ (X ⟨tmulHilbert Ω₁.1 ξ.1, hξ⟩ ⟨tmulHilbert Ω₁.1 ξ.1, hξ⟩).re)
    (Ψ : q_tot.domain) :
    c * ‖(Ψ : HilbertTensor L₁ L₂)‖ ^ 2 ≤ (X Ψ Ψ).re := by
  have hmem_tmul : ∀ (e : D₁) (ξ : D₂), tmulHilbert e.1 ξ.1 ∈ q_tot.domain := fun e ξ =>
    hcore.le_domain (Submodule.subset_span ⟨e, ξ, rfl⟩)
  -- Step 1: Lower bound on `X_tilde` via the test vector `Ω₁ ⊗̂ ξ`.
  have hXtilde_ge : ∀ ξ : D₂, c * ‖ξ.1‖ ^ 2 ≤ (X_tilde ξ ξ).re := fun ξ => by
    have h1 := hlower ξ (hmem_tmul Ω₁ ξ)
    rw [hfactor Ω₁ Ω₁ ξ ξ (hmem_tmul Ω₁ ξ) (hmem_tmul Ω₁ ξ)] at h1
    have hΩ_in : ⟪Ω₁.1, Ω₁.1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ₁]; simp
    rw [hΩ_in, one_mul] at h1
    exact h1
  -- Step 2: Lower bound on the algebraic tensor core `algTensorSpan D₁ D₂` via Gram–Schmidt.
  have hcore_ge : ∀ u : q_tot.domain, u.1 ∈ algTensorSpan D₁ D₂ →
      c * ‖(u : HilbertTensor L₁ L₂)‖ ^ 2 ≤ (X u u).re := by
    intro u hu
    -- Represent `u.1` as a finite sum `∑ i ∈ s, tmulHilbert (e i) (ξ i)` using `Finsupp.linearCombination`.
    rw [algTensorSpan, Submodule.mem_span_set] at hu
    obtain ⟨f, hf_supp, hf_sum⟩ := hu
    classical
    have hex : ∀ z ∈ f.support, ∃ (e : D₁) (ξ : D₂), z = tmulHilbert e.1 ξ.1 := fun z hz =>
      hf_supp hz
    let e_fun : f.support → D₁ := fun z => (hex z.1 z.2).choose
    let ξ_fun : f.support → D₂ := fun z => (hex z.1 z.2).choose_spec.choose
    have hz_eq : ∀ z : f.support, z.1 = tmulHilbert (e_fun z).1 (ξ_fun z).1 := fun z =>
      (hex z.1 z.2).choose_spec.choose_spec
    let S : Submodule ℂ L₁ := Submodule.span ℂ (Set.range (fun z : f.support => (e_fun z).1))
    have hS_le : S ≤ D₁ := Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact (e_fun z).2)
    have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let onb := stdOrthonormalBasis ℂ S
    let k := Module.finrank ℂ S
    let u_vec : Fin k → D₁ := fun a => ⟨(onb a : L₁), hS_le (onb a).2⟩
    have hu_ortho : ∀ a b : Fin k, ⟪(u_vec a).1, (u_vec b).1⟫_ℂ = if a = b then 1 else 0 := fun a b => by
      have h := onb.orthonormal.2
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl]
        have hn := onb.orthonormal.1 a
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖(onb a : S)‖ : ℂ) ^ 2) = 1
        rw [hn]; simp
      · rw [ite_eq_right hab]
        exact h hab
    let η : Fin k → D₂ := fun a =>
      ∑ z : f.support, (f z.1 * ⟪(u_vec a).1, (e_fun z).1⟫_ℂ) • ξ_fun z
    have hu_eq : u = ∑ a : Fin k,
        (⟨tmulHilbert (u_vec a).1 (η a).1, hmem_tmul (u_vec a) (η a)⟩ : q_tot.domain) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change u.1 = ∑ a : Fin k, tmulHilbert (u_vec a).1 (η a).1
      rw [← hf_sum, Finsupp.sum]
      have hstep1 : ∑ z ∈ f.support, f z • z =
          ∑ z : f.support, f z.1 • tmulHilbert (e_fun z).1 (ξ_fun z).1 := by
        rw [← Finset.sum_coe_sort f.support]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← hz_eq z]
      rw [hstep1]
      have hexp_e : ∀ z : f.support,
          (e_fun z).1 = ∑ a : Fin k, ⟪(u_vec a).1, (e_fun z).1⟫_ℂ • (u_vec a).1 := fun z => by
        let ez : S := ⟨(e_fun z).1, Submodule.subset_span ⟨z, rfl⟩⟩
        have h := (onb.sum_repr' ez).symm
        have hcoe := congrArg (Subtype.val : S → L₁) h
        rw [AddSubmonoidClass.coe_finsetSum] at hcoe
        exact hcoe
      have htmul_add : ∀ (x : L₁) (s : Finset f.support) (g : f.support → L₂),
          tmulHilbert x (∑ z ∈ s, g z) = ∑ z ∈ s, tmulHilbert x (g z) := fun x s g => by
        induction s using Finset.cons_induction with
        | empty => simp [tmulHilbert]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          simp [tmulHilbert, TensorProduct.tmul_add, UniformSpace.Completion.coe_add]
      have htmul_add_left : ∀ (s : Finset (Fin k)) (g : Fin k → L₁) (y : L₂),
          tmulHilbert (∑ a ∈ s, g a) y = ∑ a ∈ s, tmulHilbert (g a) y := fun s g y => by
        induction s using Finset.cons_induction with
        | empty => simp [tmulHilbert]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          simp [tmulHilbert, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]
      have htmul_smul_left : ∀ (α : ℂ) (x : L₁) (y : L₂),
          tmulHilbert (α • x) y = α • tmulHilbert x y := fun α x y => by
        rw [tmulHilbert, tmulHilbert, ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]
      have htmul_smul_right : ∀ (α : ℂ) (x : L₁) (y : L₂),
          tmulHilbert x (α • y) = α • tmulHilbert x y := fun α x y => by
        rw [tmulHilbert, tmulHilbert, TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]
      calc ∑ z : f.support, f z.1 • tmulHilbert (e_fun z).1 (ξ_fun z).1
          = ∑ z : f.support, ∑ a : Fin k,
              (f z.1 * ⟪(u_vec a).1, (e_fun z).1⟫_ℂ) • tmulHilbert (u_vec a).1 (ξ_fun z).1 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            conv_lhs => rw [hexp_e z]
            rw [htmul_add_left, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [htmul_smul_left, smul_smul]
        _ = ∑ a : Fin k, ∑ z : f.support,
              (f z.1 * ⟪(u_vec a).1, (e_fun z).1⟫_ℂ) • tmulHilbert (u_vec a).1 (ξ_fun z).1 :=
            Finset.sum_comm
        _ = ∑ a : Fin k, tmulHilbert (u_vec a).1 (η a).1 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hηcoe : (η a).1 = ∑ z : f.support, (f z.1 * ⟪(u_vec a).1, (e_fun z).1⟫_ℂ) • (ξ_fun z).1 := by
              simp [η, AddSubmonoidClass.coe_finsetSum]
            rw [hηcoe, htmul_add]
            refine Finset.sum_congr rfl fun z _ => (htmul_smul_right _ _ _).symm
    -- Evaluate `‖u‖²` and `(X u u).re` in the orthonormal basis `{u_vec a}`.
    rw [hu_eq]
    have hnorm_sum : ‖((∑ a : Fin k,
        (⟨tmulHilbert (u_vec a).1 (η a).1, hmem_tmul (u_vec a) (η a)⟩ : q_tot.domain) : q_tot.domain) :
        HilbertTensor L₁ L₂)‖ ^ 2 = ∑ a : Fin k, ‖(η a).1‖ ^ 2 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only
      have hin : ⟪∑ a : Fin k, tmulHilbert (u_vec a).1 (η a).1,
          ∑ b : Fin k, tmulHilbert (u_vec b).1 (η b).1⟫_ℂ =
          ((∑ a : Fin k, ‖(η a).1‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        simp_rw [inner_sum, inner_tmulHilbert, hu_ortho, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
      exact Complex.ofReal_injective (by simpa using hin)
    have hX_sum : (X (∑ a : Fin k,
          (⟨tmulHilbert (u_vec a).1 (η a).1, hmem_tmul (u_vec a) (η a)⟩ : q_tot.domain))
        (∑ b : Fin k,
          (⟨tmulHilbert (u_vec b).1 (η b).1, hmem_tmul (u_vec b) (η b)⟩ : q_tot.domain))).re =
        ∑ a : Fin k, (X_tilde (η a) (η a)).re := by
      rw [map_sum X, LinearMap.sum_apply]
      simp_rw [map_sum, hfactor, hu_ortho, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
      simp only [↓reduceIte, Complex.re_sum]
    rw [hnorm_sum, hX_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hXtilde_ge (η a)
  -- Step 3: Extend from `algTensorSpan D₁ D₂` to all of `q_tot.domain` by FormSpace continuity.
  obtain ⟨C, hC_nonneg, hC_bdd⟩ := hX_bdd
  have hcl : (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ) ∈
      closure {y : SemiboundedForm.FormSpace q_tot γ hγ | (y.val : HilbertTensor L₁ L₂) ∈ algTensorSpan D₁ D₂} :=
    hcore.2 γ hγ ⟨Ψ⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, hu_mem, hu_tend⟩ := hcl
  have hnorm_tend : Tendsto (fun n => c * ‖((u n).val : HilbertTensor L₁ L₂)‖ ^ 2) atTop
      (𝓝 (c * ‖(Ψ : HilbertTensor L₁ L₂)‖ ^ 2)) := by
    have hH := ((SemiboundedForm.FormSpace.toHilbert q_tot γ hγ).continuous.tendsto ⟨Ψ⟩).comp hu_tend
    exact (tendsto_const_nhds.mul (hH.norm.pow 2))
  have hX_tend : Tendsto (fun n => (X (u n).val (u n).val).re) atTop (𝓝 (X Ψ Ψ).re) := by
    have hdiff_tend : Tendsto (fun n => X (u n).val (u n).val - X Ψ Ψ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_n : ∀ n, ‖X (u n).val (u n).val - X Ψ Ψ‖ ≤
          C * (‖u n‖ + ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖) *
            ‖u n - (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖ := fun n => by
        have hsplit : X (u n).val (u n).val - X Ψ Ψ =
            X (u n).val ((u n).val - Ψ) + X ((u n).val - Ψ) Ψ := by
          rw [map_sub, map_sub, LinearMap.sub_apply]
          ring
        rw [hsplit]
        have h1 := hC_bdd (u n).val ((u n).val - Ψ)
        have h2 := hC_bdd ((u n).val - Ψ) Ψ
        have hdiff_eq : (⟨(u n).val - Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ) =
            u n - (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ) := rfl
        rw [hdiff_eq] at h1 h2
        calc ‖X (u n).val ((u n).val - Ψ) + X ((u n).val - Ψ) Ψ‖
            ≤ ‖X (u n).val ((u n).val - Ψ)‖ + ‖X ((u n).val - Ψ) Ψ‖ := norm_add_le _ _
          _ ≤ C * ‖u n‖ * ‖u n - ⟨Ψ⟩‖ + C * ‖u n - ⟨Ψ⟩‖ * ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖ :=
              add_le_add h1 h2
          _ = C * (‖u n‖ + ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖) *
              ‖u n - (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖ := by ring
      have hrhs : Tendsto (fun n =>
          C * (‖u n‖ + ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖) *
            ‖u n - (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => C * (‖u n‖ + ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖))
            atTop (𝓝 (C * (‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖ +
              ‖(⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖))) :=
          tendsto_const_nhds.mul (hu_tend.norm.add tendsto_const_nhds)
        have h2 : Tendsto (fun n => ‖u n - (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)‖)
            atTop (𝓝 0) := by
          simpa using (hu_tend.sub
            (tendsto_const_nhds (x := (⟨Ψ⟩ : SemiboundedForm.FormSpace q_tot γ hγ)))).norm
        simpa [mul_zero] using h1.mul h2
      exact squeeze_zero (fun _ => norm_nonneg _) hbound_n hrhs
    have hX_c : Tendsto (fun n => X (u n).val (u n).val) atTop (𝓝 (X Ψ Ψ)) := by
      have := hdiff_tend.add (tendsto_const_nhds (x := X Ψ Ψ))
      simpa using this
    exact Complex.continuous_re.continuousAt.tendsto.comp hX_c
  exact le_of_tendsto_of_tendsto hnorm_tend hX_tend (Eventually.of_forall fun n => hcore_ge (u n).val (hu_mem n))

end PauliFierzUV.Foundations.Gaussian
