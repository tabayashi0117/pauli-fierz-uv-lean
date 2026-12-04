import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PauliFierzUV.PaperII.PartII.CoreAssembly
import PauliFierzUV.PaperII.PartII.MultiplierBridge
import PauliFierzUV.PaperII.PartII.SoftMinAgmon

/-!
# Paper II, Part II: Concrete Class `𝒞` Realization of Field Estimators, Softmax, and Soft-Min

This module connects the concrete configuration-space field estimators of
`PaperII.PartII.{FieldEstimators,CoreAssembly}` directly into the Q-space Malliavin and
translation-derivative calculus of `Foundations.Gaussian.MultiplierCalculus` and
`PaperII.PartII.MultiplierBridge` (`arXiv:2610.34125`, Sections 6, 7, 9, 10, Appendix F):

1. **`FieldChannel` and one-shot `(C1)` / `(C2)` / `InClassC` constructors**:
   - Bundles a real separable Hilbert space `E_R`, its countable Hilbert basis `e`, paired `J`-real
     test vectors `h k ∈ D(S)`, the real-linear embedding `ι_S : E_R →L[ℝ] ℌ` (`e k ↦ S (h k)`),
     and the field realization `A : QSpace ι → E_R`.
   - `FieldChannel.hasMalliavinGrad_of_contDiff1`: instantiates `lem_multiplier_iv` and yields the
     exact Born-measure carré du champ identity
     `Re ⟪ψ, carreDuChamp G ψ⟫ = ∫ (2 ‖ι_S (∇Θ(A q))‖²) dP_ψ`.
   - `FieldChannel.inClassC_of_contDiff1_trans`: combines `lem_multiplier_iv` (`(C1)`) and
     `lem_multiplier_v` (`(C2)`) into `InClassC`.
2. **Concrete Paper II Lemma 6.10 (`lem:softmax`) in `QSpace ι`**:
   - Smooth softmax weights `softmaxWeight` (`p_k`) and amplitudes `softmaxAmp` (`ζ_k = √p_k`) on
     any real Hilbert space `E_R`, with exact Fréchet derivative, `ContDiff ℝ 1`, uniform gradient
     bound, and complex-Hilbert-space variance bound.
   - `lem_softmax_concrete_QSpace`: proves concrete `HasMalliavinGrad`, exact partition of unity
     `∑_k X_k² = 1`, pointwise bad-weight bound `≤ |s| e^{-β δ}`, exact carré du champ sum bound
     `∑_k Re ⟪ψ, Γ_{X_k} ψ⟫ ≤ (β² / 4) C_Γ ‖ψ‖²`, and the concrete field-only IMS identity
     `∑_k ‖a_S (X_k ψ)‖² ≤ ‖a_S ψ‖² + (β² / 8) C_Γ ‖ψ‖²`.
3. **Concrete `ContDiff ℝ 1` and `HasMalliavinGrad` for `localFieldLevel` and `coreLocator`**:
   - `contDiff1_localFieldLevel` and `localFieldLevel_hasMalliavinGrad`: continuous dependence of
     `localFieldGrad` on `A : RealFieldL2` and concrete `(C1)` membership with `Γ_{g_b} ≤ C̄_g`.
   - `contDiff1_coreLocator_coord`: concrete `ContDiff ℝ 1` in `A`, uniform bound `|X_{c,μ}| ≤ r_W`,
     and exact Riesz gradient matching `CoreAssembly.prop_Mprime_a_carre_bound`.
4. **3D Fubini + 1D FTC Hard-Ball Shift Derivative and Concrete `InClassC` for Integral
   Soft-Minimum Agmon Functions (`lem:edge` Step 2 & `prop:shell` Step 0)**:
   - `setIntegral_closedBall_eq_fubini_insertCoord` and `hasDerivAt_setIntegral_closedBall_shift`:
     exact derivative of `s ↦ ∫_{closedBall (s • e_j) R} u` for ANY Lipschitz `u : Vec3 → ℝ`,
     uniform Lipschitz derivative constant `2 π R² L_u`, and boundary flux bound `|F'(0)| ≤ π R² M_bdry`.
   - `integralSoftMin_contDiff1`: exact Gibbs-average Fréchet gradient `∫_B p(Z) • v_h(Z) dZ`
     and `ContDiff ℝ 1` in `A`.
   - `integralSoftMin_agmon_inClassC`: concrete `InClassC` membership for `G̃`, `F(G̃)`, and
     `e^{F(G̃)}` with exact carré du champ bound `≤ M_v²` and uniform Lipschitz translation
     derivative via `lem_multiplier_v`, `lem_multiplier_vi`, and `exp_mem_inClassC`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.PaperII

/-! ### 1. `FieldChannel` and One-Shot `(C1)` / `(C2)` / `InClassC` Constructors -/

section FieldChannelAPI

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Concrete real-Hilbert-space field channel into `QSpace ι` packaging the exact hypotheses
of `MultiplierCalculus.lem_multiplier_iv` for a fixed conjugation `J`, real Hilbert basis `b`,
weight operator `S`, and translation group `U`. -/
structure FieldChannel (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i)
    (S : SelfAdjointOperator ℌ)
    (U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ))
    (E_R : Type*) [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R] where
  /-- Countable orthonormal basis of the real Hilbert space `E_R`. -/
  e : HilbertBasis ℕ ℝ E_R
  /-- Paired test vectors in `D(S)`. -/
  h : ℕ → S.toPMap.domain
  /-- Each test vector `h k` is `J`-real. -/
  hh_real : ∀ k : ℕ, J.IsReal (h k : ℌ)
  /-- Real-linear embedding `ι_S : E_R →L[ℝ] ℌ` mapping `e k ↦ S (h k)`. -/
  ι_S : E_R →L[ℝ] ℌ
  /-- Compatibility `ι_S (e k) = S (h k)`. -/
  hι_S : ∀ k : ℕ, ι_S (e k) = S.toPMap (h k)
  /-- Field realization `A : QSpace ι → E_R`. -/
  A : QSpace ι → E_R
  /-- Coordinatewise pairing `⟪e k, A q⟫_ℝ = Re(qField b (h k) q)` a.e. -/
  hA_coord : ∀ k : ℕ, ∀ᵐ q ∂qMeasure ι,
    ⟪e k, A q⟫_ℝ = ((qField b (h k : ℌ) : QSpace ι → ℂ) q).re

variable {J : Conjugation ℌ} {b : HilbertBasis ι ℂ ℌ} {hb : ∀ i, J.toEquiv (b i) = b i}
variable {S : SelfAdjointOperator ℌ}
variable {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
variable {E_R : Type*} [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]

/-- Riesz gradient of a scalar functional `Θ : E_R → ℝ` at `v : E_R`. -/
def rieszGrad (Θ : E_R → ℝ) (v : E_R) : E_R :=
  (InnerProductSpace.toDual ℝ E_R).symm (fderiv ℝ Θ v)

lemma rieszGrad_eq_of_hasFDerivAt {Θ : E_R → ℝ} {v g : E_R}
    (hd : HasFDerivAt Θ (innerSL ℝ g) v) :
    rieszGrad Θ v = g := by
  unfold rieszGrad
  rw [hd.fderiv]
  change (InnerProductSpace.toDual ℝ E_R).symm (InnerProductSpace.toDual ℝ E_R g) = g
  exact (InnerProductSpace.toDual ℝ E_R).symm_apply_apply g

lemma norm_rieszGrad (Θ : E_R → ℝ) (v : E_R) :
    ‖rieszGrad Θ v‖ = ‖fderiv ℝ Θ v‖ := by
  unfold rieszGrad
  exact (InnerProductSpace.toDual ℝ E_R).symm.norm_map _

/-- **One-shot `(C1)` builder from `lem_multiplier_iv`**:
any bounded `ContDiff ℝ 1` functional `Θ : E_R → ℝ` with uniformly bounded derivative gives a
concrete `HasMalliavinGrad` operator `G` whose carré du champ Born expectation equals
`∫ 2 ‖ι_S (rieszGrad Θ (A q))‖² dP_ψ`. -/
theorem FieldChannel.hasMalliavinGrad_of_contDiff1 (ch : FieldChannel J b hb S U E_R)
    {Θ : E_R → ℝ} (hΘ_c1 : ContDiff ℝ 1 Θ)
    {M M' : ℝ} (hM_nn : 0 ≤ M) (hM'_nn : 0 ≤ M')
    (hΘ_bd : ∀ v : E_R, |Θ v| ≤ M)
    (hΘ_grad_bd : ∀ v : E_R, ‖fderiv ℝ Θ v‖ ≤ M') :
    ∃ (hΘA : MemLp (fun q => (Θ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)),
      HasMalliavinGrad J b hb S (fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA) G ∧
      (∀ ψ : FockSpace ℌ, ‖G ψ‖ ^ 2 =
        ∫ q : QSpace ι, ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι) ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) ∂stateMeasure J b hb ψ) := by
  obtain ⟨hΘA, G, hMG, hG_sq, _⟩ := lem_multiplier_iv J b hb ch.e S ch.h ch.hh_real
    ch.ι_S ch.hι_S ch.A ch.hA_coord hΘ_c1 hM_nn hM'_nn hΘ_bd hΘ_grad_bd
  refine ⟨hΘA, G, hMG, hG_sq, fun ψ => ?_⟩
  have hhalf := norm_sq_eq_half_re_inner_carreDuChamp G ψ
  rw [integral_stateMeasure_eq J b hb ψ]
  have hmul : (⟪ψ, carreDuChamp G ψ⟫_ℂ).re = 2 * ‖G ψ‖ ^ 2 := by linarith
  rw [hmul, hG_sq ψ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only [rieszGrad]; ring

/-- Pointwise bound on `2 ‖ι_S (rieszGrad Θ (A q))‖²` transfers directly to a Born-integral
upper bound on `Re ⟪ψ, carreDuChamp G ψ⟫`. -/
theorem FieldChannel.carreDuChamp_le_of_pointwise (ch : FieldChannel J b hb S U E_R)
    {Θ : E_R → ℝ} {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hG_eq : ∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
      ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) ∂stateMeasure J b hb ψ)
    {B : QSpace ι → ℝ}
    (hΘ_c1 : ContDiff ℝ 1 Θ) {M' : ℝ}
    (hΘ_grad_bd : ∀ v : E_R, ‖fderiv ℝ Θ v‖ ≤ M')
    (hA_meas : AEStronglyMeasurable ch.A (qMeasure ι))
    (hB_int : ∀ ψ : FockSpace ℌ, Integrable B (stateMeasure J b hb ψ))
    (hpt : ∀ᵐ q ∂qMeasure ι, 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 ≤ B q)
    (ψ : FockSpace ℌ) :
    (⟪ψ, carreDuChamp G ψ⟫_ℂ).re ≤ ∫ q : QSpace ι, B q ∂stateMeasure J b hb ψ := by
  rw [hG_eq ψ]
  have hgrad_cont : Continuous (rieszGrad Θ) :=
    (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
      (hΘ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))
  have hmeas_q : AEStronglyMeasurable (fun q => 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) (qMeasure ι) :=
    (((ch.ι_S.continuous.comp hgrad_cont).norm.pow 2).const_mul 2).comp_aestronglyMeasurable hA_meas
  have hbd_const : ∀ q : QSpace ι, 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 ≤ 2 * (‖ch.ι_S‖ * M') ^ 2 := fun q => by
    have h1 : ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ≤ ‖ch.ι_S‖ * M' := by
      calc ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ≤ ‖ch.ι_S‖ * ‖rieszGrad Θ (ch.A q)‖ := ch.ι_S.le_opNorm _
        _ = ‖ch.ι_S‖ * ‖fderiv ℝ Θ (ch.A q)‖ := by rw [norm_rieszGrad]
        _ ≤ ‖ch.ι_S‖ * M' := mul_le_mul_of_nonneg_left (hΘ_grad_bd _) (norm_nonneg _)
    have hsq : ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 ≤ (‖ch.ι_S‖ * M') ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hint_lhs : Integrable (fun q => 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) (stateMeasure J b hb ψ) := by
    refine integrable_stateMeasure_of_mul J b hb ψ hmeas_q ?_
    have hdom : Integrable (fun q => (2 * (‖ch.ι_S‖ * M') ^ 2) *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
      (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _
    refine hdom.mono' (hmeas_q.mul ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hbd_const q) (sq_nonneg _)
  have hpt_state : ∀ᵐ q ∂stateMeasure J b hb ψ,
      2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 ≤ B q :=
    (withDensity_absolutelyContinuous (qMeasure ι) (stateDensity J b hb ψ)) hpt
  exact integral_mono_ae hint_lhs (hB_int ψ) hpt_state

/-- Constant pointwise carré du champ bound: if `2 ‖ι_S (rieszGrad Θ v)‖² ≤ C` for all `v : E_R`,
then `Re ⟪ψ, carreDuChamp G ψ⟫ ≤ C ‖ψ‖²` for every `ψ : FockSpace ℌ`. -/
theorem FieldChannel.carreDuChamp_le_const (ch : FieldChannel J b hb S U E_R)
    {Θ : E_R → ℝ} {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    (hG_eq : ∀ ψ : FockSpace ℌ, ‖G ψ‖ ^ 2 =
      ∫ q : QSpace ι, ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι)
    {C : ℝ}
    (hpt : ∀ v : E_R, 2 * ‖ch.ι_S (rieszGrad Θ v)‖ ^ 2 ≤ C)
    (hΘ_c1 : ContDiff ℝ 1 Θ)
    (hA_meas : AEStronglyMeasurable ch.A (qMeasure ι))
    (ψ : FockSpace ℌ) :
    (⟪ψ, carreDuChamp G ψ⟫_ℂ).re ≤ C * ‖ψ‖ ^ 2 := by
  have hhalf := norm_sq_eq_half_re_inner_carreDuChamp G ψ
  have hgrad_cont : Continuous (rieszGrad Θ) :=
    (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
      (hΘ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))
  have hmeas_q : AEStronglyMeasurable (fun q => 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) (qMeasure ι) :=
    (((ch.ι_S.continuous.comp hgrad_cont).norm.pow 2).const_mul 2).comp_aestronglyMeasurable hA_meas
  have hdom : Integrable (fun q => C * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
    (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul C
  have hint : Integrable (fun q => 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
      ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    refine hdom.mono' (hmeas_q.mul ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hpt (ch.A q)) (sq_nonneg _)
  have hnorm_sq : ∫ q : QSpace ι, ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι = ‖ψ‖ ^ 2 := by
    have h1 := integral_stateMeasure_eq J b hb ψ (fun _ => (1 : ℝ))
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, Measure.real,
      stateMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg ‖ψ‖)] at h1
    exact h1.symm
  have hle : ∫ q : QSpace ι, 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
      ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι ≤ C * ‖ψ‖ ^ 2 := by
    calc ∫ q : QSpace ι, 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι
        ≤ ∫ q : QSpace ι, C * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι :=
          integral_mono hint hdom fun q => mul_le_mul_of_nonneg_right (hpt (ch.A q)) (sq_nonneg _)
      _ = C * ∫ q : QSpace ι, ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι :=
          integral_const_mul C _
      _ = C * ‖ψ‖ ^ 2 := by rw [hnorm_sq]
  have hmul : (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
      ∫ q : QSpace ι, 2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2 *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
    have h2 : (⟪ψ, carreDuChamp G ψ⟫_ℂ).re = 2 * ‖G ψ‖ ^ 2 := by linarith
    rw [h2, hG_eq ψ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  linarith

/-- `FieldChannel.A` is always `AEStronglyMeasurable` (from coordinatewise `qField` pairing). -/
lemma FieldChannel.aestronglyMeasurable_A (ch : FieldChannel J b hb S U E_R) :
    AEStronglyMeasurable ch.A (qMeasure ι) := by
  have hA_all : ∀ᵐ q ∂qMeasure ι,
      ∀ k : ℕ, ⟪ch.e k, ch.A q⟫_ℝ = ((qField b (ch.h k : ℌ) : QSpace ι → ℂ) q).re :=
    ae_all_iff.mpr ch.hA_coord
  have hproj_meas : ∀ N : ℕ,
      AEStronglyMeasurable (fun q : QSpace ι => realHilbertProj ch.e N (ch.A q)) (qMeasure ι) := fun N => by
    have hsum_meas : AEStronglyMeasurable
        (fun q : QSpace ι => ∑ j : Fin N, ((qField b (ch.h j.1 : ℌ) : QSpace ι → ℂ) q).re • ch.e j.1)
        (qMeasure ι) := by
      have h1 := Finset.aestronglyMeasurable_sum Finset.univ fun (j : Fin N) _ =>
        ((continuous_id.smul (continuous_const (y := ch.e j.1))).comp
          Complex.continuous_re).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (qField b (ch.h j.1 : ℌ)))
      refine h1.congr (Eventually.of_forall fun q => by simp [Finset.sum_apply])
    refine hsum_meas.congr ?_
    filter_upwards [hA_all] with q hq
    dsimp only [realHilbertProj]
    exact Finset.sum_congr rfl fun j _ => by rw [hq j.1]
  exact aestronglyMeasurable_of_tendsto_ae atTop hproj_meas
    (Eventually.of_forall fun q => tendsto_realHilbertProj ch.e (ch.A q))

/-- **One-shot `InClassC` builder on a `FieldChannel`**:
combines `lem_multiplier_iv` (`(C1)`) and `lem_multiplier_v` (`(C2)`) for any bounded `C¹`
functional `Θ : E_R → ℝ` whose translated symbols `t ↦ Θ_j(t, A q)` have uniformly Lipschitz
derivatives on `[-δ₀, δ₀]`. -/
theorem FieldChannel.inClassC_of_contDiff1_trans (ch : FieldChannel J b hb S U E_R)
    {Θ : E_R → ℝ} (hΘ_c1 : ContDiff ℝ 1 Θ)
    {M M' : ℝ} (hM_nn : 0 ≤ M) (hM'_nn : 0 ≤ M')
    (hΘ_bd : ∀ v : E_R, |Θ v| ≤ M)
    (hΘ_grad_bd : ∀ v : E_R, ‖fderiv ℝ Θ v‖ ≤ M')
    (Θ_t Θ'_t : Fin 3 → ℝ → E_R → ℝ)
    (hΘ_t0 : ∀ j v, Θ_t j 0 v = Θ v)
    (hΘ_t_meas : ∀ j t, AEStronglyMeasurable (fun q => (Θ_t j t (ch.A q) : ℂ)) (qMeasure ι))
    (hΘ_t_bd : ∀ j t, ∃ C : ℝ, ∀ v : E_R, |Θ_t j t v| ≤ C)
    (hΘ'_0_meas : ∀ j, AEStronglyMeasurable (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (qMeasure ι))
    (hΘ'_0_bd : ∀ j, ∃ C : ℝ, ∀ v : E_R, |Θ'_t j 0 v| ≤ C)
    (hU_eq : ∀ (j : Fin 3) (t : ℝ)
      (h0 : MemLp (fun q => (Θ_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (ht : MemLp (fun q => (Θ_t j t (ch.A q) : ℂ)) ⊤ (qMeasure ι)),
      transConj (U j t) (fockMulOp J b hb (fun q => (Θ_t j 0 (ch.A q) : ℂ)) h0) =
        fockMulOp J b hb (fun q => (Θ_t j t (ch.A q) : ℂ)) ht)
    {δ₀ M₂ : ℝ} (hδ₀ : 0 < δ₀) (hM₂ : 0 ≤ M₂)
    (hderiv : ∀ (j : Fin 3) (v : E_R) (t : ℝ), t ∈ Set.Icc (-δ₀) δ₀ →
      HasDerivAt (fun s => Θ_t j s v) (Θ'_t j t v) t)
    (hlip : ∀ (j : Fin 3) (v : E_R) (t : ℝ), t ∈ Set.Icc (-δ₀) δ₀ →
      |Θ'_t j t v - Θ'_t j 0 v| ≤ M₂ * |t|) :
    ∃ (hΘA : MemLp (fun q => (Θ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (hD_mem : ∀ j : Fin 3, MemLp (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι)),
      InClassC J b hb S U (fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA) G
        (fun j => fockMulOp J b hb (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (hD_mem j)) ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) ∂stateMeasure J b hb ψ) := by
  obtain ⟨hΘA, G, hMG, _, hΓ_eq⟩ := ch.hasMalliavinGrad_of_contDiff1 hΘ_c1 hM_nn hM'_nn hΘ_bd hΘ_grad_bd
  have hmem_t : ∀ j t, MemLp (fun q => (Θ_t j t (ch.A q) : ℂ)) ⊤ (qMeasure ι) := fun j t => by
    obtain ⟨C, hC⟩ := hΘ_t_bd j t
    exact memLp_top_of_bound (hΘ_t_meas j t) C (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC (ch.A q))
  have hD_mem : ∀ j : Fin 3, MemLp (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι) := fun j => by
    obtain ⟨C, hC⟩ := hΘ'_0_bd j
    exact memLp_top_of_bound (hΘ'_0_meas j) C (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC (ch.A q))
  have hX_eq : ∀ j : Fin 3,
      fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA =
      fockMulOp J b hb (fun q => (Θ_t j 0 (ch.A q) : ℂ)) (hmem_t j 0) := fun j =>
    fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only; rw [hΘ_t0 j (ch.A q)])
  have htrans_alg : ∀ (j : Fin 3) (t : ℝ),
      InFieldAlgebra J b hb (transConj (U j t) (fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA)) :=
    fun j t => by
      rw [hX_eq j, hU_eq j t (hmem_t j 0) (hmem_t j t)]
      exact ⟨_, hmem_t j t, rfl⟩
  have htrans_deriv : ∀ j : Fin 3,
      HasTransDeriv (U j) (fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA)
        (fockMulOp J b hb (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (hD_mem j)) := fun j => by
    rw [hX_eq j]
    exact lem_multiplier_v J b hb
      (f := fun t q => Θ_t j t (ch.A q)) (f' := fun t q => Θ'_t j t (ch.A q))
      (hmem_t j) (hD_mem j)
      (fun t => hU_eq j t (hmem_t j 0) (hmem_t j t)) hδ₀ hM₂
      (Eventually.of_forall fun q t ht => hderiv j (ch.A q) t ht)
      (Eventually.of_forall fun q t ht => hlip j (ch.A q) t ht)
  exact ⟨hΘA, G, hD_mem, { malliavin := hMG, trans_alg := htrans_alg, trans_deriv := htrans_deriv }, hΓ_eq⟩

/-- A functional `Θ : RealFieldL2 → ℝ` depends only on the field values inside the closed ball
`Metric.closedBall (0 : Vec3) R_loc`. -/
def DependsOnBall (R_loc : ℝ) (Θ : RealFieldL2 → ℝ) : Prop :=
  ∀ A B : RealFieldL2,
    (∀ᵐ x : Vec3 ∂volume, x ∈ Metric.closedBall (0 : Vec3) R_loc →
      (A : Vec3 → Vec3) x = (B : Vec3 → Vec3) x) →
    Θ A = Θ B

lemma dependsOnBall_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {Θ : RealFieldL2 → ℝ}
    (hΘ : DependsOnBall R₁ Θ) : DependsOnBall R₂ Θ := fun A B hAB =>
  hΘ A B (by
    filter_upwards [hAB] with x hx hmem
    exact hx (Metric.closedBall_subset_closedBall hR hmem))

lemma dependsOnBall_comp {R_loc : ℝ} (φ : ℝ → ℝ) {Θ : RealFieldL2 → ℝ}
    (hΘ : DependsOnBall R_loc Θ) : DependsOnBall R_loc (fun A => φ (Θ A)) := fun A B hAB =>
  congrArg φ (hΘ A B hAB)

lemma closedCube_subset_closedBall_vec3 (z : Vec3) {s : ℝ} (hs : 0 ≤ s) :
    closedCube z s ⊆ Metric.closedBall (0 : Vec3) (‖z‖ + Real.sqrt 3 * (s / 2)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxz : ‖x - z‖ ≤ Real.sqrt 3 * (s / 2) := by
    have hsq : ‖x - z‖ ^ 2 ≤ (Real.sqrt 3 * (s / 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
      have h0 : |x 0 - z 0| ≤ s / 2 := (mem_closedCube.1 hx) 0
      have h1 : |x 1 - z 1| ≤ s / 2 := (mem_closedCube.1 hx) 1
      have h2 : |x 2 - z 2| ≤ s / 2 := (mem_closedCube.1 hx) 2
      have h0' : ‖(x - z) 0‖ ^ 2 ≤ (s / 2) ^ 2 := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1' : ‖(x - z) 1‖ ^ 2 ≤ (s / 2) ^ 2 := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2' : ‖(x - z) 2‖ ^ 2 ≤ (s / 2) ^ 2 := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  calc ‖x‖ = ‖z + (x - z)‖ := by abel_nf
    _ ≤ ‖z‖ + ‖x - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + Real.sqrt 3 * (s / 2) := by linarith

lemma _root_.PauliFierzUV.PaperII.BlockProj.projAt_eq_of_ae_eq_closedCube {s : ℝ} (P : BlockProj s) (z : Vec3)
    {A B : RealFieldL2}
    (hAB : ∀ᵐ x : Vec3 ∂volume, x ∈ closedCube z s → (A : Vec3 → Vec3) x = (B : Vec3 → Vec3) x) :
    P.projAt z A = P.projAt z B := by
  suffices h0 : P.projAt z (A - B) = 0 by
    rw [map_sub] at h0; exact sub_eq_zero.1 h0
  set w : RealFieldL2 := P.projAt z (A - B)
  have hnorm_sq : ‖w‖ ^ 2 = 0 := by
    calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      _ = ⟪P.projAt z w, A - B⟫_ℝ := (P.projAt_symmetric z w (A - B)).symm
      _ = ⟪w, A - B⟫_ℝ := by rw [show P.projAt z w = w from P.projAt_idempotent z (A - B)]
      _ = ∫ x : Vec3, ⟪(w : Vec3 → Vec3) x, ((A - B : RealFieldL2) : Vec3 → Vec3) x⟫_ℝ := L2.inner_def w (A - B)
      _ = 0 := by
        have hzero : (fun x : Vec3 => ⟪(w : Vec3 → Vec3) x, ((A - B : RealFieldL2) : Vec3 → Vec3) x⟫_ℝ)
            =ᵐ[volume] fun _ => 0 := by
          filter_upwards [P.projAt_ae_zero_outside z (A - B), Lp.coeFn_sub A B, hAB] with x hw hsub hEq
          by_cases hx : x ∈ closedCube z s
          · rw [hsub, Pi.sub_apply, hEq hx, sub_self, inner_zero_right]
          · rw [hw hx, inner_zero_left]
        rw [integral_congr_ae hzero, integral_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)

lemma _root_.PauliFierzUV.PaperII.BlockProj.dependsOnBall_blockEnergy {s : ℝ} (P : BlockProj s) (z : Vec3) :
    DependsOnBall (‖z‖ + Real.sqrt 3 * (s / 2)) (P.blockEnergy z) := fun A B hAB => by
  unfold BlockProj.blockEnergy
  congr 1
  exact congrArg norm (P.projAt_eq_of_ae_eq_closedCube z (by
    filter_upwards [hAB] with x hx hmem
    exact hx (closedCube_subset_closedBall_vec3 z P.hs.le hmem)))

lemma _root_.PauliFierzUV.PaperII.BlockProj.dependsOnBall_localFieldLevel {s : ℝ} (P : BlockProj s)
    (τ : ℝ) {b : ℝ} (hb : 0 ≤ b) (Y : Vec3) :
    DependsOnBall (‖Y‖ + Real.sqrt 3 * (b + s)) (P.localFieldLevel τ b Y) := fun A B hAB => by
  unfold BlockProj.localFieldLevel
  congr 1
  refine setIntegral_congr_fun (measurableSet_closedCube Y (2 * b + s)) fun z hz => ?_
  have hz_le : ‖z‖ ≤ ‖Y‖ + Real.sqrt 3 * ((2 * b + s) / 2) := by
    have h1 := closedCube_subset_closedBall_vec3 Y (by linarith [P.hs]) hz
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  have hRle : ‖z‖ + Real.sqrt 3 * (s / 2) ≤ ‖Y‖ + Real.sqrt 3 * (b + s) := by linarith
  have hE := (dependsOnBall_mono hRle (P.dependsOnBall_blockEnergy z)) A B hAB
  dsimp only [BlockProj.satLevel]
  rw [hE]

lemma dependsOnBall_integralSoftMin {R β' R_loc : ℝ} {g_b : Vec3 → RealFieldL2 → ℝ} {Υ : Vec3 → ℝ}
    (hgb : ∀ Z ∈ Metric.closedBall (0 : Vec3) R, DependsOnBall R_loc (g_b Z)) :
    DependsOnBall R_loc (fun A => integralSoftMin R β' (fun Z => g_b Z A + Υ Z)) := fun A B hAB => by
  dsimp only [integralSoftMin]
  have hint : ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z A + Υ Z)) =
      ∫ Z in Metric.closedBall (0 : Vec3) R, Real.exp (-β' * (g_b Z B + Υ Z)) :=
    setIntegral_congr_fun (measurableSet_closedBall (x := (0 : Vec3))) fun Z hZ => by
      rw [hgb Z hZ A B hAB]
  rw [hint]

/-- Local translation-shift compatibility on `RealFieldL2`:
`transConj (U j t)` preserves `InFieldAlgebra` for all `t : ℝ`, and for every `t ∈ [-1, 1]`
and every local functional `Θ` depending only on `closedBall 0 R_loc`,
`transConj (U j t) (fockMulOp (Θ ∘ A)) = fockMulOp (Θ ∘ fieldTranslate (t e_j) ∘ A)`. -/
structure LocalShiftCompat (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (hb : ∀ i, J.toEquiv (b i) = b i)
    (U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ))
    (A : QSpace ι → RealFieldL2) (R_loc : ℝ) : Prop where
  trans_alg : ∀ (j : Fin 3) (t : ℝ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ),
    InFieldAlgebra J b hb X → InFieldAlgebra J b hb (transConj (U j t) X)
  shift_eq : ∀ (j : Fin 3) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
    ∀ (Θ : RealFieldL2 → ℝ), DependsOnBall R_loc Θ → Continuous Θ → (∃ C : ℝ, ∀ v, |Θ v| ≤ C) →
    ∀ (h0 : MemLp (fun q => (Θ (A q) : ℂ)) ⊤ (qMeasure ι))
      (ht : MemLp (fun q => (Θ (fieldTranslate (t • EuclideanSpace.single j (1 : ℝ)) (A q)) : ℂ))
        ⊤ (qMeasure ι)),
      transConj (U j t) (fockMulOp J b hb (fun q => (Θ (A q) : ℂ)) h0) =
        fockMulOp J b hb
          (fun q => (Θ (fieldTranslate (t • EuclideanSpace.single j (1 : ℝ)) (A q)) : ℂ)) ht

lemma LocalShiftCompat.mono {A : QSpace ι → RealFieldL2} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (h : LocalShiftCompat J b hb U A R₂) : LocalShiftCompat J b hb U A R₁ where
  trans_alg := h.trans_alg
  shift_eq j t ht Θ hΘ hcont hbd h0 htm :=
    h.shift_eq j t ht Θ (dependsOnBall_mono hR hΘ) hcont hbd h0 htm

omit [CompleteSpace ℌ] in
private lemma transConj_adjoint_self {V : FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ}
    {X : FockSpace ℌ →L[ℂ] FockSpace ℌ} (hX : X.adjoint = X) :
    (transConj V X).adjoint = transConj V X := by
  refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, transConj_apply, transConj_apply]
  calc ⟪V (X (V.symm v)), u⟫_ℂ
      = ⟪V.symm (V (X (V.symm v))), V.symm u⟫_ℂ := (V.symm.inner_map_map _ _).symm
    _ = ⟪X (V.symm v), V.symm u⟫_ℂ := by rw [V.symm_apply_apply]
    _ = ⟪V.symm v, X.adjoint (V.symm u)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right X _ _).symm
    _ = ⟪V.symm v, X (V.symm u)⟫_ℂ := by rw [hX]
    _ = ⟪V (V.symm v), V (X (V.symm u))⟫_ℂ := (V.inner_map_map _ _).symm
    _ = ⟪v, V (X (V.symm u))⟫_ℂ := by rw [V.apply_symm_apply]

/-- **Local-shift `InClassC` builder on a `FieldChannel`**:
same conclusion as `inClassC_of_contDiff1_trans`, requiring the explicit shift identity
`transConj (U j t) X = fockMulOp (Θ_t j t ∘ A)` ONLY on the compact interval `t ∈ [-δ₀, δ₀]`
together with field-algebra preservation `InFieldAlgebra (transConj (U j t) X)` for all `t : ℝ`. -/
theorem FieldChannel.inClassC_of_contDiff1_trans_local (ch : FieldChannel J b hb S U E_R)
    {Θ : E_R → ℝ} (hΘ_c1 : ContDiff ℝ 1 Θ)
    {M M' : ℝ} (hM_nn : 0 ≤ M) (hM'_nn : 0 ≤ M')
    (hΘ_bd : ∀ v : E_R, |Θ v| ≤ M)
    (hΘ_grad_bd : ∀ v : E_R, ‖fderiv ℝ Θ v‖ ≤ M')
    (Θ_t Θ'_t : Fin 3 → ℝ → E_R → ℝ)
    (hΘ_t0 : ∀ j v, Θ_t j 0 v = Θ v)
    (hΘ_t_meas : ∀ j t, AEStronglyMeasurable (fun q => (Θ_t j t (ch.A q) : ℂ)) (qMeasure ι))
    (hΘ_t_bd : ∀ j t, ∃ C : ℝ, ∀ v : E_R, |Θ_t j t v| ≤ C)
    (hΘ'_0_meas : ∀ j, AEStronglyMeasurable (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (qMeasure ι))
    (hΘ'_0_bd : ∀ j, ∃ C : ℝ, ∀ v : E_R, |Θ'_t j 0 v| ≤ C)
    {δ₀ M₂ : ℝ} (hδ₀ : 0 < δ₀) (hM₂ : 0 ≤ M₂)
    (hU_alg : ∀ (j : Fin 3) (t : ℝ) (X : FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InFieldAlgebra J b hb X → InFieldAlgebra J b hb (transConj (U j t) X))
    (hU_eq : ∀ (j : Fin 3) (t : ℝ), t ∈ Set.Icc (-δ₀) δ₀ →
      ∀ (h0 : MemLp (fun q => (Θ_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι))
        (ht : MemLp (fun q => (Θ_t j t (ch.A q) : ℂ)) ⊤ (qMeasure ι)),
      transConj (U j t) (fockMulOp J b hb (fun q => (Θ_t j 0 (ch.A q) : ℂ)) h0) =
        fockMulOp J b hb (fun q => (Θ_t j t (ch.A q) : ℂ)) ht)
    (hderiv : ∀ (j : Fin 3) (v : E_R) (t : ℝ), t ∈ Set.Icc (-δ₀) δ₀ →
      HasDerivAt (fun s => Θ_t j s v) (Θ'_t j t v) t)
    (hlip : ∀ (j : Fin 3) (v : E_R) (t : ℝ), t ∈ Set.Icc (-δ₀) δ₀ →
      |Θ'_t j t v - Θ'_t j 0 v| ≤ M₂ * |t|) :
    ∃ (hΘA : MemLp (fun q => (Θ (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (hD_mem : ∀ j : Fin 3, MemLp (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι)),
      InClassC J b hb S U (fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA) G
        (fun j => fockMulOp J b hb (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (hD_mem j)) ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad Θ (ch.A q))‖ ^ 2) ∂stateMeasure J b hb ψ) := by
  classical
  obtain ⟨hΘA, G, hMG, _, hΓ_eq⟩ := ch.hasMalliavinGrad_of_contDiff1 hΘ_c1 hM_nn hM'_nn hΘ_bd hΘ_grad_bd
  set X : FockSpace ℌ →L[ℂ] FockSpace ℌ := fockMulOp J b hb (fun q => (Θ (ch.A q) : ℂ)) hΘA
  have hmem_t : ∀ j t, MemLp (fun q => (Θ_t j t (ch.A q) : ℂ)) ⊤ (qMeasure ι) := fun j t => by
    obtain ⟨C, hC⟩ := hΘ_t_bd j t
    exact memLp_top_of_bound (hΘ_t_meas j t) C (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC (ch.A q))
  have hD_mem : ∀ j : Fin 3, MemLp (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) ⊤ (qMeasure ι) := fun j => by
    obtain ⟨C, hC⟩ := hΘ'_0_bd j
    exact memLp_top_of_bound (hΘ'_0_meas j) C (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC (ch.A q))
  have hX_eq : ∀ j : Fin 3,
      X = fockMulOp J b hb (fun q => (Θ_t j 0 (ch.A q) : ℂ)) (hmem_t j 0) := fun j =>
    fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only; rw [hΘ_t0 j (ch.A q)])
  have htrans_alg : ∀ (j : Fin 3) (t : ℝ), InFieldAlgebra J b hb (transConj (U j t) X) := fun j t =>
    hU_alg j t X hMG.mem_alg
  have htrans_deriv : ∀ j : Fin 3,
      HasTransDeriv (U j) X
        (fockMulOp J b hb (fun q => (Θ'_t j 0 (ch.A q) : ℂ)) (hD_mem j)) := fun j => by
    have hex : ∀ t : ℝ, ∃ (g : QSpace ι → ℝ) (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)),
        transConj (U j t) X = fockMulOp J b hb (fun q => (g q : ℂ)) hg := fun t =>
      exists_real_symbol_of_inFieldAlgebra_selfAdjoint J b hb
        (htrans_alg j t) (transConj_adjoint_self hMG.selfAdj)
    let f_tot : ℝ → QSpace ι → ℝ := fun t q =>
      if t ∈ Set.Icc (-δ₀) δ₀ then Θ_t j t (ch.A q) else Classical.choose (hex t) q
    have hf_tot_mem : ∀ t : ℝ, MemLp (fun q => (f_tot t q : ℂ)) ⊤ (qMeasure ι) := fun t => by
      by_cases ht : t ∈ Set.Icc (-δ₀) δ₀
      · refine (hmem_t j t).ae_eq (Eventually.of_forall fun q => ?_); dsimp only [f_tot]; rw [ite_eq_left ht]
      · refine (Classical.choose (Classical.choose_spec (hex t))).ae_eq (Eventually.of_forall fun q => ?_)
        dsimp only [f_tot]; rw [ite_eq_right ht]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ₀) δ₀ := ⟨by linarith, hδ₀.le⟩
    have hf0_eq : fockMulOp J b hb (fun q => (f_tot 0 q : ℂ)) (hf_tot_mem 0) = X := by
      rw [hX_eq j]
      exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only [f_tot]; rw [ite_eq_left h0_mem])
    have hU_tot : ∀ t : ℝ,
        transConj (U j t) (fockMulOp J b hb (fun q => (f_tot 0 q : ℂ)) (hf_tot_mem 0)) =
          fockMulOp J b hb (fun q => (f_tot t q : ℂ)) (hf_tot_mem t) := fun t => by
      rw [hf0_eq]
      by_cases ht : t ∈ Set.Icc (-δ₀) δ₀
      · rw [hX_eq j, hU_eq j t ht (hmem_t j 0) (hmem_t j t)]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only [f_tot]; rw [ite_eq_left ht])
      · rw [(Classical.choose_spec (Classical.choose_spec (hex t)))]
        exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => by dsimp only [f_tot]; rw [ite_eq_right ht])
    rw [← hf0_eq]
    refine lem_multiplier_v J b hb
      (f := f_tot) (f' := fun t q => Θ'_t j t (ch.A q))
      hf_tot_mem (hD_mem j) hU_tot (half_pos hδ₀) hM₂
      (Eventually.of_forall fun q t ht => ?_)
      (Eventually.of_forall fun q t ht =>
        hlip j (ch.A q) t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have ht_in : t ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hev : (fun s => f_tot s q) =ᶠ[𝓝 t] (fun s => Θ_t j s (ch.A q)) := by
      filter_upwards [Ioo_mem_nhds ht_in.1 ht_in.2] with s hs
      dsimp only [f_tot]; rw [ite_eq_left ⟨hs.1.le, hs.2.le⟩]
    exact (hderiv j (ch.A q) t ⟨ht_in.1.le, ht_in.2.le⟩).congr_of_eventuallyEq hev
  exact ⟨hΘA, G, hD_mem, { malliavin := hMG, trans_alg := htrans_alg, trans_deriv := htrans_deriv }, hΓ_eq⟩

end FieldChannelAPI

/-! ### 2. Concrete Paper II Lemma 6.10 (`lem:softmax`) in `QSpace ι` -/

section ConcreteSoftmaxBasic

variable {κ E_R : Type*}

/-- Softmax denominator `Z(v) = ∑_{j ∈ s} exp(-β g_j(v))`. -/
def softmaxDenom (β : ℝ) (g : κ → E_R → ℝ) (s : Finset κ) (v : E_R) : ℝ :=
  ∑ j ∈ s, Real.exp (-β * g j v)

/-- Softmax weight `p_k(v) = exp(-β g_k(v)) / ∑_{j ∈ s} exp(-β g_j(v))`. -/
def softmaxWeight (β : ℝ) (g : κ → E_R → ℝ) (s : Finset κ) (k : κ) (v : E_R) : ℝ :=
  Real.exp (-β * g k v) / softmaxDenom β g s v

/-- Softmax square-root amplitude `ζ_k(v) = exp(-(β/2) g_k(v)) / √(Z(v))`. -/
def softmaxAmp (β : ℝ) (g : κ → E_R → ℝ) (s : Finset κ) (k : κ) (v : E_R) : ℝ :=
  Real.exp (-(β / 2) * g k v) / Real.sqrt (softmaxDenom β g s v)

lemma softmaxDenom_pos {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty) (v : E_R) :
    0 < softmaxDenom β g s v :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

lemma softmaxWeight_pos {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty) (k : κ) (v : E_R) :
    0 < softmaxWeight β g s k v :=
  div_pos (Real.exp_pos _) (softmaxDenom_pos hs v)

lemma sum_softmaxWeight_eq_one {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty) (v : E_R) :
    ∑ k ∈ s, softmaxWeight β g s k v = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (softmaxDenom_pos hs v).ne'

lemma softmaxAmp_sq_eq_weight {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty) (k : κ) (v : E_R) :
    (softmaxAmp β g s k v) ^ 2 = softmaxWeight β g s k v := by
  unfold softmaxAmp softmaxWeight
  rw [div_pow, ← Real.exp_nat_mul, Real.sq_sqrt (softmaxDenom_pos hs v).le]
  congr 2; ring

lemma softmaxAmp_mem_Ioc {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty)
    {k : κ} (hk : k ∈ s) (v : E_R) :
    0 < softmaxAmp β g s k v ∧ softmaxAmp β g s k v ≤ 1 := by
  have hpos : 0 < softmaxAmp β g s k v :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (softmaxDenom_pos hs v))
  refine ⟨hpos, ?_⟩
  have hsq_le : (softmaxAmp β g s k v) ^ 2 ≤ 1 := by
    rw [softmaxAmp_sq_eq_weight hs k v]
    unfold softmaxWeight softmaxDenom
    refine (div_le_one (Finset.sum_pos (fun _ _ => Real.exp_pos _) hs)).2 ?_
    exact Finset.single_le_sum (f := fun j => Real.exp (-β * g j v)) (fun _ _ => (Real.exp_pos _).le) hk
  nlinarith

lemma sum_softmaxAmp_sq_eq_one {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty) (v : E_R) :
    ∑ k ∈ s, (softmaxAmp β g s k v) ^ 2 = 1 := by
  simp_rw [softmaxAmp_sq_eq_weight hs]
  exact sum_softmaxWeight_eq_one hs v

end ConcreteSoftmaxBasic

section ConcreteSoftmaxCalc

variable {κ E_R : Type*}
variable [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]

/-- Exact Fréchet derivative of `softmaxAmp β g s k` (`lem:softmax`):
`D ζ_k(v) = (-(β / 2) * ζ_k(v)) • (D g_k(v) - ∑_{j ∈ s} p_j(v) • D g_j(v))`. -/
theorem hasFDerivAt_softmaxAmp {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty)
    (hg_c1 : ∀ j ∈ s, ContDiff ℝ 1 (g j)) {k : κ} (hk : k ∈ s) (v : E_R) :
    HasFDerivAt (softmaxAmp β g s k)
      ((-(β / 2) * softmaxAmp β g s k v) •
        (fderiv ℝ (g k) v - ∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v)) v := by
  have hZpos : 0 < softmaxDenom β g s v := softmaxDenom_pos hs v
  have hdiff_g : ∀ j ∈ s, HasFDerivAt (g j) (fderiv ℝ (g j) v) v := fun j hj =>
    ((hg_c1 j hj).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) v).hasFDerivAt
  let a_k : E_R → ℝ := fun w => Real.exp (-(β / 2) * g k w)
  have ha_fd : HasFDerivAt a_k ((-(β / 2) * a_k v) • fderiv ℝ (g k) v) v := by
    have h1 := ((hdiff_g k hk).const_mul (-(β / 2))).exp
    convert h1 using 1
    ext u; simp only [smul_apply, smul_eq_mul, a_k]; ring
  have hZ_fd : HasFDerivAt (softmaxDenom β g s)
      (∑ j ∈ s, (-β * Real.exp (-β * g j v)) • fderiv ℝ (g j) v) v := by
    have hterm : ∀ j ∈ s, HasFDerivAt (fun w => Real.exp (-β * g j w))
        ((-β * Real.exp (-β * g j v)) • fderiv ℝ (g j) v) v := fun j hj => by
      have h1 := ((hdiff_g j hj).const_mul (-β)).exp
      convert h1 using 1
      ext u; simp only [smul_apply, smul_eq_mul]; ring
    exact HasFDerivAt.fun_sum hterm
  have hsqrt_d : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
      (-(1 / 2 : ℝ) * (Real.sqrt (softmaxDenom β g s v))⁻¹ / softmaxDenom β g s v)
      (softmaxDenom β g s v) := by
    have h1 := Real.hasDerivAt_sqrt hZpos.ne'
    have h2 := h1.inv (Real.sqrt_pos.2 hZpos).ne'
    convert h2 using 1
    rw [Real.sq_sqrt hZpos.le]
    have hsqne : Real.sqrt (softmaxDenom β g s v) ≠ 0 := (Real.sqrt_pos.2 hZpos).ne'
    field_simp [hZpos.ne', hsqne]
  have hu_fd : HasFDerivAt (fun w => (Real.sqrt (softmaxDenom β g s w))⁻¹)
      ((-(1 / 2 : ℝ) * (Real.sqrt (softmaxDenom β g s v))⁻¹ / softmaxDenom β g s v) •
        (∑ j ∈ s, (-β * Real.exp (-β * g j v)) • fderiv ℝ (g j) v)) v :=
    hsqrt_d.comp_hasFDerivAt v hZ_fd
  have hprod := ha_fd.mul hu_fd
  have heq_fn : softmaxAmp β g s k = fun w => a_k w * (Real.sqrt (softmaxDenom β g s w))⁻¹ := by
    ext w; simp [softmaxAmp, a_k, div_eq_mul_inv]
  rw [heq_fn]
  convert hprod using 1
  ext u
  simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hsum_eq :
      a_k v * (-(1 / 2 : ℝ) * (Real.sqrt (softmaxDenom β g s v))⁻¹ / softmaxDenom β g s v *
        ∑ x ∈ s, -β * Real.exp (-β * g x v) * (fderiv ℝ (g x) v) u) =
      ∑ x ∈ s, (-(β / 2) * softmaxAmp β g s k v) * (-(softmaxWeight β g s x v * (fderiv ℝ (g x) v) u)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold softmaxAmp softmaxWeight
    dsimp only [a_k]
    field_simp [hZpos.ne', (Real.sqrt_pos.2 hZpos).ne']
  rw [mul_sub, Finset.mul_sum]
  have hterm1 : (Real.sqrt (softmaxDenom β g s v))⁻¹ * (-(β / 2) * a_k v * (fderiv ℝ (g k) v) u) =
      -(β / 2) * softmaxAmp β g s k v * (fderiv ℝ (g k) v) u := by
    unfold softmaxAmp; dsimp only [a_k]; ring
  rw [hterm1, hsum_eq]
  have hneg : ∑ x ∈ s, -(β / 2) * softmaxAmp β g s k v * -(softmaxWeight β g s x v * (fderiv ℝ (g x) v) u) =
      -(∑ x ∈ s, -(β / 2) * softmaxAmp β g s k v * (softmaxWeight β g s x v * (fderiv ℝ (g x) v) u)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hneg]
  simp only [softmaxAmp, a_k, div_eq_mul_inv]
  ring

lemma contDiff1_softmaxAmp {β : ℝ} {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty)
    (hg_c1 : ∀ j ∈ s, ContDiff ℝ 1 (g j)) {k : κ} (hk : k ∈ s) :
    ContDiff ℝ 1 (softmaxAmp β g s k) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v => (hasFDerivAt_softmaxAmp hs hg_c1 hk v).differentiableAt, ?_⟩
  have hfd_eq : fderiv ℝ (softmaxAmp β g s k) = fun v =>
      (-(β / 2) * softmaxAmp β g s k v) •
        (fderiv ℝ (g k) v - ∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v) :=
    funext fun v => (hasFDerivAt_softmaxAmp hs hg_c1 hk v).fderiv
  rw [hfd_eq]
  have hcont_g : ∀ j ∈ s, Continuous (g j) := fun j hj => (hg_c1 j hj).continuous
  have hcont_fg : ∀ j ∈ s, Continuous (fderiv ℝ (g j)) := fun j hj =>
    (hg_c1 j hj).continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hcont_Z : Continuous (softmaxDenom β g s) :=
    continuous_finsetSum s fun j hj => Real.continuous_exp.comp (continuous_const.mul (hcont_g j hj))
  have hcont_w : ∀ j ∈ s, Continuous (softmaxWeight β g s j) := fun j hj =>
    (Real.continuous_exp.comp (continuous_const.mul (hcont_g j hj))).div hcont_Z
      (fun v => (softmaxDenom_pos hs v).ne')
  have hcont_amp : Continuous (softmaxAmp β g s k) :=
    (Real.continuous_exp.comp (continuous_const.mul (hcont_g k hk))).div
      (Real.continuous_sqrt.comp hcont_Z) (fun v => (Real.sqrt_pos.2 (softmaxDenom_pos hs v)).ne')
  exact (continuous_const.mul hcont_amp).smul
    ((hcont_fg k hk).sub (continuous_finsetSum s fun j hj => (hcont_w j hj).smul (hcont_fg j hj)))

lemma norm_fderiv_softmaxAmp_le {β M_g : ℝ} (hβ : 0 ≤ β)
    {g : κ → E_R → ℝ} {s : Finset κ} (hs : s.Nonempty)
    (hg_c1 : ∀ j ∈ s, ContDiff ℝ 1 (g j))
    (hg_grad : ∀ j ∈ s, ∀ v : E_R, ‖fderiv ℝ (g j) v‖ ≤ M_g)
    {k : κ} (hk : k ∈ s) (v : E_R) :
    ‖fderiv ℝ (softmaxAmp β g s k) v‖ ≤ β * M_g := by
  rw [(hasFDerivAt_softmaxAmp hs hg_c1 hk v).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / 2),
    abs_of_pos (softmaxAmp_mem_Ioc hs hk v).1]
  have hsum_norm : ‖∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖ ≤ M_g := by
    calc ‖∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖
        ≤ ∑ j ∈ s, ‖softmaxWeight β g s j v • fderiv ℝ (g j) v‖ := norm_sum_le _ _
      _ = ∑ j ∈ s, softmaxWeight β g s j v * ‖fderiv ℝ (g j) v‖ :=
          Finset.sum_congr rfl fun j _ => by
            rw [norm_smul, Real.norm_of_nonneg (softmaxWeight_pos hs j v).le]
      _ ≤ ∑ j ∈ s, softmaxWeight β g s j v * M_g :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hg_grad j hj v) (softmaxWeight_pos hs j v).le
      _ = (∑ j ∈ s, softmaxWeight β g s j v) * M_g := (Finset.sum_mul _ _ _).symm
      _ = M_g := by rw [sum_softmaxWeight_eq_one hs v, one_mul]
  have hdiff : ‖fderiv ℝ (g k) v - ∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖ ≤ 2 * M_g := by
    calc ‖fderiv ℝ (g k) v - ∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖
        ≤ ‖fderiv ℝ (g k) v‖ + ‖∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖ := norm_sub_le _ _
      _ ≤ M_g + M_g := add_le_add (hg_grad k hk v) hsum_norm
      _ = 2 * M_g := by ring
  have hamp_le : softmaxAmp β g s k v ≤ 1 := (softmaxAmp_mem_Ioc hs hk v).2
  calc β / 2 * softmaxAmp β g s k v *
        ‖fderiv ℝ (g k) v - ∑ j ∈ s, softmaxWeight β g s j v • fderiv ℝ (g j) v‖
      ≤ β / 2 * 1 * (2 * M_g) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hamp_le (by positivity)) hdiff (norm_nonneg _) (by positivity)
    _ = β * M_g := by ring

/-- Exact complex-Hilbert-space variance inequality for probability weights `p`:
`∑_{k ∈ s} p_k ‖w_k - ∑_j p_j w_j‖² ≤ ∑_{k ∈ s} p_k ‖w_k‖²`. -/
lemma complex_hilbert_variance_le {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {s : Finset κ} {p : κ → ℝ} (hp_one : ∑ k ∈ s, p k = 1)
    (w : κ → ℌ) :
    ∑ k ∈ s, p k * ‖w k - ∑ j ∈ s, p j • w j‖ ^ 2 ≤ ∑ k ∈ s, p k * ‖w k‖ ^ 2 := by
  set w_bar : ℌ := ∑ j ∈ s, p j • w j
  have hinner_sum : ∑ k ∈ s, p k * (⟪w k, w_bar⟫_ℂ).re = ‖w_bar‖ ^ 2 := by
    have h1 : ⟪w_bar, w_bar⟫_ℂ = ∑ k ∈ s, (p k : ℂ) * ⟪w k, w_bar⟫_ℂ := by
      dsimp only [w_bar]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsm : p k • w k = (p k : ℂ) • w k := (Complex.coe_smul (p k) (w k)).symm
      rw [hsm, inner_smul_left, Complex.conj_ofReal]
    have hre := congrArg Complex.re h1
    rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]
  have hexp : ∑ k ∈ s, p k * ‖w k - w_bar‖ ^ 2 = (∑ k ∈ s, p k * ‖w k‖ ^ 2) - ‖w_bar‖ ^ 2 := by
    have hpt : ∀ k ∈ s, p k * ‖w k - w_bar‖ ^ 2 =
        p k * ‖w k‖ ^ 2 - 2 * (p k * (⟪w k, w_bar⟫_ℂ).re) + p k * ‖w_bar‖ ^ 2 := fun k _ => by
      have hsq : ‖w k - w_bar‖ ^ 2 = ‖w k‖ ^ 2 - 2 * (⟪w k, w_bar⟫_ℂ).re + ‖w_bar‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) (w k) w_bar
      rw [hsq]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hinner_sum, hp_one, one_mul]
    ring
  linarith [sq_nonneg ‖w_bar‖]

/-- **Paper II, Lemma 6.10 (`lem:softmax`) — Concrete Q-Space Softmax Partition of Unity**:
given any `FieldChannel`, finite nonempty `s : Finset κ`, `β > 0`, and `ContDiff ℝ 1` field
functionals `g : κ → E_R → ℝ` with uniformly bounded Fréchet derivatives (`‖fderiv (g k) v‖ ≤ M_g`)
and carré du champ bound `2 ‖ι_S (rieszGrad (g k) v)‖² ≤ C_Γ`:
1. Each softmax amplitude `X_k = fockMulOp (ζ_k ∘ A)` belongs to `(C1)` (`HasMalliavinGrad S X_k G_k`),
2. `∑_{k ∈ s} X_k² = 1` on `FockSpace ℌ`,
3. Bad-weight bound: for every `q : QSpace ι`, `j₀ ∈ s`, `δ > 0`,
   `∑_{k ∈ s, g k (A q) > g j₀ (A q) + δ} (ζ_k (A q))² ≤ |s| e^{-β δ}`,
4. Exact carré du champ sum bound:
   `∑_{k ∈ s} Re ⟪ψ, carreDuChamp (G_k) ψ⟫ ≤ (β² / 4) C_Γ ‖ψ‖²`,
5. Exact field-only IMS identity on `D(a_S)`:
   `∑_{k ∈ s} ‖a_S (X_k ψ)‖² ≤ ‖a_S ψ‖² + (β² / 8) C_Γ ‖ψ‖²`. -/
theorem lem_softmax_concrete_QSpace {ι ℌ : Type*} [DecidableEq κ] [CompleteSpace E_R]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b : HilbertBasis ι ℂ ℌ} {hb : ∀ i, J.toEquiv (b i) = b i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b hb S U E_R)
    {s : Finset κ} (hs : s.Nonempty) {β M_g C_Γ : ℝ}
    (hβ : 0 < β) (hMg : 0 ≤ M_g)
    {g : κ → E_R → ℝ}
    (hg_c1 : ∀ k ∈ s, ContDiff ℝ 1 (g k))
    (hg_grad : ∀ k ∈ s, ∀ v : E_R, ‖fderiv ℝ (g k) v‖ ≤ M_g)
    (hg_carre : ∀ k ∈ s, ∀ v : E_R, 2 * ‖ch.ι_S (rieszGrad (g k) v)‖ ^ 2 ≤ C_Γ) :
    ∃ (hζ_mem : ∀ k : κ, k ∈ s →
          MemLp (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : ∀ k : κ, k ∈ s → FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)),
      (∀ (k : κ) (hk : k ∈ s),
        HasMalliavinGrad J b hb S
          (fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk))
          (G k hk)) ∧
      (∑ k ∈ s.attach,
        (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)).comp
          (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)) =
        ContinuousLinearMap.id ℂ (FockSpace ℌ)) ∧
      (∀ (q : QSpace ι) {j₀ : κ}, j₀ ∈ s → ∀ {δ : ℝ}, 0 < δ →
        ∑ k ∈ s, (if g j₀ (ch.A q) + δ < g k (ch.A q) then (softmaxAmp β g s k (ch.A q)) ^ 2 else 0) ≤
          (s.card : ℝ) * Real.exp (-β * δ)) ∧
      (∀ ψ : FockSpace ℌ,
        ∑ k ∈ s.attach, (⟪ψ, carreDuChamp (G k.1 k.2) ψ⟫_ℂ).re ≤ (β ^ 2 / 4) * C_Γ * ‖ψ‖ ^ 2) ∧
      (∀ ψ : (weightedAnnihilate S).domain,
        ∃ hmem : ∀ (k : κ) (hk : k ∈ s),
            fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk) ψ.1 ∈
              (weightedAnnihilate S).domain,
          ∑ k ∈ s.attach,
              ‖weightedAnnihilate S
                ⟨fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2) ψ.1,
                  hmem k.1 k.2⟩‖ ^ 2 ≤
            ‖weightedAnnihilate S ψ‖ ^ 2 + (β ^ 2 / 8) * C_Γ * ‖ψ.1‖ ^ 2) := by
  have hbuild : ∀ (k : κ) (hk : k ∈ s),
      ∃ (hm : MemLp (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) ⊤ (qMeasure ι))
        (Gk : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)),
        HasMalliavinGrad J b hb S
          (fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) hm) Gk ∧
        (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp Gk ψ⟫_ℂ).re =
          ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k) (ch.A q))‖ ^ 2)
            ∂stateMeasure J b hb ψ) := fun k hk => by
    obtain ⟨hm, Gk, hMG, _, hΓ⟩ := ch.hasMalliavinGrad_of_contDiff1
      (contDiff1_softmaxAmp hs hg_c1 hk) zero_le_one (mul_nonneg hβ.le hMg)
      (fun v => by
        rw [abs_of_pos (softmaxAmp_mem_Ioc hs hk v).1]
        exact (softmaxAmp_mem_Ioc hs hk v).2)
      (norm_fderiv_softmaxAmp_le hβ.le hs hg_c1 hg_grad hk)
    exact ⟨hm, Gk, hMG, hΓ⟩
  let hζ_mem : ∀ k : κ, k ∈ s →
      MemLp (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) ⊤ (qMeasure ι) :=
    fun k hk => (hbuild k hk).choose
  let G : ∀ k : κ, k ∈ s → FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
    fun k hk => (hbuild k hk).choose_spec.choose
  have hMG : ∀ (k : κ) (hk : k ∈ s),
      HasMalliavinGrad J b hb S
        (fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk)) (G k hk) :=
    fun k hk => (hbuild k hk).choose_spec.choose_spec.1
  have hΓ_eq : ∀ (k : κ) (hk : k ∈ s) (ψ : FockSpace ℌ),
      (⟪ψ, carreDuChamp (G k hk) ψ⟫_ℂ).re =
        ∫ q : QSpace ι, (2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k) (ch.A q))‖ ^ 2)
          ∂stateMeasure J b hb ψ :=
    fun k hk => (hbuild k hk).choose_spec.choose_spec.2
  have hpart : ∑ k ∈ s.attach,
      (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)).comp
        (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)) =
      ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
    have hsq_mem : ∀ k ∈ s.attach,
        MemLp (fun q => ((softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ)))
          ⊤ (qMeasure ι) := fun k _ => memLp_top_mul (hζ_mem k.1 k.2) (hζ_mem k.1 k.2)
    have hterm : ∀ k ∈ s.attach,
        (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)).comp
          (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)) =
        fockMulOp J b hb
          (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
          (hsq_mem k (Finset.mem_attach _ k)) := fun k _ => (fockMulOp_mul J b hb _ _).symm
    rw [Finset.sum_congr rfl hterm]
    have hsum_mem : MemLp (fun q => ∑ k ∈ s.attach,
        (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ)) ⊤ (qMeasure ι) :=
      memLp_finsetSum s.attach fun k hk => hsq_mem k hk
    have hsum_op : ∑ k ∈ s.attach,
        fockMulOp J b hb
          (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
          (hsq_mem k (Finset.mem_attach _ k)) =
        fockMulOp J b hb (fun q => ∑ k ∈ s.attach,
          (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ)) hsum_mem := by
      ext1 ψ
      apply (wisEquiv J b hb).injective
      rw [sum_apply, map_sum, wisEquiv_fockMulOp]
      have hlhs : ∑ k ∈ s.attach,
          wisEquiv J b hb (fockMulOp J b hb
            (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
            (hsq_mem k (Finset.mem_attach _ k)) ψ) =
          ∑ k ∈ s.attach, qMulOp
            (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
            (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ) :=
        Finset.sum_congr rfl fun k _ => wisEquiv_fockMulOp J b hb _ _ ψ
      rw [hlhs]
      apply Lp.ext_iff.2
      have hae_sum :
          ((∑ k ∈ s.attach, qMulOp
            (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
            (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
          fun q => ∑ k ∈ s.attach,
            ((qMulOp (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
              (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q := by
        induction s.attach using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q _
          simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add
            (qMulOp (fun q => (softmaxAmp β g s a.1 (ch.A q) : ℂ) * (softmaxAmp β g s a.1 (ch.A q) : ℂ))
              (hsq_mem a (Finset.mem_attach _ a)) (wisEquiv J b hb ψ))
            (∑ k ∈ t, qMulOp (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
              (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ)), ih] with q hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      have hae_each : ∀ᵐ q ∂qMeasure ι, ∀ k : {x // x ∈ s},
          ((qMulOp (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ))
            (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q =
          ((softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ)) *
            ((wisEquiv J b hb ψ : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q :=
        ae_all_iff.mpr fun k => qMulOp_coeFn _ (hsq_mem k (Finset.mem_attach _ k)) (wisEquiv J b hb ψ)
      filter_upwards [hae_sum, qMulOp_coeFn _ hsum_mem (wisEquiv J b hb ψ), hae_each] with q h1 h2 h3
      rw [h1, h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => h3 k
    rw [hsum_op, ← fockMulOp_one J b hb]
    refine fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => ?_)
    have h1 : ∑ k ∈ s.attach, (softmaxAmp β g s k.1 (ch.A q)) ^ 2 = 1 := by
      rw [Finset.sum_attach s (fun k => (softmaxAmp β g s k (ch.A q)) ^ 2)]
      exact sum_softmaxAmp_sq_eq_one hs (ch.A q)
    have h2 : ∑ k ∈ s.attach,
        (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ) =
        ((∑ k ∈ s.attach, (softmaxAmp β g s k.1 (ch.A q)) ^ 2 : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun k _ => by ring
    change ∑ k ∈ s.attach,
        (softmaxAmp β g s k.1 (ch.A q) : ℂ) * (softmaxAmp β g s k.1 (ch.A q) : ℂ) = 1
    rw [h2, h1, Complex.ofReal_one]
  have hbad : ∀ (q : QSpace ι) {j₀ : κ}, j₀ ∈ s → ∀ {δ : ℝ}, 0 < δ →
      ∑ k ∈ s, (if g j₀ (ch.A q) + δ < g k (ch.A q) then (softmaxAmp β g s k (ch.A q)) ^ 2 else 0) ≤
        (s.card : ℝ) * Real.exp (-β * δ) := fun q j₀ hj₀ δ _ => by
    have hrew : ∑ k ∈ s, (if g j₀ (ch.A q) + δ < g k (ch.A q) then (softmaxAmp β g s k (ch.A q)) ^ 2 else 0) =
        ∑ k ∈ s.filter (fun k => g j₀ (ch.A q) + δ < g k (ch.A q)),
          PauliFierzUV.PaperII.softmaxWeight s β (fun k => g k (ch.A q)) k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [softmaxAmp_sq_eq_weight hs, softmaxWeight, softmaxDenom,
        PauliFierzUV.PaperII.softmaxWeight, PauliFierzUV.PaperII.softmaxDenom]
    rw [hrew]
    exact softmax_bad_weight_le hj₀ (δ := δ) hβ.le (fun k => g k (ch.A q))
  have hpt_carre : ∀ v : E_R,
      ∑ k ∈ s.attach, 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) v)‖ ^ 2 ≤ (β ^ 2 / 4) * C_Γ := by
    intro v
    let w : κ → ℌ := fun k => ch.ι_S (rieszGrad (g k) v)
    let p : κ → ℝ := fun k => softmaxWeight β g s k v
    let w_bar : ℌ := ∑ j ∈ s, p j • w j
    have hvec : ∀ k ∈ s, ch.ι_S (rieszGrad (softmaxAmp β g s k) v) =
        (-(β / 2) * softmaxAmp β g s k v) • (w k - w_bar) := fun k hk => by
      have hfd := (hasFDerivAt_softmaxAmp (β := β) hs hg_c1 hk v).fderiv
      have hriesz : rieszGrad (softmaxAmp β g s k) v =
          (-(β / 2) * softmaxAmp β g s k v) •
            (rieszGrad (g k) v - ∑ j ∈ s, p j • rieszGrad (g j) v) := by
        unfold rieszGrad
        rw [hfd, map_smul, map_sub, map_sum]
        congr 2; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      dsimp only [w, w_bar]
      rw [hriesz, map_smul, map_sub, map_sum]
      congr 2; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have hsum_eq : ∑ k ∈ s.attach, 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) v)‖ ^ 2 =
        (β ^ 2 / 2) * ∑ k ∈ s, p k * ‖w k - w_bar‖ ^ 2 := by
      rw [Finset.sum_attach s (fun k => 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k) v)‖ ^ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hvec k hk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        softmaxAmp_sq_eq_weight hs k v]
      dsimp only [p]; ring
    rw [hsum_eq]
    have hvar := complex_hilbert_variance_le (sum_softmaxWeight_eq_one (β := β) (g := g) hs v) w
    have havg : ∑ k ∈ s, p k * (2 * ‖w k‖ ^ 2) ≤ C_Γ := by
      calc ∑ k ∈ s, p k * (2 * ‖w k‖ ^ 2)
          ≤ ∑ k ∈ s, p k * C_Γ :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hg_carre k hk v) (softmaxWeight_pos hs k v).le
        _ = (∑ k ∈ s, p k) * C_Γ := (Finset.sum_mul _ _ _).symm
        _ = C_Γ := by rw [sum_softmaxWeight_eq_one (β := β) (g := g) hs v, one_mul]
    have h2 : ∑ k ∈ s, p k * (2 * ‖w k‖ ^ 2) = 2 * ∑ k ∈ s, p k * ‖w k‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    nlinarith
  have hA_meas : AEStronglyMeasurable ch.A (qMeasure ι) := ch.aestronglyMeasurable_A
  have hsum_carre : ∀ ψ : FockSpace ℌ,
      ∑ k ∈ s.attach, (⟪ψ, carreDuChamp (G k.1 k.2) ψ⟫_ℂ).re ≤ (β ^ 2 / 4) * C_Γ * ‖ψ‖ ^ 2 := by
    intro ψ
    have hint_k : ∀ k ∈ s.attach,
        Integrable (fun q => 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖ ^ 2)
          (stateMeasure J b hb ψ) := fun k _ => by
      have hgrad_cont : Continuous (rieszGrad (softmaxAmp β g s k.1)) :=
        (InnerProductSpace.toDual ℝ E_R).symm.continuous.comp
          ((contDiff1_softmaxAmp hs hg_c1 k.2).continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0))
      have hmeas_q : AEStronglyMeasurable
          (fun q => 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖ ^ 2) (qMeasure ι) :=
        (((ch.ι_S.continuous.comp hgrad_cont).norm.pow 2).const_mul 2).comp_aestronglyMeasurable hA_meas
      refine integrable_stateMeasure_of_mul J b hb ψ hmeas_q ?_
      have hdom : Integrable (fun q => (2 * (‖ch.ι_S‖ * (β * M_g)) ^ 2) *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
        (Lp.memLp (wisEquiv J b hb ψ)).norm.integrable_sq.const_mul _
      refine hdom.mono' (hmeas_q.mul ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ)).norm.pow 2))
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖ ≤ ‖ch.ι_S‖ * (β * M_g) := by
        calc ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖
            ≤ ‖ch.ι_S‖ * ‖rieszGrad (softmaxAmp β g s k.1) (ch.A q)‖ := ch.ι_S.le_opNorm _
          _ = ‖ch.ι_S‖ * ‖fderiv ℝ (softmaxAmp β g s k.1) (ch.A q)‖ := by rw [norm_rieszGrad]
          _ ≤ ‖ch.ι_S‖ * (β * M_g) :=
              mul_le_mul_of_nonneg_left (norm_fderiv_softmaxAmp_le hβ.le hs hg_c1 hg_grad k.2 _) (norm_nonneg _)
      have hsq : ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖ ^ 2 ≤ (‖ch.ι_S‖ * (β * M_g)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    simp_rw [hΓ_eq _ _ ψ]
    rw [← integral_finsetSum s.attach hint_k]
    have hconst_int : Integrable (fun _ : QSpace ι => (β ^ 2 / 4) * C_Γ) (stateMeasure J b hb ψ) :=
      integrable_const _
    calc ∫ q, ∑ k ∈ s.attach, 2 * ‖ch.ι_S (rieszGrad (softmaxAmp β g s k.1) (ch.A q))‖ ^ 2
            ∂stateMeasure J b hb ψ
        ≤ ∫ _q, (β ^ 2 / 4) * C_Γ ∂stateMeasure J b hb ψ :=
          integral_mono (integrable_finsetSum s.attach hint_k) hconst_int (fun q => hpt_carre (ch.A q))
      _ = (β ^ 2 / 4) * C_Γ * ‖ψ‖ ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real, stateMeasure_univ,
            ENNReal.toReal_ofReal (sq_nonneg ‖ψ‖), mul_comm]
  refine ⟨hζ_mem, G, hMG, hpart, hbad, hsum_carre, ?_⟩
  intro ψ
  have hmem : ∀ (k : κ) (hk : k ∈ s),
      fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk) ψ.1 ∈
        (weightedAnnihilate S).domain := fun k hk =>
    ((hMG k hk).weightedAnnihilate_apply J b hb ψ).1
  refine ⟨hmem, ?_⟩
  have hmem_sq : ∀ (k : κ) (hk : k ∈ s),
      ((fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk)).comp
        (fockMulOp J b hb (fun q => (softmaxAmp β g s k (ch.A q) : ℂ)) (hζ_mem k hk))) ψ.1 ∈
        (weightedAnnihilate S).domain := fun k hk =>
    ((hMG k hk).weightedAnnihilate_sq_apply J b hb ψ).1
  let u : {k // k ∈ s} → (weightedAnnihilate S).domain := fun k =>
    ⟨((fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)).comp
      (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2))) ψ.1,
      hmem_sq k.1 k.2⟩
  have hu_sum : ∑ k ∈ s.attach, u k = ψ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have h1 : ∑ k ∈ s.attach, (u k : FockSpace ℌ) =
        (∑ k ∈ s.attach,
          (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2)).comp
            (fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2))) ψ.1 := by
      rw [sum_apply]
    rw [h1, hpart, ContinuousLinearMap.id_apply]
  have hlin : ∑ k ∈ s.attach, weightedAnnihilate S (u k) = weightedAnnihilate S ψ := by
    change ∑ k ∈ s.attach, (weightedAnnihilate S).toFun (u k) = (weightedAnnihilate S).toFun ψ
    rw [← map_sum, hu_sum]
  have hsum_re : ∑ k ∈ s.attach, (⟪weightedAnnihilate S (u k), weightedAnnihilate S ψ⟫_ℂ).re =
      ‖weightedAnnihilate S ψ‖ ^ 2 := by
    rw [← Complex.re_sum, ← sum_inner, hlin, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hterm : ∀ k ∈ s.attach,
      ‖weightedAnnihilate S
          ⟨fockMulOp J b hb (fun q => (softmaxAmp β g s k.1 (ch.A q) : ℂ)) (hζ_mem k.1 k.2) ψ.1,
            hmem k.1 k.2⟩‖ ^ 2 =
        (⟪weightedAnnihilate S (u k), weightedAnnihilate S ψ⟫_ℂ).re +
          (1 / 2 : ℝ) * (⟪ψ.1, carreDuChamp (G k.1 k.2) ψ.1⟫_ℂ).re := fun k _ => by
    have hdc := (hMG k.1 k.2).field_double_commutator J b hb ψ
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re]
  linarith [hsum_carre ψ.1]

end ConcreteSoftmaxCalc

/-! ### 3. Concrete `ContDiff ℝ 1` and `HasMalliavinGrad` for `localFieldLevel` and `coreLocator` -/

section ConcreteFieldEstimators

/-- Continuous dependence of `P.blockGrad τ z A` on the field `A : RealFieldL2`. -/
lemma continuous_blockGrad_field {s : ℝ} (P : BlockProj s) (τ : ℝ) (z : Vec3) :
    Continuous (fun A : RealFieldL2 => P.blockGrad τ z A) := by
  unfold BlockProj.blockGrad BlockProj.blockEnergy
  have hp : Continuous (fun A : RealFieldL2 => P.projAt z A) := (P.projAt z).continuous
  have hscal : Continuous (fun A : RealFieldL2 =>
      (2 / s ^ 3) * Real.exp (-((‖P.projAt z A‖ ^ 2) / s ^ 3) / τ)) :=
    continuous_const.mul
      (Real.continuous_exp.comp ((((hp.norm.pow 2).div_const (s ^ 3)).neg).div_const τ))
  exact hscal.smul hp

/-- Continuous dependence of `P.localFieldGrad τ b Y A` on the field `A : RealFieldL2`. -/
lemma continuous_localFieldGrad_field {s : ℝ} (P : BlockProj s) {τ : ℝ} (hτ : 0 < τ)
    (b : ℝ) (Y : Vec3) :
    Continuous (fun A : RealFieldL2 => P.localFieldGrad τ b Y A) := by
  unfold BlockProj.localFieldGrad
  have hint_cont : Continuous (fun A : RealFieldL2 =>
      ∫ z in closedCube Y (2 * b + s), P.blockGrad τ z A) := by
    refine continuous_iff_continuousAt.2 fun A₀ => ?_
    set C := closedCube Y (2 * b + s)
    set M₀ : ℝ := Real.sqrt (2 * τ / (Real.exp 1 * s ^ 3))
    refine continuousAt_of_dominated (μ := volume.restrict C)
      (F := fun A z => P.blockGrad τ z A) (bound := fun _ => M₀) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun A => (P.continuous_blockGrad_center τ A).aestronglyMeasurable
    · exact Eventually.of_forall fun A => ae_of_all _ fun z =>
        Real.le_sqrt_of_sq_le (P.norm_sq_blockGrad_le hτ z A)
    · exact (continuousOn_const (c := M₀)).integrableOn_compact (isCompact_closedCube Y (2 * b + s))
    · exact ae_of_all _ fun z => (continuous_blockGrad_field P τ z).continuousAt
  exact (continuous_const (y := ((2 * b + s) ^ 3)⁻¹)).smul hint_cont

/-- **`P.localFieldLevel τ b Y` is `ContDiff ℝ 1` on `RealFieldL2`** with exact Riesz gradient
`P.localFieldGrad τ b Y` and uniform bound `‖fderiv‖ ≤ √(2 τ / (e b³))`. -/
theorem contDiff1_localFieldLevel {s : ℝ} (P : BlockProj s)
    {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (Y : Vec3) :
    ContDiff ℝ 1 (P.localFieldLevel τ b Y) ∧
    (∀ A : RealFieldL2, rieszGrad (P.localFieldLevel τ b Y) A = P.localFieldGrad τ b Y A) ∧
    (∀ A : RealFieldL2, ‖fderiv ℝ (P.localFieldLevel τ b Y) A‖ ≤
      Real.sqrt (2 * τ / (Real.exp 1 * b ^ 3))) := by
  have hfd : ∀ A : RealFieldL2,
      HasFDerivAt (P.localFieldLevel τ b Y) (innerSL ℝ (P.localFieldGrad τ b Y A)) A :=
    fun A => P.hasFDerivAt_localFieldLevel hτ hb.le Y A
  have hriesz : ∀ A : RealFieldL2,
      rieszGrad (P.localFieldLevel τ b Y) A = P.localFieldGrad τ b Y A :=
    fun A => rieszGrad_eq_of_hasFDerivAt (hfd A)
  have hc1 : ContDiff ℝ 1 (P.localFieldLevel τ b Y) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun A => (hfd A).differentiableAt, ?_⟩
    have heq : fderiv ℝ (P.localFieldLevel τ b Y) = fun A => innerSL ℝ (P.localFieldGrad τ b Y A) :=
      funext fun A => (hfd A).fderiv
    rw [heq]
    exact (InnerProductSpace.toDual ℝ RealFieldL2).continuous.comp
      (continuous_localFieldGrad_field P hτ b Y)
  refine ⟨hc1, hriesz, fun A => ?_⟩
  rw [← norm_rieszGrad, hriesz A]
  exact Real.le_sqrt_of_sq_le (P.norm_sq_localFieldGrad_le hτ hb Y A)

/-- **Concrete `(C1)` membership for `P.localFieldLevel τ b Y` on `QSpace ι`**:
when `2 ‖ch.ι_S v‖² ≤ ‖v‖²`, `g_b^{(τ)}(Y; A)` satisfies `HasMalliavinGrad` with
`Re ⟪ψ, Γ ψ⟫ ≤ (2 τ / (e b³)) ‖ψ‖²`. -/
theorem localFieldLevel_hasMalliavinGrad {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    (hι_contr : ∀ v : RealFieldL2, 2 * ‖ch.ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {s : ℝ} (P : BlockProj s) {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (Y : Vec3) :
    ∃ (hg_mem : MemLp (fun q => (P.localFieldLevel τ b Y (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)),
      HasMalliavinGrad J b_onb hb_onb S
        (fockMulOp J b_onb hb_onb (fun q => (P.localFieldLevel τ b Y (ch.A q) : ℂ)) hg_mem) G ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G ψ⟫_ℂ).re ≤ (2 * τ / (Real.exp 1 * b ^ 3)) * ‖ψ‖ ^ 2) := by
  obtain ⟨hc1, hriesz, hgrad⟩ := contDiff1_localFieldLevel P hτ hb Y
  obtain ⟨hm, G, hMG, hG_sq, _⟩ := ch.hasMalliavinGrad_of_contDiff1 hc1 hτ.le (Real.sqrt_nonneg _)
    (fun v => by
      have hr := P.localFieldLevel_range hτ hb.le Y v
      rw [abs_of_nonneg hr.1]; exact hr.2)
    hgrad
  refine ⟨hm, G, hMG, fun ψ => ?_⟩
  refine ch.carreDuChamp_le_const hG_sq (fun v => ?_) hc1 ch.aestronglyMeasurable_A ψ
  rw [hriesz v]
  exact (hι_contr _).trans (P.norm_sq_localFieldGrad_le hτ hb Y v)

/-- Coordinate projection `x ↦ x.ofLp μ` as a continuous linear map `Vec3 →L[ℝ] ℝ`. -/
private def vec3CoordCLM (μ : Fin 3) : Vec3 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) μ

private lemma vec3CoordCLM_apply (μ : Fin 3) (x : Vec3) :
    vec3CoordCLM μ x = x.ofLp μ := rfl

private lemma norm_innerSL_eq {E_R : Type*} [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R]
    [CompleteSpace E_R] (v : E_R) : ‖innerSL ℝ v‖ = ‖v‖ :=
  (InnerProductSpace.toDual ℝ E_R).norm_map v

private lemma weighted_field_integral_fderiv_and_cont {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {w : Vec3 → ℝ} {φM : Vec3 → E_R → ℝ} {v_φ : Vec3 → E_R → E_R}
    {r_W M_w M_v : ℝ} (hMw : 0 ≤ M_w) (_hMv : 0 ≤ M_v)
    (hw_cont : Continuous w) (hw_supp : ∀ Y : Vec3, Y ∉ Metric.closedBall (0 : Vec3) r_W → w Y = 0)
    (hw_le : ∀ Y ∈ Metric.closedBall (0 : Vec3) r_W, |w Y| ≤ M_w)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (hφ_fd : ∀ Y A, HasFDerivAt (fun B => φM Y B) (innerSL ℝ (v_φ Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_φ Y A))
    (hv_cont_A : ∀ Y, Continuous (fun A => v_φ Y A))
    (hv_bd : ∀ Y A, ‖v_φ Y A‖ ≤ M_v) :
    (∀ A : E_R, HasFDerivAt (fun B' => ∫ Y : Vec3, w Y * φM Y B')
      (innerSL ℝ (∫ Y : Vec3, w Y • v_φ Y A)) A) ∧
    (∀ A : E_R, Integrable (fun Y : Vec3 => w Y • v_φ Y A) volume) ∧
    Continuous (fun A : E_R => ∫ Y : Vec3, w Y • v_φ Y A) := by
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) r_W
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec3) r_W
  have hint_eq_B : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F),
      (∀ Y, Y ∉ B → f Y = 0) → ∫ Y : Vec3, f Y = ∫ Y in B, f Y := fun f hzero => by
    rw [← integral_indicator hB_meas]
    congr 1; funext Y
    by_cases hY : Y ∈ B
    · rw [Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hY, hzero Y hY]
  have hfd : ∀ A : E_R, HasFDerivAt (fun B' => ∫ Y : Vec3, w Y * φM Y B')
      (innerSL ℝ (∫ Y : Vec3, w Y • v_φ Y A)) A := fun A => by
    have hfd_B := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict B)
      (F := fun B' Y => w Y * φM Y B')
      (F' := fun B' Y => w Y • innerSL ℝ (v_φ Y B'))
      (bound := fun _ => M_w * M_v)
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun B' => (hw_cont.mul (hφ_cont B')).aestronglyMeasurable)
      ((hw_cont.mul (hφ_cont A)).continuousOn.integrableOn_compact hB_comp)
      ((hw_cont.smul ((InnerProductSpace.toDual ℝ E_R).continuous.comp (hv_cont_Y A))).continuousOn.integrableOn_compact
        hB_comp).aestronglyMeasurable
      (by
        rw [ae_restrict_iff' hB_meas]
        exact ae_of_all _ fun Y hY B' _ => by
          rw [norm_smul, Real.norm_eq_abs, norm_innerSL_eq]
          exact mul_le_mul (hw_le Y hY) (hv_bd Y B') (norm_nonneg _) hMw)
      ((continuousOn_const (c := M_w * M_v)).integrableOn_compact hB_comp)
      (ae_of_all _ fun Y B' _ => (hφ_fd Y B').const_mul (w Y))
    have hfn_eq : (fun B' => ∫ Y : Vec3, w Y * φM Y B') = fun B' => ∫ Y in B, w Y * φM Y B' :=
      funext fun B' => hint_eq_B (fun Y => w Y * φM Y B') (fun Y hY => by rw [hw_supp Y hY, zero_mul])
    have hD_eq : ∫ Y in B, w Y • innerSL ℝ (v_φ Y A) = innerSL ℝ (∫ Y : Vec3, w Y • v_φ Y A) := by
      have hint_v : IntegrableOn (fun Y => w Y • v_φ Y A) B volume :=
        (hw_cont.smul (hv_cont_Y A)).continuousOn.integrableOn_compact hB_comp
      have hcomm := (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)).integral_comp_comm hint_v
      rw [hint_eq_B (fun Y => w Y • v_φ Y A) (fun Y hY => by rw [hw_supp Y hY, zero_smul]), ← hcomm]
      exact integral_congr_ae (Eventually.of_forall fun Y =>
        (map_smul (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)) (w Y) (v_φ Y A)).symm)
    rw [hfn_eq, ← hD_eq]; exact hfd_B
  have hint_all : ∀ A : E_R, Integrable (fun Y : Vec3 => w Y • v_φ Y A) volume := fun A => by
    have h1 : IntegrableOn (fun Y => w Y • v_φ Y A) B volume :=
      (hw_cont.smul (hv_cont_Y A)).continuousOn.integrableOn_compact hB_comp
    have heq : (fun Y => w Y • v_φ Y A) = B.indicator (fun Y => w Y • v_φ Y A) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hw_supp Y hY, zero_smul]
    rw [heq]; exact h1.integrable_indicator hB_meas
  have hcont : Continuous (fun A : E_R => ∫ Y : Vec3, w Y • v_φ Y A) := by
    have heq : (fun A : E_R => ∫ Y : Vec3, w Y • v_φ Y A) = fun A => ∫ Y in B, w Y • v_φ Y A :=
      funext fun A => hint_eq_B _ (fun Y hY => by rw [hw_supp Y hY, zero_smul])
    rw [heq]
    refine continuous_iff_continuousAt.2 fun A₀ => continuousAt_of_dominated (μ := volume.restrict B)
      (F := fun A Y => w Y • v_φ Y A) (bound := fun _ => M_w * M_v) ?_ ?_
      ((continuousOn_const (c := M_w * M_v)).integrableOn_compact hB_comp) ?_
    · exact Eventually.of_forall fun A =>
        ((hw_cont.smul (hv_cont_Y A)).continuousOn.integrableOn_compact hB_comp).aestronglyMeasurable
    · exact Eventually.of_forall fun A => by
        rw [ae_restrict_iff' hB_meas]
        exact ae_of_all _ fun Y hY => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hw_le Y hY) (hv_bd Y A) (norm_nonneg _) hMw
    · exact ae_of_all _ fun Y => ((continuous_const (y := w Y)).smul (hv_cont_A Y)).continuousAt
  exact ⟨hfd, hint_all, hcont⟩

private lemma contDiff1_lifted_ratio_coord {E_R : Type}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {χ_W : Vec3 → ℝ} {φM : Vec3 → E_R → ℝ} {v_φ : Vec3 → E_R → E_R}
    {r_W a_c M_χ M_v : ℝ}
    (hrW : 0 < r_W) (hac : 0 < a_c) (hMχ : 0 ≤ M_χ) (hMv : 0 ≤ M_v)
    (hχ_cont : Continuous χ_W)
    (hχ_nn : ∀ Y, 0 ≤ χ_W Y)
    (hχ_le : ∀ Y, χ_W Y ≤ M_χ)
    (hχ_supp : ∀ Y, r_W < ‖Y‖ → χ_W Y = 0)
    (hφ_nn : ∀ Y A, 0 ≤ φM Y A)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (hφ_fd : ∀ Y A, HasFDerivAt (fun B => φM Y B) (innerSL ℝ (v_φ Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_φ Y A))
    (hv_cont_A : ∀ Y, Continuous (fun A => v_φ Y A))
    (hv_bd : ∀ Y A, ‖v_φ Y A‖ ≤ M_v)
    (μ : Fin 3) :
    let W_fn : E_R → ℝ := fun A => ∫ Y : Vec3, χ_W Y * φM Y A
    let Xc_μ : E_R → ℝ := fun A => ((liftedDenom a_c (W_fn A))⁻¹ • ∫ Y : Vec3, (χ_W Y * φM Y A) • Y) μ
    let grad_μ : E_R → E_R := fun A =>
      (liftedDenom a_c (W_fn A))⁻¹ •
        ∫ Y : Vec3, (χ_W Y * (Y μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A)) • v_φ Y A
    ContDiff ℝ 1 Xc_μ ∧
    (∀ A : E_R, |Xc_μ A| ≤ r_W) ∧
    (∀ A : E_R, rieszGrad Xc_μ A = grad_μ A) ∧
    (∀ A : E_R, ‖fderiv ℝ Xc_μ A‖ ≤
      (2 * r_W * M_χ * M_v * volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c) := by
  intro W_fn Xc_μ grad_μ
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) r_W
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec3) r_W
  have hnotB : ∀ Y, Y ∉ B → χ_W Y = 0 := fun Y hY => by
    apply hχ_supp Y
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
  have hint_eq_B : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F),
      (∀ Y, Y ∉ B → f Y = 0) → ∫ Y : Vec3, f Y = ∫ Y in B, f Y := fun f hzero => by
    rw [← integral_indicator hB_meas]
    congr 1; funext Y
    by_cases hY : Y ∈ B
    · rw [Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hY, hzero Y hY]
  have hW_nn : ∀ A, 0 ≤ W_fn A := fun A =>
    integral_nonneg fun Y => mul_nonneg (hχ_nn Y) (hφ_nn Y A)
  have hcoord_le : ∀ Y ∈ B, |Y.ofLp μ| ≤ r_W := fun Y hY => by
    have h1 : |Y.ofLp μ| ≤ ‖Y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y μ
    have h2 : ‖Y‖ ≤ r_W := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hY
    exact h1.trans h2
  have hint_vec : ∀ A : E_R, Integrable (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) volume := fun A => by
    have h1 : IntegrableOn (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) B volume :=
      ((hχ_cont.mul (hφ_cont A)).smul continuous_id).continuousOn.integrableOn_compact hB_comp
    have heq : (fun Y : Vec3 => (χ_W Y * φM Y A) • Y) = B.indicator (fun Y => (χ_W Y * φM Y A) • Y) := by
      funext Y; by_cases hY : Y ∈ B
      · rw [Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem hY, hnotB Y hY, zero_mul, zero_smul]
    rw [heq]; exact h1.integrable_indicator hB_meas
  have hcomp_eq : ∀ A : E_R,
      (∫ Y : Vec3, (χ_W Y * φM Y A) • Y).ofLp μ = ∫ Y : Vec3, (χ_W Y * φM Y A) * Y.ofLp μ := fun A => by
    have heval := (vec3CoordCLM μ).integral_comp_comm (hint_vec A)
    change vec3CoordCLM μ (∫ Y : Vec3, (χ_W Y * φM Y A) • Y) = _
    rw [← heval]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp [vec3CoordCLM_apply]
  have hXc_bd : ∀ A : E_R, |Xc_μ A| ≤ r_W := fun A => by
    dsimp only [Xc_μ]
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 (liftedDenom_pos hac (hW_nn A))), hcomp_eq A]
    have hint_W : Integrable (fun Y : Vec3 => χ_W Y * φM Y A) volume := by
      have h1 : IntegrableOn (fun Y : Vec3 => χ_W Y * φM Y A) B volume :=
        (hχ_cont.mul (hφ_cont A)).continuousOn.integrableOn_compact hB_comp
      have heq : (fun Y : Vec3 => χ_W Y * φM Y A) = B.indicator (fun Y => χ_W Y * φM Y A) := by
        ext Y; by_cases hY : Y ∈ B
        · rw [Set.indicator_of_mem hY]
        · rw [Set.indicator_of_notMem hY, hnotB Y hY, zero_mul]
      rw [heq]; exact h1.integrable_indicator hB_meas
    have hnum_le : |∫ Y : Vec3, (χ_W Y * φM Y A) * Y.ofLp μ| ≤ r_W * W_fn A := by
      have h1 : |∫ Y : Vec3, (χ_W Y * φM Y A) * Y.ofLp μ| ≤
          ∫ Y : Vec3, ‖(χ_W Y * φM Y A) * Y.ofLp μ‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h2 : ∫ Y : Vec3, ‖(χ_W Y * φM Y A) * Y.ofLp μ‖ ≤
          ∫ Y : Vec3, r_W * (χ_W Y * φM Y A) := by
        refine integral_mono ?_ (hint_W.const_mul r_W) fun Y => ?_
        · have hsub : IntegrableOn (fun Y : Vec3 => ‖(χ_W Y * φM Y A) * Y.ofLp μ‖) B volume :=
            (((hχ_cont.mul (hφ_cont A)).mul (vec3CoordCLM μ).continuous).norm).continuousOn.integrableOn_compact hB_comp
          have heq : (fun Y : Vec3 => ‖(χ_W Y * φM Y A) * Y.ofLp μ‖) =
              B.indicator (fun Y => ‖(χ_W Y * φM Y A) * Y.ofLp μ‖) := by
            ext Y; by_cases hY : Y ∈ B
            · rw [Set.indicator_of_mem hY]
            · rw [Set.indicator_of_notMem hY, hnotB Y hY, zero_mul, zero_mul, norm_zero]
          rw [heq]; exact hsub.integrable_indicator hB_meas
        · by_cases hY : Y ∈ B
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hχ_nn Y) (hφ_nn Y A))]
            have := mul_le_mul_of_nonneg_left (hcoord_le Y hY) (mul_nonneg (hχ_nn Y) (hφ_nn Y A))
            linarith
          · rw [hnotB Y hY, zero_mul, zero_mul, norm_zero, mul_zero]
      rw [integral_const_mul] at h2
      exact h1.trans h2
    have hden_ge : W_fn A ≤ liftedDenom a_c (W_fn A) := self_le_liftedDenom hac
    have hden_pos : 0 < liftedDenom a_c (W_fn A) := liftedDenom_pos hac (hW_nn A)
    calc (liftedDenom a_c (W_fn A))⁻¹ * |∫ Y : Vec3, (χ_W Y * φM Y A) * Y.ofLp μ|
        ≤ (liftedDenom a_c (W_fn A))⁻¹ * (r_W * W_fn A) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.2 hden_pos.le)
      _ ≤ (liftedDenom a_c (W_fn A))⁻¹ * (r_W * liftedDenom a_c (W_fn A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge hrW.le) (inv_nonneg.2 hden_pos.le)
      _ = r_W := by field_simp [hden_pos.ne']
  let N_fn : E_R → ℝ := fun A => ∫ Y : Vec3, (χ_W Y * Y.ofLp μ) * φM Y A
  have hXc_eq : ∀ A, Xc_μ A = (liftedDenom a_c (W_fn A))⁻¹ * N_fn A := fun A => by
    dsimp only [Xc_μ, N_fn]
    rw [PiLp.smul_apply, smul_eq_mul, hcomp_eq A]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun Y => by ring)
  obtain ⟨hW_fd, hint2_all, hint2_cont⟩ := weighted_field_integral_fderiv_and_cont hMχ hMv
    hχ_cont hnotB (fun Y _ => by rw [abs_of_nonneg (hχ_nn Y)]; exact hχ_le Y)
    hφ_cont hφ_fd hv_cont_Y hv_cont_A hv_bd
  obtain ⟨hN_fd, hint1_all, hint1_cont⟩ := weighted_field_integral_fderiv_and_cont
    (w := fun Y => χ_W Y * Y.ofLp μ)
    (mul_nonneg hMχ hrW.le) hMv
    (hχ_cont.mul (vec3CoordCLM μ).continuous)
    (fun Y hY => by rw [hnotB Y hY, zero_mul])
    (fun Y hY => by
      rw [abs_mul, abs_of_nonneg (hχ_nn Y)]
      exact mul_le_mul (hχ_le Y) (hcoord_le Y hY) (abs_nonneg _) hMχ)
    hφ_cont hφ_fd hv_cont_Y hv_cont_A hv_bd
  have hgrad_split_all : ∀ A : E_R,
      grad_μ A = (liftedDenom a_c (W_fn A))⁻¹ •
        ((∫ Y : Vec3, (χ_W Y * Y.ofLp μ) • v_φ Y A) -
          (deriv (liftedDenom a_c) (W_fn A) * Xc_μ A) • (∫ Y : Vec3, χ_W Y • v_φ Y A)) := fun A => by
    dsimp only [grad_μ]
    congr 1
    set c : ℝ := deriv (liftedDenom a_c) (W_fn A) * Xc_μ A
    have hsm : Integrable (fun Y : Vec3 => c • (χ_W Y • v_φ Y A)) volume := (hint2_all A).smul c
    have hsub : (∫ Y : Vec3, (χ_W Y * Y.ofLp μ) • v_φ Y A) - c • (∫ Y : Vec3, χ_W Y • v_φ Y A) =
        ∫ Y : Vec3, ((χ_W Y * Y.ofLp μ) • v_φ Y A - c • (χ_W Y • v_φ Y A)) := by
      rw [← integral_smul, ← integral_sub (hint1_all A) hsm]
    rw [hsub]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    rw [smul_smul, ← sub_smul]; congr 1; dsimp only [c, W_fn]; ring
  have hXc_fd : ∀ A : E_R, HasFDerivAt Xc_μ (innerSL ℝ (grad_μ A)) A := fun A => by
    have hr_pos : 0 < liftedDenom a_c (W_fn A) := liftedDenom_pos hac (hW_nn A)
    have hinv_d : HasDerivAt (fun t : ℝ => (liftedDenom a_c t)⁻¹)
        (-(deriv (liftedDenom a_c) (W_fn A)) / (liftedDenom a_c (W_fn A)) ^ 2) (W_fn A) := by
      have h1 := (hasDerivAt_liftedDenom hac (W_fn A)).inv hr_pos.ne'
      rwa [deriv_liftedDenom_eq hac (W_fn A)]
    have hcomp : HasFDerivAt (fun B' => (liftedDenom a_c (W_fn B'))⁻¹)
        ((-(deriv (liftedDenom a_c) (W_fn A)) / (liftedDenom a_c (W_fn A)) ^ 2) •
          innerSL ℝ (∫ Y : Vec3, χ_W Y • v_φ Y A)) A :=
      hinv_d.comp_hasFDerivAt A (hW_fd A)
    have hprod := hcomp.mul (hN_fd A)
    have hfn : Xc_μ = fun B' => (liftedDenom a_c (W_fn B'))⁻¹ * N_fn B' := funext hXc_eq
    rw [hfn]
    convert hprod using 1
    rw [hgrad_split_all A, smul_sub, smul_smul, hXc_eq A]
    ext u
    simp only [innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      add_apply, smul_apply, smul_eq_mul]
    field_simp [hr_pos.ne']; ring
  have hgrad_cont : Continuous grad_μ := by
    have hW_cont : Continuous W_fn :=
      continuous_iff_continuousAt.2 fun A => (hW_fd A).continuousAt
    have hXc_cont : Continuous Xc_μ :=
      continuous_iff_continuousAt.2 fun A => (hXc_fd A).continuousAt
    have hden_cont : Continuous (fun A => (liftedDenom a_c (W_fn A))⁻¹) :=
      (((liftedDenomUnit_contDiff (n := 1)).continuous.comp (hW_cont.div_const a_c)).const_mul a_c).inv₀
        (fun A => (liftedDenom_pos hac (hW_nn A)).ne')
    have hderiv_cont : Continuous (fun A => deriv (liftedDenom a_c) (W_fn A)) := by
      have heq : (fun A => deriv (liftedDenom a_c) (W_fn A)) = fun A => liftedSlope (W_fn A / a_c) :=
        funext fun A => deriv_liftedDenom_eq hac (W_fn A)
      rw [heq]; exact liftedSlope_continuous.comp (hW_cont.div_const a_c)
    rw [funext hgrad_split_all]
    exact hden_cont.smul (hint1_cont.sub ((hderiv_cont.mul hXc_cont).smul hint2_cont))
  have hc1 : ContDiff ℝ 1 Xc_μ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun A => (hXc_fd A).differentiableAt, ?_⟩
    have heq : fderiv ℝ Xc_μ = fun A => innerSL ℝ (grad_μ A) := funext fun A => (hXc_fd A).fderiv
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E_R).continuous.comp hgrad_cont
  have hriesz : ∀ A, rieszGrad Xc_μ A = grad_μ A := fun A => rieszGrad_eq_of_hasFDerivAt (hXc_fd A)
  refine ⟨hc1, hXc_bd, hriesz, fun A => ?_⟩
  rw [← norm_rieszGrad, hriesz A]
  dsimp only [grad_μ]
  have hr_ge : a_c ≤ liftedDenom a_c (W_fn A) := a_le_liftedDenom hac (hW_nn A)
  have hr_pos : 0 < liftedDenom a_c (W_fn A) := liftedDenom_pos hac (hW_nn A)
  have hr'_01 := deriv_liftedDenom_mem_Icc hac (W_fn A)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
    hint_eq_B _ (fun Y hY => by rw [hnotB Y hY, zero_mul, zero_smul])]
  have hint_norm : ‖∫ Y in B,
      (χ_W Y * (Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A)) • v_φ Y A‖ ≤
      2 * r_W * M_χ * M_v * volume.real B := by
    calc ‖∫ Y in B, (χ_W Y * (Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A)) • v_φ Y A‖
        ≤ ∫ Y in B, ‖(χ_W Y * (Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A)) • v_φ Y A‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _Y in B, (2 * r_W * M_χ * M_v) := by
          refine setIntegral_mono_on ?_
            ((continuousOn_const (c := 2 * r_W * M_χ * M_v)).integrableOn_compact hB_comp) hB_meas fun Y hY => ?_
          · exact (((hχ_cont.mul ((vec3CoordCLM μ).continuous.sub continuous_const)).smul
              (hv_cont_Y A)).norm).continuousOn.integrableOn_compact hB_comp
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn Y)]
            have hdiff : |Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A| ≤ 2 * r_W := by
              calc |Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A|
                  ≤ |Y.ofLp μ| + |deriv (liftedDenom a_c) (W_fn A) * Xc_μ A| := abs_sub _ _
                _ = |Y.ofLp μ| + deriv (liftedDenom a_c) (W_fn A) * |Xc_μ A| := by
                      rw [abs_mul, abs_of_nonneg hr'_01.1]
                _ ≤ r_W + 1 * r_W := by nlinarith [hcoord_le Y hY, hXc_bd A, abs_nonneg (Xc_μ A)]
                _ = 2 * r_W := by ring
            have h1 : χ_W Y * |Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A| ≤ M_χ * (2 * r_W) :=
              mul_le_mul (hχ_le Y) hdiff (abs_nonneg _) hMχ
            have h2 := mul_le_mul h1 (hv_bd Y A) (norm_nonneg _) (mul_nonneg hMχ (by positivity))
            linarith
      _ = 2 * r_W * M_χ * M_v * volume.real B := by rw [setIntegral_const, smul_eq_mul]; ring
  calc (liftedDenom a_c (W_fn A))⁻¹ *
        ‖∫ Y in B, (χ_W Y * (Y.ofLp μ - deriv (liftedDenom a_c) (W_fn A) * Xc_μ A)) • v_φ Y A‖
      ≤ a_c⁻¹ * (2 * r_W * M_χ * M_v * volume.real B) :=
        mul_le_mul (inv_anti₀ hac hr_ge) hint_norm (norm_nonneg _) (inv_nonneg.2 hac.le)
    _ = 2 * r_W * M_χ * M_v * volume.real B / a_c := by ring

/-- **Concrete `ContDiff ℝ 1` and exact Fréchet gradient for each coordinate of `coreLocator` (`X_c`)**:
for any compactly-supported continuous cutoff `χ_W` (on `closedBall 0 r_W`) and any `C¹` uniformly
bounded field density `φM(Y; A)` with jointly continuous uniformly bounded gradient `v_φ(Y; A)`,
each coordinate `A ↦ (coreLocator χ_W φM a_c A) μ` is bounded by `r_W`, `ContDiff ℝ 1`, and has
exact Riesz gradient
`(r_{a_c}(W_ms))⁻¹ • ∫ Y, (χ_W Y * (Y μ - r'_{a_c}(W_ms) * X_c(A) μ)) • v_φ Y A`. -/
theorem contDiff1_coreLocator_coord
    {χ_W : Vec3 → ℝ} {φM : Vec3 → RealFieldL2 → ℝ} {v_φ : Vec3 → RealFieldL2 → RealFieldL2}
    {r_W a_c M_χ M_v : ℝ}
    (hrW : 0 < r_W) (hac : 0 < a_c) (hMχ : 0 ≤ M_χ) (hMv : 0 ≤ M_v)
    (hχ_cont : Continuous χ_W)
    (hχ_nn : ∀ Y, 0 ≤ χ_W Y)
    (hχ_le : ∀ Y, χ_W Y ≤ M_χ)
    (hχ_supp : ∀ Y, r_W < ‖Y‖ → χ_W Y = 0)
    (hφ_nn : ∀ Y A, 0 ≤ φM Y A)
    (hφ_cont : ∀ A, Continuous (fun Y => φM Y A))
    (hφ_fd : ∀ Y A, HasFDerivAt (fun B => φM Y B) (innerSL ℝ (v_φ Y A)) A)
    (hv_cont_Y : ∀ A, Continuous (fun Y => v_φ Y A))
    (hv_cont_A : ∀ Y, Continuous (fun A => v_φ Y A))
    (hv_bd : ∀ Y A, ‖v_φ Y A‖ ≤ M_v)
    (μ : Fin 3) :
    let Xc_μ : RealFieldL2 → ℝ := fun A => (coreLocator χ_W φM a_c A) μ
    let grad_μ : RealFieldL2 → RealFieldL2 := fun A =>
      (liftedDenom a_c (coreLocatorMass χ_W φM A))⁻¹ •
        ∫ Y : Vec3, (χ_W Y * (Y μ - deriv (liftedDenom a_c) (coreLocatorMass χ_W φM A) * Xc_μ A)) • v_φ Y A
    ContDiff ℝ 1 Xc_μ ∧
    (∀ A : RealFieldL2, |Xc_μ A| ≤ r_W) ∧
    (∀ A : RealFieldL2, rieszGrad Xc_μ A = grad_μ A) ∧
    (∀ A : RealFieldL2, ‖fderiv ℝ Xc_μ A‖ ≤
      (2 * r_W * M_χ * M_v * volume.real (Metric.closedBall (0 : Vec3) r_W)) / a_c) :=
  contDiff1_lifted_ratio_coord hrW hac hMχ hMv hχ_cont hχ_nn hχ_le hχ_supp
    hφ_nn hφ_cont hφ_fd hv_cont_Y hv_cont_A hv_bd μ

end ConcreteFieldEstimators

/-! ### 4. 3D Fubini + 1D FTC Hard-Ball Shift Derivative & Concrete `InClassC` Integral Soft-Min -/

section HardBallShiftAndSoftMin

/-- Two-dimensional real Euclidean space `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Coordinate insertion `(t, y) ↦ x` placing `t` at index `j : Fin 3` and `y : Vec2` in the
remaining two coordinates. -/
def insertCoord (j : Fin 3) (p : ℝ × Vec2) : Vec3 :=
  WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) p.1 p.2.ofLp)

/-- Coordinate splitting `x ↦ (x_j, x_{\neq j})` inverse to `insertCoord j`. -/
def splitCoord (j : Fin 3) (x : Vec3) : ℝ × Vec2 :=
  (x.ofLp j, WithLp.toLp 2 (j.removeNth x.ofLp))

lemma splitCoord_insertCoord (j : Fin 3) (p : ℝ × Vec2) :
    splitCoord j (insertCoord j p) = p := by
  ext
  · simp [splitCoord, insertCoord]
  · simp [splitCoord, insertCoord]

lemma insertCoord_splitCoord (j : Fin 3) (x : Vec3) :
    insertCoord j (splitCoord j x) = x := by
  apply PiLp.ext; intro i
  change j.insertNth (α := fun _ => ℝ) (x.ofLp j) (j.removeNth x.ofLp) i = x.ofLp i
  exact congrFun (Fin.insertNth_self_removeNth j x.ofLp) i

/-- Measurable equivalence `Vec3 ≃ᵐ ℝ × Vec2` preserving Lebesgue measure. -/
def splitCoordMeasEquiv (j : Fin 3) : Vec3 ≃ᵐ ℝ × Vec2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma splitCoordMeasEquiv_apply (j : Fin 3) (x : Vec3) :
    splitCoordMeasEquiv j x = splitCoord j x := rfl

lemma splitCoordMeasEquiv_symm_apply (j : Fin 3) (p : ℝ × Vec2) :
    (splitCoordMeasEquiv j).symm p = insertCoord j p := rfl

lemma volume_preserving_splitCoord (j : Fin 3) :
    MeasurePreserving (splitCoordMeasEquiv j) volume volume := by
  unfold splitCoordMeasEquiv
  refine ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))).comp ?_
  exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

lemma volume_preserving_insertCoord (j : Fin 3) :
    MeasurePreserving (insertCoord j) volume volume :=
  (volume_preserving_splitCoord j).symm (splitCoordMeasEquiv j)

lemma norm_sq_insertCoord (j : Fin 3) (t : ℝ) (y : Vec2) :
    ‖insertCoord j (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ i : Fin 3, ‖(insertCoord j (t, y)).ofLp i‖ ^ 2 =
      ‖t‖ ^ 2 + ∑ i : Fin 2, ‖y.ofLp i‖ ^ 2 := by
    rw [Fin.sum_univ_succAbove (fun i : Fin 3 => ‖(insertCoord j (t, y)).ofLp i‖ ^ 2) j]
    simp [insertCoord]
  rw [h1, Real.norm_eq_abs, sq_abs]

lemma insertCoord_sub_single (j : Fin 3) (t s : ℝ) (y : Vec2) :
    insertCoord j (t, y) - s • EuclideanSpace.single j (1 : ℝ) = insertCoord j (t - s, y) := by
  apply PiLp.ext; intro i
  change j.insertNth (α := fun _ => ℝ) t y.ofLp i -
      s * (PiLp.single (β := fun _ : Fin 3 => ℝ) 2 j (1 : ℝ)).ofLp i =
    j.insertNth (α := fun _ => ℝ) (t - s) y.ofLp i
  by_cases hi : i = j
  · subst hi; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Fin.succAbove_ne j k]

lemma continuous_insertCoord (j : Fin 3) : Continuous (insertCoord j) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  by_cases hi : i = j
  · subst hi
    simpa only [Fin.insertNth_apply_same] using (continuous_fst : Continuous (fun p : ℝ × Vec2 => p.1))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [Fin.insertNth_apply_succAbove, Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) k).continuous.comp
        (continuous_snd : Continuous (fun p : ℝ × Vec2 => p.2))

lemma dist_insertCoord_le (j : Fin 3) (t₁ t₂ : ℝ) (y : Vec2) :
    ‖insertCoord j (t₁, y) - insertCoord j (t₂, y)‖ = |t₁ - t₂| := by
  have hsub : insertCoord j (t₁, y) - insertCoord j (t₂, y) = insertCoord j (t₁ - t₂, 0) := by
    apply PiLp.ext; intro i
    change j.insertNth (α := fun _ => ℝ) t₁ y.ofLp i - j.insertNth (α := fun _ => ℝ) t₂ y.ofLp i =
      j.insertNth (α := fun _ => ℝ) (t₁ - t₂) (0 : Vec2).ofLp i
    by_cases hi : i = j
    · subst hi; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi; simp
  rw [hsub]
  have hsq : ‖insertCoord j (t₁ - t₂, (0 : Vec2))‖ ^ 2 = (t₁ - t₂) ^ 2 := by
    rw [norm_sq_insertCoord, norm_zero, zero_pow two_ne_zero, add_zero]
  nlinarith [sq_abs (t₁ - t₂), norm_nonneg (insertCoord j (t₁ - t₂, (0 : Vec2))), abs_nonneg (t₁ - t₂)]

/-- Exact 2D disk area `volume.real (closedBall (0 : Vec2) R) = π R²` for `R ≥ 0`. -/
lemma volume_real_closedBall_vec2 {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.closedBall (0 : Vec2) R) = Real.pi * R ^ 2 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Reusable 3D Fubini Slicing of Any Shifted Closed Ball**:
`∫ x in closedBall (s • e_j) R, u x = ∫ y in closedBall (0 : Vec2) R, ∫ t in (-a(y) + s)..(a(y) + s), u (insertCoord j (t, y))`. -/
theorem setIntegral_closedBall_eq_fubini_insertCoord {R : ℝ} (hR : 0 < R) (j : Fin 3) (s : ℝ)
    {u : Vec3 → ℝ} (hu : Continuous u) :
    ∫ x in Metric.closedBall (s • EuclideanSpace.single j (1 : ℝ)) R, u x =
      ∫ y in Metric.closedBall (0 : Vec2) R,
        ∫ t in (-Real.sqrt (R ^ 2 - ‖y‖ ^ 2) + s)..(Real.sqrt (R ^ 2 - ‖y‖ ^ 2) + s),
          u (insertCoord j (t, y)) := by
  set B_s : Set Vec3 := Metric.closedBall (s • EuclideanSpace.single j (1 : ℝ)) R
  set D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
  let a : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
  have hB_s_meas : MeasurableSet B_s := measurableSet_closedBall
  have hB_s_comp : IsCompact B_s := isCompact_closedBall _ R
  have hint_B : Integrable (B_s.indicator u) volume :=
    (hu.continuousOn.integrableOn_compact hB_s_comp).integrable_indicator hB_s_meas
  have hmp := volume_preserving_insertCoord j
  have hemb : MeasurableEmbedding (insertCoord j) := (splitCoordMeasEquiv j).symm.measurableEmbedding
  have hpull : ∫ x in B_s, u x = ∫ p : ℝ × Vec2, B_s.indicator u (insertCoord j p) ∂(volume.prod volume) := by
    rw [← integral_indicator hB_s_meas, ← Measure.volume_eq_prod]
    exact (hmp.integral_comp hemb (B_s.indicator u)).symm
  have hint_prod : Integrable (fun p : ℝ × Vec2 => B_s.indicator u (insertCoord j p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb hemb).2 hint_B
  rw [hpull, MeasureTheory.integral_prod_symm _ hint_prod]
  have houter : ∀ y : Vec2,
      (∫ t : ℝ, B_s.indicator u (insertCoord j (t, y))) =
        D_R.indicator (fun y => ∫ t in (-a y + s)..(a y + s), u (insertCoord j (t, y))) y := fun y => by
    by_cases hy : y ∈ D_R
    · rw [Set.indicator_of_mem hy]
      have hyR : ‖y‖ ≤ R := by simpa [D_R, Metric.mem_closedBall, dist_zero_right] using hy
      have ha_nn : 0 ≤ a y := Real.sqrt_nonneg _
      have hmem_iff : ∀ t : ℝ, insertCoord j (t, y) ∈ B_s ↔ t ∈ Set.Icc (-a y + s) (a y + s) := fun t => by
        simp only [B_s, Metric.mem_closedBall, dist_eq_norm, Set.mem_Icc]
        rw [insertCoord_sub_single]
        have hsq : ‖insertCoord j (t - s, y)‖ ≤ R ↔ (t - s) ^ 2 + ‖y‖ ^ 2 ≤ R ^ 2 := by
          rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_insertCoord]
        rw [hsq]
        have ha2 : a y ^ 2 = R ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
        constructor
        · intro h
          have habs : |t - s| ≤ a y := by
            rw [← sq_le_sq₀ (abs_nonneg _) ha_nn, sq_abs]; linarith
          have hlr := abs_le.1 habs; constructor <;> linarith
        · intro ⟨h1, h2⟩
          have habs : |t - s| ≤ a y := abs_le.2 ⟨by linarith, by linarith⟩
          have hts : (t - s) ^ 2 ≤ a y ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          linarith
      have hind_eq : (fun t : ℝ => B_s.indicator u (insertCoord j (t, y))) =
          (Set.Icc (-a y + s) (a y + s)).indicator (fun t => u (insertCoord j (t, y))) := by
        ext t; by_cases ht : insertCoord j (t, y) ∈ B_s
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hmem_iff t).1 ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt (hmem_iff t).2 ht)]
      rw [hind_eq, integral_indicator measurableSet_Icc,
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    · rw [Set.indicator_of_notMem hy]
      have hyR : R < ‖y‖ := by simpa [D_R, Metric.mem_closedBall, dist_zero_right] using hy
      have hzero : ∀ t : ℝ, B_s.indicator u (insertCoord j (t, y)) = 0 := fun t => by
        apply Set.indicator_of_notMem
        simp only [B_s, Metric.mem_closedBall, dist_eq_norm, not_le]
        rw [insertCoord_sub_single]
        have hsq : R ^ 2 < ‖insertCoord j (t - s, y)‖ ^ 2 := by
          rw [norm_sq_insertCoord]; nlinarith [sq_nonneg (t - s), norm_nonneg y]
        nlinarith [norm_nonneg (insertCoord j (t - s, y))]
      simp [hzero]
  simp_rw [houter]
  rw [integral_indicator measurableSet_closedBall]

/-- Reusable continuity of slice integrals `y ↦ ∫ t in (-a y + s)..(a y + s), f (t, y)`. -/
lemma continuous_slice_intervalIntegral {a : Vec2 → ℝ} (ha : Continuous a) (s : ℝ)
    {f : ℝ × Vec2 → ℝ} (hf : Continuous f) :
    Continuous (fun y : Vec2 => ∫ t in (-a y + s)..(a y + s), f (t, y)) := by
  have hchg : (fun y : Vec2 => ∫ t in (-a y + s)..(a y + s), f (t, y)) =
      fun y => (2 * a y) * ∫ θ in (0 : ℝ)..1, f (-a y + s + θ * (2 * a y), y) := funext fun y => by
    by_cases hay : a y = 0
    · simp [hay]
    · have hne : 2 * a y ≠ 0 := mul_ne_zero two_ne_zero hay
      have hsub := intervalIntegral.integral_comp_mul_add (f := fun t => f (t, y))
        (a := (0 : ℝ)) (b := 1) (c := 2 * a y) (d := -a y + s) hne
      have heq1 : (2 * a y) * 0 + (-a y + s) = -a y + s := by ring
      have heq2 : (2 * a y) * 1 + (-a y + s) = a y + s := by ring
      rw [heq1, heq2] at hsub
      have hsub' := congrArg (fun z => (2 * a y) * z) hsub
      dsimp only [smul_eq_mul] at hsub'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hsub'
      rw [← hsub']; congr 1
      refine intervalIntegral.integral_congr fun θ _ => by congr 2; ring
  rw [hchg]
  refine (continuous_const.mul ha).mul (continuous_iff_continuousAt.2 fun y₀ => ?_)
  have hK_comp : IsCompact ((Metric.closedBall y₀ 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall y₀ 1).prod isCompact_Icc
  have hmap_cont : Continuous (fun p : Vec2 × ℝ => f (-a p.1 + s + p.2 * (2 * a p.1), p.1)) :=
    hf.comp ((((ha.comp continuous_fst).neg.add continuous_const).add
      (continuous_snd.mul (continuous_const.mul (ha.comp continuous_fst)))).prodMk continuous_fst)
  obtain ⟨C_loc, hC_loc⟩ := hK_comp.exists_bound_of_continuousOn hmap_cont.continuousOn
  have hcont_Ioc : ContinuousAt (fun y : Vec2 =>
      ∫ θ in Set.Ioc (0 : ℝ) 1, f (-a y + s + θ * (2 * a y), y)) y₀ := by
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (bound := fun _ => C_loc) ?_ ?_
      (((continuousOn_const (c := C_loc)).integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self) ?_
    · exact Eventually.of_forall fun y =>
        (hmap_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun θ hθ => hC_loc (y, θ) ⟨hy, Set.Ioc_subset_Icc_self hθ⟩
    · exact ae_of_all _ fun θ =>
        (hmap_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hcont_Ioc

/-- Reusable 1D FTC for a shifting interval `r ↦ ∫ t in (-a + r)..(a + r), g t`. -/
lemma hasDerivAt_shift_intervalIntegral {g : ℝ → ℝ} (hg : Continuous g) (a s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ t in (-a + r)..(a + r), g t) (g (a + s) - g (-a + s)) s := by
  have h1 : HasDerivAt (fun r : ℝ => ∫ t in (0 : ℝ)..(a + r), g t) (g (a + s)) s := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := a + s)
      (hg.intervalIntegrable 0 (a + s))
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hlin : HasDerivAt (fun r : ℝ => a + r) 1 s := (hasDerivAt_id s).const_add a
    have hc := HasDerivAt.comp s hftc hlin
    rw [mul_one] at hc; exact hc
  have h2 : HasDerivAt (fun r : ℝ => ∫ t in (0 : ℝ)..(-a + r), g t) (g (-a + s)) s := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := -a + s)
      (hg.intervalIntegrable 0 (-a + s))
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hlin : HasDerivAt (fun r : ℝ => -a + r) 1 s := (hasDerivAt_id s).const_add (-a)
    have hc := HasDerivAt.comp s hftc hlin
    rw [mul_one] at hc; exact hc
  have hsplit : (fun r : ℝ => ∫ t in (-a + r)..(a + r), g t) =
      fun r => (∫ t in (0 : ℝ)..(a + r), g t) - (∫ t in (0 : ℝ)..(-a + r), g t) := funext fun r => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-a + r) 0) (hg.intervalIntegrable (μ := volume) 0 (a + r))
    rw [intervalIntegral.integral_symm 0 (-a + r)] at hadd
    linarith
  rw [hsplit]
  exact h1.sub h2

/-- **3D Fubini + 1D FTC Hard-Ball Shift Derivative (`sec6_shell.tex:37` & `lem:edge` Step 2)**:
for ANY `R > 0`, `j : Fin 3`, and globally `L_u`-Lipschitz function `u : Vec3 → ℝ`:
1. The shifted-ball integral `F(s) = ∫ x in closedBall (s • e_j) R, u x` has exact derivative
   `F'(s) = ∫ y in closedBall (0 : Vec2) R, (u(insertCoord j (a(y) + s, y)) - u(insertCoord j (-a(y) + s, y)))`
   where `a(y) = √(R² - ‖y‖²)`;
2. `F'` is uniformly Lipschitz: `|F'(s) - F'(0)| ≤ (2 π R² L_u) |s|` for all `s ∈ ℝ`;
3. If `0 ≤ u x ≤ M_bdry` on `Metric.sphere (0 : Vec3) R`, then `|F'(0)| ≤ π R² M_bdry`
   (yielding `|F'(0)| / (β' |B|) ≤ (3 / (4 β' R)) M_bdry`). -/
theorem hasDerivAt_setIntegral_closedBall_shift {R L_u : ℝ} (hR : 0 < R) (hLu : 0 ≤ L_u)
    (j : Fin 3) {u : Vec3 → ℝ}
    (hu_lip : ∀ x x' : Vec3, |u x - u x'| ≤ L_u * ‖x - x'‖) :
    let e_j : Vec3 := EuclideanSpace.single j (1 : ℝ)
    let D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
    let a : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
    let F : ℝ → ℝ := fun s => ∫ x in Metric.closedBall (s • e_j) R, u x
    let F' : ℝ → ℝ := fun s =>
      ∫ y in D_R, (u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y)))
    (∀ s : ℝ, HasDerivAt F (F' s) s) ∧
    (∀ s : ℝ, |F' s - F' 0| ≤ (2 * Real.pi * R ^ 2 * L_u) * |s|) ∧
    (∀ {M_bdry : ℝ}, 0 ≤ M_bdry →
      (∀ x ∈ Metric.sphere (0 : Vec3) R, 0 ≤ u x ∧ u x ≤ M_bdry) →
      |F' 0| ≤ Real.pi * R ^ 2 * M_bdry) := by
  intro e_j D_R a F F'
  have hu_cont : Continuous u := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L_u + 1), by positivity, fun x' hx' => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx'
    calc |u x' - u x| ≤ L_u * ‖x' - x‖ := hu_lip x' x
      _ ≤ (L_u + 1) * ‖x' - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_u + 1) * (ε / (L_u + 1)) := mul_lt_mul_of_pos_left hx' (by positivity)
      _ = ε := by field_simp [show (L_u + 1 : ℝ) ≠ 0 by positivity]
  have hD_meas : MeasurableSet D_R := measurableSet_closedBall
  have hD_comp : IsCompact D_R := isCompact_closedBall (0 : Vec2) R
  have ha_cont : Continuous a :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have hF_fubini : ∀ s : ℝ,
      F s = ∫ y in D_R, ∫ t in (-a y + s)..(a y + s), u (insertCoord j (t, y)) :=
    fun s => setIntegral_closedBall_eq_fubini_insertCoord hR j s hu_cont
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s => by
    have hcont_F' : ∀ r : ℝ, Continuous (fun y : Vec2 =>
        u (insertCoord j (a y + r, y)) - u (insertCoord j (-a y + r, y))) := fun r =>
      (hu_cont.comp ((continuous_insertCoord j).comp ((ha_cont.add continuous_const).prodMk continuous_id))).sub
        (hu_cont.comp ((continuous_insertCoord j).comp ((ha_cont.neg.add continuous_const).prodMk continuous_id)))
    have hcont_slice : ∀ r : ℝ, Continuous (fun y : Vec2 =>
        ∫ t in (-a y + r)..(a y + r), u (insertCoord j (t, y))) := fun r =>
      continuous_slice_intervalIntegral ha_cont r (hu_cont.comp (continuous_insertCoord j))
    have hbd_deriv : ∀ y ∈ D_R, ∀ r ∈ Metric.ball s 1,
        ‖u (insertCoord j (a y + r, y)) - u (insertCoord j (-a y + r, y))‖ ≤
          L_u * (2 * R) := fun y _ r _ => by
      rw [Real.norm_eq_abs]
      have h1 := hu_lip (insertCoord j (a y + r, y)) (insertCoord j (-a y + r, y))
      rw [dist_insertCoord_le] at h1
      have ha_le : a y ≤ R := by
        calc a y = Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := rfl
          _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
          _ = R := Real.sqrt_sq hR.le
      have habs : |(a y + r) - (-a y + r)| ≤ 2 * R := by
        rw [show (a y + r) - (-a y + r) = 2 * a y by ring, abs_of_nonneg (by positivity)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left habs hLu)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D_R)
      (F := fun r y => ∫ t in (-a y + r)..(a y + r), u (insertCoord j (t, y)))
      (F' := fun r y => u (insertCoord j (a y + r, y)) - u (insertCoord j (-a y + r, y)))
      (bound := fun _ => L_u * (2 * R))
      (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun r => (hcont_slice r).aestronglyMeasurable)
      ((hcont_slice s).continuousOn.integrableOn_compact hD_comp)
      (hcont_F' s).aestronglyMeasurable
      (by rw [ae_restrict_iff' hD_meas]; exact ae_of_all _ hbd_deriv)
      ((continuousOn_const (c := L_u * (2 * R))).integrableOn_compact hD_comp)
      (ae_of_all _ fun y r _ =>
        hasDerivAt_shift_intervalIntegral (hu_cont.comp ((continuous_insertCoord j).comp
          (continuous_id.prodMk continuous_const))) (a y) r)
    rw [funext hF_fubini]
    exact hres.2
  have hcont_r : ∀ r : ℝ, IntegrableOn (fun y : Vec2 =>
      u (insertCoord j (a y + r, y)) - u (insertCoord j (-a y + r, y))) D_R volume := fun r =>
    ((hu_cont.comp ((continuous_insertCoord j).comp ((ha_cont.add continuous_const).prodMk continuous_id))).sub
      (hu_cont.comp ((continuous_insertCoord j).comp ((ha_cont.neg.add continuous_const).prodMk continuous_id)))).continuousOn.integrableOn_compact hD_comp
  have hF'_lip : ∀ s : ℝ, |F' s - F' 0| ≤ (2 * Real.pi * R ^ 2 * L_u) * |s| := fun s => by
    dsimp only [F']
    rw [← integral_sub (hcont_r s) (hcont_r 0)]
    have h1 : |∫ y in D_R, ((u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y))) -
          (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y))))| ≤
        ∫ y in D_R, ‖(u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y))) -
          (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y)))‖ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h2 : ∫ y in D_R, ‖(u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y))) -
          (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y)))‖ ≤
        ∫ _y in D_R, (2 * L_u * |s|) := by
      refine setIntegral_mono_on ((hcont_r s).sub (hcont_r 0)).norm
        ((continuousOn_const (c := 2 * L_u * |s|)).integrableOn_compact hD_comp) hD_meas fun y _ => ?_
      rw [Real.norm_eq_abs]
      have h1' := hu_lip (insertCoord j (a y + s, y)) (insertCoord j (a y + 0, y))
      have h2' := hu_lip (insertCoord j (-a y + s, y)) (insertCoord j (-a y + 0, y))
      rw [dist_insertCoord_le, show a y + s - (a y + 0) = s by ring] at h1'
      rw [dist_insertCoord_le, show -a y + s - (-a y + 0) = s by ring] at h2'
      have htri : |(u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y))) -
          (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y)))| ≤
          |u (insertCoord j (a y + s, y)) - u (insertCoord j (a y + 0, y))| +
          |u (insertCoord j (-a y + s, y)) - u (insertCoord j (-a y + 0, y))| := by
        have heq : (u (insertCoord j (a y + s, y)) - u (insertCoord j (-a y + s, y))) -
            (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y))) =
            (u (insertCoord j (a y + s, y)) - u (insertCoord j (a y + 0, y))) -
            (u (insertCoord j (-a y + s, y)) - u (insertCoord j (-a y + 0, y))) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_vec2 hR.le] at h2
    linarith
  refine ⟨hF_deriv, hF'_lip, fun {M_bdry} _ hbdry => ?_⟩
  dsimp only [F']
  have h1 : |∫ y in D_R, (u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y)))| ≤
      ∫ y in D_R, ‖u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y))‖ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have h2 : ∫ y in D_R, ‖u (insertCoord j (a y + 0, y)) - u (insertCoord j (-a y + 0, y))‖ ≤
      ∫ _y in D_R, M_bdry := by
    refine setIntegral_mono_on (hcont_r 0).norm
      ((continuousOn_const (c := M_bdry)).integrableOn_compact hD_comp) hD_meas fun y hy => ?_
    rw [Real.norm_eq_abs, add_zero, add_zero]
    have hyR : ‖y‖ ≤ R := by simpa [D_R, Metric.mem_closedBall, dist_zero_right] using hy
    have hsph_pos : insertCoord j (a y, y) ∈ Metric.sphere (0 : Vec3) R := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖insertCoord j (a y, y)‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_insertCoord, Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
      nlinarith [norm_nonneg (insertCoord j (a y, y))]
    have hsph_neg : insertCoord j (-a y, y) ∈ Metric.sphere (0 : Vec3) R := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖insertCoord j (-a y, y)‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_insertCoord, neg_sq, Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
      nlinarith [norm_nonneg (insertCoord j (-a y, y))]
    have h1' := hbdry _ hsph_pos
    have h2' := hbdry _ hsph_neg
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_vec2 hR.le] at h2
  exact h1.trans h2

/-- **Concrete `ContDiff ℝ 1` and exact Gibbs-average Fréchet gradient for `integralSoftMin`**:
for any bounded `h : Vec3 → RealFieldL2 → ℝ` (`0 ≤ h Z A ≤ H_max`) that is `C¹` in `A` with
jointly continuous, uniformly bounded gradient `v_h(Z; A)` (`‖v_h Z A‖ ≤ M_v`), the integral
soft-minimum `G̃(A) = -(1/β') log(|B|⁻¹ ∫_B e^{-β' h(Z; A)} dZ)` is bounded in `[0, H_max]`,
`ContDiff ℝ 1`, and has exact Riesz gradient equal to the Gibbs average
`∫ Z in B, p(Z; A) • v_h(Z; A)` (norm `≤ M_v`, completely independent of `β'`!). -/
theorem integralSoftMin_contDiff1 {E_R : Type*}
    [NormedAddCommGroup E_R] [InnerProductSpace ℝ E_R] [CompleteSpace E_R]
    {R β' H_max M_v : ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hMv_nn : 0 ≤ M_v)
    {h : Vec3 → E_R → ℝ} {v_h : Vec3 → E_R → E_R}
    (hh_range : ∀ Z A, 0 ≤ h Z A ∧ h Z A ≤ H_max)
    (hh_cont_Z : ∀ A, ContinuousOn (fun Z => h Z A) (Metric.closedBall (0 : Vec3) R))
    (hh_fd : ∀ Z A, HasFDerivAt (fun B' => h Z B') (innerSL ℝ (v_h Z A)) A)
    (hv_cont_Z : ∀ A, ContinuousOn (fun Z => v_h Z A) (Metric.closedBall (0 : Vec3) R))
    (hv_cont_A : ∀ Z, Continuous (fun A => v_h Z A))
    (hv_bd : ∀ Z A, ‖v_h Z A‖ ≤ M_v) :
    let B : Set Vec3 := Metric.closedBall (0 : Vec3) R
    let G_fn : E_R → ℝ := fun A => integralSoftMin R β' (fun Z => h Z A)
    let Z_fn : E_R → ℝ := fun A => ∫ Z in B, Real.exp (-β' * h Z A)
    let gibbsGrad : E_R → E_R := fun A =>
      (Z_fn A)⁻¹ • ∫ Z in B, Real.exp (-β' * h Z A) • v_h Z A
    ContDiff ℝ 1 G_fn ∧
    (∀ A : E_R, 0 ≤ G_fn A ∧ G_fn A ≤ H_max) ∧
    (∀ A : E_R, rieszGrad G_fn A = gibbsGrad A) ∧
    (∀ A : E_R, ‖fderiv ℝ G_fn A‖ ≤ M_v) := by
  intro B G_fn Z_fn gibbsGrad
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec3) R
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hZ_lo : ∀ A : E_R, volume.real B * Real.exp (-β' * H_max) ≤ Z_fn A := fun A => by
    have hexp_int : IntegrableOn (fun Z => Real.exp (-β' * h Z A)) B volume :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).integrableOn_compact hB_comp
    have hle := setIntegral_mono_on
      ((continuousOn_const (c := Real.exp (-β' * H_max))).integrableOn_compact hB_comp)
      hexp_int hB_meas fun Z _ => Real.exp_le_exp.2 (by nlinarith [(hh_range Z A).2])
    rwa [setIntegral_const, smul_eq_mul] at hle
  have hZ_pos : ∀ A : E_R, 0 < Z_fn A := fun A =>
    lt_of_lt_of_le (mul_pos hB_pos (Real.exp_pos _)) (hZ_lo A)
  have hG_range : ∀ A : E_R, 0 ≤ G_fn A ∧ G_fn A ≤ H_max := fun A => by
    constructor
    · exact integralSoftMin_ge_min hR hβ (hh_cont_Z A) (fun Z _ => (hh_range Z A).1)
    · have havg : Real.exp (-β' * H_max) ≤ (volume.real B)⁻¹ * Z_fn A := by
        have h1 := mul_le_mul_of_nonneg_left (hZ_lo A) (inv_nonneg.2 hB_pos.le)
        rwa [inv_mul_cancel_left₀ hB_pos.ne'] at h1
      have hlog : -β' * H_max ≤ Real.log ((volume.real B)⁻¹ * Z_fn A) := by
        calc -β' * H_max = Real.log (Real.exp (-β' * H_max)) := (Real.log_exp _).symm
          _ ≤ Real.log ((volume.real B)⁻¹ * Z_fn A) := Real.log_le_log (Real.exp_pos _) havg
      unfold G_fn integralSoftMin
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hβ.le)
      have hcancel : (1 / β') * (-β' * H_max) = -H_max := by field_simp [hβ.ne']
      rw [one_div] at hcancel ⊢
      linarith
  have hZ_fd : ∀ A : E_R,
      HasFDerivAt Z_fn (innerSL ℝ ((-β') • ∫ Z in B, Real.exp (-β' * h Z A) • v_h Z A)) A := fun A => by
    have hfd_B := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict B)
      (F := fun B' Z => Real.exp (-β' * h Z B'))
      (F' := fun B' Z => (-β' * Real.exp (-β' * h Z B')) • innerSL ℝ (v_h Z B'))
      (bound := fun _ => β' * M_v)
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun B' =>
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z B'))).aestronglyMeasurable hB_meas)
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).integrableOn_compact hB_comp)
      ((((continuousOn_const (c := -β')).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A)))).smul
        ((InnerProductSpace.toDual ℝ E_R).continuous.comp_continuousOn (hv_cont_Z A))).integrableOn_compact
        hB_comp).aestronglyMeasurable
      (ae_of_all _ fun Z B' _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _),
          norm_innerSL_eq]
        have hexp_le : Real.exp (-β' * h Z B') ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [(hh_range Z B').1])
        calc β' * Real.exp (-β' * h Z B') * ‖v_h Z B'‖
            ≤ β' * 1 * M_v := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hβ.le) (hv_bd Z B') (norm_nonneg _) (by positivity)
          _ = β' * M_v := by ring)
      ((continuousOn_const (c := β' * M_v)).integrableOn_compact hB_comp)
      (ae_of_all _ fun Z B' _ => by
        have h1 := ((hh_fd Z B').const_mul (-β')).exp
        convert h1 using 1
        ext u; simp only [smul_apply, smul_eq_mul]; ring)
    have hD_eq : ∫ Z in B, (-β' * Real.exp (-β' * h Z A)) • innerSL ℝ (v_h Z A) =
        innerSL ℝ ((-β') • ∫ Z in B, Real.exp (-β' * h Z A) • v_h Z A) := by
      have hint_v : IntegrableOn (fun Z => Real.exp (-β' * h Z A) • v_h Z A) B volume :=
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).smul
          (hv_cont_Z A)).integrableOn_compact hB_comp
      have hcomm := (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)).integral_comp_comm hint_v
      rw [map_smul, ← hcomm, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [map_smul (innerSL ℝ : E_R →L[ℝ] (E_R →L[ℝ] ℝ)), smul_smul]
    rw [← hD_eq]; exact hfd_B
  have hG_fd : ∀ A : E_R, HasFDerivAt G_fn (innerSL ℝ (gibbsGrad A)) A := fun A => by
    have hlog_d : HasDerivAt (fun t : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * t))
        (-(1 / β') * (Z_fn A)⁻¹) (Z_fn A) := by
      have h1 : HasDerivAt (fun t : ℝ => (volume.real B)⁻¹ * t) (volume.real B)⁻¹ (Z_fn A) := by
        simpa using (hasDerivAt_id (Z_fn A)).const_mul (volume.real B)⁻¹
      have h2 := (h1.log (mul_pos (inv_pos.2 hB_pos) (hZ_pos A)).ne').const_mul (-(1 / β'))
      convert h2 using 1
      field_simp [hB_pos.ne', (hZ_pos A).ne', hβ.ne']
    have hcomp := hlog_d.comp_hasFDerivAt A (hZ_fd A)
    have hfn : G_fn = (fun t : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * t)) ∘ Z_fn :=
      funext fun _ => rfl
    rw [hfn]
    convert hcomp using 1
    dsimp only [gibbsGrad]
    rw [map_smul, map_smul, smul_smul]
    congr 1
    field_simp [hβ.ne', (hZ_pos A).ne']
  have hgibbs_cont : Continuous gibbsGrad := by
    have hZ_cont : Continuous Z_fn :=
      continuous_iff_continuousAt.2 fun A => (hZ_fd A).continuousAt
    have hh_cont_A : ∀ Z, Continuous (fun A => h Z A) := fun Z =>
      continuous_iff_continuousAt.2 fun A => (hh_fd Z A).continuousAt
    have hint_cont : Continuous (fun A => ∫ Z in B, Real.exp (-β' * h Z A) • v_h Z A) := by
      refine continuous_iff_continuousAt.2 fun A₀ => continuousAt_of_dominated (μ := volume.restrict B)
        (F := fun A Z => Real.exp (-β' * h Z A) • v_h Z A)
        (bound := fun _ => M_v) ?_ ?_ ((continuousOn_const (c := M_v)).integrableOn_compact hB_comp) ?_
      · exact Eventually.of_forall fun A =>
          (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).smul
            (hv_cont_Z A)).integrableOn_compact hB_comp).aestronglyMeasurable
      · exact Eventually.of_forall fun A => ae_of_all _ fun Z => by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp_le : Real.exp (-β' * h Z A) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [(hh_range Z A).1])
          calc Real.exp (-β' * h Z A) * ‖v_h Z A‖ ≤ 1 * M_v :=
                mul_le_mul hexp_le (hv_bd Z A) (norm_nonneg _) zero_le_one
            _ = M_v := one_mul M_v
      · exact ae_of_all _ fun Z =>
          ((Real.continuous_exp.comp ((continuous_const (y := -β')).mul (hh_cont_A Z))).smul
            (hv_cont_A Z)).continuousAt
    exact (hZ_cont.inv₀ (fun A => (hZ_pos A).ne')).smul hint_cont
  have hc1 : ContDiff ℝ 1 G_fn := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun A => (hG_fd A).differentiableAt, ?_⟩
    have heq : fderiv ℝ G_fn = fun A => innerSL ℝ (gibbsGrad A) := funext fun A => (hG_fd A).fderiv
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E_R).continuous.comp hgibbs_cont
  have hriesz : ∀ A, rieszGrad G_fn A = gibbsGrad A := fun A => rieszGrad_eq_of_hasFDerivAt (hG_fd A)
  refine ⟨hc1, hG_range, hriesz, fun A => ?_⟩
  rw [← norm_rieszGrad, hriesz A]
  have hsq : ‖gibbsGrad A‖ ^ 2 ≤ M_v ^ 2 := by
    have hZ_ne : Z_fn A ≠ 0 := (hZ_pos A).ne'
    have hrew : gibbsGrad A = ∫ Z in B, ((Z_fn A)⁻¹ * Real.exp (-β' * h Z A)) • v_h Z A := by
      dsimp only [gibbsGrad]
      rw [← integral_smul]
      refine setIntegral_congr_fun hB_meas fun Z _ => by rw [smul_smul]
    rw [hrew]
    refine norm_sq_integral_gibbs_le hB_meas (sq_nonneg M_v)
      (fun Z _ => mul_nonneg (inv_nonneg.2 (hZ_pos A).le) (Real.exp_pos _).le)
      (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).const_mul _).integrableOn_compact hB_comp)
      (by rw [integral_const_mul]; exact inv_mul_cancel₀ hZ_ne)
      ((((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hh_cont_Z A))).const_mul _).smul
        (hv_cont_Z A)).integrableOn_compact hB_comp)
      (fun Z _ => pow_le_pow_left₀ (norm_nonneg _) (hv_bd Z A) 2)
  nlinarith [norm_nonneg (gibbsGrad A)]

/-- Reusable 1D Leibniz rule for a shifting interval with a differentiable parameter `s`:
`d/ds ∫_{-a - s}^{a - s} E(w, s) dw = -(E(a - s, s) - E(-a - s, s)) + ∫_{-a - s}^{a - s} ∂_s E(w, s) dw`. -/
lemma hasDerivAt_shift_leibniz {E E' : ℝ → ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hE_cont : Continuous (fun p : ℝ × ℝ => E p.1 p.2))
    (hE'_cont : Continuous (fun p : ℝ × ℝ => E' p.1 p.2))
    (hE_deriv : ∀ w s, HasDerivAt (fun r => E w r) (E' w s) s)
    (hE'_bd : ∀ w s, |E' w s| ≤ M)
    {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    HasDerivAt (fun s => ∫ w in (-a - s)..(a - s), E w s)
      (-(E (a - r) r - E (-a - r) r) + ∫ w in (-a - r)..(a - r), E' w r) r := by
  let g_r : ℝ → ℝ := fun w => E w r
  have hgr_cont : Continuous g_r := hE_cont.comp (continuous_id.prodMk continuous_const)
  have hA_d : HasDerivAt (fun s => ∫ w in (-a - s)..(a - s), g_r w)
      (-(g_r (a - r) - g_r (-a - r))) r := by
    have hsh := hasDerivAt_shift_intervalIntegral hgr_cont a (-r)
    have hcomp := HasDerivAt.comp r hsh (hasDerivAt_neg r)
    convert hcomp using 1
    · ext s; congr 1
    · simp only [sub_eq_add_neg]; ring
  have hB_d : HasDerivAt (fun s => ∫ w in (-a - r)..(a - r), E w s)
      (∫ w in (-a - r)..(a - r), E' w r) r := by
    have hle : -a - r ≤ a - r := by linarith
    simp_rw [intervalIntegral.integral_of_le hle]
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioc (-a - r) (a - r)))
      (F := fun s w => E w s) (F' := fun s w => E' w s)
      (bound := fun _ => M) (x₀ := r) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun s => (hE_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hE_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
      (hE'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun w s _ => by rw [Real.norm_eq_abs]; exact hE'_bd w s)
      (((continuousOn_const (c := M)).integrableOn_compact (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun w s _ => hE_deriv w s)
    exact hres.2
  let rem : ℝ → ℝ := fun s =>
    (∫ w in (-a - s)..(a - s), E w s) -
    ((∫ w in (-a - s)..(a - s), g_r w) +
      (∫ w in (-a - r)..(a - r), E w s) -
      (∫ w in (-a - r)..(a - r), g_r w))
  have hrem_bd : ∀ s : ℝ, |rem s| ≤ (2 * M) * |s - r| ^ 2 := fun s => by
    have hEs_cont : Continuous (fun w => E w s) := hE_cont.comp (continuous_id.prodMk continuous_const)
    have hd_cont : Continuous (fun w => E w s - g_r w) := hEs_cont.sub hgr_cont
    have hrem_eq : rem s =
        (∫ w in (a - r)..(a - s), (E w s - g_r w)) -
        (∫ w in (-a - r)..(-a - s), (E w s - g_r w)) := by
      have hgrp : rem s =
          ((∫ w in (-a - s)..(a - s), E w s) - (∫ w in (-a - s)..(a - s), g_r w)) -
          ((∫ w in (-a - r)..(a - r), E w s) - (∫ w in (-a - r)..(a - r), g_r w)) := by
        dsimp only [rem]; ring
      rw [hgrp,
        ← intervalIntegral.integral_sub (hEs_cont.intervalIntegrable _ _) (hgr_cont.intervalIntegrable _ _),
        ← intervalIntegral.integral_sub (hEs_cont.intervalIntegrable _ _) (hgr_cont.intervalIntegrable _ _)]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hd_cont.intervalIntegrable (μ := volume) (-a - s) (-a - r))
        (hd_cont.intervalIntegrable (μ := volume) (-a - r) (a - r))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hd_cont.intervalIntegrable (μ := volume) (-a - s) (a - r))
        (hd_cont.intervalIntegrable (μ := volume) (a - r) (a - s))
      rw [intervalIntegral.integral_symm (-a - r) (-a - s)] at h1
      linarith
    have hEdiff : ∀ w : ℝ, |E w s - g_r w| ≤ M * |s - r| := fun w => by
      have hmvt := (convex_uIcc r s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hE_deriv w u).hasDerivWithinAt)
        (fun u _ => by rw [Real.norm_eq_abs]; exact hE'_bd w u)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs, g_r] using hmvt
    have hI1 : |∫ w in (a - r)..(a - s), (E w s - g_r w)| ≤ (M * |s - r|) * |(a - s) - (a - r)| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => by
        rw [Real.norm_eq_abs]; exact hEdiff w
    have hI2 : |∫ w in (-a - r)..(-a - s), (E w s - g_r w)| ≤ (M * |s - r|) * |(-a - s) - (-a - r)| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => by
        rw [Real.norm_eq_abs]; exact hEdiff w
    rw [show (a - s) - (a - r) = -(s - r) by ring, abs_neg] at hI1
    rw [show (-a - s) - (-a - r) = -(s - r) by ring, abs_neg] at hI2
    rw [hrem_eq]
    have htri := abs_sub (∫ w in (a - r)..(a - s), (E w s - g_r w))
      (∫ w in (-a - r)..(-a - s), (E w s - g_r w))
    nlinarith
  have hrem_d : HasDerivAt rem 0 r := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hrem0 : rem r = 0 := by dsimp only [rem, g_r]; ring
    have hup : Tendsto (fun h : ℝ => (2 * M) * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (2 * M)
    refine squeeze_zero_norm' ?_ hup
    refine eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) => ?_
    rw [hrem0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hb := hrem_bd (r + h)
    rw [add_sub_cancel_left] at hb
    calc |h|⁻¹ * |rem (r + h)| ≤ |h|⁻¹ * ((2 * M) * |h| ^ 2) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (abs_nonneg h))
      _ = (2 * M) * |h| := by field_simp [abs_ne_zero.2 hh]
  have htot := ((hA_d.fun_add hB_d).sub_const (∫ w in (-a - r)..(a - r), g_r w)).fun_add hrem_d
  have hfn : (fun s => ∫ w in (-a - s)..(a - s), E w s) =
      fun s => ((∫ w in (-a - s)..(a - s), g_r w) +
        (∫ w in (-a - r)..(a - r), E w s) -
        (∫ w in (-a - r)..(a - r), g_r w)) + rem s := funext fun s => by dsimp only [rem]; ring
  rw [hfn]
  simpa only [add_zero, g_r] using htot

/-- Uniform translation derivative and Lipschitz constant for the partition integral
`Z_t(j, t, A) = ∫_{closedBall 0 R} exp(-β' (g_b(Z; τ_{t e_j} A) + Υ(Z))) dZ`. -/
theorem integralSoftMin_partition_trans_deriv {R β' H_max L_h : ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hLh_nn : 0 ≤ L_h)
    {g_b : Vec3 → RealFieldL2 → ℝ} {Υ : Vec3 → ℝ}
    (hgb_cov : ∀ Z a A, g_b Z (fieldTranslate a A) = g_b (Z - a) A)
    (hh_range : ∀ Z A, 0 ≤ g_b Z A + Υ Z ∧ g_b Z A + Υ Z ≤ H_max)
    (hh_lip : ∀ A Z Z', |(g_b Z A + Υ Z) - (g_b Z' A + Υ Z')| ≤ L_h * ‖Z - Z'‖)
    (hΥ_lip : ∀ Z Z', |Υ Z - Υ Z'| ≤ L_h * ‖Z - Z'‖)
    (hΥ_c1 : ContDiff ℝ 1 Υ) :
    let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
    let B : Set Vec3 := Metric.closedBall (0 : Vec3) R
    let D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
    let a_sl : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
    let Z_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
      ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z))
    let Z'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
      -(∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
      β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
        (fderiv ℝ Υ Z (e_v j))
    (∀ j t A, volume.real B * Real.exp (-β' * H_max) ≤ Z_t j t A) ∧
    (∀ j A t, HasDerivAt (fun s => Z_t j s A) (Z'_t j t A) t) ∧
    (∀ j t A, |Z'_t j t A| ≤ Real.pi * R ^ 2 + β' * L_h * volume.real B) ∧
    (∀ j t A, |Z'_t j t A - Z'_t j 0 A| ≤
      (4 * Real.pi * R ^ 2 * β' * L_h + 2 * β' ^ 2 * L_h ^ 2 * volume.real B) * |t|) := by
  intro e_v B D_R a_sl Z_t Z'_t
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Vec3) R
  have hD_meas : MeasurableSet D_R := measurableSet_closedBall
  have hD_comp : IsCompact D_R := isCompact_closedBall (0 : Vec2) R
  have ha_c : Continuous a_sl := Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have he_norm : ∀ j : Fin 3, ‖e_v j‖ = 1 := fun j => by
    dsimp only [e_v]; rw [PiLp.norm_single, norm_one]
  have hh_cont_Z : ∀ A, Continuous (fun Z => g_b Z A + Υ Z) := fun A => by
    rw [Metric.continuous_iff]
    intro Z ε hε
    refine ⟨ε / (L_h + 1), by positivity, fun Z' hZ' => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hZ'
    calc |(g_b Z' A + Υ Z') - (g_b Z A + Υ Z)| ≤ L_h * ‖Z' - Z‖ := hh_lip A Z' Z
      _ ≤ (L_h + 1) * ‖Z' - Z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_h + 1) * (ε / (L_h + 1)) := mul_lt_mul_of_pos_left hZ' (by positivity)
      _ = ε := by field_simp [show (L_h + 1 : ℝ) ≠ 0 by positivity]
  have hgb_cont_Z : ∀ A, Continuous (fun Z => g_b Z A) := fun A => by
    have heq : (fun Z => g_b Z A) = fun Z => (g_b Z A + Υ Z) - Υ Z := funext fun Z => by ring
    rw [heq]; exact (hh_cont_Z A).sub hΥ_c1.continuous
  have hΥ_deriv_le : ∀ Z : Vec3, ‖fderiv ℝ Υ Z‖ ≤ L_h := fun Z => by
    refine ContinuousLinearMap.opNorm_le_bound _ hLh_nn fun v => ?_
    have hd : HasDerivAt (fun t : ℝ => Υ (Z + t • v)) (fderiv ℝ Υ Z v) 0 := by
      have h1 : HasFDerivAt Υ (fderiv ℝ Υ Z) (Z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using
          (hΥ_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) Z).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add Z
      exact h1.comp_hasDerivAt 0 h2
    have hlim := hd.tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero] at hlim
    have hbd_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (Υ (Z + t • v) - Υ Z)‖ ≤ L_h * ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht]
      have hlip := hΥ_lip (Z + t • v) Z
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      calc t⁻¹ * |Υ (Z + t • v) - Υ Z| ≤ t⁻¹ * (L_h * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht.le)
        _ = L_h * ‖v‖ := by field_simp [ht.ne']
    exact le_of_tendsto hlim.norm hbd_ev
  have hfd_ej_le : ∀ (j : Fin 3) (Z : Vec3), |fderiv ℝ Υ Z (e_v j)| ≤ L_h := fun j Z => by
    calc |fderiv ℝ Υ Z (e_v j)| = ‖fderiv ℝ Υ Z (e_v j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ Υ Z‖ * ‖e_v j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Υ Z‖ := by rw [he_norm j, mul_one]
      _ ≤ L_h := hΥ_deriv_le Z
  have hZ_t_lo : ∀ j t A, volume.real B * Real.exp (-β' * H_max) ≤ Z_t j t A := fun j t A => by
    have hcont : Continuous (fun Z => Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z))) :=
      Real.continuous_exp.comp (continuous_const.mul (hh_cont_Z (fieldTranslate (t • e_v j) A)))
    have hle := setIntegral_mono_on
      ((continuousOn_const (c := Real.exp (-β' * H_max))).integrableOn_compact (μ := volume) hB_comp)
      (hcont.continuousOn.integrableOn_compact (μ := volume) hB_comp) hB_meas fun Z _ =>
        Real.exp_le_exp.2 (by nlinarith [(hh_range Z (fieldTranslate (t • e_v j) A)).2])
    rw [setIntegral_const, smul_eq_mul] at hle
    exact hle
  have hZ_t_eq : ∀ j t A,
      Z_t j t A = ∫ Z in Metric.closedBall ((-t) • e_v j) R,
        Real.exp (-β' * (g_b Z A + Υ (Z + t • e_v j))) := fun j t A => by
    dsimp only [Z_t]
    simp_rw [hgb_cov _ (t • e_v j) A]
    have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (t • e_v j)
    have hemb : MeasurableEmbedding (fun Z : Vec3 => Z - t • e_v j) :=
      (Homeomorph.subRight (t • e_v j)).measurableEmbedding
    have hpre : (fun Z : Vec3 => Z - t • e_v j) ⁻¹' Metric.closedBall ((-t) • e_v j) R = B := by
      ext Z
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, B, sub_zero, neg_smul, sub_neg_eq_add]
      rw [sub_add_cancel]
    have hrew : (fun Z : Vec3 => Real.exp (-β' * (g_b (Z - t • e_v j) A + Υ Z))) =
        fun Z => Real.exp (-β' * (g_b (Z - t • e_v j) A + Υ ((Z - t • e_v j) + t • e_v j))) := by
      ext Z; rw [sub_add_cancel]
    rw [hrew, ← hpre]
    exact hmp.setIntegral_preimage_emb hemb
      (fun W => Real.exp (-β' * (g_b W A + Υ (W + t • e_v j)))) (Metric.closedBall ((-t) • e_v j) R)
  have hZ_t_deriv : ∀ j A t, HasDerivAt (fun s => Z_t j s A) (Z'_t j t A) t := fun j A t => by
    let E_int : ℝ → ℝ → Vec2 → ℝ := fun w s y =>
      Real.exp (-β' * (g_b (insertCoord j (w, y)) A + Υ (insertCoord j (w + s, y))))
    let E'_s : ℝ → ℝ → Vec2 → ℝ := fun w s y =>
      -β' * E_int w s y * (fderiv ℝ Υ (insertCoord j (w + s, y)) (e_v j))
    have hE_cont : Continuous (fun p : (ℝ × ℝ) × Vec2 => E_int p.1.1 p.1.2 p.2) := by
      have h1 : Continuous (fun p : (ℝ × ℝ) × Vec2 => g_b (insertCoord j (p.1.1, p.2)) A) :=
        (hgb_cont_Z A).comp ((continuous_insertCoord j).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      have h2 : Continuous (fun p : (ℝ × ℝ) × Vec2 => Υ (insertCoord j (p.1.1 + p.1.2, p.2))) :=
        hΥ_c1.continuous.comp ((continuous_insertCoord j).comp
          (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      exact Real.continuous_exp.comp (continuous_const.mul (h1.add h2))
    have hE'_cont : Continuous (fun p : (ℝ × ℝ) × Vec2 => E'_s p.1.1 p.1.2 p.2) := by
      have hfd_cont : Continuous (fun p : (ℝ × ℝ) × Vec2 =>
          fderiv ℝ Υ (insertCoord j (p.1.1 + p.1.2, p.2)) (e_v j)) :=
        ((hΥ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).comp
          ((continuous_insertCoord j).comp
            (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).prodMk
              continuous_snd))).clm_apply continuous_const
      exact (continuous_const.mul hE_cont).mul hfd_cont
    have hE_01 : ∀ w s y, 0 < E_int w s y ∧ E_int w s y ≤ 1 := fun w s y => by
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
      have heq : g_b (insertCoord j (w, y)) A + Υ (insertCoord j (w + s, y)) =
          g_b (insertCoord j (w + s, y)) (fieldTranslate (s • e_v j) A) + Υ (insertCoord j (w + s, y)) := by
        rw [hgb_cov, insertCoord_sub_single, add_sub_cancel_right]
      rw [heq]
      nlinarith [(hh_range (insertCoord j (w + s, y)) (fieldTranslate (s • e_v j) A)).1]
    have hE'_bd : ∀ w s y, |E'_s w s y| ≤ β' * L_h := fun w s y => by
      dsimp only [E'_s]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (hE_01 w s y).1]
      exact mul_le_mul (by nlinarith [(hE_01 w s y).2]) (hfd_ej_le j _) (abs_nonneg _) hβ.le
    have hE_s_deriv : ∀ w s y, HasDerivAt (fun r => E_int w r y) (E'_s w s y) s := fun w s y => by
      have harg : HasDerivAt (fun r : ℝ => insertCoord j (w + r, y)) (e_v j) s := by
        have hlin : (fun r : ℝ => insertCoord j (w + r, y)) =
            fun r => insertCoord j (w, y) + r • e_v j := funext fun r => by
          have h1 := insertCoord_sub_single j (w + r) r y
          rw [add_sub_cancel_right] at h1
          exact eq_add_of_sub_eq h1
        rw [hlin]
        simpa using ((hasDerivAt_id s).smul_const (e_v j)).const_add (insertCoord j (w, y))
      have hΥd : HasDerivAt (fun r => Υ (insertCoord j (w + r, y)))
          (fderiv ℝ Υ (insertCoord j (w + s, y)) (e_v j)) s :=
        ((hΥ_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) _).hasFDerivAt).comp_hasDerivAt s harg
      have h1 := ((hΥd.const_add (g_b (insertCoord j (w, y)) A)).const_mul (-β')).exp
      convert h1 using 1
      dsimp only [E'_s, E_int]; ring
    have hZ_fub : ∀ s : ℝ,
        Z_t j s A = ∫ y in D_R, ∫ w in (-a_sl y - s)..(a_sl y - s), E_int w s y := fun s => by
      rw [hZ_t_eq j s A]
      have hu_cont : Continuous (fun W => Real.exp (-β' * (g_b W A + Υ (W + s • e_v j)))) :=
        Real.continuous_exp.comp (continuous_const.mul ((hgb_cont_Z A).add
          (hΥ_c1.continuous.comp (continuous_id.add continuous_const))))
      rw [setIntegral_closedBall_eq_fubini_insertCoord hR j (-s) hu_cont]
      refine setIntegral_congr_fun hD_meas fun y _ => ?_
      have h1 : -a_sl y + -s = -a_sl y - s := by ring
      have h2 : a_sl y + -s = a_sl y - s := by ring
      change ∫ w in (-a_sl y + -s)..(a_sl y + -s), _ = _
      rw [h1, h2]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [E_int]
      have hadd : insertCoord j (w, y) + s • e_v j = insertCoord j (w + s, y) := by
        have h' := insertCoord_sub_single j (w + s) s y
        rw [add_sub_cancel_right] at h'
        exact (eq_add_of_sub_eq h').symm
      rw [hadd]
    have hZ'_fub :
        Z'_t j t A = ∫ y in D_R,
          (-(E_int (a_sl y - t) t y - E_int (-a_sl y - t) t y) +
            ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) := by
      have hterm2 : -β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
            (fderiv ℝ Υ Z (e_v j)) =
          ∫ y in D_R, ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y := by
        rw [← integral_const_mul]
        have hvt_cont : Continuous (fun Z =>
            -β' * (Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j))) :=
          continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul (hh_cont_Z _))).mul
            ((hΥ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const))
        have hB0 : B = Metric.closedBall ((0 : ℝ) • e_v j) R := by simp [B]
        rw [hB0, setIntegral_closedBall_eq_fubini_insertCoord hR j 0 hvt_cont]
        refine setIntegral_congr_fun hD_meas fun y _ => ?_
        change ∫ u in (-a_sl y + 0)..(a_sl y + 0), _ = _
        rw [add_zero, add_zero]
        have hsh := intervalIntegral.integral_comp_add_right
          (f := fun u => -β' * (Real.exp (-β' * (g_b (insertCoord j (u, y)) (fieldTranslate (t • e_v j) A) +
            Υ (insertCoord j (u, y)))) * fderiv ℝ Υ (insertCoord j (u, y)) (e_v j)))
          (a := -a_sl y - t) (b := a_sl y - t) t
        rw [sub_add_cancel, sub_add_cancel] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun w _ => ?_
        dsimp only [E'_s, E_int]
        rw [hgb_cov, insertCoord_sub_single, add_sub_cancel_right]; ring
      have hc1 : Continuous (fun y : Vec2 => -(E_int (a_sl y - t) t y - E_int (-a_sl y - t) t y)) :=
        ((hE_cont.comp (((ha_c.sub continuous_const).prodMk continuous_const).prodMk continuous_id)).sub
          (hE_cont.comp (((ha_c.neg.sub continuous_const).prodMk continuous_const).prodMk continuous_id))).neg
      have hc2 : Continuous (fun y : Vec2 => ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) := by
        have h1 : (fun y : Vec2 => ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) =
            fun y => ∫ w in (-a_sl y + (-t))..(a_sl y + (-t)), E'_s w t y := by
          ext y; congr 1
        rw [h1]
        exact continuous_slice_intervalIntegral ha_c (-t)
          (hE'_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      have heq_t : Z'_t j t A = -(∫ y in D_R, (E_int (a_sl y - t) t y - E_int (-a_sl y - t) t y)) +
          (-β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)) := by
        dsimp only [Z'_t, E_int]
        have h1 : ∀ y : Vec2, a_sl y - t + t = a_sl y := fun y => by ring
        have h2 : ∀ y : Vec2, -a_sl y - t + t = -a_sl y := fun y => by ring
        simp_rw [h1, h2]; ring
      rw [heq_t, ← integral_neg, hterm2,
        ← integral_add (hc1.continuousOn.integrableOn_compact hD_comp)
          (hc2.continuousOn.integrableOn_compact hD_comp)]
    have hcont_sl : ∀ s : ℝ, Continuous (fun y : Vec2 => ∫ w in (-a_sl y - s)..(a_sl y - s), E_int w s y) := fun s => by
      have h1 : (fun y : Vec2 => ∫ w in (-a_sl y - s)..(a_sl y - s), E_int w s y) =
          fun y => ∫ w in (-a_sl y + (-s))..(a_sl y + (-s)), E_int w s y := by
        ext y; congr 1
      rw [h1]
      exact continuous_slice_intervalIntegral ha_c (-s)
        (hE_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    have hcont_sl' : Continuous (fun y : Vec2 =>
        -(E_int (a_sl y - t) t y - E_int (-a_sl y - t) t y) +
          ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) := by
      have hc1 : Continuous (fun y : Vec2 => -(E_int (a_sl y - t) t y - E_int (-a_sl y - t) t y)) :=
        ((hE_cont.comp (((ha_c.sub continuous_const).prodMk continuous_const).prodMk continuous_id)).sub
          (hE_cont.comp (((ha_c.neg.sub continuous_const).prodMk continuous_const).prodMk continuous_id))).neg
      have hc2 : Continuous (fun y : Vec2 => ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) := by
        have h1 : (fun y : Vec2 => ∫ w in (-a_sl y - t)..(a_sl y - t), E'_s w t y) =
            fun y => ∫ w in (-a_sl y + (-t))..(a_sl y + (-t)), E'_s w t y := by
          ext y; congr 1
        rw [h1]
        exact continuous_slice_intervalIntegral ha_c (-t)
          (hE'_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      exact hc1.add hc2
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D_R)
      (F := fun s y => ∫ w in (-a_sl y - s)..(a_sl y - s), E_int w s y)
      (F' := fun s y => -(E_int (a_sl y - s) s y - E_int (-a_sl y - s) s y) +
        ∫ w in (-a_sl y - s)..(a_sl y - s), E'_s w s y)
      (bound := fun _ => 1 + 2 * R * (β' * L_h))
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun s => (hcont_sl s).aestronglyMeasurable)
      ((hcont_sl t).continuousOn.integrableOn_compact hD_comp)
      hcont_sl'.aestronglyMeasurable
      (by
        rw [ae_restrict_iff' hD_meas]
        exact ae_of_all _ fun y _ s _ => by
          rw [Real.norm_eq_abs]
          have h1 : |-(E_int (a_sl y - s) s y - E_int (-a_sl y - s) s y)| ≤ 1 := by
            rw [abs_neg]
            have ha := hE_01 (a_sl y - s) s y
            have hb := hE_01 (-a_sl y - s) s y
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have ha_le : a_sl y ≤ R := by
            calc a_sl y = Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := rfl
              _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
              _ = R := Real.sqrt_sq hR.le
          have h2 : |∫ w in (-a_sl y - s)..(a_sl y - s), E'_s w s y| ≤ 2 * R * (β' * L_h) := by
            have hbd_i : |∫ w in (-a_sl y - s)..(a_sl y - s), E'_s w s y| ≤
                (β' * L_h) * |(a_sl y - s) - (-a_sl y - s)| := by
              rw [← Real.norm_eq_abs]
              exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => by
                rw [Real.norm_eq_abs]; exact hE'_bd w s y
            have hlen : |(a_sl y - s) - (-a_sl y - s)| ≤ 2 * R := by
              rw [show (a_sl y - s) - (-a_sl y - s) = 2 * a_sl y by ring,
                abs_of_nonneg (by positivity)]
              linarith
            have h3 := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ β' * L_h)
            linarith
          have htri := abs_add_le (-(E_int (a_sl y - s) s y - E_int (-a_sl y - s) s y))
            (∫ w in (-a_sl y - s)..(a_sl y - s), E'_s w s y)
          linarith)
      ((continuousOn_const (c := 1 + 2 * R * (β' * L_h))).integrableOn_compact hD_comp)
      (ae_of_all _ fun y r _ =>
        hasDerivAt_shift_leibniz (by positivity : 0 ≤ β' * L_h)
          (hE_cont.comp (continuous_id.prodMk continuous_const))
          (hE'_cont.comp (continuous_id.prodMk continuous_const))
          (fun w s => hE_s_deriv w s y) (fun w s => hE'_bd w s y) (Real.sqrt_nonneg _) r)
    rw [funext hZ_fub, hZ'_fub]
    exact hres.2
  have hgb_lip : ∀ A Z Z', |g_b Z A - g_b Z' A| ≤ 2 * L_h * ‖Z - Z'‖ := fun A Z Z' => by
    have h1 := hh_lip A Z Z'
    have h2 := hΥ_lip Z Z'
    have heq : g_b Z A - g_b Z' A = ((g_b Z A + Υ Z) - (g_b Z' A + Υ Z')) - (Υ Z - Υ Z') := by ring
    rw [heq]
    have htri := abs_sub ((g_b Z A + Υ Z) - (g_b Z' A + Υ Z')) (Υ Z - Υ Z')
    linarith
  have hexp_lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.exp (-β' * x) - Real.exp (-β' * y)| ≤ β' * |x - y| := by
    intro x y hx hy
    have hmvt := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => Real.exp (-β' * u)) (f' := fun u => -β' * Real.exp (-β' * u)) (C := β')
      (fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-β' * t)) (-β' * Real.exp (-β' * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-β')).exp
        exact h1.hasDerivWithinAt)
      (fun u hu => by
        have hu_nn : 0 ≤ u := by
          rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-β' * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        nlinarith)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using hmvt
  have hZ'_bd : ∀ j t A, |Z'_t j t A| ≤ Real.pi * R ^ 2 + β' * L_h * volume.real B := fun j t A => by
    have hc_bdry : IntegrableOn (fun y : Vec2 =>
        Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
        Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))
        D_R volume := by
      have hc1 : Continuous (fun y : Vec2 =>
          Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y))))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((hgb_cont_Z A).comp ((continuous_insertCoord j).comp ((ha_c.sub continuous_const).prodMk continuous_id))).add
            (hΥ_c1.continuous.comp ((continuous_insertCoord j).comp (ha_c.prodMk continuous_id)))))
      have hc2 : Continuous (fun y : Vec2 =>
          Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((hgb_cont_Z A).comp ((continuous_insertCoord j).comp ((ha_c.neg.sub continuous_const).prodMk continuous_id))).add
            (hΥ_c1.continuous.comp ((continuous_insertCoord j).comp (ha_c.neg.prodMk continuous_id)))))
      exact (hc1.sub hc2).continuousOn.integrableOn_compact hD_comp
    have h1 : |∫ y in D_R,
        (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
         Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))| ≤
        Real.pi * R ^ 2 := by
      have h1a : |∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))| ≤
          ∫ y in D_R, ‖Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h1b : ∫ y in D_R, ‖Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))‖ ≤
          ∫ _y in D_R, (1 : ℝ) := by
        refine setIntegral_mono_on hc_bdry.norm
          ((continuousOn_const (c := (1 : ℝ))).integrableOn_compact hD_comp) hD_meas fun y _ => ?_
        rw [Real.norm_eq_abs]
        have hle1 : Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) ≤ 1 := by
          have heq : g_b (insertCoord j (a_sl y - t, y)) A =
              g_b (insertCoord j (a_sl y, y)) (fieldTranslate (t • e_v j) A) := by
            rw [hgb_cov, insertCoord_sub_single]
          rw [heq]
          exact Real.exp_le_one_iff.2
            (by nlinarith [(hh_range (insertCoord j (a_sl y, y)) (fieldTranslate (t • e_v j) A)).1])
        have hle2 : Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))) ≤ 1 := by
          have heq : g_b (insertCoord j (-a_sl y - t, y)) A =
              g_b (insertCoord j (-a_sl y, y)) (fieldTranslate (t • e_v j) A) := by
            rw [hgb_cov, insertCoord_sub_single]
          rw [heq]
          exact Real.exp_le_one_iff.2
            (by nlinarith [(hh_range (insertCoord j (-a_sl y, y)) (fieldTranslate (t • e_v j) A)).1])
        exact abs_le.2 ⟨by linarith [Real.exp_pos (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y))))],
          by linarith [Real.exp_pos (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))]⟩
      rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_closedBall_vec2 hR.le] at h1b
      exact h1a.trans h1b
    have h2 : |β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
        (fderiv ℝ Υ Z (e_v j))| ≤ β' * L_h * volume.real B := by
      rw [abs_mul, abs_of_pos hβ]
      have hint_2 : IntegrableOn (fun Z : Vec3 =>
          Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)) B volume :=
        ((Real.continuous_exp.comp (continuous_const.mul (hh_cont_Z _))).mul
          ((hΥ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)).continuousOn.integrableOn_compact hB_comp
      have hIa : |∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
          (fderiv ℝ Υ Z (e_v j))| ≤
          ∫ Z in B, ‖Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
            (fderiv ℝ Υ Z (e_v j))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have hIb : ∫ Z in B, ‖Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
            (fderiv ℝ Υ Z (e_v j))‖ ≤ ∫ _Z in B, L_h := by
        refine setIntegral_mono_on hint_2.norm
          ((continuousOn_const (c := L_h)).integrableOn_compact hB_comp) hB_meas fun Z _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [(hh_range Z (fieldTranslate (t • e_v j) A)).1])
        exact (mul_le_mul hexp (hfd_ej_le j Z) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      rw [setIntegral_const, smul_eq_mul] at hIb
      have hI : |∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
          (fderiv ℝ Υ Z (e_v j))| ≤ L_h * volume.real B := by linarith
      nlinarith
    dsimp only [Z'_t]
    have htri := abs_sub (-(∫ y in D_R,
        (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
         Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))))
      (β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j))
    rw [abs_neg] at htri
    linarith
  have hZ'_lip : ∀ j t A, |Z'_t j t A - Z'_t j 0 A| ≤
      (4 * Real.pi * R ^ 2 * β' * L_h + 2 * β' ^ 2 * L_h ^ 2 * volume.real B) * |t| := fun j t A => by
    have hc_bdry : ∀ r : ℝ, IntegrableOn (fun y : Vec2 =>
        Real.exp (-β' * (g_b (insertCoord j (a_sl y - r, y)) A + Υ (insertCoord j (a_sl y, y)))) -
        Real.exp (-β' * (g_b (insertCoord j (-a_sl y - r, y)) A + Υ (insertCoord j (-a_sl y, y)))))
        D_R volume := fun r => by
      have hc1 : Continuous (fun y : Vec2 =>
          Real.exp (-β' * (g_b (insertCoord j (a_sl y - r, y)) A + Υ (insertCoord j (a_sl y, y))))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((hgb_cont_Z A).comp ((continuous_insertCoord j).comp ((ha_c.sub continuous_const).prodMk continuous_id))).add
            (hΥ_c1.continuous.comp ((continuous_insertCoord j).comp (ha_c.prodMk continuous_id)))))
      have hc2 : Continuous (fun y : Vec2 =>
          Real.exp (-β' * (g_b (insertCoord j (-a_sl y - r, y)) A + Υ (insertCoord j (-a_sl y, y))))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((hgb_cont_Z A).comp ((continuous_insertCoord j).comp ((ha_c.neg.sub continuous_const).prodMk continuous_id))).add
            (hΥ_c1.continuous.comp ((continuous_insertCoord j).comp (ha_c.neg.prodMk continuous_id)))))
      exact (hc1.sub hc2).continuousOn.integrableOn_compact hD_comp
    have hdiff1 : |(∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
        (∫ y in D_R,
          (Real.exp (-β' * (g_b (insertCoord j (a_sl y - 0, y)) A + Υ (insertCoord j (a_sl y, y)))) -
           Real.exp (-β' * (g_b (insertCoord j (-a_sl y - 0, y)) A + Υ (insertCoord j (-a_sl y, y))))))| ≤
        (4 * Real.pi * R ^ 2 * β' * L_h) * |t| := by
      rw [← integral_sub (hc_bdry t) (hc_bdry 0)]
      have h1a : |∫ y in D_R, ((Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))) -
            (Real.exp (-β' * (g_b (insertCoord j (a_sl y - 0, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - 0, y)) A + Υ (insertCoord j (-a_sl y, y))))))| ≤
          ∫ y in D_R, ‖(Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))) -
            (Real.exp (-β' * (g_b (insertCoord j (a_sl y - 0, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - 0, y)) A + Υ (insertCoord j (-a_sl y, y)))))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have h1b : ∫ y in D_R, ‖(Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y))))) -
            (Real.exp (-β' * (g_b (insertCoord j (a_sl y - 0, y)) A + Υ (insertCoord j (a_sl y, y)))) -
            Real.exp (-β' * (g_b (insertCoord j (-a_sl y - 0, y)) A + Υ (insertCoord j (-a_sl y, y)))))‖ ≤
          ∫ _y in D_R, (4 * β' * L_h * |t|) := by
        refine setIntegral_mono_on ((hc_bdry t).sub (hc_bdry 0)).norm
          ((continuousOn_const (c := 4 * β' * L_h * |t|)).integrableOn_compact hD_comp) hD_meas fun y _ => ?_
        rw [Real.norm_eq_abs]
        have hp : ∀ s_sign : ℝ,
            |Real.exp (-β' * (g_b (insertCoord j (s_sign - t, y)) A + Υ (insertCoord j (s_sign, y)))) -
             Real.exp (-β' * (g_b (insertCoord j (s_sign - 0, y)) A + Υ (insertCoord j (s_sign, y))))| ≤
            2 * β' * L_h * |t| := fun s_sign => by
          have hnn1 : 0 ≤ g_b (insertCoord j (s_sign - t, y)) A + Υ (insertCoord j (s_sign, y)) := by
            have heq : g_b (insertCoord j (s_sign - t, y)) A =
                g_b (insertCoord j (s_sign, y)) (fieldTranslate (t • e_v j) A) := by
              rw [hgb_cov, insertCoord_sub_single]
            rw [heq]; exact (hh_range _ _).1
          have hnn2 : 0 ≤ g_b (insertCoord j (s_sign - 0, y)) A + Υ (insertCoord j (s_sign, y)) := by
            rw [sub_zero]; exact (hh_range _ _).1
          have h1 := hexp_lip _ _ hnn1 hnn2
          have h2 : |(g_b (insertCoord j (s_sign - t, y)) A + Υ (insertCoord j (s_sign, y))) -
              (g_b (insertCoord j (s_sign - 0, y)) A + Υ (insertCoord j (s_sign, y)))| ≤ 2 * L_h * |t| := by
            rw [add_sub_add_right_eq_sub]
            have h3 := hgb_lip A (insertCoord j (s_sign - t, y)) (insertCoord j (s_sign - 0, y))
            rw [dist_insertCoord_le, show (s_sign - t) - (s_sign - 0) = -t by ring, abs_neg] at h3
            exact h3
          have := mul_le_mul_of_nonneg_left h2 hβ.le
          linarith
        have htri : ∀ a b c d : ℝ, |(a - b) - (c - d)| ≤ |a - c| + |b - d| := fun a b c d => by
          have heq : (a - b) - (c - d) = (a - c) - (b - d) := by ring
          rw [heq]; exact abs_sub _ _
        refine (htri _ _ _ _).trans ?_
        linarith [hp (a_sl y), hp (-a_sl y)]
      rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_vec2 hR.le] at h1b
      linarith
    have hint_2 : ∀ r : ℝ, IntegrableOn (fun Z : Vec3 =>
        Real.exp (-β' * (g_b Z (fieldTranslate (r • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)) B volume := fun r =>
      ((Real.continuous_exp.comp (continuous_const.mul (hh_cont_Z _))).mul
        ((hΥ_c1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)).continuousOn.integrableOn_compact hB_comp
    have hdiff2 : |(β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)) -
        (β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j))| ≤
        (2 * β' ^ 2 * L_h ^ 2 * volume.real B) * |t| := by
      rw [← mul_sub, abs_mul, abs_of_pos hβ, ← integral_sub (hint_2 t) (hint_2 0)]
      have hIa : |∫ Z in B, (Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j) -
          Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j))| ≤
          ∫ Z in B, ‖Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j) -
            Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have hIb : ∫ Z in B, ‖Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j) -
            Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j)‖ ≤
          ∫ _Z in B, (2 * β' * L_h ^ 2 * |t|) := by
        refine setIntegral_mono_on ((hint_2 t).sub (hint_2 0)).norm
          ((continuousOn_const (c := 2 * β' * L_h ^ 2 * |t|)).integrableOn_compact hB_comp) hB_meas fun Z _ => ?_
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have h1 := hexp_lip _ _ (hh_range Z (fieldTranslate (t • e_v j) A)).1
          (hh_range Z (fieldTranslate ((0 : ℝ) • e_v j) A)).1
        have h2 : |(g_b Z (fieldTranslate (t • e_v j) A) + Υ Z) -
            (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)| ≤ 2 * L_h * |t| := by
          rw [add_sub_add_right_eq_sub, hgb_cov, hgb_cov, zero_smul, sub_zero]
          have h3 := hgb_lip A (Z - t • e_v j) Z
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, he_norm j, mul_one] at h3
          exact h3
        have hexp_d : |Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) -
            Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z))| ≤ 2 * β' * L_h * |t| := by
          have := mul_le_mul_of_nonneg_left h2 hβ.le; linarith
        calc _ ≤ (2 * β' * L_h * |t|) * L_h :=
              mul_le_mul hexp_d (hfd_ej_le j Z) (abs_nonneg _) (by positivity)
          _ = 2 * β' * L_h ^ 2 * |t| := by ring
      rw [setIntegral_const, smul_eq_mul] at hIb
      have hI : |∫ Z in B, (Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j) -
          Real.exp (-β' * (g_b Z (fieldTranslate ((0 : ℝ) • e_v j) A) + Υ Z)) * fderiv ℝ Υ Z (e_v j))| ≤
          (2 * β' * L_h ^ 2 * volume.real B) * |t| := by linarith
      calc β' * |∫ Z in B, _| ≤ β' * ((2 * β' * L_h ^ 2 * volume.real B) * |t|) :=
            mul_le_mul_of_nonneg_left hI hβ.le
        _ = (2 * β' ^ 2 * L_h ^ 2 * volume.real B) * |t| := by ring
    dsimp only [Z'_t]
    have htri : ∀ a b c d : ℝ, |(-a - b) - (-c - d)| ≤ |a - c| + |b - d| := fun a b c d => by
      have heq : (-a - b) - (-c - d) = -(a - c) - (b - d) := by ring
      rw [heq]; calc |-(a - c) - (b - d)| ≤ |-(a - c)| + |b - d| := abs_sub _ _
        _ = |a - c| + |b - d| := by rw [abs_neg]
    refine (htri _ _ _ _).trans ?_
    linarith [hdiff1, hdiff2]
  exact ⟨hZ_t_lo, hZ_t_deriv, hZ'_bd, hZ'_lip⟩

/-- **Concrete `InClassC` membership for `G̃ = integralSoftMin` and its Agmon profiles `F(G̃)`, `e^{F(G̃)}`
(`lem:edge` Step 2 & `prop:shell` Step 0)**:
given a translation-covariant `FieldChannel` into `RealFieldL2`, a `C¹` field level `g_b(Z; A)`
satisfying `g_b(Z; τ_a A) = g_b(Z - a; A)` and Lipschitz in `Z` uniformly in `A`, and a `C¹`
Lipschitz radial profile `Υ : Vec3 → ℝ`:
1. `G̃(A) = integralSoftMin R β' (fun Z => g_b Z A + Υ Z)` belongs to `InClassC` with exact
   Gibbs-average carré du champ `≤ M_v²` (completely independent of `β'`)!
2. For ANY `C¹` Agmon profile `F_prof : ℝ → ℝ`, BOTH `F_prof(G̃)` and `e^{F_prof(G̃)}` belong
   to `InClassC` via `MultiplierCalculus.lem_multiplier_vi` and `exp_mem_inClassC`! -/
theorem integralSoftMin_agmon_inClassC {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b_onb : HilbertBasis ι ℂ ℌ} {hb_onb : ∀ i, J.toEquiv (b_onb i) = b_onb i}
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    (ch : FieldChannel J b_onb hb_onb S U RealFieldL2)
    (hι_contr : ∀ v : RealFieldL2, 2 * ‖ch.ι_S v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {R_loc : ℝ}
    (hU_shift : LocalShiftCompat J b_onb hb_onb U ch.A R_loc)
    {R β' H_max M_v L_h : ℝ}
    (hR : 0 < R) (hβ : 0 < β') (hH_nn : 0 ≤ H_max) (hMv_nn : 0 ≤ M_v) (hLh_nn : 0 ≤ L_h)
    {g_b : Vec3 → RealFieldL2 → ℝ} {v_g : Vec3 → RealFieldL2 → RealFieldL2}
    {Υ : Vec3 → ℝ}
    (hgb_loc : ∀ Z ∈ Metric.closedBall (0 : Vec3) R, DependsOnBall R_loc (g_b Z))
    (hgb_cov : ∀ Z a A, g_b Z (fieldTranslate a A) = g_b (Z - a) A)
    (hh_range : ∀ Z A, 0 ≤ g_b Z A + Υ Z ∧ g_b Z A + Υ Z ≤ H_max)
    (hh_lip : ∀ A Z Z', |(g_b Z A + Υ Z) - (g_b Z' A + Υ Z')| ≤ L_h * ‖Z - Z'‖)
    (hΥ_lip : ∀ Z Z', |Υ Z - Υ Z'| ≤ L_h * ‖Z - Z'‖)
    (hΥ_c1 : ContDiff ℝ 1 Υ)
    (hgb_fd : ∀ Z A, HasFDerivAt (fun B' => g_b Z B') (innerSL ℝ (v_g Z A)) A)
    (hvg_cont_Z : ∀ A, ContinuousOn (fun Z => v_g Z A) (Metric.closedBall (0 : Vec3) R))
    (hvg_cont_A : ∀ Z, Continuous (fun A => v_g Z A))
    (hvg_bd : ∀ Z A, ‖v_g Z A‖ ≤ M_v)
    {F_prof : ℝ → ℝ} (hF_c1 : ContDiff ℝ 1 F_prof) :
    let G_tilde : RealFieldL2 → ℝ := fun A => integralSoftMin R β' (fun Z => g_b Z A + Υ Z)
    ∃ (hG_mem : MemLp (fun q => (G_tilde (ch.A q) : ℂ)) ⊤ (qMeasure ι))
      (G_op : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ))
      (D_op : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ),
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (G_tilde (ch.A q) : ℂ)) hG_mem) G_op D_op ∧
      (∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G_op ψ⟫_ℂ).re ≤ M_v ^ 2 * ‖ψ‖ ^ 2) ∧
      InClassC J b_onb hb_onb S U
        (fockMulOp J b_onb hb_onb (fun q => (F_prof (G_tilde (ch.A q)) : ℂ))
          (memLp_top_comp_real hG_mem hF_c1.continuous))
        ((HilbertTensor.lTensor ℌ
          (fockMulOp J b_onb hb_onb (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ))
            (memLp_top_comp_real hG_mem (hF_c1.continuous_deriv le_rfl)))).comp G_op)
        (fun j => (fockMulOp J b_onb hb_onb (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ))
          (memLp_top_comp_real hG_mem (hF_c1.continuous_deriv le_rfl))).comp (D_op j)) ∧
      let hFG := memLp_top_comp_real hG_mem hF_c1.continuous
      let X_exp := fockMulOp J b_onb hb_onb
        (fun q => (Real.exp (F_prof (G_tilde (ch.A q))) : ℂ))
        (memLp_top_comp_real hFG Real.continuous_exp)
      InClassC J b_onb hb_onb S U X_exp
        ((HilbertTensor.lTensor ℌ X_exp).comp
          ((HilbertTensor.lTensor ℌ
            (fockMulOp J b_onb hb_onb (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ))
              (memLp_top_comp_real hG_mem (hF_c1.continuous_deriv le_rfl)))).comp G_op))
        (fun j => X_exp.comp
          ((fockMulOp J b_onb hb_onb (fun q => ((deriv F_prof (G_tilde (ch.A q)) : ℝ) : ℂ))
            (memLp_top_comp_real hG_mem (hF_c1.continuous_deriv le_rfl))).comp (D_op j))) := by
  intro G_tilde
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) R
  have hB_pos : 0 < volume.real B := volume_real_closedBall_vec3_pos hR (0 : Vec3)
  have hh_cont_Z : ∀ A, Continuous (fun Z => g_b Z A + Υ Z) := fun A => by
    rw [Metric.continuous_iff]
    intro Z ε hε
    refine ⟨ε / (L_h + 1), by positivity, fun Z' hZ' => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hZ'
    calc |(g_b Z' A + Υ Z') - (g_b Z A + Υ Z)| ≤ L_h * ‖Z' - Z‖ := hh_lip A Z' Z
      _ ≤ (L_h + 1) * ‖Z' - Z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_h + 1) * (ε / (L_h + 1)) := mul_lt_mul_of_pos_left hZ' (by positivity)
      _ = ε := by field_simp [show (L_h + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨hG_c1, hG_range, _, hG_grad⟩ := integralSoftMin_contDiff1 hR hβ hMv_nn
    (h := fun Z A => g_b Z A + Υ Z) (v_h := v_g)
    hh_range (fun A => (hh_cont_Z A).continuousOn)
    (fun Z A => (hgb_fd Z A).add_const (Υ Z)) hvg_cont_Z hvg_cont_A hvg_bd
  obtain ⟨hZ_t_lo, hZ_t_deriv, hZ'_bd, hZ'_lip⟩ :=
    integralSoftMin_partition_trans_deriv hR hβ hLh_nn hgb_cov hh_range hh_lip hΥ_lip hΥ_c1
  let e_v : Fin 3 → Vec3 := fun j => EuclideanSpace.single j (1 : ℝ)
  let D_R : Set Vec2 := Metric.closedBall (0 : Vec2) R
  let a_sl : Vec2 → ℝ := fun y => Real.sqrt (R ^ 2 - ‖y‖ ^ 2)
  let Z_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z))
  let Z'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A =>
    -(∫ y in D_R,
        (Real.exp (-β' * (g_b (insertCoord j (a_sl y - t, y)) A + Υ (insertCoord j (a_sl y, y)))) -
         Real.exp (-β' * (g_b (insertCoord j (-a_sl y - t, y)) A + Υ (insertCoord j (-a_sl y, y)))))) -
    β' * ∫ Z in B, Real.exp (-β' * (g_b Z (fieldTranslate (t • e_v j) A) + Υ Z)) *
      (fderiv ℝ Υ Z (e_v j))
  set Z_min : ℝ := volume.real B * Real.exp (-β' * H_max)
  have hZmin_pos : 0 < Z_min := mul_pos hB_pos (Real.exp_pos _)
  let M_Z' : ℝ := Real.pi * R ^ 2 + β' * L_h * volume.real B
  let L_Z' : ℝ := 4 * Real.pi * R ^ 2 * β' * L_h + 2 * β' ^ 2 * L_h ^ 2 * volume.real B
  have hMZ'_nn : 0 ≤ M_Z' := by dsimp only [M_Z']; positivity
  have hLZ'_nn : 0 ≤ L_Z' := by dsimp only [L_Z']; positivity
  have hZ_l : ∀ j t A, Z_min ≤ Z_t j t A := hZ_t_lo
  have hZ_d : ∀ j A t, HasDerivAt (fun s => Z_t j s A) (Z'_t j t A) t := hZ_t_deriv
  have hZ'_b : ∀ j t A, |Z'_t j t A| ≤ M_Z' := hZ'_bd
  have hZ'_l : ∀ j t A, |Z'_t j t A - Z'_t j 0 A| ≤ L_Z' * |t| := hZ'_lip
  have hZ_t_pos : ∀ j t A, 0 < Z_t j t A := fun j t A => lt_of_lt_of_le hZmin_pos (hZ_l j t A)
  let G_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => G_tilde (fieldTranslate (t • e_v j) A)
  let G'_t : Fin 3 → ℝ → RealFieldL2 → ℝ := fun j t A => -(1 / β') * (Z'_t j t A / Z_t j t A)
  have hG_t_deriv : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ),
      HasDerivAt (fun s => G_t j s A) (G'_t j t A) t := fun j A t => by
    have hlog_d : HasDerivAt (fun u : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * u))
        (-(1 / β') * (Z_t j t A)⁻¹) (Z_t j t A) := by
      have h1 : HasDerivAt (fun u : ℝ => (volume.real B)⁻¹ * u) (volume.real B)⁻¹ (Z_t j t A) := by
        simpa using (hasDerivAt_id (Z_t j t A)).const_mul (volume.real B)⁻¹
      have h2 := (h1.log (mul_pos (inv_pos.2 hB_pos) (hZ_t_pos j t A)).ne').const_mul (-(1 / β'))
      convert h2 using 1
      field_simp [hB_pos.ne', (hZ_t_pos j t A).ne', hβ.ne']
    have hcomp := hlog_d.comp t (hZ_d j A t)
    have hfn : (fun s => G_t j s A) =
        (fun u : ℝ => -(1 / β') * Real.log ((volume.real B)⁻¹ * u)) ∘ fun s => Z_t j s A :=
      funext fun _ => rfl
    rw [hfn]
    convert hcomp using 1
    dsimp only [G'_t]; ring
  let M₂ : ℝ := (1 / β') * (L_Z' / Z_min + M_Z' ^ 2 / Z_min ^ 2)
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hG'_lip : ∀ (j : Fin 3) (A : RealFieldL2) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      |G'_t j t A - G'_t j 0 A| ≤ M₂ * |t| := fun j A t _ => by
    dsimp only [G'_t]
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hβ)]
    have hZt_pos := hZ_t_pos j t A
    have hZ0_pos := hZ_t_pos j 0 A
    have hZt_ge : Z_min ≤ Z_t j t A := hZ_l j t A
    have hZ0_ge : Z_min ≤ Z_t j 0 A := hZ_l j 0 A
    have hZ_diff : |Z_t j t A - Z_t j 0 A| ≤ M_Z' * |t| := by
      have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M_Z')
        (fun u _ => (hZ_d j A u).hasDerivWithinAt)
        (fun u _ => by rw [Real.norm_eq_abs]; exact hZ'_b j u A)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs] using hmvt
    have hsplit : Z'_t j t A / Z_t j t A - Z'_t j 0 A / Z_t j 0 A =
        (Z'_t j t A - Z'_t j 0 A) / Z_t j t A -
        Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A) := by
      field_simp [hZt_pos.ne', hZ0_pos.ne']; ring
    rw [hsplit]
    have hterm1 : |(Z'_t j t A - Z'_t j 0 A) / Z_t j t A| ≤ L_Z' / Z_min * |t| := by
      rw [abs_div, abs_of_pos hZt_pos]
      calc |Z'_t j t A - Z'_t j 0 A| / Z_t j t A
          ≤ (L_Z' * |t|) / Z_min :=
            div_le_div₀ (by positivity) (hZ'_l j t A) hZmin_pos hZt_ge
        _ = L_Z' / Z_min * |t| := by ring
    have hterm2 : |Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A)| ≤
        M_Z' ^ 2 / Z_min ^ 2 * |t| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hZt_pos hZ0_pos)]
      have hnum : |Z'_t j 0 A| * |Z_t j t A - Z_t j 0 A| ≤ M_Z' ^ 2 * |t| := by
        have h1 := mul_le_mul (hZ'_b j 0 A) hZ_diff (abs_nonneg _) hMZ'_nn
        linarith
      have hden : Z_min ^ 2 ≤ Z_t j t A * Z_t j 0 A := by nlinarith
      calc |Z'_t j 0 A| * |Z_t j t A - Z_t j 0 A| / (Z_t j t A * Z_t j 0 A)
          ≤ (M_Z' ^ 2 * |t|) / Z_min ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hZmin_pos) hden
        _ = M_Z' ^ 2 / Z_min ^ 2 * |t| := by ring
    have htri := abs_sub ((Z'_t j t A - Z'_t j 0 A) / Z_t j t A)
      (Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A))
    have hsum : |(Z'_t j t A - Z'_t j 0 A) / Z_t j t A -
        Z'_t j 0 A * (Z_t j t A - Z_t j 0 A) / (Z_t j t A * Z_t j 0 A)| ≤
        (L_Z' / Z_min + M_Z' ^ 2 / Z_min ^ 2) * |t| := by linarith
    dsimp only [M₂]
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_pos.2 hβ).le
    linarith
  have hA_meas : AEStronglyMeasurable ch.A (qMeasure ι) := ch.aestronglyMeasurable_A
  have hGt_meas : ∀ j t, AEStronglyMeasurable (fun q => (G_t j t (ch.A q) : ℂ)) (qMeasure ι) := fun j t => by
    have hcont : Continuous (G_t j t) := hG_c1.continuous.comp (fieldTranslate (t • e_v j)).continuous
    exact (Complex.continuous_ofReal.comp hcont).comp_aestronglyMeasurable hA_meas
  have hG'0_meas : ∀ j, AEStronglyMeasurable (fun q => (G'_t j 0 (ch.A q) : ℂ)) (qMeasure ι) := fun j => by
    have hlim : ∀ q : QSpace ι,
        Tendsto (fun n : ℕ => (((((n : ℝ) + 1) * (G_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - G_t j 0 (ch.A q))) : ℝ) : ℂ))
          atTop (𝓝 (G'_t j 0 (ch.A q) : ℂ)) := fun q => by
      have hd := (hG_t_deriv j (ch.A q) 0).tendsto_slope_zero_right
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun n : ℕ => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ from inv_pos.2 (by positivity))
      have hcomp := hd.comp hseq
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (G_t j (((n : ℝ) + 1)⁻¹) (ch.A q) - G_t j 0 (ch.A q)))
          atTop (𝓝 (G'_t j 0 (ch.A q))) := by
        refine hcomp.congr fun n => ?_
        simp [smul_eq_mul, inv_inv]
      exact (Complex.continuous_ofReal.tendsto _).comp hreal
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall hlim)
    have h1 := ((hGt_meas j (((n : ℝ) + 1)⁻¹)).sub (hGt_meas j 0)).const_mul (((n : ℝ) + 1 : ℝ) : ℂ)
    refine h1.congr (Eventually.of_forall fun q => by push_cast; rfl)
  have hG_loc : DependsOnBall R_loc G_tilde := dependsOnBall_integralSoftMin hgb_loc
  obtain ⟨hG_mem, G_op, hD_mem, hInC, hΓ_eq⟩ := ch.inClassC_of_contDiff1_trans_local hG_c1 hH_nn hMv_nn
    (fun A => by rw [abs_of_nonneg (hG_range A).1]; exact (hG_range A).2)
    hG_grad G_t G'_t
    (fun j A => by dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])
    hGt_meas
    (fun j t => ⟨H_max, fun A => by
      dsimp only [G_t]
      rw [abs_of_nonneg (hG_range _).1]; exact (hG_range _).2⟩)
    hG'0_meas
    (fun j => ⟨(1 / β') * (M_Z' / Z_min), fun A => by
      dsimp only [G'_t]
      rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hβ), abs_div, abs_of_pos (hZ_t_pos j 0 A)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ hMZ'_nn (hZ'_b j 0 A) hZmin_pos (hZ_l j 0 A))
        (one_div_pos.2 hβ).le⟩)
    zero_lt_one hM₂_nn hU_shift.trans_alg
    (fun j t htIcc h0 ht => by
      have h0_eq : fockMulOp J b_onb hb_onb (fun q => (G_t j 0 (ch.A q) : ℂ)) h0 =
          fockMulOp J b_onb hb_onb (fun q => (G_tilde (ch.A q) : ℂ))
            (h0.ae_eq (Eventually.of_forall fun q => by dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])) :=
        fockMulOp_congr_ae J b_onb hb_onb _ _ (Eventually.of_forall fun q => by
          dsimp only [G_t]; rw [zero_smul, fieldTranslate_zero])
      rw [h0_eq]
      exact hU_shift.shift_eq j t htIcc G_tilde hG_loc hG_c1.continuous
        ⟨H_max, fun A => by rw [abs_of_nonneg (hG_range A).1]; exact (hG_range A).2⟩ _ ht)
    (fun j A t _ => hG_t_deriv j A t) hG'_lip
  have hΓ_bd : ∀ ψ : FockSpace ℌ, (⟪ψ, carreDuChamp G_op ψ⟫_ℂ).re ≤ M_v ^ 2 * ‖ψ‖ ^ 2 := fun ψ => by
    have hle := ch.carreDuChamp_le_of_pointwise hΓ_eq hG_c1 hG_grad hA_meas
      (B := fun _ => M_v ^ 2) (fun _ => integrable_const _)
      (Eventually.of_forall fun q => by
        have h1 := hι_contr (rieszGrad G_tilde (ch.A q))
        have h2 : ‖rieszGrad G_tilde (ch.A q)‖ ≤ M_v := by rw [norm_rieszGrad]; exact hG_grad (ch.A q)
        exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)) ψ
    rwa [integral_const, smul_eq_mul, Measure.real, stateMeasure_univ,
      ENNReal.toReal_ofReal (sq_nonneg ‖ψ‖), mul_comm] at hle
  refine ⟨hG_mem, G_op, fun j => fockMulOp J b_onb hb_onb (fun q => (G'_t j 0 (ch.A q) : ℂ)) (hD_mem j),
    hInC, hΓ_bd, lem_multiplier_vi J b_onb hb_onb hG_mem hInC hF_c1, ?_⟩
  exact exp_mem_inClassC J b_onb hb_onb (memLp_top_comp_real hG_mem hF_c1.continuous)
    (lem_multiplier_vi J b_onb hb_onb hG_mem hInC hF_c1)

end HardBallShiftAndSoftMin

end PauliFierzUV.PaperII.PartII
