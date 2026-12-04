import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.PaperI.FieldEnergy
import PauliFierzUV.PaperI.ModelAndScaling
import PauliFierzUV.PaperI.PeriodizationField
import PauliFierzUV.PaperI.PeriodizationQSpace
import PauliFierzUV.PaperI.QSpaceForm

/-!
# Paper I, Section 5 (`thm:periodization`): Periodization Principle

Paper I is arXiv:2610.34122. Building on `PeriodizationQSpace`, `PeriodizationField`,
`FieldEnergy`, `ModelAndScaling`, and `QSpaceForm`, this module proves Theorem 5.1
(`thm:periodization`) in full:

1. **Abstract electron coupling (`(W±)`) and Q-space ground-state energies**:
   - `ElectronCoupling n_e K` encoding a nonnegative quadratic form family `h_el[a]` with
     `a`-independent closed form domain and uniform `(W±)` bounds over `C(𝒞_e, ℝ³)`.
   - `couplingTotalEnergy`, `couplingGroundEnergyExt`, and `couplingGroundEnergy`, proved
     strictly independent of the choice of `J`-real orthonormal basis via `wisChangeBasis`.
   - Continuum (`hInfGroundEnergy`), torus (`hTorusGroundEnergy`), and inner-mode
     (`hInnerGroundEnergy`) ground-state energies.
2. **Theorem 5.1(a) and the two-sided uniform periodization principle**:
   - Adapted split `J`-real bases for `BallPhotonSpace = innerSubspace ⊕ innerSubspaceᗮ`
     and `TorusPhotonSpace L = TorusInnerSpace L ⊕ TorusOuterSpace L`.
   - Explicit threshold `L₀(δ, n_e, C_W) ≥ 119` depending only on `(δ, n_e, C_W)` such that
     for every `L ≥ L₀` and every nontrivial `ElectronCoupling n_e K` with constant `≤ C_W`,
     `((1 - δ) / (1 + δ)) E^L - δ ≤ E^∞ ≤ ((1 + δ) / (1 - δ)) E^L + δ`.
   - `paperI_theorem_5_1_a` and `paperI_theorem_5_1_a_limsup` (`limsup_L E^L ≤ E^∞`).
3. **Unitary identification `BallPhotonSpace ≃ₗᵢ[ℂ] BallFieldSpace`**:
   - `ballPhotonToFieldEquiv` intertwining reflection conjugation, frequency multiplication,
     form vectors `contFieldVec ↔ ballFormVec`, and the continuous Gaussian field version
     `contSmoothField ↔ bandContField`.
4. **Theorem 5.1(b) — Uniform periodization of `E_field^{ℝ³}(ρ)`**:
   - Scalar density coupling `rhoCoupling` for `g ∫ ρ |A|²` with `supp ρ ⊆ 𝒞_e`.
   - Exact identifications `hTorusGroundEnergy (rhoCoupling ...) = torusFieldEnergy` and
     `hInfGroundEnergy (rhoCoupling ...) = workingContFieldEnergyFock`.
   - Uniform two-sided convergence (`paperI_theorem_5_1_b_uniform`) and pointwise limit
     `tendsto_torusFieldEnergy_workingContFieldEnergyFock` (`paperI_theorem_5_1_b_tendsto`).
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory Filter Topology Real Set ContinuousMap
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.MinimalCoupling
open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Statements

/-! ### Section 1: Abstract Electron Coupling `(W±)` and Basis-Independent Q-Space Ground Energy -/

section AbstractElectronCoupling

/-- Abstract electron coupling family `h_el[a] ≥ 0` on a complex Hilbert space `K` with
`a`-independent closed form domain `dom` and uniform `(W±)` bounds over `FieldContSpace n_e`
(Paper I, Section 5.1, `(eq:W)`). -/
structure ElectronCoupling (n_e : ℝ) (K : Type u)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  dom : Submodule ℂ K
  form : FieldContSpace n_e → SemiboundedForm K
  form_dom : ∀ a, (form a).domain = dom
  form_nonneg : ∀ a (u : (form a).domain), 0 ≤ (form a).eval u
  form0_isClosed : (form 0).IsClosed
  sesq_cont : ∀ u v : dom, Continuous fun a : FieldContSpace n_e =>
    (form a).toSesq ⟨u.1, (form_dom a).symm ▸ u.2⟩ ⟨v.1, (form_dom a).symm ▸ v.2⟩
  C_W : ℝ
  C_W_nonneg : 0 ≤ C_W
  lower_W : ∀ (a b : FieldContSpace n_e) {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ u : dom,
    (1 - δ) * (form a).eval ⟨u.1, (form_dom a).symm ▸ u.2⟩ -
        (C_W / δ) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2 ≤
      (form (a + b)).eval ⟨u.1, (form_dom (a + b)).symm ▸ u.2⟩
  upper_W : ∀ (a b : FieldContSpace n_e) {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ u : dom,
    (form (a + b)).eval ⟨u.1, (form_dom (a + b)).symm ▸ u.2⟩ ≤
      (1 + δ) * (form a).eval ⟨u.1, (form_dom a).symm ▸ u.2⟩ +
        C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖u.1‖ ^ 2

variable {n_e : ℝ} {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Shift `1` is coercive for `E.form 0` since `E.form 0 ≥ 0`. -/
lemma ElectronCoupling.form0_coercive (E : ElectronCoupling n_e K) :
    (E.form 0).IsCoerciveShift 1 := fun u => by
  linarith [E.form_nonneg 0 u]

/-- Hilbert form space `FormSpace (E.form 0) 1` associated to `E.form 0`. -/
abbrev FormH (E : ElectronCoupling n_e K) : Type u :=
  SemiboundedForm.FormSpace (E.form 0) 1 E.form0_coercive

instance (E : ElectronCoupling n_e K) : CompleteSpace (FormH E) :=
  E.form0_isClosed.completeSpace E.form0_coercive

/-- Contractive continuous linear embedding `FormH E →L[ℂ] K`. -/
def formToHilbert (E : ElectronCoupling n_e K) : FormH E →L[ℂ] K :=
  SemiboundedForm.FormSpace.toHilbert (E.form 0) 1 E.form0_coercive

lemma formToHilbert_apply (E : ElectronCoupling n_e K) (u : FormH E) :
    formToHilbert E u = u.val.1 := rfl

/-- Embed `u : FormH E` into `(E.form a).domain`. -/
def ElectronCoupling.toFormDom (E : ElectronCoupling n_e K) (a : FieldContSpace n_e)
    (u : FormH E) : (E.form a).domain :=
  ⟨u.val.1, (E.form_dom a).symm ▸ (E.form_dom 0) ▸ u.val.2⟩

/-- Embed `u : FormH E` into `E.dom`. -/
def ElectronCoupling.toDom (E : ElectronCoupling n_e K) (u : FormH E) : E.dom :=
  ⟨u.val.1, (E.form_dom 0) ▸ u.val.2⟩

/-- Sesquilinear form `E.form a` pulled back to `FormH E`. -/
def ElectronCoupling.sesqForm (E : ElectronCoupling n_e K) (a : FieldContSpace n_e)
    (u v : FormH E) : ℂ :=
  (E.form a).toSesq (E.toFormDom a u) (E.toFormDom a v)

/-- Quadratic form evaluation `E.form a` on `FormH E`. -/
def ElectronCoupling.evalForm (E : ElectronCoupling n_e K) (a : FieldContSpace n_e)
    (u : FormH E) : ℝ :=
  (E.form a).eval (E.toFormDom a u)

lemma ElectronCoupling.sesqForm_re_eq_evalForm (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u : FormH E) :
    (E.sesqForm a u u).re = E.evalForm a u := rfl

lemma ElectronCoupling.evalForm_nonneg (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u : FormH E) :
    0 ≤ E.evalForm a u :=
  E.form_nonneg a (E.toFormDom a u)

lemma ElectronCoupling.evalForm_smul (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (c : ℂ) (u : FormH E) :
    E.evalForm a (c • u) = ‖c‖ ^ 2 * E.evalForm a u := by
  have hdom : E.toFormDom a (c • u) = c • E.toFormDom a u := Subtype.ext rfl
  unfold ElectronCoupling.evalForm
  rw [hdom]
  exact (E.form a).eval_smul c (E.toFormDom a u)

lemma ElectronCoupling.sesqForm_add_left (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u₁ u₂ v : FormH E) :
    E.sesqForm a (u₁ + u₂) v = E.sesqForm a u₁ v + E.sesqForm a u₂ v := by
  have hdom : E.toFormDom a (u₁ + u₂) = E.toFormDom a u₁ + E.toFormDom a u₂ := Subtype.ext rfl
  unfold ElectronCoupling.sesqForm
  rw [hdom, map_add, LinearMap.add_apply]

lemma ElectronCoupling.sesqForm_smul_left (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (c : ℂ) (u v : FormH E) :
    E.sesqForm a (c • u) v = conj c * E.sesqForm a u v := by
  have hdom : E.toFormDom a (c • u) = c • E.toFormDom a u := Subtype.ext rfl
  unfold ElectronCoupling.sesqForm
  rw [hdom, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

lemma ElectronCoupling.sesqForm_add_right (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u v₁ v₂ : FormH E) :
    E.sesqForm a u (v₁ + v₂) = E.sesqForm a u v₁ + E.sesqForm a u v₂ := by
  have hdom : E.toFormDom a (v₁ + v₂) = E.toFormDom a v₁ + E.toFormDom a v₂ := Subtype.ext rfl
  unfold ElectronCoupling.sesqForm
  rw [hdom, map_add]

lemma ElectronCoupling.sesqForm_smul_right (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (c : ℂ) (u v : FormH E) :
    E.sesqForm a u (c • v) = c * E.sesqForm a u v := by
  have hdom : E.toFormDom a (c • v) = c • E.toFormDom a v := Subtype.ext rfl
  unfold ElectronCoupling.sesqForm
  rw [hdom, map_smul, smul_eq_mul]

lemma ElectronCoupling.sesqForm_symm (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u v : FormH E) :
    E.sesqForm a v u = conj (E.sesqForm a u v) :=
  ((E.form a).isHermitian (E.toFormDom a u) (E.toFormDom a v)).symm

lemma ElectronCoupling.sesqForm_cont (E : ElectronCoupling n_e K) (u v : FormH E) :
    Continuous fun a : FieldContSpace n_e => E.sesqForm a u v :=
  E.sesq_cont (E.toDom u) (E.toDom v)

/-- Uniform quadratic bound `E.evalForm a u ≤ (2 + 2 C_W) (1 + ‖a‖²) ‖u‖²_{FormH E}` from `(W+)`. -/
lemma ElectronCoupling.evalForm_le (E : ElectronCoupling n_e K)
    (a : FieldContSpace n_e) (u : FormH E) :
    E.evalForm a u ≤ (2 + 2 * E.C_W) * (1 + ‖a‖ ^ 2) * ‖u‖ ^ 2 := by
  have hu := E.upper_W 0 a one_pos le_rfl (E.toDom u)
  rw [zero_add] at hu
  have h1 : (E.form 0).eval ⟨(E.toDom u).1, (E.form_dom 0).symm ▸ (E.toDom u).2⟩ =
      (E.form 0).eval u.val := congrArg (E.form 0).eval (Subtype.ext rfl)
  have h2 : (E.form a).eval ⟨(E.toDom u).1, (E.form_dom a).symm ▸ (E.toDom u).2⟩ =
      E.evalForm a u := congrArg (E.form a).eval (Subtype.ext rfl)
  rw [h1, h2] at hu
  dsimp only [ElectronCoupling.toDom] at hu
  have hnorm : ‖u‖ ^ 2 = (E.form 0).eval u.val + 1 * ‖u.val.1‖ ^ 2 :=
    SemiboundedForm.FormSpace.norm_sq_eq u
  have h0 : 0 ≤ (E.form 0).eval u.val := E.form_nonneg 0 u.val
  have hCW : 0 ≤ E.C_W := E.C_W_nonneg
  have ha : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hu1 : 0 ≤ ‖u.val.1‖ ^ 2 := sq_nonneg _
  have h1inv : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
  rw [h1inv] at hu
  nlinarith [mul_nonneg hCW ha, mul_nonneg h0 ha, mul_nonneg hu1 ha,
    mul_nonneg hCW h0, mul_nonneg hCW hu1, mul_nonneg (mul_nonneg hCW ha) h0]

lemma ElectronCoupling.lower_W_evalForm (E : ElectronCoupling n_e K)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : FormH E) :
    (1 - δ) * E.evalForm a u ≤
      E.evalForm (a + b) u + (E.C_W / δ) * ‖b‖ ^ 2 * ‖formToHilbert E u‖ ^ 2 := by
  have h := E.lower_W a b hδ0 hδ1 (E.toDom u)
  have ha : (E.form a).eval ⟨(E.toDom u).1, (E.form_dom a).symm ▸ (E.toDom u).2⟩ =
      E.evalForm a u := congrArg (E.form a).eval (Subtype.ext rfl)
  have hab : (E.form (a + b)).eval ⟨(E.toDom u).1, (E.form_dom (a + b)).symm ▸ (E.toDom u).2⟩ =
      E.evalForm (a + b) u := congrArg (E.form (a + b)).eval (Subtype.ext rfl)
  rw [ha, hab] at h
  dsimp only [ElectronCoupling.toDom] at h
  change (1 - δ) * E.evalForm a u ≤ E.evalForm (a + b) u + (E.C_W / δ) * ‖b‖ ^ 2 * ‖u.val.1‖ ^ 2
  linarith

lemma ElectronCoupling.upper_W_evalForm (E : ElectronCoupling n_e K)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : FormH E) :
    E.evalForm (a + b) u ≤
      (1 + δ) * E.evalForm a u + E.C_W * (1 + δ⁻¹) * ‖b‖ ^ 2 * ‖formToHilbert E u‖ ^ 2 := by
  have h := E.upper_W a b hδ0 hδ1 (E.toDom u)
  have ha : (E.form a).eval ⟨(E.toDom u).1, (E.form_dom a).symm ▸ (E.toDom u).2⟩ =
      E.evalForm a u := congrArg (E.form a).eval (Subtype.ext rfl)
  have hab : (E.form (a + b)).eval ⟨(E.toDom u).1, (E.form_dom (a + b)).symm ▸ (E.toDom u).2⟩ =
      E.evalForm (a + b) u := congrArg (E.form (a + b)).eval (Subtype.ext rfl)
  rw [ha, hab] at h
  exact h

private lemma clm_compLp_smul {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (c : ℂ) (f : Lp E 2 μ) :
    L.compLp (c • f) = c • L.compLp f :=
  (L.compLpₗ 2 μ).map_smul c f

/-- Scaling of `dGammaTensorForm` under scalar multiplication `c • Ψ`. -/
lemma dGammaTensorForm_smul {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {ι : Type*}
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (c : ℂ) (Ψ : Lp K 2 (qMeasure ι)) :
    dGammaTensorForm J b hb T hT0 (c • Ψ) =
      ENNReal.ofReal (‖c‖ ^ 2) * dGammaTensorForm J b hb T hT0 Ψ := by
  unfold dGammaTensorForm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun α => ?_
  rw [clm_compLp_smul]
  exact dGammaQExt_smul J b hb T hT0 c _

/-- Total Q-space quadratic form energy `(dΓ(T) ⊗ 1 + ∫⊕ h_el[A_q] dμ)[Φ]` in `ℝ≥0∞`. -/
def couplingTotalEnergy {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K)
    (Φ : Lp (FormH E) 2 (qMeasure ι)) : ℝ≥0∞ :=
  dGammaTensorForm J b hb T hT0 ((formToHilbert E).compLp Φ) +
    ∫⁻ q, ENNReal.ofReal (E.evalForm ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q)
      ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι

/-- Extended-real ground-state energy `inf_{‖Φ‖_K = 1} couplingTotalEnergy Φ` in `ℝ≥0∞`. -/
def couplingGroundEnergyExt {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) : ℝ≥0∞ :=
  ⨅ (Φ : Lp (FormH E) 2 (qMeasure ι)) (_ : ‖(formToHilbert E).compLp Φ‖ = 1),
    couplingTotalEnergy J b hb T hT0 F E Φ

/-- Real-valued ground-state energy `inf σ(dΓ(T) ⊗ 1 + ∫⊕ h_el[A_q] dμ)`. -/
def couplingGroundEnergy {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) : ℝ :=
  (couplingGroundEnergyExt J b hb T hT0 F E).toReal

lemma couplingGroundEnergy_nonneg {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) :
    0 ≤ couplingGroundEnergy J b hb T hT0 F E :=
  ENNReal.toReal_nonneg

/-- Scaling of `couplingTotalEnergy` under `c • Φ`. -/
lemma couplingTotalEnergy_smul {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K)
    (c : ℂ) (Φ : Lp (FormH E) 2 (qMeasure ι)) :
    couplingTotalEnergy J b hb T hT0 F E (c • Φ) =
      ENNReal.ofReal (‖c‖ ^ 2) * couplingTotalEnergy J b hb T hT0 F E Φ := by
  unfold couplingTotalEnergy
  rw [clm_compLp_smul, dGammaTensorForm_smul, mul_add]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c Φ] with q hq
  rw [hq, Pi.smul_apply, E.evalForm_smul, ENNReal.ofReal_mul (sq_nonneg ‖c‖)]

/-- Homogeneity / Rayleigh-quotient inequality for `couplingGroundEnergyExt`:
valid for EVERY `Φ : Lp (FormH E) 2 (qMeasure ι)` without normalization or finiteness hypotheses. -/
theorem couplingGroundEnergyExt_mul_norm_sq_le {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K)
    (Φ : Lp (FormH E) 2 (qMeasure ι)) :
    couplingGroundEnergyExt J b hb T hT0 F E * ENNReal.ofReal (‖(formToHilbert E).compLp Φ‖ ^ 2) ≤
      couplingTotalEnergy J b hb T hT0 F E Φ := by
  set r : ℝ := ‖(formToHilbert E).compLp Φ‖
  by_cases hr : r = 0
  · simp [hr, r]
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = r⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    have hnorm1 : ‖(formToHilbert E).compLp (c • Φ)‖ = 1 := by
      rw [clm_compLp_smul, norm_smul, hc_norm]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hle : couplingGroundEnergyExt J b hb T hT0 F E ≤
        couplingTotalEnergy J b hb T hT0 F E (c • Φ) :=
      iInf₂_le (c • Φ) hnorm1
    rw [couplingTotalEnergy_smul, hc_norm] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le (a := ENNReal.ofReal (r ^ 2)))
    refine hmul.trans_eq ?_
    rw [mul_comm (ENNReal.ofReal (r⁻¹ ^ 2)), mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'),
      ENNReal.ofReal_one, mul_one]

/-- Exact basis-invariance of `couplingTotalEnergy` under `wisChangeBasis`. -/
theorem couplingTotalEnergy_wisChangeBasis {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K)
    (Φ : Lp (FormH E) 2 (qMeasure ι₁)) :
    couplingTotalEnergy J b₂ hb₂ T hT0 F E
        (lpTensorUnitary (K := FormH E) (wisChangeBasis J b₁ hb₁ b₂ hb₂) Φ) =
      couplingTotalEnergy J b₁ hb₁ T hT0 F E Φ := by
  unfold couplingTotalEnergy
  congr 1
  · rw [compLp_lpTensorUnitary, dGammaTensorForm_wisChangeBasis]
  · refine (wisChangeBasis_lintegral_form_eq J b₁ hb₁ b₂ hb₂
      (F.fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e)
      (F.fieldLp b₂ : QSpace ι₂ → FieldContSpace n_e)
      SmoothFieldFamily.approxLen F.approxVec F.approxVec_isReal
      (SmoothFieldFamily.approxWeight n_e hn)
      (F.tendstoInMeasure_approx b₁ hb₁) (F.tendstoInMeasure_approx b₂ hb₂)
      E.sesqForm E.sesqForm_add_left E.sesqForm_smul_left
      E.sesqForm_add_right E.sesqForm_smul_right E.sesqForm_symm
      (fun a u => E.evalForm_nonneg a u) E.sesqForm_cont
      (C := 2 + 2 * E.C_W) (by linarith [E.C_W_nonneg])
      (fun a u => E.evalForm_le a u) Φ).symm

/-- `couplingGroundEnergyExt` is strictly independent of the choice of `J`-real Hilbert basis. -/
theorem couplingGroundEnergyExt_basis_indep {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) :
    couplingGroundEnergyExt J b₁ hb₁ T hT0 F E =
      couplingGroundEnergyExt J b₂ hb₂ T hT0 F E := by
  let V := wisChangeBasis J b₁ hb₁ b₂ hb₂
  let U := lpTensorUnitary (K := FormH E) V
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Φ₂ => le_iInf fun hΦ₂ => ?_
    have hnorm : ‖(formToHilbert E).compLp (U.symm Φ₂)‖ = 1 := by
      have hcomp := congrArg (fun x => ‖x‖) (compLp_lpTensorUnitary V (formToHilbert E) (U.symm Φ₂))
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at hcomp
      rw [← hcomp, hΦ₂]
    have htot := couplingTotalEnergy_wisChangeBasis J b₁ hb₁ b₂ hb₂ T hT0 F E (U.symm Φ₂)
    change couplingTotalEnergy J b₂ hb₂ T hT0 F E (U (U.symm Φ₂)) =
      couplingTotalEnergy J b₁ hb₁ T hT0 F E (U.symm Φ₂) at htot
    rw [LinearIsometryEquiv.apply_symm_apply] at htot
    rw [htot]
    exact iInf₂_le (U.symm Φ₂) hnorm
  · refine le_iInf fun Φ₁ => le_iInf fun hΦ₁ => ?_
    have hnorm : ‖(formToHilbert E).compLp (U Φ₁)‖ = 1 := by
      rw [compLp_lpTensorUnitary, LinearIsometryEquiv.norm_map, hΦ₁]
    rw [← couplingTotalEnergy_wisChangeBasis J b₁ hb₁ b₂ hb₂ T hT0 F E Φ₁]
    exact iInf₂_le (U Φ₁) hnorm

/-- `couplingGroundEnergy` is strictly independent of the choice of `J`-real Hilbert basis. -/
theorem couplingGroundEnergy_basis_indep {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) :
    couplingGroundEnergy J b₁ hb₁ T hT0 F E =
      couplingGroundEnergy J b₂ hb₂ T hT0 F E :=
  congrArg ENNReal.toReal (couplingGroundEnergyExt_basis_indep J b₁ hb₁ b₂ hb₂ T hT0 F E)

/-- Unitary invariance of `couplingGroundEnergyExt` under a `J`-intertwining unitary `U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂`. -/
theorem couplingGroundEnergyExt_mapUnitary {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (J₁ : Conjugation ℌ₁) (J₂ : Conjugation ℌ₂)
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (hJU : ∀ x, J₂.toEquiv (U x) = U (J₁.toEquiv x))
    {ι : Type*} (b₁ : HilbertBasis ι ℂ ℌ₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (T : SelfAdjointOperator ℌ₁) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hUT0 : (SelfAdjointOperator.conjUnitary U T).toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ₁ J₁ n_e hn)
    (E : ElectronCoupling n_e K) :
    couplingGroundEnergyExt J₂ (hilbertBasisMap b₁ U)
        (fun i => by rw [hilbertBasisMap_apply, hJU, hb₁ i])
        (SelfAdjointOperator.conjUnitary U T) hUT0 (F.mapUnitary U hJU) E =
      couplingGroundEnergyExt J₁ b₁ hb₁ T hT0 F E := by
  unfold couplingGroundEnergyExt
  refine iInf_congr fun Φ => iInf_congr fun _ => ?_
  unfold couplingTotalEnergy
  rw [dGammaTensorForm_map_unitary J₁ b₁ hb₁ J₂ U hJU T hT0 hUT0,
    SmoothFieldFamily.mapUnitary_fieldLp F U hJU b₁ (hilbertBasisMap b₁ U) (fun _ => rfl)]

/-- Finiteness of `couplingGroundEnergyExt` whenever `E.dom` is nontrivial (vacuum × electron trial state). -/
theorem couplingGroundEnergyExt_lt_top {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) (hE : ∃ u : E.dom, u.1 ≠ 0) :
    couplingGroundEnergyExt J b hb T hT0 F E < ⊤ := by
  obtain ⟨u, hu_ne⟩ := hE
  have hu_pos : 0 < ‖u.1‖ := norm_pos_iff.2 hu_ne
  let u₀ : FormH E :=
    ⟨⟨((‖u.1‖⁻¹ : ℝ) : ℂ) • u.1,
      (E.form 0).domain.smul_mem _ ((E.form_dom 0).symm ▸ u.2)⟩⟩
  have hu₀_norm : ‖formToHilbert E u₀‖ = 1 := by
    change ‖((‖u.1‖⁻¹ : ℝ) : ℂ) • u.1‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le)]
    exact inv_mul_cancel₀ hu_pos.ne'
  let vacQ : Lp ℂ 2 (qMeasure ι) := wisEquiv J b hb (vacuum ℌ)
  have hvac_ae : (vacQ : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun _ => 1 := by
    have h0 : vacuum ℌ = expVec (0 : ℌ) := expVec_zero.symm
    have h1 : vacQ = wickExp (b.repr 0) := by
      dsimp only [vacQ]; rw [h0, wisEquiv_expVec]
    rw [h1, map_zero]
    have h2 : (0 : lp (fun _ : ι => ℂ) 2) = ofFinsuppLp (0 : ι →₀ ℂ) := by
      ext i; simp [ofFinsuppLp_apply]
    rw [h2, wickExp_ofFinsuppLp]
    filter_upwards [wickExpFin_coeFn (0 : ι →₀ ℂ)] with q hq
    rw [hq]; simp [wickExpFinFun]
  let Φ₀ : Lp (FormH E) 2 (qMeasure ι) := prodState vacQ u₀
  have hcomp : (formToHilbert E).compLp Φ₀ = prodState vacQ (formToHilbert E u₀) := by
    apply Lp.ext
    filter_upwards [(formToHilbert E).coeFn_compLp Φ₀, prodState_coeFn vacQ u₀,
      prodState_coeFn vacQ (formToHilbert E u₀)] with q h1 h2 h3
    rw [h1, h2, h3, map_smul]
  have hΦ₀_norm : ‖(formToHilbert E).compLp Φ₀‖ = 1 := by
    rw [hcomp, norm_prodState, show ‖vacQ‖ = 1 from by
      dsimp only [vacQ]; rw [(wisEquiv J b hb).norm_map, norm_vacuum], hu₀_norm, mul_one]
  refine (iInf₂_le Φ₀ hΦ₀_norm).trans_lt ?_
  unfold couplingTotalEnergy
  have hdG : dGammaTensorForm J b hb T hT0 ((formToHilbert E).compLp Φ₀) = 0 := by
    rw [hcomp, dGammaTensorForm_prodState]
    have hvac_dG : dGammaQExt J b hb T hT0 vacQ = 0 := by
      have hdom : vacuum ℌ ∈ (dGamma T).toPMap.domain := by
        have h := expVec_mem_dGamma T (0 : T.toPMap.domain)
        simpa only [Submodule.coe_zero, expVec_zero] using h
      have hqmem : (wisEquiv J b hb).symm vacQ ∈
          ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain := by
        dsimp only [vacQ]
        rw [(wisEquiv J b hb).symm_apply_apply]
        exact ((dGamma T).form_hasFormCore_domain _).le_domain hdom
      unfold dGammaQExt
      rw [dite_eq_left hqmem]
      have hsymm : (wisEquiv J b hb).symm vacQ = vacuum ℌ :=
        (wisEquiv J b hb).symm_apply_apply _
      have hev : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval
          ⟨(wisEquiv J b hb).symm vacQ, hqmem⟩ = 0 := by
        have h1 : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval
            ⟨(wisEquiv J b hb).symm vacQ, hqmem⟩ =
            ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval
              ⟨vacuum ℌ, ((dGamma T).form_hasFormCore_domain _).le_domain hdom⟩ :=
          congrArg _ (Subtype.ext hsymm)
        rw [h1, (dGamma T).form_eval_domain _ ⟨vacuum ℌ, hdom⟩]
        have hzero : (dGamma T).toPMap ⟨vacuum ℌ, hdom⟩ = 0 := by
          refine lp.ext (funext fun n => ?_)
          rw [dGamma_apply]
          cases n with
          | zero =>
            have hv0 : vacuum ℌ 0 ∈ (dGammaSectorPre 0 T.toPMap).domain := by
              rw [vacuum_apply_zero, ← SymHilbert.symPow_zero_eq_vacuumZero (0 : ℌ)]
              exact symPow_mem_symCore (0 : T.toPMap.domain)
            rw [((dGammaSectorPre_le_dGammaSector 0 T).2 (x := ⟨vacuum ℌ 0, hv0⟩) rfl).symm]
            exact dGammaSectorPre_zero _ _
          | succ m =>
            have h0s : (⟨vacuum ℌ (m + 1), hdom.1 (m + 1)⟩ :
                (dGammaSector (m + 1) T).toPMap.domain) = 0 :=
              Subtype.ext (vacuum_apply_succ m)
            rw [h0s, LinearPMap.map_zero]; rfl
        rw [hzero, inner_zero_right, Complex.zero_re]
      rw [hev, ENNReal.ofReal_zero]
    rw [hvac_dG, mul_zero]
  rw [hdG, zero_add]
  have hle_int : ∫⁻ q, ENNReal.ofReal (E.evalForm ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q)
        ((Φ₀ : QSpace ι → FormH E) q)) ∂qMeasure ι ≤
      ENNReal.ofReal ((2 + 2 * E.C_W) * ‖u₀‖ ^ 2) *
        (1 + ∫⁻ q, ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2) ∂qMeasure ι) := by
    have hCnn : 0 ≤ (2 + 2 * E.C_W) * ‖u₀‖ ^ 2 := by
      have := E.C_W_nonneg; positivity
    have hae : (fun q => ENNReal.ofReal (E.evalForm ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q)
          ((Φ₀ : QSpace ι → FormH E) q))) ≤ᵐ[qMeasure ι]
        fun q => ENNReal.ofReal ((2 + 2 * E.C_W) * ‖u₀‖ ^ 2) *
          (1 + ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2)) := by
      filter_upwards [prodState_coeFn vacQ u₀, hvac_ae] with q h1 h2
      rw [h1, h2, one_smul]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ← ENNReal.ofReal_mul hCnn]
      apply ENNReal.ofReal_le_ofReal
      have hbd := E.evalForm_le ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q) u₀
      linarith
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine hle_int.trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩)
  exact (F.lintegral_fieldLp_norm_sq_le b).trans_lt ENNReal.ofReal_lt_top

lemma ofReal_couplingGroundEnergy {ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {hn : 0 < n_e} (F : SmoothFieldFamily ℌ J n_e hn)
    (E : ElectronCoupling n_e K) (hE : ∃ u : E.dom, u.1 ≠ 0) :
    ENNReal.ofReal (couplingGroundEnergy J b hb T hT0 F E) =
      couplingGroundEnergyExt J b hb T hT0 F E :=
  ENNReal.ofReal_toReal (couplingGroundEnergyExt_lt_top J b hb T hT0 F E hE).ne

/-! #### Canonical Continuum, Torus, and Inner-Mode Ground-State Energies -/

/-- Canonical continuum ground-state energy `inf σ(h^∞)` in `ℝ≥0∞`. -/
def hInfGroundEnergyExt {hn : 0 < n_e} (E : ElectronCoupling n_e K) : ℝ≥0∞ :=
  let h := exists_real_hilbertBasis ballConj
  couplingGroundEnergyExt ballConj (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))
    ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero (contSmoothField n_e hn) E

/-- Canonical continuum ground-state energy `inf σ(h^∞)` in `ℝ` (Paper I, Section 5.1). -/
def hInfGroundEnergy {hn : 0 < n_e} (E : ElectronCoupling n_e K) : ℝ :=
  (hInfGroundEnergyExt (hn := hn) E).toReal

/-- Canonical torus ground-state energy `inf σ(h^L)` in `ℝ≥0∞`. -/
def hTorusGroundEnergyExt (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K) : ℝ≥0∞ :=
  let h := exists_real_hilbertBasis (torusConj L)
  couplingGroundEnergyExt (torusConj L) (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))
    (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) (torusSmoothField L n_e hn) E

/-- Canonical torus ground-state energy `inf σ(h^L)` in `ℝ` (Paper I, Section 5.1). -/
def hTorusGroundEnergy (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K) : ℝ :=
  (hTorusGroundEnergyExt L (hn := hn) E).toReal

/-- Canonical inner-mode ground-state energy `inf σ(h^ℳ)` in `ℝ≥0∞`. -/
def hInnerGroundEnergyExt {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) : ℝ≥0∞ :=
  let h := exists_real_hilbertBasis (torusInnerConj hL)
  couplingGroundEnergyExt (torusInnerConj hL) (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))
    (torusInnerFreqOp hL) (torusInnerFreqOp_isSemiboundedBelow_zero hL)
    (torusInnerSmoothField L hL n_e hn) E

/-- Canonical inner-mode ground-state energy `inf σ(h^ℳ)` in `ℝ` (Paper I, Section 5.4). -/
def hInnerGroundEnergy {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) : ℝ :=
  (hInnerGroundEnergyExt hL (hn := hn) E).toReal

lemma hInfGroundEnergyExt_eq {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    {ι : Type*} (b : HilbertBasis ι ℂ BallPhotonSpace)
    (hb : ∀ i, ballConj.toEquiv (b i) = b i) :
    hInfGroundEnergyExt (hn := hn) E =
      couplingGroundEnergyExt ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero
        (contSmoothField n_e hn) E :=
  couplingGroundEnergyExt_basis_indep ballConj _ _ b hb _ _ _ E

lemma hInfGroundEnergy_eq {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    {ι : Type*} (b : HilbertBasis ι ℂ BallPhotonSpace)
    (hb : ∀ i, ballConj.toEquiv (b i) = b i) :
    hInfGroundEnergy (hn := hn) E =
      couplingGroundEnergy ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero
        (contSmoothField n_e hn) E :=
  congrArg ENNReal.toReal (hInfGroundEnergyExt_eq E b hb)

lemma hTorusGroundEnergyExt_eq (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    {ι : Type*} (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (hb : ∀ i, (torusConj L).toEquiv (b i) = b i) :
    hTorusGroundEnergyExt L (hn := hn) E =
      couplingGroundEnergyExt (torusConj L) b hb (torusFreqOp L)
        (torusFreqOp_isSemiboundedBelow_zero L) (torusSmoothField L n_e hn) E :=
  couplingGroundEnergyExt_basis_indep (torusConj L) _ _ b hb _ _ _ E

lemma hTorusGroundEnergy_eq (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    {ι : Type*} (b : HilbertBasis ι ℂ (TorusPhotonSpace L))
    (hb : ∀ i, (torusConj L).toEquiv (b i) = b i) :
    hTorusGroundEnergy L (hn := hn) E =
      couplingGroundEnergy (torusConj L) b hb (torusFreqOp L)
        (torusFreqOp_isSemiboundedBelow_zero L) (torusSmoothField L n_e hn) E :=
  congrArg ENNReal.toReal (hTorusGroundEnergyExt_eq L E b hb)

lemma hInnerGroundEnergyExt_eq {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {ι : Type*} (b : HilbertBasis ι ℂ (TorusInnerSpace L))
    (hb : ∀ i, (torusInnerConj hL).toEquiv (b i) = b i) :
    hInnerGroundEnergyExt hL (hn := hn) E =
      couplingGroundEnergyExt (torusInnerConj hL) b hb (torusInnerFreqOp hL)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL) (torusInnerSmoothField L hL n_e hn) E :=
  couplingGroundEnergyExt_basis_indep (torusInnerConj hL) _ _ b hb _ _ _ E

lemma hInnerGroundEnergy_eq {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {ι : Type*} (b : HilbertBasis ι ℂ (TorusInnerSpace L))
    (hb : ∀ i, (torusInnerConj hL).toEquiv (b i) = b i) :
    hInnerGroundEnergy hL (hn := hn) E =
      couplingGroundEnergy (torusInnerConj hL) b hb (torusInnerFreqOp hL)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL) (torusInnerSmoothField L hL n_e hn) E :=
  congrArg ENNReal.toReal (hInnerGroundEnergyExt_eq hL E b hb)

lemma hInfGroundEnergy_nonneg {hn : 0 < n_e} (E : ElectronCoupling n_e K) :
    0 ≤ hInfGroundEnergy (hn := hn) E := ENNReal.toReal_nonneg

lemma hTorusGroundEnergy_nonneg (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K) :
    0 ≤ hTorusGroundEnergy L (hn := hn) E := ENNReal.toReal_nonneg

lemma hInnerGroundEnergy_nonneg {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) :
    0 ≤ hInnerGroundEnergy hL (hn := hn) E := ENNReal.toReal_nonneg

lemma ofReal_hInfGroundEnergy {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    (hE : ∃ u : E.dom, u.1 ≠ 0) :
    ENNReal.ofReal (hInfGroundEnergy (hn := hn) E) = hInfGroundEnergyExt (hn := hn) E :=
  ofReal_couplingGroundEnergy ballConj _ _ _ _ _ E hE

lemma ofReal_hTorusGroundEnergy (L : ℕ) {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    (hE : ∃ u : E.dom, u.1 ≠ 0) :
    ENNReal.ofReal (hTorusGroundEnergy L (hn := hn) E) = hTorusGroundEnergyExt L (hn := hn) E :=
  ofReal_couplingGroundEnergy (torusConj L) _ _ _ _ _ E hE

lemma ofReal_hInnerGroundEnergy {L : ℕ} (hL : 1 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) (hE : ∃ u : E.dom, u.1 ≠ 0) :
    ENNReal.ofReal (hInnerGroundEnergy hL (hn := hn) E) = hInnerGroundEnergyExt hL (hn := hn) E :=
  ofReal_couplingGroundEnergy (torusInnerConj hL) _ _ _ _ _ E hE

end AbstractElectronCoupling

/-! ### Section 2: Proof of Theorem 5.1(a) and the Two-Sided Uniform Periodization Principle -/

section PeriodizationPrinciple

/-- Combine Hilbert bases `b₁` of `H₁` and `b₂` of `H₂` into a Hilbert basis of `ℌ` via
an orthogonal splitting `E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ`. -/
private def splitHilbertBasis {H₁ H₂ ℌ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ) :
    HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ := by
  classical
  exact HilbertBasis.mk
    (v := fun x : ι₁ ⊕ ι₂ => match x with
      | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
      | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j)))
    (by
      rw [orthonormal_iff_ite]
      intro x y
      cases x with
      | inl i =>
        cases y with
        | inl i' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply, (orthonormal_iff_ite.1 b₁.orthonormal) i i']
        | inr j' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply]
      | inr j =>
        cases y with
        | inl i' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply]
        | inr j' =>
          rw [E.inner_map_map]
          simp [WithLp.prod_inner_apply, (orthonormal_iff_ite.1 b₂.orthonormal) j j'])
    (by
      intro v _
      set p := E.symm v
      have hv_eq : v = E (WithLp.toLp 2 (p.ofLp.1, 0)) + E (WithLp.toLp 2 (0, p.ofLp.2)) := by
        rw [← map_add]
        have hp : WithLp.toLp 2 (p.ofLp.1, (0 : H₂)) + WithLp.toLp 2 ((0 : H₁), p.ofLp.2) = p := by
          apply (WithLp.equiv 2 (H₁ × H₂)).injective; ext <;> simp
        rw [hp, E.apply_symm_apply]
      rw [hv_eq]
      refine Submodule.add_mem _ ?_ ?_
      · let L₁ : H₁ →L[ℂ] ℌ :=
          E.toLinearIsometry.toContinuousLinearMap.comp
            (LinearMap.mkContinuous
              ({ toFun := fun x₁ => WithLp.toLp 2 (x₁, (0 : H₂))
                 map_add' := fun a c => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext rfl (add_zero (0 : H₂)).symm
                 map_smul' := fun c a => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext rfl (by simp) } : H₁ →ₗ[ℂ] WithLp 2 (H₁ × H₂))
              1 fun x₁ => by
                rw [one_mul]
                change ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ ≤ ‖x₁‖
                have hsq : ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ ^ 2 = ‖x₁‖ ^ 2 := by
                  rw [WithLp.prod_norm_sq_eq_of_L2]; simp
                have h1 : 0 ≤ ‖WithLp.toLp 2 (x₁, (0 : H₂))‖ := norm_nonneg _
                have h2 : 0 ≤ ‖x₁‖ := norm_nonneg _
                nlinarith)
        have hmem1 : p.ofLp.1 ∈ (Submodule.span ℂ (Set.range b₁)).topologicalClosure := by
          rw [b₁.dense_span]; trivial
        have hsub1 : L₁ '' (Submodule.span ℂ (Set.range b₁) : Set H₁) ⊆
            (Submodule.span ℂ (Set.range fun x : ι₁ ⊕ ι₂ => match x with
              | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
              | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j))) : Set ℌ) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro a c _ _ ha hc; rw [map_add]; exact Submodule.add_mem _ ha hc
          · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
        exact closure_mono hsub1 (image_closure_subset_closure_image L₁.continuous ⟨p.ofLp.1, hmem1, rfl⟩)
      · let L₂ : H₂ →L[ℂ] ℌ :=
          E.toLinearIsometry.toContinuousLinearMap.comp
            (LinearMap.mkContinuous
              ({ toFun := fun x₂ => WithLp.toLp 2 ((0 : H₁), x₂)
                 map_add' := fun a c => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext (add_zero (0 : H₁)).symm rfl
                 map_smul' := fun c a => by
                   apply (WithLp.equiv 2 (H₁ × H₂)).injective
                   exact Prod.ext (by simp) rfl } : H₂ →ₗ[ℂ] WithLp 2 (H₁ × H₂))
              1 fun x₂ => by
                rw [one_mul]
                change ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ ≤ ‖x₂‖
                have hsq : ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ ^ 2 = ‖x₂‖ ^ 2 := by
                  rw [WithLp.prod_norm_sq_eq_of_L2]; simp
                have h1 : 0 ≤ ‖WithLp.toLp 2 ((0 : H₁), x₂)‖ := norm_nonneg _
                have h2 : 0 ≤ ‖x₂‖ := norm_nonneg _
                nlinarith)
        have hmem2 : p.ofLp.2 ∈ (Submodule.span ℂ (Set.range b₂)).topologicalClosure := by
          rw [b₂.dense_span]; trivial
        have hsub2 : L₂ '' (Submodule.span ℂ (Set.range b₂) : Set H₂) ⊆
            (Submodule.span ℂ (Set.range fun x : ι₁ ⊕ ι₂ => match x with
              | Sum.inl i => E (WithLp.toLp 2 (b₁ i, 0))
              | Sum.inr j => E (WithLp.toLp 2 (0, b₂ j))) : Set ℌ) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro a c _ _ ha hc; rw [map_add]; exact Submodule.add_mem _ ha hc
          · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
        exact closure_mono hsub2 (image_closure_subset_closure_image L₂.continuous ⟨p.ofLp.2, hmem2, rfl⟩))

private lemma splitHilbertBasis_inl {H₁ H₂ ℌ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ) (i : ι₁) :
    splitHilbertBasis b₁ b₂ E (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)) := by
  simp [splitHilbertBasis]

private lemma splitHilbertBasis_inr {H₁ H₂ ℌ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ) (j : ι₂) :
    splitHilbertBasis b₁ b₂ E (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)) := by
  simp [splitHilbertBasis]

private lemma tendsto_dL_div_rL_zero :
    Tendsto (fun L : ℕ => dL L / rL L) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun L : ℕ => (√(L : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul : Tendsto (fun L : ℕ => √3 * π * (√(L : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsqrt.const_mul (√3 * π)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsq : √(L : ℝ) * √(L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
  unfold dL rL
  have hrt_ne : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hL_pos).ne'
  rw [div_inv_eq_mul]
  field_simp [hL_pos.ne', hrt_ne]
  nlinarith [hsq]

private lemma tendsto_rL_add_dL_zero :
    Tendsto (fun L : ℕ => rL L + dL L) atTop (𝓝 0) := by
  have hr : Tendsto rL atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun L : ℕ => ((L : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto dL atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℕ => √3 * π * ((L : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv.const_mul (√3 * π)
    exact h.congr fun L => by unfold dL; rw [div_eq_mul_inv]
  simpa only [add_zero] using hr.add hd

private lemma ennreal_mul_iInf_cond_add {α : Type*} (P : α → Prop) (f : α → ℝ≥0∞)
    {c d : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    c * (⨅ x, ⨅ (_ : P x), f x) + d = ⨅ x, ⨅ (_ : P x), (c * f x + d) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x => le_iInf fun hx =>
      add_le_add (mul_le_mul_of_nonneg_left (iInf₂_le x hx) zero_le) le_rfl
  · have hadd : (⨅ x, ⨅ (_ : P x), (c * f x + d)) = (⨅ x, ⨅ (_ : P x), c * f x) + d := by
      rw [ENNReal.iInf_add]
      exact iInf_congr fun x => (ENNReal.iInf_add).symm
    rw [hadd]
    refine add_le_add ?_ le_rfl
    have h1 : c⁻¹ * (⨅ x, ⨅ (_ : P x), c * f x) ≤ ⨅ x, ⨅ (_ : P x), f x := by
      refine le_iInf fun x => le_iInf fun hx => ?_
      calc c⁻¹ * (⨅ x, ⨅ (_ : P x), c * f x) ≤ c⁻¹ * (c * f x) :=
            mul_le_mul_of_nonneg_left (iInf₂_le x hx) zero_le
        _ = (c⁻¹ * c) * f x := (mul_assoc _ _ _).symm
        _ = f x := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    calc (⨅ x, ⨅ (_ : P x), c * f x)
        = (c * c⁻¹) * (⨅ x, ⨅ (_ : P x), c * f x) := by rw [ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ = c * (c⁻¹ * (⨅ x, ⨅ (_ : P x), c * f x)) := mul_assoc _ _ _
      _ ≤ c * (⨅ x, ⨅ (_ : P x), f x) := mul_le_mul_of_nonneg_left h1 zero_le

variable {n_e : ℝ} {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Joint continuity of `(a, u) ↦ E.evalForm a u` on `FieldContSpace n_e × FormH E`. -/
private lemma continuous_evalForm (E : ElectronCoupling n_e K) :
    Continuous fun p : FieldContSpace n_e × FormH E => E.evalForm p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro ⟨a₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hCW : 0 ≤ E.C_W := E.C_W_nonneg
  set C : ℝ := 2 + 2 * E.C_W
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have ha_cont : ContinuousAt (fun a => E.evalForm a u₀) a₀ :=
    (Complex.continuous_re.comp (E.sesqForm_cont u₀ u₀)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 ha_cont (ε / 2) (half_pos hε)
  set M : ℝ := C * (1 + (‖a₀‖ + 1) ^ 2) * (2 * ‖u₀‖ + 1) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨min (min δ₁ 1) (ε / (2 * M)), by positivity, fun ⟨a, u⟩ hp => ?_⟩
  have ha_dist : dist a a₀ < min δ₁ 1 := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have ha_d1 : dist a a₀ < δ₁ := ha_dist.trans_le (min_le_left _ _)
  have ha_1 : ‖a - a₀‖ < 1 := by simpa [dist_eq_norm] using ha_dist.trans_le (min_le_right _ _)
  have hu_dist : ‖u - u₀‖ < ε / (2 * M) := by
    have h := (le_max_right (dist a a₀) (dist u u₀)).trans_lt (hp.trans_le (min_le_right _ _))
    simpa [dist_eq_norm] using h
  have hu_1 : ‖u - u₀‖ < 1 := by
    have h := (le_max_right (dist a a₀) (dist u u₀)).trans_lt (hp.trans_le (min_le_left _ _))
    simpa [dist_eq_norm] using h.trans_le (min_le_right _ _)
  have ha_norm : ‖a‖ ≤ ‖a₀‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' a a₀
    linarith
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' u u₀
    linarith
  have hdiff_u : |E.evalForm a u - E.evalForm a u₀| ≤ M * ‖u - u₀‖ := by
    have hcs : ∀ x y : FormH E, ‖E.sesqForm a x y‖ ^ 2 ≤ E.evalForm a x * E.evalForm a y := by
      intro x y
      by_cases hy : E.evalForm a y = 0
      · by_cases hxy : E.sesqForm a x y = 0
        · simp [hxy, hy]
        · exfalso
          have hy0 : E.sesqForm a y y = 0 := by
            have him : (E.sesqForm a y y).im = 0 := by
              have h := congrArg Complex.im (E.sesqForm_symm a y y); simp at h; linarith
            exact Complex.ext hy him
          set t : ℝ := -(E.evalForm a x + 1) / ‖E.sesqForm a x y‖ ^ 2
          let c : ℂ := ((t : ℝ) : ℂ) * conj (E.sesqForm a x y)
          have hnn := E.evalForm_nonneg a (x + c • y)
          have hexp : E.evalForm a (x + c • y) =
              E.evalForm a x + 2 * (c * E.sesqForm a x y).re := by
            rw [← E.sesqForm_re_eq_evalForm]
            simp only [E.sesqForm_add_left, E.sesqForm_add_right, E.sesqForm_smul_left,
              E.sesqForm_smul_right, hy0, mul_zero, add_zero, E.sesqForm_symm a x y]
            rw [Complex.add_re, Complex.add_re, E.sesqForm_re_eq_evalForm]
            have hconj : (conj c * conj (E.sesqForm a x y)).re = (c * E.sesqForm a x y).re := by
              rw [← map_mul, Complex.conj_re]
            rw [hconj]; ring
          have hprod : (c * E.sesqForm a x y).re = -(E.evalForm a x + 1) := by
            dsimp only [c, t]
            rw [mul_assoc, mul_comm (conj (E.sesqForm a x y)), Complex.mul_conj',
              ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            have hpos : ‖E.sesqForm a x y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hxy)
            field_simp [hpos]
          rw [hexp, hprod] at hnn
          linarith [E.evalForm_nonneg a x]
      · have hy_pos : 0 < E.evalForm a y := lt_of_le_of_ne (E.evalForm_nonneg a y) (Ne.symm hy)
        let c : ℂ := -(((E.evalForm a y)⁻¹ : ℝ) : ℂ) * conj (E.sesqForm a x y)
        have hnn := E.evalForm_nonneg a (x + c • y)
        have hexp : E.evalForm a (x + c • y) =
            E.evalForm a x + 2 * (c * E.sesqForm a x y).re + ‖c‖ ^ 2 * E.evalForm a y := by
          rw [← E.sesqForm_re_eq_evalForm]
          simp only [E.sesqForm_add_left, E.sesqForm_add_right, E.sesqForm_smul_left,
            E.sesqForm_smul_right, E.sesqForm_symm a x y]
          rw [Complex.add_re, Complex.add_re, Complex.add_re, E.sesqForm_re_eq_evalForm]
          have hconj : (conj c * conj (E.sesqForm a x y)).re = (c * E.sesqForm a x y).re := by
            rw [← map_mul, Complex.conj_re]
          have hlast : (conj c * (c * E.sesqForm a y y)).re = ‖c‖ ^ 2 * E.evalForm a y := by
            rw [← mul_assoc, mul_comm (conj c), Complex.mul_conj', ← Complex.ofReal_pow,
              Complex.re_ofReal_mul, E.sesqForm_re_eq_evalForm]
          rw [hconj, hlast]; ring
        have hprod : (c * E.sesqForm a x y).re = -(‖E.sesqForm a x y‖ ^ 2 / E.evalForm a y) := by
          have hm : c * E.sesqForm a x y =
              -(((E.evalForm a y)⁻¹ : ℝ) : ℂ) * (E.sesqForm a x y * conj (E.sesqForm a x y)) := by
            dsimp only [c]; ring
          rw [hm, Complex.mul_conj', ← Complex.ofReal_pow, neg_mul, ← Complex.ofReal_mul,
            Complex.neg_re, Complex.ofReal_re, div_eq_inv_mul]
        have hcnorm : ‖c‖ ^ 2 * E.evalForm a y = ‖E.sesqForm a x y‖ ^ 2 / E.evalForm a y := by
          dsimp only [c]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le),
            Complex.norm_conj, mul_pow, inv_pow]
          field_simp [hy_pos.ne']
        rw [hexp, hprod, hcnorm] at hnn
        have hmul := mul_le_mul_of_nonneg_right hnn hy_pos.le
        have hsimp : (E.evalForm a x + 2 * -(‖E.sesqForm a x y‖ ^ 2 / E.evalForm a y) +
            ‖E.sesqForm a x y‖ ^ 2 / E.evalForm a y) * E.evalForm a y =
            E.evalForm a x * E.evalForm a y - ‖E.sesqForm a x y‖ ^ 2 := by
          field_simp [hy_pos.ne']; ring
        rw [hsimp, zero_mul] at hmul
        linarith
    have hsub : E.evalForm a u - E.evalForm a u₀ =
        (E.sesqForm a (u - u₀) (u + u₀)).re := by
      rw [← E.sesqForm_re_eq_evalForm, ← E.sesqForm_re_eq_evalForm]
      have heq : E.sesqForm a (u - u₀) (u + u₀) =
          E.sesqForm a u u - E.sesqForm a u₀ u₀ +
            (E.sesqForm a u u₀ - conj (E.sesqForm a u u₀)) := by
        have h1 : u - u₀ = u + (-1 : ℂ) • u₀ := by simp [sub_eq_add_neg]
        rw [h1, E.sesqForm_add_left, E.sesqForm_add_right, E.sesqForm_add_right,
          E.sesqForm_smul_left, E.sesqForm_smul_left, E.sesqForm_symm a u u₀]
        simp; ring
      rw [heq, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.conj_re, sub_self, add_zero]
    have hle1 : |E.evalForm a u - E.evalForm a u₀| ≤
        √(E.evalForm a (u - u₀)) * √(E.evalForm a (u + u₀)) := by
      rw [hsub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [← Real.sqrt_mul (E.evalForm_nonneg a (u - u₀)), ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs (u - u₀) (u + u₀))
    have hbd1 : √(E.evalForm a (u - u₀)) ≤ √(C * (1 + (‖a₀‖ + 1) ^ 2)) * ‖u - u₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (u - u₀)), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ((E.evalForm_le a (u - u₀)).trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC_pos.le) (sq_nonneg _)
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ha_norm 2)
    have hbd2 : √(E.evalForm a (u + u₀)) ≤ √(C * (1 + (‖a₀‖ + 1) ^ 2)) * (2 * ‖u₀‖ + 1) := by
      have hsum_norm : ‖u + u₀‖ ≤ 2 * ‖u₀‖ + 1 :=
        (norm_add_le u u₀).trans (by linarith)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖u₀‖ + 1), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ((E.evalForm_le a (u + u₀)).trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ha_norm 2)) hC_pos.le)
        (pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2) (sq_nonneg _) (by positivity)
    calc |E.evalForm a u - E.evalForm a u₀|
        ≤ (√(C * (1 + (‖a₀‖ + 1) ^ 2)) * ‖u - u₀‖) *
            (√(C * (1 + (‖a₀‖ + 1) ^ 2)) * (2 * ‖u₀‖ + 1)) :=
          hle1.trans (mul_le_mul hbd1 hbd2 (Real.sqrt_nonneg _) (by positivity))
      _ = (C * (1 + (‖a₀‖ + 1) ^ 2) * (2 * ‖u₀‖ + 1)) * ‖u - u₀‖ := by
          have hsq : √(C * (1 + (‖a₀‖ + 1) ^ 2)) * √(C * (1 + (‖a₀‖ + 1) ^ 2)) =
              C * (1 + (‖a₀‖ + 1) ^ 2) := Real.mul_self_sqrt (by positivity)
          calc (√(C * (1 + (‖a₀‖ + 1) ^ 2)) * ‖u - u₀‖) *
                (√(C * (1 + (‖a₀‖ + 1) ^ 2)) * (2 * ‖u₀‖ + 1))
              = (√(C * (1 + (‖a₀‖ + 1) ^ 2)) * √(C * (1 + (‖a₀‖ + 1) ^ 2))) *
                  (2 * ‖u₀‖ + 1) * ‖u - u₀‖ := by ring
            _ = (C * (1 + (‖a₀‖ + 1) ^ 2) * (2 * ‖u₀‖ + 1)) * ‖u - u₀‖ := by rw [hsq]
      _ ≤ M * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
  have htri : |E.evalForm a u - E.evalForm a₀ u₀| ≤
      |E.evalForm a u - E.evalForm a u₀| + |E.evalForm a u₀ - E.evalForm a₀ u₀| := by
    have h := abs_add_le (E.evalForm a u - E.evalForm a u₀) (E.evalForm a u₀ - E.evalForm a₀ u₀)
    simpa only [sub_add_sub_cancel] using h
  have h1 : |E.evalForm a u - E.evalForm a u₀| < ε / 2 :=
    hdiff_u.trans_lt ((mul_lt_mul_of_pos_left hu_dist hM_pos).trans_eq (by field_simp [hM_pos.ne']))
  have h2 : |E.evalForm a u₀ - E.evalForm a₀ u₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ ha_d1
  rw [Real.dist_eq]
  linarith

/-- `AEMeasurable` helper for `q ↦ ENNReal.ofReal (E.evalForm (A q) (Φ q))`. -/
private lemma aemeasurable_evalForm {ι : Type*} (E : ElectronCoupling n_e K)
    {A : QSpace ι → FieldContSpace n_e} (hA : AEStronglyMeasurable A (qMeasure ι))
    {Φ : QSpace ι → FormH E} (hΦ : AEStronglyMeasurable Φ (qMeasure ι)) :
    AEMeasurable (fun q => ENNReal.ofReal (E.evalForm (A q) (Φ q))) (qMeasure ι) :=
  ((continuous_evalForm E).comp_aestronglyMeasurable (hA.prodMk hΦ)).aemeasurable.ennreal_ofReal

/-- `AEMeasurable` helper for the slice integral `q₂ ↦ ∫⁻ q₁, ENNReal.ofReal (E.evalForm (A₁ q₁) (qSlice Φ q₂ q₁))`. -/
private lemma aemeasurable_lintegral_evalForm_slice {ι₁ ι₂ : Type*} (E : ElectronCoupling n_e K)
    (A₁ : QSpace ι₁ → FieldContSpace n_e) (hA₁ : AEStronglyMeasurable A₁ (qMeasure ι₁))
    (Φ : Lp (FormH E) 2 (qMeasure (ι₁ ⊕ ι₂))) :
    AEMeasurable (fun q₂ => ∫⁻ q₁, ENNReal.ofReal (E.evalForm (A₁ q₁)
      ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁) (qMeasure ι₂) := by
  set e := qSpaceSumEquiv ι₁ ι₂
  have hmp_inv : MeasurePreserving e.symm ((qMeasure ι₁).prod (qMeasure ι₂)) (qMeasure (ι₁ ⊕ ι₂)) :=
    (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  let A₁' : QSpace ι₁ → FieldContSpace n_e := hA₁.mk A₁
  have hΦ_meas : AEStronglyMeasurable (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (qMeasure (ι₁ ⊕ ι₂)) :=
    Lp.aestronglyMeasurable Φ
  let Φ' : QSpace (ι₁ ⊕ ι₂) → FormH E := hΦ_meas.mk Φ
  let F_meas : QSpace ι₁ × QSpace ι₂ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (E.evalForm (A₁' p.1) (Φ' (e.symm p)))
  have hF_meas : Measurable F_meas := by
    have hpair : StronglyMeasurable fun p : QSpace ι₁ × QSpace ι₂ => (A₁' p.1, Φ' (e.symm p)) :=
      (hA₁.stronglyMeasurable_mk.comp_measurable measurable_fst).prodMk
        (hΦ_meas.stronglyMeasurable_mk.comp_measurable e.symm.measurable)
    exact ENNReal.continuous_ofReal.measurable.comp
      ((continuous_evalForm E).comp_stronglyMeasurable hpair).measurable
  have hslice_ae : ∀ᵐ q₂ ∂qMeasure ι₂,
      (qSlice Φ q₂ : QSpace ι₁ → FormH E) =ᵐ[qMeasure ι₁] fun q₁ => Φ' (e.symm (q₁, q₂)) := by
    have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
        (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (e.symm p) = Φ' (e.symm p) :=
      hmp_inv.quasiMeasurePreserving.ae hΦ_meas.ae_eq_mk
    have hswap_ae : ∀ᵐ p ∂((qMeasure ι₂).prod (qMeasure ι₁)),
        (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (e.symm p.swap) = Φ' (e.symm p.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae
    filter_upwards [qSlice_coeFn_ae Φ, Measure.ae_ae_of_ae_prod hswap_ae] with q₂ h1 h2
    exact h1.trans h2
  have hae : (fun q₂ => ∫⁻ q₁, F_meas (q₁, q₂) ∂qMeasure ι₁) =ᵐ[qMeasure ι₂]
      fun q₂ => ∫⁻ q₁, ENNReal.ofReal (E.evalForm (A₁ q₁)
        ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ := by
    filter_upwards [hslice_ae] with q₂ hq₂
    refine lintegral_congr_ae ?_
    filter_upwards [hA₁.ae_eq_mk, hq₂] with q₁ h1 h2
    dsimp only [F_meas]; rw [h1, h2]
  exact hF_meas.lintegral_prod_left'.aemeasurable.congr hae

/-- Tonelli identity for `E.evalForm (A₁ q₁) (Φ q)` on a split Q-space `QSpace (ι₁ ⊕ ι₂)`. -/
private lemma lintegral_evalForm_split {ι₁ ι₂ : Type*} (E : ElectronCoupling n_e K)
    (A₁ : QSpace ι₁ → FieldContSpace n_e) (hA₁ : AEStronglyMeasurable A₁ (qMeasure ι₁))
    (Φ : Lp (FormH E) 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∫⁻ q, ENNReal.ofReal (E.evalForm (A₁ (fun i => q (Sum.inl i)))
        ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) =
      ∫⁻ q₂, (∫⁻ q₁, ENNReal.ofReal (E.evalForm (A₁ q₁)
        ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁) ∂qMeasure ι₂ := by
  set e := qSpaceSumEquiv ι₁ ι₂
  have hmp : MeasurePreserving e (qMeasure (ι₁ ⊕ ι₂)) ((qMeasure ι₁).prod (qMeasure ι₂)) :=
    measurePreserving_qSpaceSumEquiv ι₁ ι₂
  have hmp_inv : MeasurePreserving e.symm ((qMeasure ι₁).prod (qMeasure ι₂)) (qMeasure (ι₁ ⊕ ι₂)) :=
    hmp.symm
  let A₁' : QSpace ι₁ → FieldContSpace n_e := hA₁.mk A₁
  have hA₁'_ae : A₁ =ᵐ[qMeasure ι₁] A₁' := hA₁.ae_eq_mk
  have hΦ_meas : AEStronglyMeasurable (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (qMeasure (ι₁ ⊕ ι₂)) :=
    Lp.aestronglyMeasurable Φ
  let Φ' : QSpace (ι₁ ⊕ ι₂) → FormH E := hΦ_meas.mk Φ
  have hΦ'_smeas : StronglyMeasurable Φ' := hΦ_meas.stronglyMeasurable_mk
  have hΦ'_ae : (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) =ᵐ[qMeasure (ι₁ ⊕ ι₂)] Φ' := hΦ_meas.ae_eq_mk
  let F_meas : QSpace ι₁ × QSpace ι₂ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (E.evalForm (A₁' p.1) (Φ' (e.symm p)))
  have hF_meas : Measurable F_meas := by
    have hpair : StronglyMeasurable fun p : QSpace ι₁ × QSpace ι₂ => (A₁' p.1, Φ' (e.symm p)) :=
      (hA₁.stronglyMeasurable_mk.comp_measurable measurable_fst).prodMk
        (hΦ'_smeas.comp_measurable e.symm.measurable)
    exact ENNReal.continuous_ofReal.measurable.comp
      ((continuous_evalForm E).comp_stronglyMeasurable hpair).measurable
  have hL : ∫⁻ q, ENNReal.ofReal (E.evalForm (A₁ (fun i => q (Sum.inl i)))
        ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) =
      ∫⁻ p, F_meas p ∂((qMeasure ι₁).prod (qMeasure ι₂)) := by
    rw [← hmp.lintegral_comp hF_meas]
    refine lintegral_congr_ae ?_
    have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp hmp
    filter_upwards [hmp1.quasiMeasurePreserving.ae hA₁'_ae, hΦ'_ae] with q hq1 hq2
    dsimp only [Function.comp_apply, F_meas]
    rw [hq1, hq2, e.symm_apply_apply]
    rfl
  rw [hL, MeasureTheory.lintegral_prod_symm F_meas hF_meas.aemeasurable]
  refine lintegral_congr_ae ?_
  have hslice_ae : ∀ᵐ q₂ ∂qMeasure ι₂,
      (qSlice Φ q₂ : QSpace ι₁ → FormH E) =ᵐ[qMeasure ι₁] fun q₁ => Φ' (e.symm (q₁, q₂)) := by
    have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
        (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (e.symm p) = Φ' (e.symm p) :=
      hmp_inv.quasiMeasurePreserving.ae hΦ'_ae
    have hswap_ae : ∀ᵐ p ∂((qMeasure ι₂).prod (qMeasure ι₁)),
        (Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) (e.symm p.swap) = Φ' (e.symm p.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae
    filter_upwards [qSlice_coeFn_ae Φ, Measure.ae_ae_of_ae_prod hswap_ae] with q₂ h1 h2
    exact h1.trans h2
  filter_upwards [hslice_ae] with q₂ hq₂
  refine lintegral_congr_ae ?_
  filter_upwards [hA₁'_ae, hq₂] with q₁ h1 h2
  dsimp only [F_meas]
  rw [h1, h2]

/-- Marginalization identity for `E.evalForm (A₁ q₁) (Φ₁ q₁)` on `QSpace (ι₁ ⊕ ι₂)`. -/
private lemma lintegral_evalForm_inl {ι₁ ι₂ : Type*} (E : ElectronCoupling n_e K)
    (A₁ : QSpace ι₁ → FieldContSpace n_e) (hA₁ : AEStronglyMeasurable A₁ (qMeasure ι₁))
    (Φ₁ : Lp (FormH E) 2 (qMeasure ι₁)) :
    ∫⁻ q, ENNReal.ofReal (E.evalForm (A₁ (fun i => q (Sum.inl i)))
        ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) ∂qMeasure (ι₁ ⊕ ι₂) =
      ∫⁻ q₁, ENNReal.ofReal (E.evalForm (A₁ q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ := by
  have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
      (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
    (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
      (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
  let A₁' : QSpace ι₁ → FieldContSpace n_e := hA₁.mk A₁
  have hΦ₁_meas : AEStronglyMeasurable (Φ₁ : QSpace ι₁ → FormH E) (qMeasure ι₁) :=
    Lp.aestronglyMeasurable Φ₁
  let Φ₁' : QSpace ι₁ → FormH E := hΦ₁_meas.mk Φ₁
  let g : QSpace ι₁ → ℝ≥0∞ := fun q₁ => ENNReal.ofReal (E.evalForm (A₁' q₁) (Φ₁' q₁))
  have hg_meas : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_evalForm E).comp_stronglyMeasurable
        (hA₁.stronglyMeasurable_mk.prodMk hΦ₁_meas.stronglyMeasurable_mk)).measurable
  have hL : ∫⁻ q, ENNReal.ofReal (E.evalForm (A₁ (fun i => q (Sum.inl i)))
        ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) ∂qMeasure (ι₁ ⊕ ι₂) =
      ∫⁻ q, g (fun i => q (Sum.inl i)) ∂qMeasure (ι₁ ⊕ ι₂) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hmp1.quasiMeasurePreserving.ae hA₁.ae_eq_mk,
      hmp1.quasiMeasurePreserving.ae hΦ₁_meas.ae_eq_mk] with q h1 h2
    dsimp only [g]; rw [h1, h2]
  rw [hL, hmp1.lintegral_comp hg_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hA₁.ae_eq_mk, hΦ₁_meas.ae_eq_mk] with q₁ h1 h2
  dsimp only [g]; rw [h1, h2]

/-- **Section 5.4 Steps 1–3**: lower bound `(1 - δ) h^ℳ ≤ h^∞ + (π/2) ε_L` for `L ≥ 119`
whenever `0 ≤ ε_L ≤ 1` and `1 - δ ≤ (1 - ε_L) (1 - d_L / r_L)`. -/
theorem hInner_le_hInf_add {L : ℕ} (hL : 119 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∃ u : E.dom, u.1 ≠ 0)
    (hε1 : (E.C_W / δ) * (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
        errVarsigma L (√3 * (n_e + 2) / 2)) ≤ 1)
    (hstep3 : 1 - δ ≤
      (1 - (E.C_W / δ) * (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
        errVarsigma L (√3 * (n_e + 2) / 2))) * (1 - dL L / rL L)) :
    (1 - δ) * hInnerGroundEnergy (by omega : 1 ≤ L) (hn := hn) E ≤
      hInfGroundEnergy (hn := hn) E +
        (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
          errVarsigma L (√3 * (n_e + 2) / 2)) := by
  have hL1 : 1 ≤ L := by omega
  set C_rem : ℝ := 56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
    errVarsigma L (√3 * (n_e + 2) / 2)
  set ε_L : ℝ := (E.C_W / δ) * C_rem
  have hC_rem_nn : 0 ≤ C_rem := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos
    have := rL_pos hL1; have := dL_pos hL1
    dsimp only [C_rem, errVarsigma]; positivity
  have hε_nn : 0 ≤ ε_L := mul_nonneg (div_nonneg E.C_W_nonneg hδ0.le) hC_rem_nn
  have hconst_eq : (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
      errVarsigma L (√3 * (n_e + 2) / 2)) = (π / 2) * ε_L := by
    dsimp only [ε_L, C_rem]; ring
  -- Construct adapted split `J`-real basis of `BallPhotonSpace`.
  obtain ⟨ι₁, b₁, hb₁⟩ := exists_real_hilbertBasis (torusInnerConj hL1)
  obtain ⟨ι₂, b₂, hb₂⟩ := exists_real_hilbertBasis (perpBallConj hL1)
  let b₁' : HilbertBasis ι₁ ℂ (innerSubspace hL1) := hilbertBasisMap b₁ (innerUnitary hL)
  have hb₁' : ∀ i, (innerBallConj hL1).toEquiv (b₁' i) = b₁' i := fun i => by
    rw [hilbertBasisMap_apply, innerUnitary_conj hL, hb₁ i]
  let b : HilbertBasis (ι₁ ⊕ ι₂) ℂ BallPhotonSpace :=
    splitHilbertBasis b₁' b₂ (ballSplitEquiv hL1)
  have hb : ∀ x, ballConj.toEquiv (b x) = b x := fun x => by
    cases x with
    | inl i => rw [splitHilbertBasis_inl, ballSplitEquiv_conj_left hL1, hb₁' i]
    | inr j => rw [splitHilbertBasis_inr, ballSplitEquiv_conj_right hL1, hb₂ j]
  -- Prove the inequality in `ℝ≥0∞` first, then convert via `ofReal`.
  suffices hExt : ENNReal.ofReal (1 - δ) * hInnerGroundEnergyExt hL1 (hn := hn) E ≤
      hInfGroundEnergyExt (hn := hn) E + ENNReal.ofReal ((π / 2) * ε_L) by
    rw [hconst_eq]
    rw [← ofReal_hInnerGroundEnergy hL1 E hE, ← ofReal_hInfGroundEnergy E hE,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (hInfGroundEnergy_nonneg E) (by positivity)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hInfGroundEnergy_nonneg E) (by positivity))).1 hExt
  rw [hInfGroundEnergyExt_eq E b hb, hInnerGroundEnergyExt_eq hL1 E b₁ hb₁]
  unfold couplingGroundEnergyExt
  rw [ENNReal.iInf_add]
  refine le_iInf fun Φ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hΦ => ?_
  set Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂)) := (formToHilbert E).compLp Φ
  -- Step 1: lower bound `dΓ(ω)` by `(1 - d_L / r_L) ∫⁻ dΓ(ω_ℳ)[qSlice Ψ q₂]`.
  have hfield_step1 : ENNReal.ofReal (1 - dL L / rL L) *
        ∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂ ≤
      dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ := by
    have hmono : dGammaTensorForm ballConj b hb
          (SelfAdjointOperator.ofCLM (ballOmegaBlockMinCLM hL) (ballOmegaBlockMinCLM_isSelfAdjoint hL))
          (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
            rw [zero_mul]; exact ballOmegaBlockMinCLM_inner_nonneg hL x.1⟩) Ψ ≤
        dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ := by
      refine dGammaTensorForm_mono ballConj b hb _ _ (fun _ _ => Submodule.mem_top) ?_ Ψ
      intro x
      exact ballOmegaBlockMinCLM_le_ballOmegaCLM hL x.1
    have hblk := dGammaTensorForm_blockLeft (innerBallConj hL1) b₁' hb₁' (perpBallConj hL1) b₂ hb₂
      ballConj b hb (ballSplitEquiv hL1) (splitHilbertBasis_inl b₁' b₂ _) (splitHilbertBasis_inr b₁' b₂ _)
      (innerBallFreqMinCLM hL) (innerBallFreqMinCLM_isSelfAdjoint hL)
      (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
        rw [zero_mul]; exact innerBallFreqMinCLM_inner_nonneg hL x.1⟩)
      (ballOmegaBlockMinCLM hL) (ballOmegaBlockMinCLM_isSelfAdjoint hL)
      (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
        rw [zero_mul]; exact ballOmegaBlockMinCLM_inner_nonneg hL x.1⟩)
      (ballOmegaBlockMinCLM_split hL) Ψ
    refine le_trans ?_ (hblk.trans hmono)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q₂ => ?_
    have hsm : dGammaTensorForm (innerBallConj hL1) b₁' hb₁'
          (SelfAdjointOperator.ofCLM (innerBallFreqMinCLM hL) (innerBallFreqMinCLM_isSelfAdjoint hL))
          (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
            rw [zero_mul]; exact innerBallFreqMinCLM_inner_nonneg hL x.1⟩) (qSlice Ψ q₂) =
        ENNReal.ofReal (1 - dL L / rL L) *
          dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) := by
      have heq_op : SelfAdjointOperator.ofCLM (innerBallFreqMinCLM hL) (innerBallFreqMinCLM_isSelfAdjoint hL) =
          smulRealSelfAdjoint (1 - dL L / rL L) (one_sub_dL_div_rL_pos hL)
            (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)) :=
        innerBallFreqMinOp_eq_smul_conj hL
      have hconj0 : (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.IsSemiboundedBelow 0 := by
        refine ⟨(SelfAdjointOperator.conjUnitary _ _).isSymmetric, fun x => ?_⟩
        rw [zero_mul]
        have hdom : (innerUnitary hL).symm x.1 ∈ (torusInnerFreqOp hL1).toPMap.domain :=
          Submodule.mem_top
        have hval := conjUnitary_apply (innerUnitary hL) (torusInnerFreqOp hL1).toPMap
          ⟨(innerUnitary hL).symm x.1, hdom⟩
        have harg : (⟨innerUnitary hL ((innerUnitary hL).symm x.1),
            conjUnitary_mem (innerUnitary hL) (torusInnerFreqOp hL1).toPMap hdom⟩ :
            (LinearPMap.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1).toPMap).domain) = x :=
          Subtype.ext ((innerUnitary hL).apply_symm_apply x.1)
        change 0 ≤ (⟪x.1, (LinearPMap.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1).toPMap) x⟫_ℂ).re
        rw [← harg, hval, (innerUnitary hL).inner_map_map]
        exact torusInnerFreqCLM_inner_nonneg hL1 _
      have hsm0 : (smulRealSelfAdjoint (1 - dL L / rL L) (one_sub_dL_div_rL_pos hL)
            (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1))).toPMap.IsSemiboundedBelow 0 := by
        rw [← heq_op]
        exact ⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
          rw [zero_mul]; exact innerBallFreqMinCLM_inner_nonneg hL x.1⟩
      have hcongr_op : dGammaTensorForm (innerBallConj hL1) b₁' hb₁'
            (SelfAdjointOperator.ofCLM (innerBallFreqMinCLM hL) (innerBallFreqMinCLM_isSelfAdjoint hL))
            (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
              rw [zero_mul]; exact innerBallFreqMinCLM_inner_nonneg hL x.1⟩) (qSlice Ψ q₂) =
          dGammaTensorForm (innerBallConj hL1) b₁' hb₁'
            (smulRealSelfAdjoint (1 - dL L / rL L) (one_sub_dL_div_rL_pos hL)
              (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)))
            hsm0 (qSlice Ψ q₂) := by
        have aux : ∀ {T₁ T₂ : SelfAdjointOperator (innerSubspace hL1)} (hT : T₁ = T₂)
            (h1 : T₁.toPMap.IsSemiboundedBelow 0) (h2 : T₂.toPMap.IsSemiboundedBelow 0),
            dGammaTensorForm (innerBallConj hL1) b₁' hb₁' T₁ h1 (qSlice Ψ q₂) =
              dGammaTensorForm (innerBallConj hL1) b₁' hb₁' T₂ h2 (qSlice Ψ q₂) := by
          rintro _ _ rfl _ _; rfl
        exact aux heq_op _ hsm0
      rw [hcongr_op,
        dGammaTensorForm_smulReal (innerBallConj hL1) b₁' hb₁' (one_sub_dL_div_rL_pos hL) _ hconj0 hsm0 (qSlice Ψ q₂)]
      congr 1
      exact dGammaTensorForm_map_unitary (torusInnerConj hL1) b₁ hb₁ (innerBallConj hL1)
        (innerUnitary hL) (innerUnitary_conj hL) (torusInnerFreqOp hL1)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL1) hconj0 (qSlice Ψ q₂)
    exact hsm.symm.le
  -- Step 2: lower bound the electron integral by `(1 - δ)` times the cell integral minus `R` error.
  have helec_step2 : ENNReal.ofReal (1 - δ) *
        ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂) ≤
      ∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂) +
      ENNReal.ofReal ε_L *
        dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ +
      ENNReal.ofReal ((π / 2) * ε_L) := by
    have hpt : (fun q => ENNReal.ofReal (1 - δ) *
          ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))) ≤ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) +
          ENNReal.ofReal (E.C_W / δ) *
            ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2) := by
      filter_upwards [contField_eq_cell_add_rem_ae hL1 hn b, (formToHilbert E).coeFn_compLp Φ] with q hq hΨq
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ),
        ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le),
        ← ENNReal.ofReal_add (E.evalForm_nonneg _ _) (mul_nonneg (div_nonneg E.C_W_nonneg hδ0.le) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have hW := E.lower_W_evalForm
        (((cellSmoothField L hL1 n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q)
        (((remSmoothField L hL1 n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q)
        hδ0 hδ1 ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)
      rw [← hq] at hW
      have hΨq' : (Ψ : QSpace (ι₁ ⊕ ι₂) → K) q = formToHilbert E ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q) := hΨq
      rw [hΨq']
      linarith
    have hrem := remSmoothField_lintegral_sup_sq_le hL hn b hb Ψ
    rw [hΦ, one_pow, mul_one] at hrem
    calc ENNReal.ofReal (1 - δ) * ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂)
        = ∫⁻ q, ENNReal.ofReal (1 - δ) * ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ q, (ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) +
            ENNReal.ofReal (E.C_W / δ) *
              ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
                QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2))
            ∂qMeasure (ι₁ ⊕ ι₂) := lintegral_mono_ae hpt
      _ = (∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂)) +
            ENNReal.ofReal (E.C_W / δ) *
              ∫⁻ q, ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
                QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2)
                ∂qMeasure (ι₁ ⊕ ι₂) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_add_left' (aemeasurable_evalForm E (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)) _
      _ ≤ _ := by
            rw [add_assoc]
            refine add_le_add le_rfl ?_
            refine (mul_le_mul_of_nonneg_left hrem zero_le).trans_eq ?_
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le),
              ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le), hconst_eq]
  -- Step 3: relate inner slices to `couplingGroundEnergyExt (torusInner)` and combine.
  have hcell_slice : ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
        ∂qMeasure (ι₁ ⊕ ι₂) =
      ∫⁻ q₂, (∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
          QSpace ι₁ → FieldContSpace n_e) q₁) ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁))
        ∂qMeasure ι₁) ∂qMeasure ι₂ := by
    have hcell_ae := cellField_eq_torusInner_ae hL hn b₁ b₁' (fun _ => rfl) b₂ b
      (splitHilbertBasis_inl b₁' b₂ _) (splitHilbertBasis_inr b₁' b₂ _)
    have hcongr : ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂) =
        ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
          ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) :=
      lintegral_congr_ae (by filter_upwards [hcell_ae] with q hq; exact congrArg (fun a => ENNReal.ofReal (E.evalForm a _)) hq)
    rw [hcongr]
    exact lintegral_evalForm_split E _ (Lp.aestronglyMeasurable _) Φ
  have hinner_le : couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E ≤
      (∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂) +
      ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
        ∂qMeasure (ι₁ ⊕ ι₂) := by
    rw [hcell_slice]
    have hnorm_int : ∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ = 1 := by
      rw [lintegral_norm_sq_qSlice Ψ, hΦ, one_pow, ENNReal.ofReal_one]
    have hslice_le : (fun q₂ =>
          couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2)) ≤ᵐ[qMeasure ι₂]
        fun q₂ =>
          dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) +
          ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) q₁) ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁))
            ∂qMeasure ι₁ := by
      filter_upwards [compLp_qSlice_ae (formToHilbert E) Φ] with q₂ hq₂
      have hray := couplingGroundEnergyExt_mul_norm_sq_le (torusInnerConj hL1) b₁ hb₁
        (torusInnerFreqOp hL1) (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
        (torusInnerSmoothField L hL1 n_e hn) E (qSlice Φ q₂)
      unfold couplingTotalEnergy at hray
      simpa only [Ψ, hq₂] using hray
    calc couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E
        = couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ := by rw [hnorm_int, mul_one]
      _ = ∫⁻ q₂, couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ :=
          (lintegral_const_mul' _ _
            (couplingGroundEnergyExt_lt_top (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
              (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
              (torusInnerSmoothField L hL1 n_e hn) E hE).ne).symm
      _ ≤ ∫⁻ q₂, (dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
              (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) +
            ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) q₁) ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁))
              ∂qMeasure ι₁) ∂qMeasure ι₂ := lintegral_mono_ae hslice_le
      _ = _ := lintegral_add_right' _
            (aemeasurable_lintegral_evalForm_slice E _ (Lp.aestronglyMeasurable _) Φ)
  -- Final combination in `ℝ≥0∞`.
  set F_in := ∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
    (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂
  set E_cell := ∫⁻ q, ENNReal.ofReal (E.evalForm (((cellSmoothField L hL1 n_e hn).fieldLp b :
    QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
    ∂qMeasure (ι₁ ⊕ ι₂)
  set dG := dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ
  set E_cont := ∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
    QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
    ∂qMeasure (ι₁ ⊕ ι₂)
  have h1 : ENNReal.ofReal (1 - δ) * F_in ≤ ENNReal.ofReal (1 - ε_L) * dG := by
    calc ENNReal.ofReal (1 - δ) * F_in
        ≤ ENNReal.ofReal ((1 - ε_L) * (1 - dL L / rL L)) * F_in :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hstep3) zero_le
      _ = ENNReal.ofReal (1 - ε_L) * (ENNReal.ofReal (1 - dL L / rL L) * F_in) := by
          rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
      _ ≤ ENNReal.ofReal (1 - ε_L) * dG :=
          mul_le_mul_of_nonneg_left hfield_step1 zero_le
  calc ENNReal.ofReal (1 - δ) * couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁
          (torusInnerFreqOp hL1) (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
          (torusInnerSmoothField L hL1 n_e hn) E
      ≤ ENNReal.ofReal (1 - δ) * (F_in + E_cell) :=
        mul_le_mul_of_nonneg_left hinner_le zero_le
    _ = ENNReal.ofReal (1 - δ) * F_in + ENNReal.ofReal (1 - δ) * E_cell := mul_add _ _ _
    _ ≤ ENNReal.ofReal (1 - ε_L) * dG + (E_cont + ENNReal.ofReal ε_L * dG + ENNReal.ofReal ((π / 2) * ε_L)) :=
        add_le_add h1 helec_step2
    _ = (ENNReal.ofReal (1 - ε_L) + ENNReal.ofReal ε_L) * dG + E_cont + ENNReal.ofReal ((π / 2) * ε_L) := by
        rw [add_mul]; ac_rfl
    _ = (dG + E_cont) + ENNReal.ofReal ((π / 2) * ε_L) := by
        rw [← ENNReal.ofReal_add (by linarith) hε_nn, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    _ = couplingTotalEnergy ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero
          (contSmoothField n_e hn) E Φ + ENNReal.ofReal ((π / 2) * ε_L) := rfl

/-- **Section 5.4 Step 4**: upper bound `h^L ≤ (1 + δ) h^ℳ + ε'_L` for `L ≥ 119` via vacuum
pullback trial states `Φ₁ ⊗ Ω_𝒪`. -/
theorem hTorus_le_hInner_add {L : ℕ} (hL : 119 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∃ u : E.dom, u.1 ≠ 0) :
    hTorusGroundEnergy L (hn := hn) E ≤
      (1 + δ) * hInnerGroundEnergy (by omega : 1 ≤ L) (hn := hn) E +
        E.C_W * (1 + δ⁻¹) *
          (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) := by
  have hL1 : 1 ≤ L := by omega
  set C_vac : ℝ := 7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)
  set ε'_L : ℝ := E.C_W * (1 + δ⁻¹) * C_vac
  have hC_vac_nn : 0 ≤ C_vac := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos; have := pi_pos
    have := rL_pos hL1; have := dL_pos hL1
    dsimp only [C_vac]; positivity
  have hε'_nn : 0 ≤ ε'_L := by
    have := E.C_W_nonneg; dsimp only [ε'_L]; positivity
  obtain ⟨ι₁, b₁, hb₁⟩ := exists_real_hilbertBasis (torusInnerConj hL1)
  obtain ⟨ι₂, b₂, hb₂⟩ := exists_real_hilbertBasis (torusOuterConj hL1)
  let b : HilbertBasis (ι₁ ⊕ ι₂) ℂ (TorusPhotonSpace L) :=
    splitHilbertBasis b₁ b₂ (torusSplitEquiv hL1)
  have hb : ∀ x, (torusConj L).toEquiv (b x) = b x := fun x => by
    cases x with
    | inl i => rw [splitHilbertBasis_inl, torusSplitEquiv_conj_left hL1, hb₁ i]
    | inr j => rw [splitHilbertBasis_inr, torusSplitEquiv_conj_right hL1, hb₂ j]
  suffices hExt : hTorusGroundEnergyExt L (hn := hn) E ≤
      ENNReal.ofReal (1 + δ) * hInnerGroundEnergyExt hL1 (hn := hn) E + ENNReal.ofReal ε'_L by
    rw [← ofReal_hTorusGroundEnergy L E hE, ← ofReal_hInnerGroundEnergy hL1 E hE,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (hInnerGroundEnergy_nonneg hL1 E)) hε'_nn] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by linarith)
      (hInnerGroundEnergy_nonneg hL1 E)) hε'_nn)).1 hExt
  rw [hTorusGroundEnergyExt_eq L E b hb, hInnerGroundEnergyExt_eq hL1 E b₁ hb₁]
  unfold couplingGroundEnergyExt
  rw [ennreal_mul_iInf_cond_add _ _ (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun Φ₁ => le_iInf fun hΦ₁ => ?_
  let Φ : Lp (FormH E) 2 (qMeasure (ι₁ ⊕ ι₂)) := qPullback (ι₂ := ι₂) Φ₁
  have hcomp : (formToHilbert E).compLp Φ = qPullback (ι₂ := ι₂) ((formToHilbert E).compLp Φ₁) :=
    compLp_qPullback (formToHilbert E) Φ₁
  have hΦ_norm : ‖(formToHilbert E).compLp Φ‖ = 1 := by
    rw [hcomp, norm_qPullback, hΦ₁]
  refine (iInf₂_le Φ hΦ_norm).trans ?_
  unfold couplingTotalEnergy
  -- Field term: `dΓ(ω_L)[qPullback Ψ₁] ≤ dΓ(ω_ℳ)[Ψ₁] ≤ (1 + δ) dΓ(ω_ℳ)[Ψ₁]`.
  have hfield : dGammaTensorForm (torusConj L) b hb (torusFreqOp L)
        (torusFreqOp_isSemiboundedBelow_zero L) ((formToHilbert E).compLp Φ) ≤
      ENNReal.ofReal (1 + δ) *
        dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) ((formToHilbert E).compLp Φ₁) := by
    rw [hcomp]
    have hpull : dGammaTensorForm (torusConj L) b hb (torusFreqOp L)
          (torusFreqOp_isSemiboundedBelow_zero L) (qPullback (ι₂ := ι₂) ((formToHilbert E).compLp Φ₁)) ≤
        dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) ((formToHilbert E).compLp Φ₁) :=
      dGammaTensorForm_pullback_le (torusInnerConj hL1) b₁ hb₁ (torusOuterConj hL1) b₂ hb₂
        (torusConj L) b hb (torusSplitEquiv hL1) (splitHilbertBasis_inl b₁ b₂ _) (splitHilbertBasis_inr b₁ b₂ _)
        (torusInnerFreqCLM hL1) (torusInnerFreqCLM_isSelfAdjoint hL1)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
        (torusFreqCLM L) (torusFreqCLM_isSelfAdjoint L)
        (torusFreqOp_isSemiboundedBelow_zero L)
        (torusFreqCLM_comp_inner hL1) ((formToHilbert E).compLp Φ₁)
    refine hpull.trans ?_
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le
      (zero_le (a := dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL1) ((formToHilbert E).compLp Φ₁)))
  -- Electron term: split `A^L = A^ℳ + A^𝒪` and use `(W+)` + `lintegral_prod_qPullback` + outer vacuum bound.
  have helec : ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
        ∂qMeasure (ι₁ ⊕ ι₂) ≤
      ENNReal.ofReal (1 + δ) *
        ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ +
      ENNReal.ofReal ε'_L := by
    have hsplit_ae := torusField_eq_inner_add_outer_ae hL1 hn b₁ b₂ b
      (splitHilbertBasis_inl b₁ b₂ _) (splitHilbertBasis_inr b₁ b₂ _)
    have hpt : (fun q => ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))) ≤ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => ENNReal.ofReal (1 + δ) *
            ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
              ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) +
          ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
            (ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
              QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
             ENNReal.ofReal (‖((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i))‖ ^ 2)) := by
      have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
          (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
        (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
          (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
      filter_upwards [hsplit_ae, qPullback_coeFn (ι₂ := ι₂) Φ₁,
        hmp1.quasiMeasurePreserving.ae ((formToHilbert E).coeFn_compLp Φ₁)] with q hq hΦq hΨ1q
      rw [hq, hΦq, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + δ),
        ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by have := E.C_W_nonneg; positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (E.evalForm_nonneg _ _))
          (mul_nonneg (by have := E.C_W_nonneg; positivity) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have hW := E.upper_W_evalForm
        (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
        (((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ : QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j)))
        hδ0 hδ1 ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))
      have hΨ1q' : ((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i)) =
          formToHilbert E ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i))) := hΨ1q
      rw [hΨ1q']
      linarith
    have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    have h1_eq : ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
            ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) ∂qMeasure (ι₁ ⊕ ι₂) =
        ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ :=
      lintegral_evalForm_inl E _ (Lp.aestronglyMeasurable _) Φ₁
    have h2_eq : ∫⁻ q, (ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
              QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
            ENNReal.ofReal (‖((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i))‖ ^ 2))
          ∂qMeasure (ι₁ ⊕ ι₂) =
        ∫⁻ q₂, ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
          QSpace ι₂ → FieldContSpace n_e) q₂‖ ^ 2) ∂qMeasure ι₂ := by
      have hcongr : (fun q => ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
              QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
            ENNReal.ofReal (‖((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i))‖ ^ 2)) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
          fun q => ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
              QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
            ENNReal.ofReal (‖(qPullback (ι₂ := ι₂) ((formToHilbert E).compLp Φ₁) : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2) := by
        filter_upwards [qPullback_coeFn (ι₂ := ι₂) ((formToHilbert E).compLp Φ₁)] with q hq
        rw [hq]
      rw [lintegral_congr_ae hcongr]
      have hprod := lintegral_prod_qPullback
        (g := fun q₂ : QSpace ι₂ => ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
          QSpace ι₂ → FieldContSpace n_e) q₂‖ ^ 2))
        (by simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable
            ((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂)).norm.pow 2).aemeasurable.ennreal_ofReal)
        ((formToHilbert E).compLp Φ₁)
      rw [hprod, hΦ₁, one_pow, ENNReal.ofReal_one, mul_one]
    have hmeas_l : AEMeasurable (fun q : QSpace (ι₁ ⊕ ι₂) => ENNReal.ofReal (1 + δ) *
          ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
            ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i))))) (qMeasure (ι₁ ⊕ ι₂)) :=
      (aemeasurable_evalForm E
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving)
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving)).const_mul _
    calc ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂)
        ≤ ∫⁻ q, (ENNReal.ofReal (1 + δ) *
              ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
                QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
                ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) +
            ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
              (ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
                QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
               ENNReal.ofReal (‖((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i))‖ ^ 2)))
            ∂qMeasure (ι₁ ⊕ ι₂) := lintegral_mono_ae hpt
      _ = (∫⁻ q, ENNReal.ofReal (1 + δ) *
              ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
                QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
                ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) ∂qMeasure (ι₁ ⊕ ι₂)) +
            ∫⁻ q, ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
              (ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
                QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j))‖ ^ 2) *
               ENNReal.ofReal (‖((formToHilbert E).compLp Φ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i))‖ ^ 2))
              ∂qMeasure (ι₁ ⊕ ι₂) := lintegral_add_left' hmeas_l _
      _ = ENNReal.ofReal (1 + δ) *
            ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ +
          ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
            ∫⁻ q₂, ENNReal.ofReal (‖((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ :
              QSpace ι₂ → FieldContSpace n_e) q₂‖ ^ 2) ∂qMeasure ι₂ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1_eq, h2_eq]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          refine (mul_le_mul_of_nonneg_left (torusOuterSmoothField_lintegral_norm_sq_le hL hn b₂)
            zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by have := E.C_W_nonneg; positivity)]
  rw [mul_add, add_assoc]
  exact add_le_add hfield helec

/-- **Reverse Step 1 (for two-sided bound)**: lower bound `(1 - δ) h^ℳ ≤ h^L + (π/2) η_L`
for `L ≥ 119` whenever `η_L ≤ δ`. -/
theorem hInner_le_hTorus_add {L : ℕ} (hL : 119 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∃ u : E.dom, u.1 ≠ 0)
    (hη : (E.C_W / δ) * (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E * (rL L + dL L)) ≤ δ) :
    (1 - δ) * hInnerGroundEnergy (by omega : 1 ≤ L) (hn := hn) E ≤
      hTorusGroundEnergy L (hn := hn) E +
        (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) := by
  have hL1 : 1 ≤ L := by omega
  set C_out : ℝ := 56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E * (rL L + dL L)
  set η_L : ℝ := (E.C_W / δ) * C_out
  have hC_out_nn : 0 ≤ C_out := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos; have := rL_pos hL1; have := dL_pos hL1
    dsimp only [C_out]; positivity
  have hη_nn : 0 ≤ η_L := mul_nonneg (div_nonneg E.C_W_nonneg hδ0.le) hC_out_nn
  have hconst_eq : (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) =
      (π / 2) * η_L := by
    dsimp only [η_L, C_out]; ring
  obtain ⟨ι₁, b₁, hb₁⟩ := exists_real_hilbertBasis (torusInnerConj hL1)
  obtain ⟨ι₂, b₂, hb₂⟩ := exists_real_hilbertBasis (torusOuterConj hL1)
  let b : HilbertBasis (ι₁ ⊕ ι₂) ℂ (TorusPhotonSpace L) :=
    splitHilbertBasis b₁ b₂ (torusSplitEquiv hL1)
  have hb : ∀ x, (torusConj L).toEquiv (b x) = b x := fun x => by
    cases x with
    | inl i => rw [splitHilbertBasis_inl, torusSplitEquiv_conj_left hL1, hb₁ i]
    | inr j => rw [splitHilbertBasis_inr, torusSplitEquiv_conj_right hL1, hb₂ j]
  suffices hExt : ENNReal.ofReal (1 - δ) * hInnerGroundEnergyExt hL1 (hn := hn) E ≤
      hTorusGroundEnergyExt L (hn := hn) E + ENNReal.ofReal ((π / 2) * η_L) by
    rw [hconst_eq]
    rw [← ofReal_hInnerGroundEnergy hL1 E hE, ← ofReal_hTorusGroundEnergy L E hE,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (hTorusGroundEnergy_nonneg L E) (by positivity)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hTorusGroundEnergy_nonneg L E) (by positivity))).1 hExt
  rw [hTorusGroundEnergyExt_eq L E b hb, hInnerGroundEnergyExt_eq hL1 E b₁ hb₁]
  unfold couplingGroundEnergyExt
  rw [ENNReal.iInf_add]
  refine le_iInf fun Φ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hΦ => ?_
  set Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂)) := (formToHilbert E).compLp Φ
  -- Field term: `∫⁻ dΓ(ω_ℳ)[qSlice Ψ q₂] ≤ dΓ(ω_L)[Ψ]`.
  have hfield : ∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂ ≤
      dGammaTensorForm (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) Ψ := by
    have hblk := dGammaTensorForm_blockLeft (torusInnerConj hL1) b₁ hb₁ (torusOuterConj hL1) b₂ hb₂
      (torusConj L) b hb (torusSplitEquiv hL1) (splitHilbertBasis_inl b₁ b₂ _) (splitHilbertBasis_inr b₁ b₂ _)
      (torusInnerFreqCLM hL1) (torusInnerFreqCLM_isSelfAdjoint hL1)
      (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
      (torusBlockLeftFreqCLM hL1) (torusBlockLeftFreqCLM_isSelfAdjoint hL1)
      (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
        rw [zero_mul]; exact torusBlockLeftFreqCLM_inner_nonneg hL1 x.1⟩)
      (torusBlockLeftFreqCLM_split hL1) Ψ
    have hmono : dGammaTensorForm (torusConj L) b hb
          (SelfAdjointOperator.ofCLM (torusBlockLeftFreqCLM hL1) (torusBlockLeftFreqCLM_isSelfAdjoint hL1))
          (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
            rw [zero_mul]; exact torusBlockLeftFreqCLM_inner_nonneg hL1 x.1⟩) Ψ ≤
        dGammaTensorForm (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) Ψ := by
      refine dGammaTensorForm_mono (torusConj L) b hb _ _ (fun _ _ => Submodule.mem_top) ?_ Ψ
      intro x
      exact torusBlockLeftFreqCLM_le_torusFreqCLM hL1 x.1
    exact hblk.trans hmono
  -- Electron term: `(1 - δ) E_in ≤ E_tor + η_L dΓ(ω_L) + (π/2) η_L`.
  let F_O := (torusOuterSmoothField L hL1 n_e hn).mapBlockRight
    (torusSplitEquiv hL1) (torusSplitEquiv_conj_right hL1)
  have hFO_ae := SmoothFieldFamily.mapBlockRight_fieldLp_ae (torusOuterSmoothField L hL1 n_e hn)
    (torusSplitEquiv hL1) (torusSplitEquiv_conj_right hL1) b₁ b₂ b
    (splitHilbertBasis_inl b₁ b₂ _) (splitHilbertBasis_inr b₁ b₂ _)
  have helec : ENNReal.ofReal (1 - δ) *
        ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
          QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
          ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) ≤
      ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂) +
      ENNReal.ofReal η_L *
        dGammaTensorForm (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) Ψ +
      ENNReal.ofReal ((π / 2) * η_L) := by
    have hsplit_ae := torusField_eq_inner_add_outer_ae hL1 hn b₁ b₂ b
      (splitHilbertBasis_inl b₁ b₂ _) (splitHilbertBasis_inr b₁ b₂ _)
    have hpt : (fun q => ENNReal.ofReal (1 - δ) *
          ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
            ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))) ≤ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) +
          ENNReal.ofReal (E.C_W / δ) *
            ENNReal.ofReal (‖(F_O.fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 *
              ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2) := by
      filter_upwards [hsplit_ae, hFO_ae, (formToHilbert E).coeFn_compLp Φ] with q hq hFOq hΨq
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ),
        ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le),
        ← ENNReal.ofReal_add (E.evalForm_nonneg _ _) (mul_nonneg (div_nonneg E.C_W_nonneg hδ0.le) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have hW := E.lower_W_evalForm
        (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
        (((torusOuterSmoothField L hL1 n_e hn).fieldLp b₂ : QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j)))
        hδ0 hδ1 ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)
      rw [← hq] at hW
      have hΨq' : (Ψ : QSpace (ι₁ ⊕ ι₂) → K) q = formToHilbert E ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q) := hΨq
      rw [hFOq, hΨq']
      linarith
    have hout := torusOuterBlockRight_lintegral_sup_sq_le hL hn b hb Ψ
    rw [hΦ, one_pow, mul_one] at hout
    calc ENNReal.ofReal (1 - δ) * ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
              ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂)
        = ∫⁻ q, ENNReal.ofReal (1 - δ) * ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
              ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ q, (ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) +
            ENNReal.ofReal (E.C_W / δ) *
              ENNReal.ofReal (‖(F_O.fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 *
                ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2)) ∂qMeasure (ι₁ ⊕ ι₂) := lintegral_mono_ae hpt
      _ = (∫⁻ q, ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂)) +
            ENNReal.ofReal (E.C_W / δ) *
              ∫⁻ q, ENNReal.ofReal (‖(F_O.fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 *
                ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2) ∂qMeasure (ι₁ ⊕ ι₂) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_add_left' (aemeasurable_evalForm E (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)) _
      _ ≤ _ := by
            rw [add_assoc]
            refine add_le_add le_rfl ?_
            refine (mul_le_mul_of_nonneg_left hout zero_le).trans_eq ?_
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le),
              ← ENNReal.ofReal_mul (div_nonneg E.C_W_nonneg hδ0.le), hconst_eq]
  -- Slice lower bound for `hInner`.
  have hinner_le : couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
        (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E ≤
      (∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂) +
      ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
          QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
        ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂) := by
    rw [lintegral_evalForm_split E _ (Lp.aestronglyMeasurable _) Φ]
    have hnorm_int : ∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ = 1 := by
      rw [lintegral_norm_sq_qSlice Ψ, hΦ, one_pow, ENNReal.ofReal_one]
    have hslice_le : (fun q₂ =>
          couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2)) ≤ᵐ[qMeasure ι₂]
        fun q₂ =>
          dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) +
          ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) q₁) ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁))
            ∂qMeasure ι₁ := by
      filter_upwards [compLp_qSlice_ae (formToHilbert E) Φ] with q₂ hq₂
      have hray := couplingGroundEnergyExt_mul_norm_sq_le (torusInnerConj hL1) b₁ hb₁
        (torusInnerFreqOp hL1) (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
        (torusInnerSmoothField L hL1 n_e hn) E (qSlice Φ q₂)
      unfold couplingTotalEnergy at hray
      simpa only [Ψ, hq₂] using hray
    calc couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E
        = couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ := by rw [hnorm_int, mul_one]
      _ = ∫⁻ q₂, couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
            (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (torusInnerSmoothField L hL1 n_e hn) E *
            ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ :=
          (lintegral_const_mul' _ _
            (couplingGroundEnergyExt_lt_top (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
              (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
              (torusInnerSmoothField L hL1 n_e hn) E hE).ne).symm
      _ ≤ ∫⁻ q₂, (dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
              (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) +
            ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) q₁) ((qSlice Φ q₂ : QSpace ι₁ → FormH E) q₁))
              ∂qMeasure ι₁) ∂qMeasure ι₂ := lintegral_mono_ae hslice_le
      _ = _ := lintegral_add_right' _
            (aemeasurable_lintegral_evalForm_slice E _ (Lp.aestronglyMeasurable _) Φ)
  -- Combine with `1 - δ ≤ 1 - η_L`.
  set F_in := ∫⁻ q₂, dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
    (torusInnerFreqOp_isSemiboundedBelow_zero hL1) (qSlice Ψ q₂) ∂qMeasure ι₂
  set E_in := ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
    QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
    ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)) ∂qMeasure (ι₁ ⊕ ι₂)
  set dG := dGammaTensorForm (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) Ψ
  set E_tor := ∫⁻ q, ENNReal.ofReal (E.evalForm (((torusSmoothField L n_e hn).fieldLp b :
    QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
    ∂qMeasure (ι₁ ⊕ ι₂)
  have h1 : ENNReal.ofReal (1 - δ) * F_in ≤ ENNReal.ofReal (1 - η_L) * dG :=
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le).trans
      (mul_le_mul_of_nonneg_left hfield zero_le)
  calc ENNReal.ofReal (1 - δ) * couplingGroundEnergyExt (torusInnerConj hL1) b₁ hb₁
          (torusInnerFreqOp hL1) (torusInnerFreqOp_isSemiboundedBelow_zero hL1)
          (torusInnerSmoothField L hL1 n_e hn) E
      ≤ ENNReal.ofReal (1 - δ) * (F_in + E_in) := mul_le_mul_of_nonneg_left hinner_le zero_le
    _ = ENNReal.ofReal (1 - δ) * F_in + ENNReal.ofReal (1 - δ) * E_in := mul_add _ _ _
    _ ≤ ENNReal.ofReal (1 - η_L) * dG + (E_tor + ENNReal.ofReal η_L * dG + ENNReal.ofReal ((π / 2) * η_L)) :=
        add_le_add h1 helec
    _ = (ENNReal.ofReal (1 - η_L) + ENNReal.ofReal η_L) * dG + E_tor + ENNReal.ofReal ((π / 2) * η_L) := by
        rw [add_mul]; ac_rfl
    _ = (dG + E_tor) + ENNReal.ofReal ((π / 2) * η_L) := by
        rw [← ENNReal.ofReal_add (by linarith) hη_nn, sub_add_cancel, ENNReal.ofReal_one, one_mul]
    _ = couplingTotalEnergy (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)
          (torusSmoothField L n_e hn) E Φ + ENNReal.ofReal ((π / 2) * η_L) := rfl

/-- **Reverse Step 2 (for two-sided bound)**: upper bound `h^∞ ≤ (1 + δ) h^ℳ + (π/2) η'_L`
for `L ≥ 119` via vacuum pullback `Φ₁ ⊗ Ω_⊥` whenever `(1 + η'_L) (1 + d_L / r_L) ≤ 1 + δ`. -/
theorem hInf_le_hInner_add {L : ℕ} (hL : 119 ≤ L) {hn : 0 < n_e}
    (E : ElectronCoupling n_e K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∃ u : E.dom, u.1 ≠ 0)
    (hstepU2 : (1 + E.C_W * (1 + δ⁻¹) * (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
        errVarsigma L (√3 * (n_e + 2) / 2))) * (1 + dL L / rL L) ≤ 1 + δ) :
    hInfGroundEnergy (hn := hn) E ≤
      (1 + δ) * hInnerGroundEnergy (by omega : 1 ≤ L) (hn := hn) E +
        E.C_W * (1 + δ⁻¹) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
          errVarsigma L (√3 * (n_e + 2) / 2)) := by
  have hL1 : 1 ≤ L := by omega
  set C_rem : ℝ := 56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
    errVarsigma L (√3 * (n_e + 2) / 2)
  set η'_L : ℝ := E.C_W * (1 + δ⁻¹) * C_rem
  have hC_rem_nn : 0 ≤ C_rem := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos; have := rL_pos hL1; have := dL_pos hL1
    dsimp only [C_rem, errVarsigma]; positivity
  have hη'_nn : 0 ≤ η'_L := by
    have := E.C_W_nonneg; dsimp only [η'_L]; positivity
  have hconst_eq : E.C_W * (1 + δ⁻¹) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
      errVarsigma L (√3 * (n_e + 2) / 2)) = (π / 2) * η'_L := by
    dsimp only [η'_L, C_rem]; ring
  obtain ⟨ι₁, b₁, hb₁⟩ := exists_real_hilbertBasis (torusInnerConj hL1)
  obtain ⟨ι₂, b₂, hb₂⟩ := exists_real_hilbertBasis (perpBallConj hL1)
  let b₁' : HilbertBasis ι₁ ℂ (innerSubspace hL1) := hilbertBasisMap b₁ (innerUnitary hL)
  have hb₁' : ∀ i, (innerBallConj hL1).toEquiv (b₁' i) = b₁' i := fun i => by
    rw [hilbertBasisMap_apply, innerUnitary_conj hL, hb₁ i]
  let b : HilbertBasis (ι₁ ⊕ ι₂) ℂ BallPhotonSpace :=
    splitHilbertBasis b₁' b₂ (ballSplitEquiv hL1)
  have hb : ∀ x, ballConj.toEquiv (b x) = b x := fun x => by
    cases x with
    | inl i => rw [splitHilbertBasis_inl, ballSplitEquiv_conj_left hL1, hb₁' i]
    | inr j => rw [splitHilbertBasis_inr, ballSplitEquiv_conj_right hL1, hb₂ j]
  suffices hExt : hInfGroundEnergyExt (hn := hn) E ≤
      ENNReal.ofReal (1 + δ) * hInnerGroundEnergyExt hL1 (hn := hn) E +
        ENNReal.ofReal ((π / 2) * η'_L) by
    rw [hconst_eq]
    rw [← ofReal_hInfGroundEnergy E hE, ← ofReal_hInnerGroundEnergy hL1 E hE,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (hInnerGroundEnergy_nonneg hL1 E)) (by positivity)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by linarith)
      (hInnerGroundEnergy_nonneg hL1 E)) (by positivity))).1 hExt
  rw [hInfGroundEnergyExt_eq E b hb, hInnerGroundEnergyExt_eq hL1 E b₁ hb₁]
  unfold couplingGroundEnergyExt
  rw [ennreal_mul_iInf_cond_add _ _ (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun Φ₁ => le_iInf fun hΦ₁ => ?_
  let Φ : Lp (FormH E) 2 (qMeasure (ι₁ ⊕ ι₂)) := qPullback (ι₂ := ι₂) Φ₁
  set Ψ₁ : Lp K 2 (qMeasure ι₁) := (formToHilbert E).compLp Φ₁
  have hcomp : (formToHilbert E).compLp Φ = qPullback (ι₂ := ι₂) Ψ₁ :=
    compLp_qPullback (formToHilbert E) Φ₁
  have hΦ_norm : ‖(formToHilbert E).compLp Φ‖ = 1 := by
    rw [hcomp, norm_qPullback, hΦ₁]
  refine (iInf₂_le Φ hΦ_norm).trans ?_
  unfold couplingTotalEnergy
  set Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂)) := (formToHilbert E).compLp Φ
  -- Field pullback upper bound: `dΓ(ω)[Ψ] ≤ (1 + d_L / r_L) dΓ(ω_ℳ)[Ψ₁]`.
  have hfield : dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ ≤
      ENNReal.ofReal (1 + dL L / rL L) *
        dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
          (torusInnerFreqOp_isSemiboundedBelow_zero hL1) Ψ₁ := by
    have hpull : dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ ≤
        dGammaTensorForm (innerBallConj hL1) b₁' hb₁'
          (SelfAdjointOperator.ofCLM (innerBallOmegaCompCLM hL) (innerBallOmegaCompCLM_isSelfAdjoint hL))
          (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
            rw [zero_mul]; exact innerBallOmegaCompCLM_inner_nonneg hL x.1⟩) Ψ₁ := by
      rw [hcomp]
      exact dGammaTensorForm_pullback_le (innerBallConj hL1) b₁' hb₁' (perpBallConj hL1) b₂ hb₂
        ballConj b hb (ballSplitEquiv hL1) (splitHilbertBasis_inl b₁' b₂ _) (splitHilbertBasis_inr b₁' b₂ _)
        (innerBallOmegaCompCLM hL) (innerBallOmegaCompCLM_isSelfAdjoint hL)
        (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
          rw [zero_mul]; exact innerBallOmegaCompCLM_inner_nonneg hL x.1⟩)
        ballOmegaCLM ballOmegaCLM_isSelfAdjoint ballOmegaOp_isSemiboundedBelow_zero
        (innerBallOmegaCompCLM_inner hL) Ψ₁
    have hconj0 : (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.IsSemiboundedBelow 0 := by
      refine ⟨(SelfAdjointOperator.conjUnitary _ _).isSymmetric, fun x => ?_⟩
      rw [zero_mul]
      set y := (innerUnitary hL).symm x.1
      have hdom : y ∈ (torusInnerFreqOp hL1).toPMap.domain := Submodule.mem_top
      have hval := conjUnitary_apply (innerUnitary hL) (torusInnerFreqOp hL1).toPMap ⟨y, hdom⟩
      have harg : (⟨innerUnitary hL y,
          conjUnitary_mem (innerUnitary hL) (torusInnerFreqOp hL1).toPMap hdom⟩ :
          (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.domain) = x :=
        Subtype.ext ((innerUnitary hL).apply_symm_apply x.1)
      have heq : (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap x =
          innerUnitary hL ((torusInnerFreqOp hL1).toPMap ⟨y, hdom⟩) :=
        (congrArg (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap harg.symm).trans hval
      have hy : innerUnitary hL y = x.1 := (innerUnitary hL).apply_symm_apply x.1
      rw [heq, ← hy, (innerUnitary hL).inner_map_map]
      exact torusInnerFreqCLM_inner_nonneg hL1 y
    have hc_pos : 0 < 1 + dL L / rL L := by
      have := dL_pos hL1; have := rL_pos hL1; positivity
    set S_op : SelfAdjointOperator (innerSubspace hL1) :=
      smulRealSelfAdjoint (1 + dL L / rL L) hc_pos
        (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1))
    have hS0 : S_op.toPMap.IsSemiboundedBelow 0 := by
      refine ⟨S_op.isSymmetric, fun x => ?_⟩
      rw [zero_mul]
      have hx_dom : x.1 ∈ (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.domain := x.2
      let v : ↥(innerSubspace hL1) :=
        (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap ⟨x.1, hx_dom⟩
      have hS_apply : S_op.toPMap x = ((1 + dL L / rL L : ℝ) : ℂ) • v := rfl
      rw [hS_apply]
      change 0 ≤ (⟪(x.1 : BallPhotonSpace), ((1 + dL L / rL L : ℝ) : ℂ) • (v : BallPhotonSpace)⟫_ℂ).re
      rw [inner_smul_right, Complex.re_ofReal_mul]
      have hnn := hconj0.2 ⟨x.1, hx_dom⟩
      rw [zero_mul] at hnn
      exact mul_nonneg hc_pos.le hnn
    have hmono : dGammaTensorForm (innerBallConj hL1) b₁' hb₁'
          (SelfAdjointOperator.ofCLM (innerBallOmegaCompCLM hL) (innerBallOmegaCompCLM_isSelfAdjoint hL))
          (⟨(SelfAdjointOperator.ofCLM _ _).isSymmetric, fun x => by
            rw [zero_mul]; exact innerBallOmegaCompCLM_inner_nonneg hL x.1⟩) Ψ₁ ≤
        dGammaTensorForm (innerBallConj hL1) b₁' hb₁' S_op hS0 Ψ₁ := by
      refine dGammaTensorForm_mono (innerBallConj hL1) b₁' hb₁' _ hS0
        (fun _ _ => Submodule.mem_top) (fun x => ?_) Ψ₁
      have hx_dom : x.1 ∈ (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.domain := x.2
      have hdom : (innerUnitary hL).symm x.1 ∈ (torusInnerFreqOp hL1).toPMap.domain :=
        Submodule.mem_top
      have hval := conjUnitary_apply (innerUnitary hL) (torusInnerFreqOp hL1).toPMap
        ⟨(innerUnitary hL).symm x.1, hdom⟩
      have harg : (⟨innerUnitary hL ((innerUnitary hL).symm x.1),
          conjUnitary_mem (innerUnitary hL) (torusInnerFreqOp hL1).toPMap hdom⟩ :
          (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap.domain) =
          ⟨x.1, hx_dom⟩ :=
        Subtype.ext ((innerUnitary hL).apply_symm_apply x.1)
      let v : ↥(innerSubspace hL1) :=
        (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap ⟨x.1, hx_dom⟩
      have heq : v = innerUnitary hL ((torusInnerFreqOp hL1).toPMap ⟨(innerUnitary hL).symm x.1, hdom⟩) :=
        (congrArg (SelfAdjointOperator.conjUnitary (innerUnitary hL) (torusInnerFreqOp hL1)).toPMap harg.symm).trans hval
      have hS_apply : S_op.toPMap x = ((1 + dL L / rL L : ℝ) : ℂ) • v := rfl
      have hS_val : (⟪x.1, S_op.toPMap x⟫_ℂ).re =
          (1 + dL L / rL L) * (⟪x.1, innerBallFreqCLM hL x.1⟫_ℂ).re := by
        rw [hS_apply]
        change (⟪(x.1 : BallPhotonSpace), ((1 + dL L / rL L : ℝ) : ℂ) • (v : BallPhotonSpace)⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul, heq]
        rfl
      rw [hS_val]
      exact innerBallOmegaCompCLM_le_smul hL x.1
    refine (hpull.trans hmono).trans_eq ?_
    rw [dGammaTensorForm_smulReal (innerBallConj hL1) b₁' hb₁' hc_pos _ hconj0 hS0 Ψ₁]
    congr 1
    exact dGammaTensorForm_map_unitary (torusInnerConj hL1) b₁ hb₁ (innerBallConj hL1)
      (innerUnitary hL) (innerUnitary_conj hL) (torusInnerFreqOp hL1)
      (torusInnerFreqOp_isSemiboundedBelow_zero hL1) hconj0 Ψ₁
  -- Electron term via `(W+)` and `remSmoothField_lintegral_sup_sq_le`.
  have helec : ∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
        ∂qMeasure (ι₁ ⊕ ι₂) ≤
      ENNReal.ofReal (1 + δ) *
        ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
          QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁ +
      ENNReal.ofReal η'_L *
        dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ +
      ENNReal.ofReal ((π / 2) * η'_L) := by
    have hcell_ae := cellField_eq_torusInner_ae hL hn b₁ b₁' (fun _ => rfl) b₂ b
      (splitHilbertBasis_inl b₁' b₂ _) (splitHilbertBasis_inr b₁' b₂ _)
    have hpt : (fun q => ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))) ≤ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => ENNReal.ofReal (1 + δ) *
            ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
              ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) +
          ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
            ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
              QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2) := by
      filter_upwards [contField_eq_cell_add_rem_ae hL1 hn b, hcell_ae,
        qPullback_coeFn (ι₂ := ι₂) Φ₁, (formToHilbert E).coeFn_compLp Φ] with q hq hcq hΦq hΨq
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + δ),
        ← ENNReal.ofReal_mul (by have := E.C_W_nonneg; positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (E.evalForm_nonneg _ _))
          (mul_nonneg (by have := E.C_W_nonneg; positivity) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have hW := E.upper_W_evalForm
        (((cellSmoothField L hL1 n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q)
        (((remSmoothField L hL1 n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q)
        hδ0 hδ1 ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q)
      rw [← hq, hcq] at hW
      have hΨq' : (Ψ : QSpace (ι₁ ⊕ ι₂) → K) q = formToHilbert E ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q) := hΨq
      rw [hΨq', ← hΦq]
      linarith
    have hrem := remSmoothField_lintegral_sup_sq_le hL hn b hb Ψ
    rw [hΦ_norm, one_pow, mul_one] at hrem
    have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    have hmeas_l : AEMeasurable (fun q : QSpace (ι₁ ⊕ ι₂) => ENNReal.ofReal (1 + δ) *
          ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
            QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
            ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i))))) (qMeasure (ι₁ ⊕ ι₂)) :=
      (aemeasurable_evalForm E
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving)
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving)).const_mul _
    calc ∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
            QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂)
        ≤ ∫⁻ q, (ENNReal.ofReal (1 + δ) *
              ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
                QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)))
                ((Φ₁ : QSpace ι₁ → FormH E) (fun i => q (Sum.inl i)))) +
            ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
              ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
                QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2))
            ∂qMeasure (ι₁ ⊕ ι₂) := lintegral_mono_ae hpt
      _ = (ENNReal.ofReal (1 + δ) *
            ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
              QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁) +
            ENNReal.ofReal (E.C_W * (1 + δ⁻¹)) *
              ∫⁻ q, ENNReal.ofReal (‖((remSmoothField L hL1 n_e hn).fieldLp b :
                QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2)
                ∂qMeasure (ι₁ ⊕ ι₂) := by
            rw [lintegral_add_left' hmeas_l _,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_evalForm_inl E _ (Lp.aestronglyMeasurable _) Φ₁]
      _ ≤ _ := by
            rw [add_assoc]
            refine add_le_add le_rfl ?_
            refine (mul_le_mul_of_nonneg_left hrem zero_le).trans_eq ?_
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by have := E.C_W_nonneg; positivity),
              ← ENNReal.ofReal_mul (by have := E.C_W_nonneg; positivity), hconst_eq]
  -- Combine field + electron bounds.
  set dG := dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ
  set dG₁ := dGammaTensorForm (torusInnerConj hL1) b₁ hb₁ (torusInnerFreqOp hL1)
    (torusInnerFreqOp_isSemiboundedBelow_zero hL1) Ψ₁
  set E_in := ∫⁻ q₁, ENNReal.ofReal (E.evalForm (((torusInnerSmoothField L hL1 n_e hn).fieldLp b₁ :
    QSpace ι₁ → FieldContSpace n_e) q₁) ((Φ₁ : QSpace ι₁ → FormH E) q₁)) ∂qMeasure ι₁
  have hstep_dG : ENNReal.ofReal (1 + η'_L) * dG ≤ ENNReal.ofReal (1 + δ) * dG₁ := by
    calc ENNReal.ofReal (1 + η'_L) * dG
        ≤ ENNReal.ofReal (1 + η'_L) * (ENNReal.ofReal (1 + dL L / rL L) * dG₁) :=
          mul_le_mul_of_nonneg_left hfield zero_le
      _ = ENNReal.ofReal ((1 + η'_L) * (1 + dL L / rL L)) * dG₁ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (1 + δ) * dG₁ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hstepU2) zero_le
  calc dG + ∫⁻ q, ENNReal.ofReal (E.evalForm (((contSmoothField n_e hn).fieldLp b :
          QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) q) ((Φ : QSpace (ι₁ ⊕ ι₂) → FormH E) q))
          ∂qMeasure (ι₁ ⊕ ι₂)
      ≤ dG + (ENNReal.ofReal (1 + δ) * E_in + ENNReal.ofReal η'_L * dG + ENNReal.ofReal ((π / 2) * η'_L)) :=
        add_le_add le_rfl helec
    _ = (1 + ENNReal.ofReal η'_L) * dG + ENNReal.ofReal (1 + δ) * E_in + ENNReal.ofReal ((π / 2) * η'_L) := by
        rw [add_mul, one_mul]; ac_rfl
    _ = ENNReal.ofReal (1 + η'_L) * dG + ENNReal.ofReal (1 + δ) * E_in + ENNReal.ofReal ((π / 2) * η'_L) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hη'_nn]
    _ ≤ ENNReal.ofReal (1 + δ) * dG₁ + ENNReal.ofReal (1 + δ) * E_in + ENNReal.ofReal ((π / 2) * η'_L) :=
        add_le_add (add_le_add hstep_dG le_rfl) le_rfl
    _ = ENNReal.ofReal (1 + δ) * (dG₁ + E_in) + ENNReal.ofReal ((π / 2) * η'_L) := by
        rw [mul_add]

/-- **Paper I, Theorem 5.1 — Unified Two-Sided Periodization Principle**:
for every `δ ∈ (0, 1/2]`, `n_e > 0`, and `C_W ≥ 0`, there exists `L₀(δ, n_e, C_W) ≥ 119`
depending ONLY on `(δ, n_e, C_W)` such that for every `L ≥ L₀` and every nontrivial
`ElectronCoupling n_e K` (on ANY Hilbert space `K`) with `E.C_W ≤ C_W`,
`((1 - δ) / (1 + δ)) E^L - δ ≤ E^∞ ≤ ((1 + δ) / (1 - δ)) E^L + δ`. -/
theorem paperI_theorem_5_1_two_sided {δ n_e C_W : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hn : 0 < n_e) (hCW : 0 ≤ C_W) :
    ∃ L₀ : ℕ, 119 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (E : ElectronCoupling n_e K), E.C_W ≤ C_W → (∃ u : E.dom, u.1 ≠ 0) →
        ((1 - δ) / (1 + δ)) * hTorusGroundEnergy L (hn := hn) E - δ ≤
          hInfGroundEnergy (hn := hn) E ∧
        hInfGroundEnergy (hn := hn) E ≤
          ((1 + δ) / (1 - δ)) * hTorusGroundEnergy L (hn := hn) E + δ := by
  have _ := hCW
  have hδ1 : δ ≤ 1 := by linarith
  set A_S : ℝ := 56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E
  have hAS_pos : 0 < A_S := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos
    dsimp only [A_S]; positivity
  set ρ₀ : ℝ := √3 * (n_e + 2) / 2
  let εMax : ℕ → ℝ := fun L => (C_W / δ) * (A_S * errVarsigma L ρ₀)
  let ε'Max : ℕ → ℝ := fun L => C_W * (1 + δ⁻¹) * (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L))
  let ηMax : ℕ → ℝ := fun L => (C_W / δ) * (A_S * (rL L + dL L))
  let η'Max : ℕ → ℝ := fun L => C_W * (1 + δ⁻¹) * (A_S * errVarsigma L ρ₀)
  have hε_tend : Tendsto εMax atTop (𝓝 0) := by
    simpa only [mul_zero] using ((errVarsigma_tendsto_zero ρ₀).const_mul A_S).const_mul (C_W / δ)
  have hε'_tend : Tendsto ε'Max atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rL_add_dL_zero.const_mul
      (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E)).const_mul (C_W * (1 + δ⁻¹))
  have hη_tend : Tendsto ηMax atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rL_add_dL_zero.const_mul A_S).const_mul (C_W / δ)
  have hη'_tend : Tendsto η'Max atTop (𝓝 0) := by
    simpa only [mul_zero] using ((errVarsigma_tendsto_zero ρ₀).const_mul A_S).const_mul (C_W * (1 + δ⁻¹))
  have hstep3_tend : Tendsto (fun L => (1 - εMax L) * (1 - dL L / rL L)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hε_tend
    have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_dL_div_rL_zero
    simpa only [sub_zero, mul_one] using h1.mul h2
  have hstepU2_tend : Tendsto (fun L => (1 + η'Max L) * (1 + dL L / rL L)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add hη'_tend
    have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_dL_div_rL_zero
    simpa only [add_zero, mul_one] using h1.mul h2
  have hsumA_tend : Tendsto (fun L => ε'Max L + (π / 2) * εMax L) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hε'_tend.add (hε_tend.const_mul (π / 2))
  have hsumB_tend : Tendsto (fun L => 3 * ((π / 2) * ηMax L) + (π / 2) * η'Max L) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hη_tend.const_mul (π / 2)).const_mul 3).add (hη'_tend.const_mul (π / 2))
  have hev1 : ∀ᶠ L in atTop, 119 ≤ L := Filter.eventually_ge_atTop 119
  have hev2 : ∀ᶠ L in atTop, εMax L ≤ 1 :=
    (hε_tend.eventually (Iio_mem_nhds one_pos)).mono fun _ h => h.le
  have hev3 : ∀ᶠ L in atTop, 1 - δ ≤ (1 - εMax L) * (1 - dL L / rL L) :=
    (hstep3_tend.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).mono fun _ h => h.le
  have hev4 : ∀ᶠ L in atTop, ε'Max L + (π / 2) * εMax L ≤ δ :=
    (hsumA_tend.eventually (Iio_mem_nhds hδ0)).mono fun _ h => h.le
  have hev5 : ∀ᶠ L in atTop, ηMax L ≤ δ :=
    (hη_tend.eventually (Iio_mem_nhds hδ0)).mono fun _ h => h.le
  have hev6 : ∀ᶠ L in atTop, (1 + η'Max L) * (1 + dL L / rL L) ≤ 1 + δ :=
    (hstepU2_tend.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))).mono fun _ h => h.le
  have hev7 : ∀ᶠ L in atTop, 3 * ((π / 2) * ηMax L) + (π / 2) * η'Max L ≤ δ :=
    (hsumB_tend.eventually (Iio_mem_nhds hδ0)).mono fun _ h => h.le
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and hev7))))))
  refine ⟨L₀, (hL₀ L₀ le_rfl).1, fun L hL K _ _ _ E hECW hE => ?_⟩
  obtain ⟨hL119, hε1_max, hst3_max, hsumA_max, hη_max, hstU2_max, hsumB_max⟩ := hL₀ L hL
  have hL1 : 1 ≤ L := by omega
  have hvar_nn : 0 ≤ errVarsigma L ρ₀ := by
    have := rL_pos hL1; have := dL_pos hL1; unfold errVarsigma; positivity
  have hrd_nn : 0 ≤ rL L + dL L := by have := rL_pos hL1; have := dL_pos hL1; positivity
  have hε_le : (E.C_W / δ) * (A_S * errVarsigma L ρ₀) ≤ εMax L :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hECW hδ0.le) (by positivity)
  have hε'_le : E.C_W * (1 + δ⁻¹) * (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) ≤ ε'Max L := by
    have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
    have := sobCutConst_pos; have := C_E_pos; have := pi_pos
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hECW (by positivity)) (by positivity)
  have hη_le : (E.C_W / δ) * (A_S * (rL L + dL L)) ≤ ηMax L :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hECW hδ0.le) (by positivity)
  have hη'_le : E.C_W * (1 + δ⁻¹) * (A_S * errVarsigma L ρ₀) ≤ η'Max L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hECW (by positivity)) (by positivity)
  have h1sub_nn : 0 ≤ 1 - dL L / rL L := (one_sub_dL_div_rL_pos hL119).le
  have h1add_nn : 0 ≤ 1 + dL L / rL L := by have := dL_pos hL1; have := rL_pos hL1; positivity
  -- Direction 1: lower bound on `hInf`.
  have hstepA1 := hInner_le_hInf_add hL119 (hn := hn) E hδ0 hδ1 hE (hε_le.trans hε1_max)
    (hst3_max.trans (mul_le_mul_of_nonneg_right (by linarith) h1sub_nn))
  have hstepA2 := hTorus_le_hInner_add hL119 (hn := hn) E hδ0 hδ1 hE
  have hdir1 : ((1 - δ) / (1 + δ)) * hTorusGroundEnergy L (hn := hn) E - δ ≤
      hInfGroundEnergy (hn := hn) E := by
    have h1p_pos : 0 < 1 + δ := by linarith
    have hfrac_le : (1 - δ) / (1 + δ) ≤ 1 := (div_le_one h1p_pos).2 (by linarith)
    have hfrac_nn : 0 ≤ (1 - δ) / (1 + δ) := div_nonneg (by linarith) h1p_pos.le
    have hmul := mul_le_mul_of_nonneg_left hstepA2 hfrac_nn
    have hsimp : ((1 - δ) / (1 + δ)) * ((1 + δ) * hInnerGroundEnergy hL1 (hn := hn) E) =
        (1 - δ) * hInnerGroundEnergy hL1 (hn := hn) E := by
      field_simp [h1p_pos.ne']
    have hpi_eq : (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * errVarsigma L ρ₀) =
        (π / 2) * ((E.C_W / δ) * (A_S * errVarsigma L ρ₀)) := by
      dsimp only [A_S]; ring
    rw [mul_add, hsimp] at hmul
    rw [hpi_eq] at hstepA1
    have hε'_nn : 0 ≤ E.C_W * (1 + δ⁻¹) * (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) := by
      have := E.C_W_nonneg; have := sobolevWeightSum_pos (by linarith : 0 < n_e + 2)
      have := sobCutConst_pos; have := C_E_pos; have := pi_pos; positivity
    have hterm1 : ((1 - δ) / (1 + δ)) * (E.C_W * (1 + δ⁻¹) *
        (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L))) ≤ ε'Max L :=
      (mul_le_of_le_one_left hε'_nn hfrac_le).trans hε'_le
    have hterm2 : (π / 2) * ((E.C_W / δ) * (A_S * errVarsigma L ρ₀)) ≤ (π / 2) * εMax L :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    linarith
  -- Direction 2: upper bound on `hInf`.
  have hstepB1 := hInner_le_hTorus_add hL119 (hn := hn) E hδ0 hδ1 hE (hη_le.trans hη_max)
  have hstepB2 := hInf_le_hInner_add hL119 (hn := hn) E hδ0 hδ1 hE
    ((mul_le_mul_of_nonneg_right (by linarith) h1add_nn).trans hstU2_max)
  have hdir2 : hInfGroundEnergy (hn := hn) E ≤
      ((1 + δ) / (1 - δ)) * hTorusGroundEnergy L (hn := hn) E + δ := by
    have h1m_pos : 0 < 1 - δ := by linarith
    have hfrac_le : (1 + δ) / (1 - δ) ≤ 3 := (div_le_iff₀ h1m_pos).2 (by linarith)
    have hfrac_nn : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) h1m_pos.le
    have hmul := mul_le_mul_of_nonneg_left hstepB1 hfrac_nn
    have hsimp : ((1 + δ) / (1 - δ)) * ((1 - δ) * hInnerGroundEnergy hL1 (hn := hn) E) =
        (1 + δ) * hInnerGroundEnergy hL1 (hn := hn) E := by
      field_simp [h1m_pos.ne']
    have hpi1 : (E.C_W / δ) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) =
        (π / 2) * ((E.C_W / δ) * (A_S * (rL L + dL L))) := by
      dsimp only [A_S]; ring
    have hpi2 : E.C_W * (1 + δ⁻¹) * (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * errVarsigma L ρ₀) =
        (π / 2) * (E.C_W * (1 + δ⁻¹) * (A_S * errVarsigma L ρ₀)) := by
      dsimp only [A_S]; ring
    rw [hsimp, mul_add] at hmul
    rw [hpi1] at hmul
    rw [hpi2] at hstepB2
    have h1_nn : 0 ≤ (π / 2) * ((E.C_W / δ) * (A_S * (rL L + dL L))) := by
      have := E.C_W_nonneg; positivity
    have hterm1 : ((1 + δ) / (1 - δ)) * ((π / 2) * ((E.C_W / δ) * (A_S * (rL L + dL L)))) ≤
        3 * ((π / 2) * ηMax L) :=
      (mul_le_mul_of_nonneg_right hfrac_le h1_nn).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le (by positivity)) (by norm_num))
    have hterm2 : (π / 2) * (E.C_W * (1 + δ⁻¹) * (A_S * errVarsigma L ρ₀)) ≤ (π / 2) * η'Max L :=
      mul_le_mul_of_nonneg_left hη'_le (by positivity)
    linarith
  exact ⟨hdir1, hdir2⟩

/-- **Paper I, Theorem 5.1(a)** (`thm:periodization`, quantitative form):
for every `δ ∈ (0, 1/2]`, `n_e > 0`, and `C_W ≥ 0`, there is `L₀(δ, n_e, C_W)` such that
`inf σ(h^∞) ≥ ((1 - δ) / (1 + δ)) inf σ(h^L) - δ` for all `L ≥ L₀` and every nontrivial
`ElectronCoupling n_e K` with constant `≤ C_W`. -/
theorem paperI_theorem_5_1_a {δ n_e C_W : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hn : 0 < n_e) (hCW : 0 ≤ C_W) :
    ∃ L₀ : ℕ, 119 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (E : ElectronCoupling n_e K), E.C_W ≤ C_W → (∃ u : E.dom, u.1 ≠ 0) →
        ((1 - δ) / (1 + δ)) * hTorusGroundEnergy L (hn := hn) E - δ ≤
          hInfGroundEnergy (hn := hn) E := by
  obtain ⟨L₀, hL₀_119, hL₀⟩ := paperI_theorem_5_1_two_sided.{u} hδ0 hδ2 hn hCW
  exact ⟨L₀, hL₀_119, fun L hL K _ _ _ E hECW hE => (hL₀ L hL E hECW hE).1⟩

/-- **Paper I, Theorem 5.1(a) — Limit / `limsup` Form**:
under `(W±)`, `hTorusGroundEnergy L E → hInfGroundEnergy E` as `L → ∞` (in particular
`limsup_L hTorusGroundEnergy L E ≤ hInfGroundEnergy E`). -/
theorem tendsto_hTorusGroundEnergy {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    (hE : ∃ u : E.dom, u.1 ≠ 0) :
    Tendsto (fun L : ℕ => hTorusGroundEnergy L (hn := hn) E) atTop
      (𝓝 (hInfGroundEnergy (hn := hn) E)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := hInfGroundEnergy (hn := hn) E + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [hInfGroundEnergy_nonneg (hn := hn) E]
  set δ : ℝ := min (1 / 2) (ε / (10 * M))
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδM : δ * (10 * M) ≤ ε := by
    have h1 : δ ≤ ε / (10 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 10 * M)
    rwa [div_mul_cancel₀ _ (by positivity : (10 : ℝ) * M ≠ 0)] at this
  obtain ⟨L₀, _, hL₀⟩ := paperI_theorem_5_1_two_sided.{u} hδ0 hδ2 hn E.C_W_nonneg
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hlo, hhi⟩ := hL₀ L hL E le_rfl hE
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  have hT_nn : 0 ≤ hTorusGroundEnergy L (hn := hn) E := hTorusGroundEnergy_nonneg L E
  have hI_nn : 0 ≤ hInfGroundEnergy (hn := hn) E := hInfGroundEnergy_nonneg E
  -- From `((1 - δ)/(1 + δ)) T - δ ≤ I`, get `T - I ≤ (2δ/(1-δ)) (I + δ) + δ ≤ 10 M δ ≤ ε`.
  have hT_le : hTorusGroundEnergy L (hn := hn) E ≤
      ((1 + δ) / (1 - δ)) * (hInfGroundEnergy (hn := hn) E + δ) := by
    have h1 : ((1 - δ) / (1 + δ)) * hTorusGroundEnergy L (hn := hn) E ≤
        hInfGroundEnergy (hn := hn) E + δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg h1p.le h1m.le)
    have hcancel : ((1 + δ) / (1 - δ)) * (((1 - δ) / (1 + δ)) * hTorusGroundEnergy L (hn := hn) E) =
        hTorusGroundEnergy L (hn := hn) E := by
      field_simp [h1m.ne', h1p.ne']
    rwa [hcancel] at hmul
  have hT_sub_I : hTorusGroundEnergy L (hn := hn) E - hInfGroundEnergy (hn := hn) E < ε := by
    have hdiff : ((1 + δ) / (1 - δ)) * (hInfGroundEnergy (hn := hn) E + δ) -
        hInfGroundEnergy (hn := hn) E =
        (2 * δ / (1 - δ)) * hInfGroundEnergy (hn := hn) E + ((1 + δ) / (1 - δ)) * δ := by
      field_simp [h1m.ne']; ring
    have h2div : 2 * δ / (1 - δ) ≤ 4 * δ := (div_le_iff₀ h1m).2 (by nlinarith)
    have h1div : (1 + δ) / (1 - δ) ≤ 3 := (div_le_iff₀ h1m).2 (by linarith)
    have hle : hTorusGroundEnergy L (hn := hn) E - hInfGroundEnergy (hn := hn) E ≤
        4 * δ * hInfGroundEnergy (hn := hn) E + 3 * δ := by
      have h1 := mul_le_mul_of_nonneg_right h2div hI_nn
      have h2 := mul_le_mul_of_nonneg_right h1div hδ0.le
      linarith
    have hlt : 4 * δ * hInfGroundEnergy (hn := hn) E + 3 * δ < 10 * M * δ := by
      dsimp only [M]; nlinarith
    linarith
  -- From `I ≤ ((1 + δ)/(1 - δ)) T + δ`, get `I - T ≤ (2δ/(1+δ)) I + δ ≤ 3 M δ < ε`.
  have hI_sub_T : hInfGroundEnergy (hn := hn) E - hTorusGroundEnergy L (hn := hn) E < ε := by
    have h1 : hInfGroundEnergy (hn := hn) E - δ ≤
        ((1 + δ) / (1 - δ)) * hTorusGroundEnergy L (hn := hn) E := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg h1m.le h1p.le)
    have hcancel : ((1 - δ) / (1 + δ)) * (((1 + δ) / (1 - δ)) * hTorusGroundEnergy L (hn := hn) E) =
        hTorusGroundEnergy L (hn := hn) E := by
      field_simp [h1m.ne', h1p.ne']
    rw [hcancel] at hmul
    have hdiff : hInfGroundEnergy (hn := hn) E - ((1 - δ) / (1 + δ)) * (hInfGroundEnergy (hn := hn) E - δ) =
        (2 * δ / (1 + δ)) * hInfGroundEnergy (hn := hn) E + ((1 - δ) / (1 + δ)) * δ := by
      field_simp [h1p.ne']; ring
    have h2div : 2 * δ / (1 + δ) ≤ 2 * δ := (div_le_iff₀ h1p).2 (by nlinarith)
    have h1div : (1 - δ) / (1 + δ) ≤ 1 := (div_le_one h1p).2 (by linarith)
    have hle : hInfGroundEnergy (hn := hn) E - hTorusGroundEnergy L (hn := hn) E ≤
        2 * δ * hInfGroundEnergy (hn := hn) E + δ := by
      have h1 := mul_le_mul_of_nonneg_right h2div hI_nn
      have h2 := mul_le_mul_of_nonneg_right h1div hδ0.le
      linarith
    have hlt : 2 * δ * hInfGroundEnergy (hn := hn) E + δ < 10 * M * δ := by
      dsimp only [M]; nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, hT_sub_I⟩

theorem paperI_theorem_5_1_a_limsup {hn : 0 < n_e} (E : ElectronCoupling n_e K)
    (hE : ∃ u : E.dom, u.1 ≠ 0) :
    Filter.limsup (fun L : ℕ => hTorusGroundEnergy L (hn := hn) E) atTop ≤
      hInfGroundEnergy (hn := hn) E :=
  (tendsto_hTorusGroundEnergy E hE).limsup_eq.le

end PeriodizationPrinciple

/-! ### Section 3: Unitary Identification `BallPhotonSpace ≃ₗᵢ[ℂ] BallFieldSpace` and `QSpaceForm` Bridge -/

section BallPhotonFieldBridge

/-- Extending `f ∈ BallPhotonSpace = L²(B_π; ℂ³)` by zero outside `BallRegion` yields a
function in `L²(ℝ³; ℂ³)`. -/
private lemma memLp_extendBall (f : BallPhotonSpace) :
    MemLp (BallRegion.indicator (f : Vec3 → Vec3C)) 2 (volume : Measure Vec3) :=
  (memLp_indicator_iff_restrict measurableSet_ballRegion.nullMeasurableSet).2 (Lp.memLp f)

/-- Restricting `g ∈ BallFieldSpace` to `BallRegion` yields a function in `BallPhotonSpace`. -/
private lemma memLp_restrictBall (g : BallFieldSpace) :
    MemLp (g.1 : Vec3 → Vec3C) 2 ballMeasure :=
  (Lp.memLp g.1).restrict BallRegion

private def ballPhotonToFieldFun (f : BallPhotonSpace) : BallFieldSpace :=
  ⟨(memLp_extendBall f).toLp _, by
    change ∀ᵐ k : Vec3 ∂volume, Real.pi ≤ ‖k‖ →
      ((memLp_extendBall f).toLp _ : Vec3 → Vec3C) k = 0
    filter_upwards [(memLp_extendBall f).coeFn_toLp] with k hk hge
    rw [hk, Set.indicator_of_notMem (by simp [BallRegion, Metric.mem_ball, not_lt.2 hge])]⟩

private def ballFieldToPhotonFun (g : BallFieldSpace) : BallPhotonSpace :=
  (memLp_restrictBall g).toLp _

private lemma ballPhotonToFieldFun_coeFn_ae (f : BallPhotonSpace) :
    ((ballPhotonToFieldFun f).1 : Vec3 → Vec3C) =ᵐ[volume]
      BallRegion.indicator (f : Vec3 → Vec3C) :=
  (memLp_extendBall f).coeFn_toLp

private lemma ballFieldToPhotonFun_coeFn_ae (g : BallFieldSpace) :
    (ballFieldToPhotonFun g : Vec3 → Vec3C) =ᵐ[ballMeasure] (g.1 : Vec3 → Vec3C) :=
  (memLp_restrictBall g).coeFn_toLp

/-- Canonical unitary isomorphism `BallPhotonSpace ≃ₗᵢ[ℂ] BallFieldSpace` between
`L²(B_π; ℂ³)` (with restricted Lebesgue measure) and `{g ∈ L²(ℝ³; ℂ³) | g = 0 a.e. on |k| ≥ π}`. -/
def ballPhotonToFieldEquiv : BallPhotonSpace ≃ₗᵢ[ℂ] BallFieldSpace where
  toFun := ballPhotonToFieldFun
  invFun := ballFieldToPhotonFun
  map_add' f₁ f₂ := by
    apply Subtype.ext; apply Lp.ext
    have hadd_b : ((f₁ + f₂ : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion]
        fun k => (f₁ : Vec3 → Vec3C) k + (f₂ : Vec3 → Vec3C) k := Lp.coeFn_add f₁ f₂
    have hadd_ind : BallRegion.indicator ((f₁ + f₂ : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume]
        fun k => BallRegion.indicator (f₁ : Vec3 → Vec3C) k +
          BallRegion.indicator (f₂ : Vec3 → Vec3C) k := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at hadd_b
      filter_upwards [hadd_b] with k hk
      by_cases hm : k ∈ BallRegion
      · simp only [Set.indicator_of_mem hm]; exact hk hm
      · simp [Set.indicator_of_notMem hm]
    filter_upwards [ballPhotonToFieldFun_coeFn_ae (f₁ + f₂),
      Lp.coeFn_add (ballPhotonToFieldFun f₁).1 (ballPhotonToFieldFun f₂).1,
      ballPhotonToFieldFun_coeFn_ae f₁, ballPhotonToFieldFun_coeFn_ae f₂, hadd_ind] with k h1 h2 h3 h4 h5
    change ((ballPhotonToFieldFun (f₁ + f₂)).1 : Vec3 → Vec3C) k =
      ((ballPhotonToFieldFun f₁).1 + (ballPhotonToFieldFun f₂).1 : Lp Vec3C 2 volume) k
    rw [h1, h5, h2, Pi.add_apply, h3, h4]
  map_smul' c f := by
    apply Subtype.ext; apply Lp.ext
    have hsm_b : ((c • f : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion]
        fun k => c • (f : Vec3 → Vec3C) k := Lp.coeFn_smul c f
    have hsm_ind : BallRegion.indicator ((c • f : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume]
        fun k => c • BallRegion.indicator (f : Vec3 → Vec3C) k := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at hsm_b
      filter_upwards [hsm_b] with k hk
      by_cases hm : k ∈ BallRegion
      · simp only [Set.indicator_of_mem hm]; exact hk hm
      · simp [Set.indicator_of_notMem hm]
    filter_upwards [ballPhotonToFieldFun_coeFn_ae (c • f),
      Lp.coeFn_smul c (ballPhotonToFieldFun f).1,
      ballPhotonToFieldFun_coeFn_ae f, hsm_ind] with k h1 h2 h3 h4
    change ((ballPhotonToFieldFun (c • f)).1 : Vec3 → Vec3C) k =
      (c • (ballPhotonToFieldFun f).1 : Lp Vec3C 2 volume) k
    rw [h1, h4, h2, Pi.smul_apply, h3]
  left_inv f := by
    apply Lp.ext
    have h1 := ballFieldToPhotonFun_coeFn_ae (ballPhotonToFieldFun f)
    have h2 : ((ballPhotonToFieldFun f).1 : Vec3 → Vec3C) =ᵐ[ballMeasure]
        BallRegion.indicator (f : Vec3 → Vec3C) :=
      ae_restrict_of_ae (ballPhotonToFieldFun_coeFn_ae f)
    filter_upwards [h1, h2, self_mem_ae_restrict measurableSet_ballRegion] with k hk1 hk2 hm
    rw [hk1, hk2, Set.indicator_of_mem hm]
  right_inv g := by
    apply Subtype.ext; apply Lp.ext
    have h1 := ballPhotonToFieldFun_coeFn_ae (ballFieldToPhotonFun g)
    have h2 : (ballFieldToPhotonFun g : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion] (g.1 : Vec3 → Vec3C) :=
      ballFieldToPhotonFun_coeFn_ae g
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at h2
    filter_upwards [h1, h2, g.2] with k hk1 hk2 hg0
    rw [hk1]
    by_cases hm : k ∈ BallRegion
    · rw [Set.indicator_of_mem hm]; exact hk2 hm
    · rw [Set.indicator_of_notMem hm]
      have hge : Real.pi ≤ ‖k‖ := by simpa [BallRegion, Metric.mem_ball, not_lt] using hm
      exact (hg0 hge).symm
  norm_map' f := by
    change ‖(ballPhotonToFieldFun f).1‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (ballPhotonToFieldFun_coeFn_ae f),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ballRegion.nullMeasurableSet]

lemma ballPhotonToFieldEquiv_coeFn_ae (f : BallPhotonSpace) :
    ((ballPhotonToFieldEquiv f).1 : Vec3 → Vec3C) =ᵐ[volume]
      BallRegion.indicator (f : Vec3 → Vec3C) :=
  ballPhotonToFieldFun_coeFn_ae f

lemma ballPhotonToFieldEquiv_symm_coeFn_ae (g : BallFieldSpace) :
    (ballPhotonToFieldEquiv.symm g : Vec3 → Vec3C) =ᵐ[ballMeasure] (g.1 : Vec3 → Vec3C) :=
  ballFieldToPhotonFun_coeFn_ae g

/-- `ballPhotonToFieldEquiv` intertwines `ballConj` and `ballFieldConj`. -/
theorem ballPhotonToFieldEquiv_conj (f : BallPhotonSpace) :
    ballFieldConj.toEquiv (ballPhotonToFieldEquiv f) =
      ballPhotonToFieldEquiv (ballConj.toEquiv f) := by
  apply Subtype.ext; apply Lp.ext
  have hmp_neg : MeasurePreserving (fun k : Vec3 => -k) (volume : Measure Vec3) volume :=
    (LinearIsometryEquiv.neg ℝ (E := Vec3)).measurePreserving
  have h1 := ballFieldConj_coeFn_ae (ballPhotonToFieldEquiv f)
  have h2 := hmp_neg.quasiMeasurePreserving.ae (ballPhotonToFieldEquiv_coeFn_ae f)
  have h3 := ballPhotonToFieldEquiv_coeFn_ae (ballConj.toEquiv f)
  have h4 : ((ballConj.toEquiv f : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion]
      fun k => ballConjVec3C ((f : Vec3 → Vec3C) (-k)) := ballConj_coeFn f
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at h4
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  rw [hk1, hk2, hk3]
  by_cases hm : k ∈ BallRegion
  · have hnegm : -k ∈ BallRegion := by simpa [BallRegion, Metric.mem_ball] using hm
    rw [Set.indicator_of_mem hnegm, Set.indicator_of_mem hm, hk4 hm]
    ext j; rfl
  · have hnegm : -k ∉ BallRegion := by simpa [BallRegion, Metric.mem_ball] using hm
    rw [Set.indicator_of_notMem hnegm, Set.indicator_of_notMem hm, map_zero]

/-- `ballPhotonToFieldEquiv` intertwines `ballOmegaCLM` and `bandFreqCLM`. -/
theorem ballPhotonToFieldEquiv_omegaCLM (f : BallPhotonSpace) :
    bandFreqCLM (ballPhotonToFieldEquiv f) = ballPhotonToFieldEquiv (ballOmegaCLM f) := by
  apply Subtype.ext; apply Lp.ext
  have h1 := bandFreqOp_coeFn_ae ⟨ballPhotonToFieldEquiv f, bandFreqOp_mem_domain _⟩
  have h2 := ballPhotonToFieldEquiv_coeFn_ae f
  have h3 := ballPhotonToFieldEquiv_coeFn_ae (ballOmegaCLM f)
  have h4 : ((ballOmegaCLM f : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion]
      fun k => ((‖k‖ : ℝ) : ℂ) • (f : Vec3 → Vec3C) k := ballOmegaCLM_coeFn f
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at h4
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  change ((bandFreqOp.toPMap ⟨ballPhotonToFieldEquiv f, bandFreqOp_mem_domain _⟩).1 : Vec3 → Vec3C) k = _
  rw [hk1, hk2, hk3]
  by_cases hm : k ∈ BallRegion
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hk4 hm]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, smul_zero]

/-- `ballPhotonToFieldEquiv` conjugates `ballOmegaOp` into `bandFreqOp`. -/
theorem ballPhotonToFieldEquiv_omegaOp :
    SelfAdjointOperator.conjUnitary ballPhotonToFieldEquiv ballOmegaOp = bandFreqOp := by
  rw [bandFreqOp_eq_ofCLM]
  ext1
  refine LinearPMap.ext ?_ ?_
  · change Submodule.map ballPhotonToFieldEquiv.toLinearMap ⊤ = ⊤
    rw [eq_top_iff]; intro g _
    exact Submodule.mem_map.2 ⟨ballPhotonToFieldEquiv.symm g, trivial, ballPhotonToFieldEquiv.apply_symm_apply g⟩
  · intro g hg1 hg2
    have hca := conjUnitary_apply ballPhotonToFieldEquiv ballOmegaOp.toPMap
      ⟨ballPhotonToFieldEquiv.symm g, Submodule.mem_top⟩
    have harg : (⟨ballPhotonToFieldEquiv (ballPhotonToFieldEquiv.symm g),
        conjUnitary_mem ballPhotonToFieldEquiv ballOmegaOp.toPMap Submodule.mem_top⟩ :
        (LinearPMap.conjUnitary ballPhotonToFieldEquiv ballOmegaOp.toPMap).domain) = ⟨g, hg1⟩ :=
      Subtype.ext (ballPhotonToFieldEquiv.apply_symm_apply g)
    change (LinearPMap.conjUnitary ballPhotonToFieldEquiv ballOmegaOp.toPMap) ⟨g, hg1⟩ = bandFreqCLM g
    rw [← harg, hca]
    change ballPhotonToFieldEquiv (ballOmegaCLM (ballPhotonToFieldEquiv.symm g)) = bandFreqCLM g
    rw [← ballPhotonToFieldEquiv_omegaCLM, ballPhotonToFieldEquiv.apply_symm_apply]

/-- `ballPhotonToFieldEquiv` maps `contFieldVec x i` to `ballFormVec x i`. -/
theorem ballPhotonToFieldEquiv_contFieldVec (x : Vec3) (i : Fin 3) :
    ballPhotonToFieldEquiv (contFieldVec x i) = ballFormVec x i := by
  apply Subtype.ext; apply Lp.ext
  have h1 := ballPhotonToFieldEquiv_coeFn_ae (contFieldVec x i)
  have h2 : ((contDerivVec (by simp [multiDeg] : multiDeg 0 ≤ 2) x i : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[volume.restrict BallRegion]
      fun k => WithLp.toLp 2 fun j => derivFormFactor 0 x k i j :=
    contDerivVec_coeFn (by simp [multiDeg] : multiDeg 0 ≤ 2) x i
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ballRegion] at h2
  have h3 := ballFormVec_coeFn_ae x i
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  rw [hk1]
  ext j
  rw [hk3 j]
  by_cases hm : k ∈ BallRegion
  · rw [Set.indicator_of_mem hm]
    have h2' := congrFun (congrArg WithLp.ofLp (hk2 hm)) j
    exact h2'
  · rw [Set.indicator_of_notMem hm]
    have hge : Real.pi ≤ ‖k‖ := by simpa [BallRegion, Metric.mem_ball, not_lt] using hm
    simp [derivFormFactor, hge]

/-- Exact `Lp` identification of `contSmoothField` pushed forward along `ballPhotonToFieldEquiv`
with `QSpaceForm.bandContField`. -/
theorem contSmoothField_mapUnitary_fieldLp_eq_bandContField
    {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) (n_e : ℝ) (hn : 0 < n_e) :
    ((contSmoothField n_e hn).mapUnitary ballPhotonToFieldEquiv ballPhotonToFieldEquiv_conj).fieldLp b =
      bandContField b n_e hn := by
  let F := (contSmoothField n_e hn).mapUnitary ballPhotonToFieldEquiv ballPhotonToFieldEquiv_conj
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (closedCenteredCube n_e)
  have : Countable D := hD_count.to_subtype
  have hD_ae : ∀ d : D, ∀ᵐ q : QSpace ι ∂qMeasure ι,
      (F.fieldLp b : QSpace ι → FieldContSpace n_e) q d.1 =
        (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q d.1 := by
    intro d
    have hcomp : ∀ i : Fin 3, ∀ᵐ q : QSpace ι ∂qMeasure ι,
        (F.fieldLp b : QSpace ι → FieldContSpace n_e) q d.1 i =
          (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q d.1 i := fun i => by
      have hvec : F.vec d.1.1 i = ballFormVec d.1.1 i :=
        ballPhotonToFieldEquiv_contFieldVec d.1.1 i
      filter_upwards [F.fieldLp_eval_ae b d.1 i, bandContField_eval_ae b hb n_e hn d.1 i] with q h1 h2
      have h1' : ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q d.1) i =
          ((qField b (F.vec d.1.1 i) : QSpace ι → ℂ) q).re := h1
      rw [hvec] at h1'
      have hre := congrArg Complex.re h2
      simp only [Complex.ofReal_re] at hre
      exact h1'.trans hre.symm
    filter_upwards [ae_all_iff.2 hcomp] with q hq
    ext i; exact hq i
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hD_ae] with q hq
  refine ContinuousMap.ext fun x => ?_
  have hcl : IsClosed {y : closedCenteredCube n_e |
      (F.fieldLp b : QSpace ι → FieldContSpace n_e) q y =
        (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q y} :=
    isClosed_eq ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q).continuous
      ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q).continuous
  have hsub : D ⊆ {y : closedCenteredCube n_e |
      (F.fieldLp b : QSpace ι → FieldContSpace n_e) q y =
        (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q y} :=
    fun y hy => hq ⟨y, hy⟩
  have huniv := Set.eq_univ_of_subset (hcl.closure_subset_iff.2 hsub) hD_dense.closure_eq
  have hmem : x ∈ {y : closedCenteredCube n_e |
      (F.fieldLp b : QSpace ι → FieldContSpace n_e) q y =
        (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q y} := by
    rw [huniv]; trivial
  exact hmem

private lemma dGammaTensorForm_congr_basis_op {ℌ ι : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ)
    {b₁ b₂ : HilbertBasis ι ℂ ℌ} (hb_eq : b₁ = b₂)
    (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    {T₁ T₂ : SelfAdjointOperator ℌ} (hT_eq : T₁ = T₂)
    (hT₁ : T₁.toPMap.IsSemiboundedBelow 0) (hT₂ : T₂.toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι)) :
    dGammaTensorForm J b₁ hb₁ T₁ hT₁ Ψ = dGammaTensorForm J b₂ hb₂ T₂ hT₂ Ψ := by
  subst hb_eq; subst hT_eq; rfl

/-- `hInfGroundEnergyExt` expressed directly on `BallFieldSpace` with `bandFreqOp` and
`bandContField` (bridge to `QSpaceForm.paperI_lemma_8_1_qform_of_box_bound_add`). -/
theorem hInfGroundEnergyExt_eq_ballField {n_e : ℝ} {hn : 0 < n_e}
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ElectronCoupling n_e K)
    {ι : Type*} (b : HilbertBasis ι ℂ BallFieldSpace)
    (hb : ∀ m : ι, ballFieldConj.IsReal (b m)) :
    hInfGroundEnergyExt (hn := hn) E =
      ⨅ (Φ : Lp (FormH E) 2 (qMeasure ι)) (_ : ‖(formToHilbert E).compLp Φ‖ = 1),
        (dGammaTensorForm ballFieldConj b hb bandFreqOp bandFreqOp_isSemiboundedBelow_zero
            ((formToHilbert E).compLp Φ) +
          ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
            ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι) := by
  let b₀ : HilbertBasis ι ℂ BallPhotonSpace := hilbertBasisMap b ballPhotonToFieldEquiv.symm
  have hb₀ : ∀ m, ballConj.toEquiv (b₀ m) = b₀ m := fun m => by
    rw [hilbertBasisMap_apply]
    apply ballPhotonToFieldEquiv.injective
    rw [← ballPhotonToFieldEquiv_conj, ballPhotonToFieldEquiv.apply_symm_apply, hb m]
  have hb_eq : hilbertBasisMap b₀ ballPhotonToFieldEquiv = b := by
    rcases b with ⟨r⟩
    dsimp only [b₀, hilbertBasisMap]
    congr 1
    exact LinearIsometryEquiv.ext fun v => by
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
        LinearIsometryEquiv.apply_symm_apply]
  have hunit := couplingGroundEnergyExt_mapUnitary ballConj ballFieldConj
    ballPhotonToFieldEquiv ballPhotonToFieldEquiv_conj b₀ hb₀
    ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero
    (by rw [ballPhotonToFieldEquiv_omegaOp]; exact bandFreqOp_isSemiboundedBelow_zero)
    (contSmoothField n_e hn) E
  rw [hInfGroundEnergyExt_eq E b₀ hb₀, ← hunit]
  unfold couplingGroundEnergyExt couplingTotalEnergy
  refine iInf_congr fun Φ => iInf_congr fun _ => ?_
  rw [dGammaTensorForm_congr_basis_op ballFieldConj hb_eq _ hb ballPhotonToFieldEquiv_omegaOp _ _ _,
    hb_eq, contSmoothField_mapUnitary_fieldLp_eq_bandContField b hb n_e hn]

end BallPhotonFieldBridge

/-! ### Section 4: Paper I, Theorem 5.1(b) — Uniform Periodization of `E_field^{ℝ³}(ρ)` -/

section FieldEnergyPeriodization

/-! #### 4.1 Scalar Potential Coupling `rhoCoupling` on `K = ℂ` -/

/-- Nonnegative multiplication quadratic form `u ↦ w * ‖u‖²` on `ℂ` with domain `⊤`. -/
def scalarPotentialForm (w : ℝ) (hw : 0 ≤ w) : SemiboundedForm ℂ where
  domain := ⊤
  toSesq :=
    { toFun := fun u =>
        { toFun := fun v => (w : ℂ) * starRingEnd ℂ u.1 * v.1
          map_add' := fun v₁ v₂ => by
            change (w : ℂ) * starRingEnd ℂ u.1 * (v₁.1 + v₂.1) = _
            ring
          map_smul' := fun c v => by
            change (w : ℂ) * starRingEnd ℂ u.1 * (c * v.1) = c * ((w : ℂ) * starRingEnd ℂ u.1 * v.1)
            ring }
      map_add' := fun u₁ u₂ => by
        ext v
        change (w : ℂ) * starRingEnd ℂ (u₁.1 + u₂.1) * v.1 =
          (w : ℂ) * starRingEnd ℂ u₁.1 * v.1 + (w : ℂ) * starRingEnd ℂ u₂.1 * v.1
        rw [map_add]; ring
      map_smul' := fun c u => by
        ext v
        change (w : ℂ) * starRingEnd ℂ (c * u.1) * v.1 =
          starRingEnd ℂ c * ((w : ℂ) * starRingEnd ℂ u.1 * v.1)
        rw [map_mul]; ring }
  isHermitian := fun u v => by
    change starRingEnd ℂ ((w : ℂ) * starRingEnd ℂ u.1 * v.1) = (w : ℂ) * starRingEnd ℂ v.1 * u.1
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  bddBelow := ⟨0, fun u => by
    rw [zero_mul]
    change 0 ≤ ((w : ℂ) * starRingEnd ℂ u.1 * u.1).re
    have hmul : starRingEnd ℂ u.1 * u.1 = ((‖u.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hw (sq_nonneg _)⟩

lemma scalarPotentialForm_eval (w : ℝ) (hw : 0 ≤ w) (u : (scalarPotentialForm w hw).domain) :
    (scalarPotentialForm w hw).eval u = w * ‖u.1‖ ^ 2 := by
  change ((w : ℂ) * starRingEnd ℂ u.1 * u.1).re = w * ‖u.1‖ ^ 2
  have hmul : starRingEnd ℂ u.1 * u.1 = ((‖u.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma scalarPotentialForm_zero_isClosed : (scalarPotentialForm 0 le_rfl).IsClosed := by
  have hγ : (scalarPotentialForm 0 le_rfl).IsCoerciveShift 1 := fun u => by
    rw [scalarPotentialForm_eval, zero_mul, zero_add, one_mul]
  refine ⟨1, hγ, ?_⟩
  let e : SemiboundedForm.FormSpace (scalarPotentialForm 0 le_rfl) 1 hγ ≃ₗᵢ[ℂ] ℂ :=
    { toFun := fun u => u.val.1
      invFun := fun z => ⟨⟨z, Submodule.mem_top⟩⟩
      left_inv := fun u => by cases u with | mk v => cases v; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun u => by
        change ‖u.val.1‖ = ‖u‖
        have hsq : ‖u‖ ^ 2 = ‖u.val.1‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, scalarPotentialForm_eval]
          ring
        nlinarith [norm_nonneg u, norm_nonneg u.val.1] }
  exact Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hc : CauchySeq (fun n => e (u n)) :=
      e.toLinearIsometry.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨e.symm x, ?_⟩
    simpa [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.tendsto x |>.comp hx

/-- Zero-extended field `aExt n_e hn a : Vec3 → Vec3` agreeing with `a` on `closedCenteredCube n_e`
and vanishing outside. -/
def aExt (n_e : ℝ) (hn : 0 < n_e) (a : FieldContSpace n_e) (x : Vec3) : Vec3 :=
  Set.indicator (closedCenteredCube n_e) (fun y => a (clampCube n_e hn y)) x

lemma aExt_of_mem {n_e : ℝ} (hn : 0 < n_e) (a : FieldContSpace n_e)
    {x : Vec3} (hx : x ∈ closedCenteredCube n_e) :
    aExt n_e hn a x = a ⟨x, hx⟩ := by
  unfold aExt
  rw [Set.indicator_of_mem hx, clampCube_of_mem hn hx]

lemma aExt_of_notMem {n_e : ℝ} (hn : 0 < n_e) (a : FieldContSpace n_e)
    {x : Vec3} (hx : x ∉ closedCenteredCube n_e) :
    aExt n_e hn a x = 0 :=
  Set.indicator_of_notMem hx _

lemma norm_aExt_le {n_e : ℝ} (hn : 0 < n_e) (a : FieldContSpace n_e) (x : Vec3) :
    ‖aExt n_e hn a x‖ ≤ ‖a‖ := by
  by_cases hx : x ∈ closedCenteredCube n_e
  · rw [aExt_of_mem hn a hx]
    exact ContinuousMap.norm_coe_le_norm a ⟨x, hx⟩
  · rw [aExt_of_notMem hn a hx, norm_zero]
    exact norm_nonneg a

lemma aExt_add {n_e : ℝ} (hn : 0 < n_e) (a b : FieldContSpace n_e) (x : Vec3) :
    aExt n_e hn (a + b) x = aExt n_e hn a x + aExt n_e hn b x := by
  by_cases hx : x ∈ closedCenteredCube n_e
  · simp only [aExt_of_mem hn _ hx, ContinuousMap.add_apply]
  · simp only [aExt_of_notMem hn _ hx, add_zero]

lemma aExt_sub {n_e : ℝ} (hn : 0 < n_e) (a b : FieldContSpace n_e) (x : Vec3) :
    aExt n_e hn (a - b) x = aExt n_e hn a x - aExt n_e hn b x := by
  by_cases hx : x ∈ closedCenteredCube n_e
  · simp only [aExt_of_mem hn _ hx, ContinuousMap.sub_apply]
  · simp only [aExt_of_notMem hn _ hx, sub_zero]

lemma aExt_zero {n_e : ℝ} (hn : 0 < n_e) (x : Vec3) :
    aExt n_e hn 0 x = 0 := by
  by_cases hx : x ∈ closedCenteredCube n_e
  · simp only [aExt_of_mem hn _ hx, ContinuousMap.zero_apply]
  · exact aExt_of_notMem hn 0 hx

lemma measurable_aExt {n_e : ℝ} (hn : 0 < n_e) (a : FieldContSpace n_e) :
    Measurable (aExt n_e hn a) :=
  (a.continuous.comp (continuous_clampCube n_e hn)).measurable.indicator
    (measurableSet_closedCenteredCube n_e)

/-- Scalar density field potential `W_{g, ρ}(a) = g ∫ ρ(x) ‖aExt(x)‖² dx` on `FieldContSpace n_e`. -/
def rhoPotential (n_e : ℝ) (hn : 0 < n_e) (g : ℝ) (ρ : Vec3 → ℝ) (a : FieldContSpace n_e) : ℝ :=
  g * ∫ x : Vec3, ρ x * ‖aExt n_e hn a x‖ ^ 2

lemma integrable_rho_mul_norm_aExt_sq {n_e : ℝ} (hn : 0 < n_e) {ρ : Vec3 → ℝ}
    (hρ_int : Integrable ρ volume) (a : FieldContSpace n_e) :
    Integrable (fun x : Vec3 => ρ x * ‖aExt n_e hn a x‖ ^ 2) volume := by
  refine (hρ_int.norm.const_mul (‖a‖ ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact hρ_int.aestronglyMeasurable.mul
      (((measurable_aExt hn a).norm.pow_const 2).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖aExt n_e hn a x‖),
      mul_comm (‖a‖ ^ 2), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_aExt_le hn a x) 2) (abs_nonneg _)

lemma rhoPotential_nonneg {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (a : FieldContSpace n_e) :
    0 ≤ rhoPotential n_e hn g ρ a :=
  mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (sq_nonneg _))

lemma rhoPotential_zero {n_e : ℝ} (hn : 0 < n_e) (g : ℝ) (ρ : Vec3 → ℝ) :
    rhoPotential n_e hn g ρ 0 = 0 := by
  unfold rhoPotential
  simp [aExt_zero]

lemma continuous_rhoPotential {n_e : ℝ} (hn : 0 < n_e) (g : ℝ) {ρ : Vec3 → ℝ}
    (hρ_int : Integrable ρ volume) :
    Continuous (rhoPotential n_e hn g ρ) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  set Iabs : ℝ := ∫ x : Vec3, ‖ρ x‖
  have hIabs_nn : 0 ≤ Iabs := integral_nonneg fun _ => norm_nonneg _
  set L : ℝ := |g| * Iabs * (2 * ‖a‖ + 1) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ |g| * Iabs * (2 * ‖a‖ + 1) := by positivity
    linarith
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL_pos), fun b hba => ?_⟩
  have hdist_lt1 : ‖b - a‖ < 1 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hba (min_le_left _ _)
  have hdist_lt : ‖b - a‖ < ε / L := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hba (min_le_right _ _)
  have hb_norm : ‖b‖ ≤ ‖a‖ + 1 := by
    have h1 := norm_sub_norm_le b a
    linarith
  have hdiff : |rhoPotential n_e hn g ρ b - rhoPotential n_e hn g ρ a| ≤
      |g| * Iabs * (2 * ‖a‖ + 1) * ‖b - a‖ := by
    unfold rhoPotential
    rw [← mul_sub, abs_mul, ← integral_sub (integrable_rho_mul_norm_aExt_sq hn hρ_int b)
      (integrable_rho_mul_norm_aExt_sq hn hρ_int a)]
    have hint_le : |∫ x : Vec3, (ρ x * ‖aExt n_e hn b x‖ ^ 2 - ρ x * ‖aExt n_e hn a x‖ ^ 2)| ≤
        ∫ x : Vec3, ‖ρ x‖ * ((2 * ‖a‖ + 1) * ‖b - a‖) := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono
        (((integrable_rho_mul_norm_aExt_sq hn hρ_int b).sub
          (integrable_rho_mul_norm_aExt_sq hn hρ_int a)).abs)
        (hρ_int.norm.mul_const _) fun x => ?_
      rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (ρ x)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hsq : |‖aExt n_e hn b x‖ ^ 2 - ‖aExt n_e hn a x‖ ^ 2| =
          |‖aExt n_e hn b x‖ - ‖aExt n_e hn a x‖| * (‖aExt n_e hn b x‖ + ‖aExt n_e hn a x‖) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      rw [hsq]
      have h1 : |‖aExt n_e hn b x‖ - ‖aExt n_e hn a x‖| ≤ ‖b - a‖ := by
        calc |‖aExt n_e hn b x‖ - ‖aExt n_e hn a x‖|
            ≤ ‖aExt n_e hn b x - aExt n_e hn a x‖ := abs_norm_sub_norm_le _ _
          _ = ‖aExt n_e hn (b - a) x‖ := by rw [aExt_sub]
          _ ≤ ‖b - a‖ := norm_aExt_le hn (b - a) x
      have h2 : ‖aExt n_e hn b x‖ + ‖aExt n_e hn a x‖ ≤ 2 * ‖a‖ + 1 := by
        linarith [norm_aExt_le hn b x, norm_aExt_le hn a x]
      calc |‖aExt n_e hn b x‖ - ‖aExt n_e hn a x‖| * (‖aExt n_e hn b x‖ + ‖aExt n_e hn a x‖)
          ≤ ‖b - a‖ * (2 * ‖a‖ + 1) :=
            mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = (2 * ‖a‖ + 1) * ‖b - a‖ := mul_comm _ _
    rw [integral_mul_const] at hint_le
    calc |g| * |∫ x : Vec3, (ρ x * ‖aExt n_e hn b x‖ ^ 2 - ρ x * ‖aExt n_e hn a x‖ ^ 2)|
        ≤ |g| * (Iabs * ((2 * ‖a‖ + 1) * ‖b - a‖)) :=
          mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
      _ = |g| * Iabs * (2 * ‖a‖ + 1) * ‖b - a‖ := by ring
  rw [Real.dist_eq]
  have h1 : |g| * Iabs * (2 * ‖a‖ + 1) * ‖b - a‖ ≤ L * ‖b - a‖ := by
    have : 0 ≤ ‖b - a‖ := norm_nonneg _
    dsimp only [L]; nlinarith
  have h2 : L * ‖b - a‖ < ε := (lt_div_iff₀' hL_pos).mp hdist_lt
  linarith

lemma rhoPotential_lower_W {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ0 : 0 < δ) :
    (1 - δ) * rhoPotential n_e hn g ρ a - ((g * ∫ x : Vec3, ρ x) / δ) * ‖b‖ ^ 2 ≤
      rhoPotential n_e hn g ρ (a + b) := by
  have hint_ab := integrable_rho_mul_norm_aExt_sq hn hρ_int (a + b)
  have hint_a := integrable_rho_mul_norm_aExt_sq hn hρ_int a
  have hpt : ∀ x : Vec3,
      (1 - δ) * (ρ x * ‖aExt n_e hn a x‖ ^ 2) - (δ⁻¹ * ‖b‖ ^ 2) * ρ x ≤
        ρ x * ‖aExt n_e hn (a + b) x‖ ^ 2 := fun x => by
    have htri : |‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖| ≤ ‖aExt n_e hn (a + b) x‖ := by
      rw [aExt_add]
      calc |‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖|
          = |‖aExt n_e hn a x‖ - ‖-(aExt n_e hn b x)‖| := by rw [norm_neg]
        _ ≤ ‖aExt n_e hn a x - -(aExt n_e hn b x)‖ := abs_norm_sub_norm_le _ _
        _ = ‖aExt n_e hn a x + aExt n_e hn b x‖ := by rw [sub_neg_eq_add]
    have hsq1 : (‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖) ^ 2 ≤ ‖aExt n_e hn (a + b) x‖ ^ 2 := by
      rw [← sq_abs (‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hbn : ‖aExt n_e hn b x‖ ^ 2 ≤ ‖b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_aExt_le hn b x) 2
    have halg : (1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - δ⁻¹ * ‖aExt n_e hn b x‖ ^ 2 ≤
        (‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖) ^ 2 := by
      have hmul : δ * ((1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - δ⁻¹ * ‖aExt n_e hn b x‖ ^ 2) ≤
          δ * (‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖) ^ 2 := by
        have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0.ne'
        have h1 : δ * ((1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - δ⁻¹ * ‖aExt n_e hn b x‖ ^ 2) =
            δ * (1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - ‖aExt n_e hn b x‖ ^ 2 := by
          calc δ * ((1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - δ⁻¹ * ‖aExt n_e hn b x‖ ^ 2)
              = δ * (1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - (δ * δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2 := by ring
            _ = _ := by rw [hinv, one_mul]
        rw [h1]
        nlinarith [sq_nonneg (δ * ‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖),
          sq_nonneg ‖aExt n_e hn b x‖, hδ0]
      exact le_of_mul_le_mul_left hmul hδ0
    have hstep : (1 - δ) * ‖aExt n_e hn a x‖ ^ 2 - δ⁻¹ * ‖b‖ ^ 2 ≤ ‖aExt n_e hn (a + b) x‖ ^ 2 := by
      have : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hstep (hρ_nn x)
    linarith
  have hint := integral_mono ((hint_a.const_mul (1 - δ)).sub (hρ_int.const_mul (δ⁻¹ * ‖b‖ ^ 2)))
    hint_ab hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_sub (hint_a.const_mul (1 - δ)) (hρ_int.const_mul (δ⁻¹ * ‖b‖ ^ 2)),
    integral_const_mul, integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint hg
  unfold rhoPotential
  rw [div_eq_mul_inv]
  linarith

lemma rhoPotential_upper_W {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (a b : FieldContSpace n_e) {δ : ℝ} (hδ0 : 0 < δ) :
    rhoPotential n_e hn g ρ (a + b) ≤
      (1 + δ) * rhoPotential n_e hn g ρ a + (g * ∫ x : Vec3, ρ x) * (1 + δ⁻¹) * ‖b‖ ^ 2 := by
  have hint_ab := integrable_rho_mul_norm_aExt_sq hn hρ_int (a + b)
  have hint_a := integrable_rho_mul_norm_aExt_sq hn hρ_int a
  have hpt : ∀ x : Vec3,
      ρ x * ‖aExt n_e hn (a + b) x‖ ^ 2 ≤
        (1 + δ) * (ρ x * ‖aExt n_e hn a x‖ ^ 2) + ((1 + δ⁻¹) * ‖b‖ ^ 2) * ρ x := fun x => by
    have htri : ‖aExt n_e hn (a + b) x‖ ≤ ‖aExt n_e hn a x‖ + ‖aExt n_e hn b x‖ := by
      rw [aExt_add]; exact norm_add_le _ _
    have hsq1 : ‖aExt n_e hn (a + b) x‖ ^ 2 ≤ (‖aExt n_e hn a x‖ + ‖aExt n_e hn b x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hbn : ‖aExt n_e hn b x‖ ^ 2 ≤ ‖b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_aExt_le hn b x) 2
    have halg : (‖aExt n_e hn a x‖ + ‖aExt n_e hn b x‖) ^ 2 ≤
        (1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (1 + δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2 := by
      have hmul : δ * (‖aExt n_e hn a x‖ + ‖aExt n_e hn b x‖) ^ 2 ≤
          δ * ((1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (1 + δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2) := by
        have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0.ne'
        have h1 : δ * ((1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (1 + δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2) =
            δ * (1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (δ + 1) * ‖aExt n_e hn b x‖ ^ 2 := by
          calc δ * ((1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (1 + δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2)
              = δ * (1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (δ + δ * δ⁻¹) * ‖aExt n_e hn b x‖ ^ 2 := by ring
            _ = _ := by rw [hinv]
        rw [h1]
        nlinarith [sq_nonneg (δ * ‖aExt n_e hn a x‖ - ‖aExt n_e hn b x‖)]
      exact le_of_mul_le_mul_left hmul hδ0
    have hstep : ‖aExt n_e hn (a + b) x‖ ^ 2 ≤
        (1 + δ) * ‖aExt n_e hn a x‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
      have : 0 ≤ 1 + δ⁻¹ := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hstep (hρ_nn x)
    linarith
  have hint := integral_mono hint_ab ((hint_a.const_mul (1 + δ)).add (hρ_int.const_mul ((1 + δ⁻¹) * ‖b‖ ^ 2))) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hint_a.const_mul (1 + δ)) (hρ_int.const_mul ((1 + δ⁻¹) * ‖b‖ ^ 2)),
    integral_const_mul, integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint hg
  unfold rhoPotential
  linarith

/-- Scalar-density `ElectronCoupling` on `K = ℂ` for `h_el[a] = g ∫ ρ(x) |aExt(x)|² dx`
with constant `C_W = g ∫ ρ`. -/
def rhoCoupling (n_e : ℝ) (hn : 0 < n_e) (g : ℝ) (hg : 0 ≤ g) (ρ : Vec3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : ElectronCoupling n_e ℂ where
  dom := ⊤
  form a := scalarPotentialForm (rhoPotential n_e hn g ρ a) (rhoPotential_nonneg hn hg hρ_nn a)
  form_dom _ := rfl
  form_nonneg a u := by
    rw [scalarPotentialForm_eval]
    exact mul_nonneg (rhoPotential_nonneg hn hg hρ_nn a) (sq_nonneg _)
  form0_isClosed := by
    have h0 : rhoPotential n_e hn g ρ 0 = 0 := rhoPotential_zero hn g ρ
    have hfeq : scalarPotentialForm (rhoPotential n_e hn g ρ 0) (rhoPotential_nonneg hn hg hρ_nn 0) =
        scalarPotentialForm 0 le_rfl := by
      refine SemiboundedForm.ext_eval rfl fun u _ _ => ?_
      rw [scalarPotentialForm_eval, scalarPotentialForm_eval]
      exact congrArg (· * ‖u‖ ^ 2) h0
    rw [hfeq]
    exact scalarPotentialForm_zero_isClosed
  sesq_cont u v := by
    change Continuous fun a : FieldContSpace n_e =>
      (rhoPotential n_e hn g ρ a : ℂ) * starRingEnd ℂ u.1 * v.1
    exact ((Complex.continuous_ofReal.comp (continuous_rhoPotential hn g hρ_int)).mul continuous_const).mul
      continuous_const
  C_W := g * ∫ x : Vec3, ρ x
  C_W_nonneg := mul_nonneg hg (integral_nonneg hρ_nn)
  lower_W a b {δ} hδ0 _ u := by
    rw [scalarPotentialForm_eval, scalarPotentialForm_eval]
    have h := rhoPotential_lower_W hn hg hρ_nn hρ_int a b hδ0
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg ‖u.1‖)
    linarith
  upper_W a b {δ} hδ0 _ u := by
    rw [scalarPotentialForm_eval, scalarPotentialForm_eval]
    have h := rhoPotential_upper_W hn hg hρ_nn hρ_int a b hδ0
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg ‖u.1‖)
    linarith

lemma rhoCoupling_evalForm {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (a : FieldContSpace n_e) (u : FormH (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int)) :
    (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int).evalForm a u =
      rhoPotential n_e hn g ρ a * ‖u.val.1‖ ^ 2 :=
  scalarPotentialForm_eval (rhoPotential n_e hn g ρ a) (rhoPotential_nonneg hn hg hρ_nn a)
    ⟨u.val.1, Submodule.mem_top⟩

/-- Unitary equivalence `FormH (rhoCoupling ...) ≃ₗᵢ[ℂ] ℂ` coinciding with `formToHilbert`. -/
def rhoFormHEquiv {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    FormH (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) ≃ₗᵢ[ℂ] ℂ where
  toFun u := u.val.1
  invFun z := ⟨⟨z, Submodule.mem_top⟩⟩
  left_inv u := by cases u with | mk v => cases v; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖u.val.1‖ = ‖u‖
    have hsq : ‖u‖ ^ 2 = ‖u.val.1‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      have h0 : ((rhoCoupling n_e hn g hg ρ hρ_nn hρ_int).form 0).eval u.val = 0 := by
        change (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int).evalForm 0 u = 0
        rw [rhoCoupling_evalForm, rhoPotential_zero, zero_mul]
      rw [h0]
      ring
    nlinarith [norm_nonneg u, norm_nonneg u.val.1]

/-- Reduction of `couplingGroundEnergyExt` for `rhoCoupling` to a scalar `Lp ℂ 2 (qMeasure ι)` infimum. -/
lemma couplingGroundEnergyExt_rhoCoupling_eq {ℌ ι : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {n_e : ℝ} (hn : 0 < n_e) (F : SmoothFieldFamily ℌ J n_e hn)
    {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    couplingGroundEnergyExt J b hb T hT0 F (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) =
      ⨅ (φ : Lp ℂ 2 (qMeasure ι)) (_ : ‖φ‖ = 1),
        (dGammaQExt J b hb T hT0 φ +
          ∫⁻ q, ENNReal.ofReal
            (rhoPotential n_e hn g ρ ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q) *
              ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι) := by
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  let e : FormH E ≃ₗᵢ[ℂ] ℂ := rhoFormHEquiv hn hg hρ_nn hρ_int
  let eSymmCLM : ℂ →L[ℂ] FormH E := e.symm.toLinearIsometry.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine le_iInf fun φ => le_iInf fun hφ => ?_
    let Φ : Lp (FormH E) 2 (qMeasure ι) := eSymmCLM.compLp φ
    have hcomp : (formToHilbert E).compLp Φ = φ := by
      apply Lp.ext
      filter_upwards [(formToHilbert E).coeFn_compLp Φ, eSymmCLM.coeFn_compLp φ] with q h1 h2
      rw [h1, h2]; exact e.apply_symm_apply _
    have hΦ : ‖(formToHilbert E).compLp Φ‖ = 1 := by rw [hcomp, hφ]
    refine (iInf₂_le Φ hΦ).trans_eq ?_
    unfold couplingTotalEnergy
    rw [hcomp, dGammaTensorForm_complex]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [eSymmCLM.coeFn_compLp φ] with q hq
    rw [hq, rhoCoupling_evalForm]
    rfl
  · refine le_iInf fun Φ => le_iInf fun hΦ => ?_
    let φ : Lp ℂ 2 (qMeasure ι) := (formToHilbert E).compLp Φ
    refine (iInf₂_le φ hΦ).trans_eq ?_
    unfold couplingTotalEnergy
    rw [dGammaTensorForm_complex]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(formToHilbert E).coeFn_compLp Φ] with q hq
    have hq' : (φ : QSpace ι → ℂ) q = ((Φ : QSpace ι → FormH E) q).val.1 := hq
    rw [hq', rhoCoupling_evalForm]

/-! #### 4.2 Bridge 1A: `hTorusGroundEnergy (rhoCoupling ...) = torusFieldEnergy` -/

private lemma dGamma_form_eval_nonneg' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (x : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain) :
    0 ≤ ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval x := by
  simpa only [zero_mul] using (dGamma T).form_eval_nonneg (dGamma_isSemiboundedBelow_zero T hT0) x

private lemma vacuum_mem_dGamma' {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) :
    vacuum ℌ ∈ (dGamma T).toPMap.domain := by
  rw [← expVec_zero]; exact expVec_mem_dGamma T 0

/-- Exact identification of the torus Q-space ground-state energy for `rhoCoupling` with
`FieldEnergy.torusFieldEnergy` whenever `supp ρ ⊆ closedCenteredCube n_e` and `1 ≤ L`. -/
theorem hTorusGroundEnergy_rhoCoupling_eq_torusFieldEnergy {L : ℕ} (hL : 1 ≤ L)
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    hTorusGroundEnergy L (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) =
      torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int := by
  classical
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  have hE : ∃ u : E.dom, u.1 ≠ 0 := ⟨⟨1, Submodule.mem_top⟩, one_ne_zero⟩
  let b := torusRealBasis L
  have hb : ∀ p : TorusModeIdx L, (torusConj L).toEquiv (b p) = b p := torusRealBasis_isReal L
  let U := wisEquiv (torusConj L) b hb
  let q_f := conjUnitaryForm U ((dGamma (torusFreqOp L)).form
    (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L)))
  let hW_meas : AEMeasurable (torusFieldPotentialQ L g ρ b) (qMeasure (TorusModeIdx L)) :=
    (continuous_torusFieldPotentialQ hL g hρ_int b).measurable.aemeasurable
  let hW_bdd : ∃ m : ℝ, ∀ᵐ q ∂qMeasure (TorusModeIdx L), m ≤ torusFieldPotentialQ L g ρ b q :=
    ⟨0, Eventually.of_forall (torusFieldPotentialQ_nonneg L hg (Eventually.of_forall hρ_nn) b)⟩
  let q_W := scalarMulForm (𝔎 := ℂ) (torusFieldPotentialQ L g ρ b) hW_meas hW_bdd
  let q_sum := q_f + q_W
  have hq_eq := conjUnitaryForm_torusFieldForm_eq_qSpace hL g hg ρ (Eventually.of_forall hρ_nn) hρ_int b hb
  have hdom_eq : q_sum.domain = q_f.domain := by
    have h1 := congrArg SemiboundedForm.domain hq_eq
    change Submodule.map U.toLinearMap (torusFieldForm L hL g hg ρ (Eventually.of_forall hρ_nn) hρ_int).domain =
      q_sum.domain at h1
    exact h1.symm
  have hq_sum_nn : ∀ φ : q_sum.domain, 0 ≤ q_sum.eval φ := fun φ => by
    rw [SemiboundedForm.add_eval, conjUnitaryForm_eval, scalarMulForm_eval]
    refine add_nonneg (dGamma_form_eval_nonneg' (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) _) ?_
    exact integral_nonneg fun q =>
      mul_nonneg (torusFieldPotentialQ_nonneg L hg (Eventually.of_forall hρ_nn) b q) (sq_nonneg _)
  have hq_sum_inf_nn : 0 ≤ q_sum.formInf := by
    have hvac_dom : vacuum (TorusPhotonSpace L) ∈ ((dGamma (torusFreqOp L)).form
        (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain :=
      ((dGamma (torusFreqOp L)).form_hasFormCore_domain _).le_domain (vacuum_mem_dGamma' _)
    have hUvac : U (vacuum (TorusPhotonSpace L)) ∈ q_sum.domain := by
      rw [hdom_eq]; exact Submodule.mem_map.2 ⟨vacuum _, hvac_dom, rfl⟩
    refine le_csInf ⟨_, ⟨U (vacuum _), hUvac⟩, by rw [U.norm_map, norm_vacuum], rfl⟩ ?_
    rintro r ⟨φ, _, rfl⟩; exact hq_sum_nn φ
  have hpot_ae : ∀ᵐ q ∂qMeasure (TorusModeIdx L),
      rhoPotential n_e hn g ρ (((torusSmoothField L n_e hn).fieldLp b :
          QSpace (TorusModeIdx L) → FieldContSpace n_e) q) =
        torusFieldPotentialQ L g ρ b q := by
    filter_upwards [torusSmoothField_fieldLp_eq_torusClassicalFieldVec L hn b] with q hq
    unfold rhoPotential torusFieldPotentialQ
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ closedCenteredCube n_e
    · rw [aExt_of_mem hn _ hx, hq ⟨x, hx⟩]
    · simp only [hρ_supp x hx, zero_mul]
  have hterm_eq : ∀ φ : Lp ℂ 2 (qMeasure (TorusModeIdx L)),
      dGammaQExt (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) φ +
        ∫⁻ q, ENNReal.ofReal
          (rhoPotential n_e hn g ρ (((torusSmoothField L n_e hn).fieldLp b :
              QSpace (TorusModeIdx L) → FieldContSpace n_e) q) *
            ‖(φ : QSpace (TorusModeIdx L) → ℂ) q‖ ^ 2) ∂qMeasure (TorusModeIdx L) =
      if hφ : φ ∈ q_sum.domain then ENNReal.ofReal (q_sum.eval ⟨φ, hφ⟩) else ⊤ := by
    intro φ
    by_cases hφ : φ ∈ q_sum.domain
    · rw [dite_eq_left hφ]
      have hφ_f : φ ∈ q_f.domain := hφ.1
      have hφ_W : φ ∈ q_W.domain := hφ.2
      have hsymm : U.symm φ ∈ ((dGamma (torusFreqOp L)).form
          (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain := by
        rcases Submodule.mem_map.1 hφ_f with ⟨ψ, hψ, hψφ⟩
        have heq : U.symm φ = ψ := by rw [← hψφ]; exact U.symm_apply_apply ψ
        rwa [heq]
      have hdG : dGammaQExt (torusConj L) b hb (torusFreqOp L)
          (torusFreqOp_isSemiboundedBelow_zero L) φ = ENNReal.ofReal (q_f.eval ⟨φ, hφ_f⟩) := by
        unfold dGammaQExt
        rw [dite_eq_left hsymm, conjUnitaryForm_eval]
      have hW_int : ∫⁻ q, ENNReal.ofReal
            (rhoPotential n_e hn g ρ (((torusSmoothField L n_e hn).fieldLp b :
                QSpace (TorusModeIdx L) → FieldContSpace n_e) q) *
              ‖(φ : QSpace (TorusModeIdx L) → ℂ) q‖ ^ 2) ∂qMeasure (TorusModeIdx L) =
          ENNReal.ofReal (q_W.eval ⟨φ, hφ_W⟩) := by
        have hcongr : ∫⁻ q, ENNReal.ofReal
              (rhoPotential n_e hn g ρ (((torusSmoothField L n_e hn).fieldLp b :
                  QSpace (TorusModeIdx L) → FieldContSpace n_e) q) *
                ‖(φ : QSpace (TorusModeIdx L) → ℂ) q‖ ^ 2) ∂qMeasure (TorusModeIdx L) =
            ∫⁻ q, ENNReal.ofReal (torusFieldPotentialQ L g ρ b q *
              ‖(φ : QSpace (TorusModeIdx L) → ℂ) q‖ ^ 2) ∂qMeasure (TorusModeIdx L) :=
          lintegral_congr_ae (by filter_upwards [hpot_ae] with q hq; rw [hq])
        rw [hcongr, scalarMulForm_eval]
        exact (ofReal_integral_eq_lintegral_ofReal hφ_W
          (Eventually.of_forall fun q =>
            mul_nonneg (torusFieldPotentialQ_nonneg L hg (Eventually.of_forall hρ_nn) b q) (sq_nonneg _))).symm
      rw [hdG, hW_int, ← ENNReal.ofReal_add]
      · rw [SemiboundedForm.add_eval]
      · rw [conjUnitaryForm_eval]
        exact dGamma_form_eval_nonneg' (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) _
      · rw [scalarMulForm_eval]
        exact integral_nonneg fun q =>
          mul_nonneg (torusFieldPotentialQ_nonneg L hg (Eventually.of_forall hρ_nn) b q) (sq_nonneg _)
    · rw [dite_eq_right hφ]
      have hnot_symm : U.symm φ ∉ ((dGamma (torusFreqOp L)).form
          (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain := by
        intro hmem
        apply hφ
        rw [hdom_eq]
        exact Submodule.mem_map.2 ⟨U.symm φ, hmem, U.apply_symm_apply φ⟩
      unfold dGammaQExt
      rw [dite_eq_right hnot_symm, top_add]
  have hExt_eq : hTorusGroundEnergyExt L (hn := hn) E = ENNReal.ofReal q_sum.formInf := by
    rw [hTorusGroundEnergyExt_eq L E b hb, couplingGroundEnergyExt_rhoCoupling_eq]
    simp_rw [hterm_eq]
    refine le_antisymm ?_ ?_
    · have hvac_dom : vacuum (TorusPhotonSpace L) ∈ ((dGamma (torusFreqOp L)).form
          (dGamma_bddBelow_of_nonneg (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L))).domain :=
        ((dGamma (torusFreqOp L)).form_hasFormCore_domain _).le_domain (vacuum_mem_dGamma' _)
      have hUvac : U (vacuum (TorusPhotonSpace L)) ∈ q_sum.domain := by
        rw [hdom_eq]; exact Submodule.mem_map.2 ⟨vacuum _, hvac_dom, rfl⟩
      have hne : {r : ℝ | ∃ φ : q_sum.domain, ‖(φ : Lp ℂ 2 (qMeasure (TorusModeIdx L)))‖ = 1 ∧
          r = q_sum.eval φ}.Nonempty :=
        ⟨_, ⟨U (vacuum _), hUvac⟩, by rw [U.norm_map, norm_vacuum], rfl⟩
      have hlt_top : (⨅ (φ : Lp ℂ 2 (qMeasure (TorusModeIdx L))) (_ : ‖φ‖ = 1),
          if hφ : φ ∈ q_sum.domain then ENNReal.ofReal (q_sum.eval ⟨φ, hφ⟩) else ⊤) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := q_sum.eval ⟨U (vacuum _), hUvac⟩)) ?_
        refine (iInf₂_le (U (vacuum (TorusPhotonSpace L))) (by rw [U.norm_map, norm_vacuum])).trans_eq ?_
        rw [dite_eq_left hUvac]
      rw [← ENNReal.ofReal_toReal hlt_top]
      apply ENNReal.ofReal_le_ofReal
      refine le_csInf hne ?_
      rintro r ⟨φ, hφ1, rfl⟩
      have hle : (⨅ (ψ : Lp ℂ 2 (qMeasure (TorusModeIdx L))) (_ : ‖ψ‖ = 1),
            if hψ : ψ ∈ q_sum.domain then ENNReal.ofReal (q_sum.eval ⟨ψ, hψ⟩) else ⊤) ≤
          ENNReal.ofReal (q_sum.eval φ) :=
        (iInf₂_le (f := fun ψ (_ : ‖ψ‖ = 1) =>
            if hψ : ψ ∈ q_sum.domain then ENNReal.ofReal (q_sum.eval ⟨ψ, hψ⟩) else ⊤)
          φ.1 hφ1).trans_eq (dite_eq_left φ.2)
      exact (ENNReal.toReal_le_toReal hlt_top ENNReal.ofReal_ne_top).2 hle |>.trans_eq
        (ENNReal.toReal_ofReal (hq_sum_nn φ))
    · refine le_iInf fun φ => le_iInf fun hφ1 => ?_
      by_cases hφ : φ ∈ q_sum.domain
      · rw [dite_eq_left hφ]
        apply ENNReal.ofReal_le_ofReal
        have hbdd : BddBelow {r : ℝ | ∃ x : q_sum.domain, ‖(x : Lp ℂ 2 (qMeasure (TorusModeIdx L)))‖ = 1 ∧
            r = q_sum.eval x} := ⟨0, by rintro r ⟨x, _, rfl⟩; exact hq_sum_nn x⟩
        exact csInf_le hbdd ⟨⟨φ, hφ⟩, hφ1, rfl⟩
      · rw [dite_eq_right hφ]; exact le_top
  have hreal : hTorusGroundEnergy L (hn := hn) E = q_sum.formInf := by
    unfold hTorusGroundEnergy
    rw [hExt_eq, ENNReal.toReal_ofReal hq_sum_inf_nn]
  rw [hreal, torusFieldEnergy_of_pos hL]
  exact torusFieldQSpaceForm_formInf_eq hL g hg ρ (Eventually.of_forall hρ_nn) hρ_int b hb

/-! #### 4.3 Unified Fock-Splitting Lower Bound -/

private lemma tmulHilbert_zero_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (y : F) :
    tmulHilbert (0 : E) y = 0 := by
  simp [tmulHilbert]

private lemma tmulHilbert_zero_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) :
    tmulHilbert x (0 : F) = 0 := by
  simp [tmulHilbert]

private lemma tmulHilbert_add_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x₁ x₂ : E) (y : F) :
    tmulHilbert (x₁ + x₂) y = tmulHilbert x₁ y + tmulHilbert x₂ y := by
  simp [tmulHilbert, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]

private lemma tmulHilbert_add_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (y₁ y₂ : F) :
    tmulHilbert x (y₁ + y₂) = tmulHilbert x y₁ + tmulHilbert x y₂ := by
  simp [tmulHilbert, TensorProduct.tmul_add, UniformSpace.Completion.coe_add]

private lemma tmulHilbert_smul_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (x : E) (y : F) :
    tmulHilbert (c • x) y = c • tmulHilbert x y := by
  unfold tmulHilbert
  rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]

private lemma tmulHilbert_smul_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (x : E) (y : F) :
    tmulHilbert x (c • y) = c • tmulHilbert x y := by
  unfold tmulHilbert
  rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]

private lemma tmulHilbert_sum_left {E F α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : Finset α) (x : α → E) (y : F) :
    tmulHilbert (∑ i ∈ s, x i) y = ∑ i ∈ s, tmulHilbert (x i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [tmulHilbert_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, tmulHilbert_add_left, ih]

private lemma tmulHilbert_sum_right {E F α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : Finset α) (x : E) (y : α → F) :
    tmulHilbert x (∑ i ∈ s, y i) = ∑ i ∈ s, tmulHilbert x (y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tmulHilbert_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, tmulHilbert_add_right, ih]

private lemma linearPMap_map_finsetSum {E F α : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (T : E →ₗ.[ℂ] F) (s : Finset α) (x : α → T.domain) :
    T (∑ i ∈ s, x i) = ∑ i ∈ s, T (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [T.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, T.map_add, ih, Finset.sum_insert ha]

private lemma dGamma_apply_vacuum_eq_zero {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (T : SelfAdjointOperator ℌ) :
    (dGamma T).toPMap ⟨vacuum ℌ, vacuum_mem_dGamma' T⟩ = 0 := by
  ext n
  rw [dGamma_apply]
  cases n with
  | zero =>
    have hv0 : vacuum ℌ 0 ∈ (dGammaSectorPre 0 T.toPMap).domain := by
      rw [vacuum_apply_zero, ← SymHilbert.symPow_zero_eq_vacuumZero (0 : ℌ)]
      exact symPow_mem_symCore (0 : T.toPMap.domain)
    rw [((dGammaSectorPre_le_dGammaSector 0 T).2 (x := ⟨vacuum ℌ 0, hv0⟩) rfl).symm]
    exact dGammaSectorPre_zero _ _
  | succ m =>
    have h0s : (⟨vacuum ℌ (m + 1), (vacuum_mem_dGamma' T).1 (m + 1)⟩ :
        (dGammaSector (m + 1) T).toPMap.domain) = 0 := Subtype.ext (vacuum_apply_succ m)
    rw [h0s, LinearPMap.map_zero]; rfl

/-- Positivity of the Gram-weighted quadratic sum
`Re ∑ r' r, ⟪F r', F r⟫ * ⟪e r', A (e r)⟫ ≥ 0` for any nonnegative operator `A ≥ 0`,
proved by expanding `F r` in a finite orthonormal basis of `span {F r}`. -/
private lemma sum_gram_nonneg_op_re_nonneg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {m : ℕ} (A : E₂ →ₗ.[ℂ] E₂) (hA0 : A.IsSemiboundedBelow 0)
    (F : Fin m → E₁) (eVec : Fin m → A.domain) :
    0 ≤ (∑ r' : Fin m, ∑ r : Fin m, ⟪F r', F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ).re := by
  classical
  let V₁ : Submodule ℂ E₁ := Submodule.span ℂ (Finset.univ.image F : Set E₁)
  have : FiniteDimensional ℂ V₁ := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let fB := stdOrthonormalBasis ℂ V₁
  let fVec : Fin (Module.finrank ℂ V₁) → E₁ := fun j => (fB j : E₁)
  have hF_inner : ∀ r' r : Fin m, ⟪F r', F r⟫_ℂ =
      ∑ j : Fin (Module.finrank ℂ V₁), starRingEnd ℂ ⟪fVec j, F r'⟫_ℂ * ⟪fVec j, F r⟫_ℂ := fun r' r => by
    have hm1 : F r' ∈ V₁ := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hrepr : F r' = ∑ j : Fin (Module.finrank ℂ V₁), ⟪fVec j, F r'⟫_ℂ • fVec j := by
      have h := congrArg Subtype.val (fB.sum_repr' ⟨F r', hm1⟩)
      simpa [fVec] using h.symm
    conv_lhs => rw [hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left]
  let G : Fin (Module.finrank ℂ V₁) → A.domain := fun j =>
    ∑ r : Fin m, ⟪fVec j, F r⟫_ℂ • eVec r
  have hdouble : ∑ r' : Fin m, ∑ r : Fin m, ⟪F r', F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ =
      ∑ j : Fin (Module.finrank ℂ V₁), ⟪(G j).1, A (G j)⟫_ℂ := by
    calc ∑ r' : Fin m, ∑ r : Fin m, ⟪F r', F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ
        = ∑ r' : Fin m, ∑ r : Fin m, ∑ j : Fin (Module.finrank ℂ V₁),
            starRingEnd ℂ ⟪fVec j, F r'⟫_ℂ * ⟪fVec j, F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ := by
          refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => ?_
          rw [hF_inner r' r, Finset.sum_mul]
      _ = ∑ r' : Fin m, ∑ j : Fin (Module.finrank ℂ V₁), ∑ r : Fin m,
            starRingEnd ℂ ⟪fVec j, F r'⟫_ℂ * ⟪fVec j, F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin (Module.finrank ℂ V₁), ∑ r' : Fin m, ∑ r : Fin m,
            starRingEnd ℂ ⟪fVec j, F r'⟫_ℂ * ⟪fVec j, F r⟫_ℂ * ⟪(eVec r').1, A (eVec r)⟫_ℂ :=
          Finset.sum_comm
      _ = ∑ j : Fin (Module.finrank ℂ V₁), ⟪(G j).1, A (G j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hGj : (G j).1 = ∑ r : Fin m, ⟪fVec j, F r⟫_ℂ • (eVec r).1 := by
            dsimp only [G]; rw [AddSubmonoidClass.coe_finsetSum]; rfl
          have hAGj : A (G j) = ∑ r : Fin m, ⟪fVec j, F r⟫_ℂ • A (eVec r) := by
            dsimp only [G]; rw [linearPMap_map_finsetSum]
            refine Finset.sum_congr rfl fun r _ => A.map_smul _ _
          rw [hGj, hAGj, sum_inner]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [inner_smul_left, inner_smul_right]; ring
  rw [hdouble, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have h0 := hA0.2 (G j)
  rwa [zero_mul] at h0

/-- **Unified Fock-factorization lower bound on the exponential core**:
if `U : ℌ ≃ₗᵢ[ℂ] WithLp 2 (ℌ₁ × ℌ₂)` splits `T` into `T₁ ⊕ T₂` with `T₂ ≥ 0`, and
`U (f x i) = (f₁ x i, 0)`, then any uniform lower bound `c ‖F‖² ≤ Re ⟪F, dΓ(T₁) F⟫ + g ∫ ρ ∑_i ‖A(f₁ x i) F‖²`
on `F ∈ span { expVec u₁ : u₁ ∈ D(T₁) }` lifts to all `w ∈ span { expVec u : u ∈ D(T) }`. -/
private lemma fockSplit_quadForm_ge {ℌ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ ≃ₗᵢ[ℂ] WithLp 2 (ℌ₁ × ℌ₂))
    (T : SelfAdjointOperator ℌ) (T₁ : SelfAdjointOperator ℌ₁) (T₂ : SelfAdjointOperator ℌ₂)
    (hT₂0 : T₂.toPMap.IsSemiboundedBelow 0)
    (hdom : ∀ u : ℌ, u ∈ T.toPMap.domain ↔
      (U u).ofLp.1 ∈ T₁.toPMap.domain ∧ (U u).ofLp.2 ∈ T₂.toPMap.domain)
    (happly : ∀ u : T.toPMap.domain,
      U (T.toPMap u) = WithLp.toLp 2
        (T₁.toPMap ⟨(U u.1).ofLp.1, ((hdom u.1).1 u.2).1⟩,
         T₂.toPMap ⟨(U u.1).ofLp.2, ((hdom u.1).1 u.2).2⟩))
    (f : Vec3 → Fin 3 → ℌ) (f₁ : Vec3 → Fin 3 → ℌ₁)
    (hf : ∀ x i, U (f x i) = WithLp.toLp 2 (f₁ x i, (0 : ℌ₂)))
    {g : ℝ} (_hg : 0 ≤ g) {ρ : Vec3 → ℝ} (_hρ_nn : ∀ x, 0 ≤ ρ x)
    (hint₁ : ∀ (F : (dGamma T₁).toPMap.domain) (hF_cr : ∀ x i, F.1 ∈ createDomain (f₁ x i)),
      Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3,
        ‖fieldOp (f₁ x i) ⟨F.1, hF_cr x i⟩‖ ^ 2) volume)
    (c : ℝ)
    (hlower₁ : ∀ (F : (dGamma T₁).toPMap.domain) (hF_cr : ∀ x i, F.1 ∈ createDomain (f₁ x i)),
      c * ‖F.1‖ ^ 2 ≤
        (⟪F.1, (dGamma T₁).toPMap F⟫_ℂ).re +
        g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (f₁ x i) ⟨F.1, hF_cr x i⟩‖ ^ 2)
    (w : FockSpace ℌ)
    (hw : w ∈ Submodule.span ℂ {z : FockSpace ℌ | ∃ u : T.toPMap.domain, z = expVec u.1})
    (hw_dom : w ∈ (dGamma T).toPMap.domain)
    (hw_cr : ∀ x i, w ∈ createDomain (f x i)) :
    c * ‖w‖ ^ 2 ≤
      (⟪w, (dGamma T).toPMap ⟨w, hw_dom⟩⟫_ℂ).re +
      g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (f x i) ⟨w, hw_cr x i⟩‖ ^ 2 := by
  classical
  -- Express `w = ∑ u ∈ s, coeff u • expVec u.1`.
  have hw' : w ∈ Submodule.span ℂ (Set.range fun u : T.toPMap.domain => expVec u.1) := by
    convert hw using 2; ext z; simp [eq_comm]
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw'
  obtain ⟨coeff, hcoeff⟩ := hw'
  have hw_sum : w = ∑ u ∈ coeff.support, coeff u • expVec u.1 := by
    rw [← hcoeff, Finsupp.sum]
  let E_fock : FockSpace ℌ ≃ₗᵢ[ℂ] HilbertTensor (FockSpace ℌ₁) (FockSpace ℌ₂) :=
    (secondQuantUnitary U).trans fockProdEquiv
  have hE_exp : ∀ u : ℌ, E_fock (expVec u) = tmulHilbert (expVec (U u).ofLp.1) (expVec (U u).ofLp.2) := fun u => by
    change fockProdEquiv (secondQuantUnitary U (expVec u)) = _
    rw [secondQuantUnitary_expVec]
    have hpair : U u = WithLp.toLp 2 ((U u).ofLp.1, (U u).ofLp.2) := rfl
    conv_lhs => rw [hpair]
    exact fockProdEquiv_expVec (U u).ofLp.1 (U u).ofLp.2
  -- Finite-dimensional span `V₂` of the `ℌ₂` exponential factors, inside `D(dΓ(T₂))` and `span {expVec}`.
  let u₁ : T.toPMap.domain → T₁.toPMap.domain := fun u => ⟨(U u.1).ofLp.1, ((hdom u.1).1 u.2).1⟩
  let u₂ : T.toPMap.domain → T₂.toPMap.domain := fun u => ⟨(U u.1).ofLp.2, ((hdom u.1).1 u.2).2⟩
  let V₂ : Submodule ℂ (FockSpace ℌ₂) :=
    Submodule.span ℂ (coeff.support.image (fun u => expVec (u₂ u).1) : Set (FockSpace ℌ₂))
  have : FiniteDimensional ℂ V₂ :=
    FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hV₂_dom : V₂ ≤ (dGamma T₂).toPMap.domain := by
    rw [Submodule.span_le]
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨u, _, rfl⟩
    exact expVec_mem_dGamma T₂ (u₂ u)
  have hV₂_spanExp : V₂ ≤ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₂))) := by
    rw [Submodule.span_le]
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨u, _, rfl⟩
    exact Submodule.subset_span ⟨(u₂ u).1, rfl⟩
  let e := stdOrthonormalBasis ℂ V₂
  let eVec : Fin (Module.finrank ℂ V₂) → FockSpace ℌ₂ := fun r => (e r : FockSpace ℌ₂)
  have he_orthonorm : ∀ r₁ r₂, ⟪eVec r₁, eVec r₂⟫_ℂ = if r₁ = r₂ then 1 else 0 := fun r₁ r₂ => by
    change ⟪e r₁, e r₂⟫_ℂ = _
    exact orthonormal_iff_ite.1 e.orthonormal r₁ r₂
  have he_dom : ∀ r, eVec r ∈ (dGamma T₂).toPMap.domain := fun r => hV₂_dom (e r).2
  -- Coefficient vectors `F r ∈ FockSpace ℌ₁` in `D(dΓ(T₁))` and `span {expVec}`.
  let F : Fin (Module.finrank ℂ V₂) → FockSpace ℌ₁ := fun r =>
    ∑ u ∈ coeff.support, (coeff u * ⟪eVec r, expVec (u₂ u).1⟫_ℂ) • expVec (u₁ u).1
  have hF_dom : ∀ r, F r ∈ (dGamma T₁).toPMap.domain := fun r =>
    Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (expVec_mem_dGamma T₁ (u₁ u))
  have hF_spanExp : ∀ r, F r ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₁))) := fun r =>
    Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u₁ u).1, rfl⟩)
  have hF_cr : ∀ r x i, F r ∈ createDomain (f₁ x i) := fun r x i =>
    Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (expVec_mem_createDomain _ _)
  -- Verify `E_fock w = ∑ r, tmulHilbert (F r) (eVec r)`.
  have hEw : E_fock w = ∑ r, tmulHilbert (F r) (eVec r) := by
    rw [hw_sum, map_sum]
    have hterm : ∀ u ∈ coeff.support,
        E_fock (coeff u • expVec u.1) =
          ∑ r, tmulHilbert ((coeff u * ⟪eVec r, expVec (u₂ u).1⟫_ℂ) • expVec (u₁ u).1) (eVec r) := by
      intro u hu
      rw [map_smul, hE_exp]
      have hu2_mem : expVec (u₂ u).1 ∈ V₂ := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))
      have hrepr : expVec (u₂ u).1 = ∑ r, ⟪eVec r, expVec (u₂ u).1⟫_ℂ • eVec r := by
        have h := congrArg Subtype.val (e.sum_repr' ⟨expVec (u₂ u).1, hu2_mem⟩)
        simpa [eVec] using h.symm
      change coeff u • tmulHilbert (expVec (u₁ u).1) (expVec (u₂ u).1) = _
      conv_lhs => rw [hrepr, tmulHilbert_sum_right]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tmulHilbert_smul_right, smul_smul, tmulHilbert_smul_left]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tmulHilbert_sum_left]
  -- Define pure tensor summands `w_r := E_fock.symm (tmulHilbert (F r) (eVec r))` with `w = ∑ r, w_r`.
  let wr : Fin (Module.finrank ℂ V₂) → FockSpace ℌ := fun r => E_fock.symm (tmulHilbert (F r) (eVec r))
  have hw_eq_wr : w = ∑ r, wr r := by
    apply E_fock.injective
    rw [hEw, map_sum]
    refine Finset.sum_congr rfl fun r _ => (E_fock.apply_symm_apply _).symm
  -- Helper: `E_fock.symm (tmulHilbert A B) ∈ span {expVec}` whenever `A, B ∈ span {expVec}`.
  have hwr_cr : ∀ r x i, wr r ∈ createDomain (f x i) := fun r x i => by
    have hmem_span : ∀ (A : FockSpace ℌ₁) (_ : A ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₁))))
        (B : FockSpace ℌ₂) (_ : B ∈ Submodule.span ℂ (Set.range (expVec (ℌ := ℌ₂)))),
        E_fock.symm (tmulHilbert A B) ∈ createDomain (f x i) := by
      intro A hA B hB
      refine Submodule.span_induction (p := fun a _ => E_fock.symm (tmulHilbert a B) ∈ createDomain (f x i))
        ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨a, rfl⟩
        refine Submodule.span_induction (p := fun b _ => E_fock.symm (tmulHilbert (expVec a) b) ∈ createDomain (f x i))
          ?_ ?_ ?_ ?_ hB
        · rintro _ ⟨b, rfl⟩
          have heq : E_fock.symm (tmulHilbert (expVec a) (expVec b)) =
              expVec (U.symm (WithLp.toLp 2 (a, b))) := by
            apply E_fock.injective
            rw [E_fock.apply_symm_apply, hE_exp, U.apply_symm_apply]
          rw [heq]
          exact expVec_mem_createDomain _ _
        · rw [tmulHilbert_zero_right, map_zero]; exact (createDomain _).zero_mem
        · intro b₁ b₂ _ _ ih1 ih2; rw [tmulHilbert_add_right, map_add]; exact (createDomain _).add_mem ih1 ih2
        · intro c b _ ih; rw [tmulHilbert_smul_right, map_smul]; exact (createDomain _).smul_mem c ih
      · rw [tmulHilbert_zero_left, map_zero]; exact (createDomain _).zero_mem
      · intro a₁ a₂ _ _ ih1 ih2; rw [tmulHilbert_add_left, map_add]; exact (createDomain _).add_mem ih1 ih2
      · intro c a _ ih; rw [tmulHilbert_smul_left, map_smul]; exact (createDomain _).smul_mem c ih
    exact hmem_span (F r) (hF_spanExp r) (eVec r) (hV₂_spanExp (e r).2)
  -- Norm identity: `‖w‖² = ∑ r, ‖F r‖²`.
  have hnorm_sq : ‖w‖ ^ 2 = ∑ r, ‖F r‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = (⟪E_fock w, E_fock w⟫_ℂ).re := by
      rw [E_fock.inner_map_map, inner_self_re_eq_norm_sq]
    rw [h1, hEw, sum_inner]
    simp_rw [inner_sum, inner_tmulHilbert, he_orthonorm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.re_sum, inner_self_re_eq_norm_sq]
  -- `dGamma T` intertwining on each `wr r` via `fockProdEquiv_dGamma_mem_and_apply`.
  let T_prod : SelfAdjointOperator (WithLp 2 (ℌ₁ × ℌ₂)) := SelfAdjointOperator.conjUnitary U T
  have hdom_prod : ∀ u : WithLp 2 (ℌ₁ × ℌ₂),
      u ∈ T_prod.toPMap.domain ↔ u.ofLp.1 ∈ T₁.toPMap.domain ∧ u.ofLp.2 ∈ T₂.toPMap.domain := by
    intro u
    change u ∈ Submodule.map U.toLinearMap T.toPMap.domain ↔ _
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, hvu⟩
      have hvu' : U v = u := hvu
      rw [← hvu']
      exact (hdom v).1 hv
    · intro hu
      refine ⟨U.symm u, (hdom (U.symm u)).2 (by rwa [U.apply_symm_apply]), U.apply_symm_apply u⟩
  have happly_prod : ∀ u : T_prod.toPMap.domain,
      T_prod.toPMap u = WithLp.toLp 2
        (T₁.toPMap ⟨u.1.ofLp.1, ((hdom_prod u.1).1 u.2).1⟩,
         T₂.toPMap ⟨u.1.ofLp.2, ((hdom_prod u.1).1 u.2).2⟩) := fun u => by
    have hsymm : U.symm u.1 ∈ T.toPMap.domain :=
      (hdom (U.symm u.1)).2 (by rw [U.apply_symm_apply]; exact (hdom_prod u.1).1 u.2)
    have hca := conjUnitary_apply U T.toPMap ⟨U.symm u.1, hsymm⟩
    have harg : (⟨U (U.symm u.1), conjUnitary_mem U T.toPMap hsymm⟩ : T_prod.toPMap.domain) = u :=
      Subtype.ext (U.apply_symm_apply u.1)
    have hT := (congrArg T_prod.toPMap harg.symm).trans hca
    rw [hT, happly ⟨U.symm u.1, hsymm⟩]
    simp only [U.apply_symm_apply]
  have hdG_wr : ∀ r, ∃ hwr_dom : wr r ∈ (dGamma T).toPMap.domain,
      E_fock ((dGamma T).toPMap ⟨wr r, hwr_dom⟩) =
        tmulHilbert ((dGamma T₁).toPMap ⟨F r, hF_dom r⟩) (eVec r) +
        tmulHilbert (F r) ((dGamma T₂).toPMap ⟨eVec r, he_dom r⟩) := fun r => by
    obtain ⟨hmem_T, hval_T⟩ := fockProdEquiv_dGamma_mem_and_apply T₁ T₂ T_prod hdom_prod happly_prod
      ⟨F r, hF_dom r⟩ ⟨eVec r, he_dom r⟩
    have hdG_eq : dGamma T_prod = SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T) :=
      (dGamma_conjUnitary U T).symm
    have hmem_conj : fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) ∈
        (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain :=
      hdG_eq ▸ hmem_T
    rcases Submodule.mem_map.1 hmem_conj with ⟨z, hz, hzeq⟩
    have hz_eq : z = wr r := by
      have h1 : secondQuantUnitary U z = fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) := hzeq
      calc z = (secondQuantUnitary U).symm (secondQuantUnitary U z) :=
              (LinearIsometryEquiv.symm_apply_apply _ z).symm
        _ = (secondQuantUnitary U).symm (fockProdEquiv.symm (tmulHilbert (F r) (eVec r))) := by rw [h1]
        _ = wr r := rfl
    have hwr_dom : wr r ∈ (dGamma T).toPMap.domain := hz_eq ▸ hz
    refine ⟨hwr_dom, ?_⟩
    change fockProdEquiv (secondQuantUnitary U ((dGamma T).toPMap ⟨wr r, hwr_dom⟩)) = _
    have hU_eq : secondQuantUnitary U (wr r) = fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have harg : (⟨fockProdEquiv.symm (tmulHilbert (F r) (eVec r)), hmem_conj⟩ :
        (LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap).domain) =
        ⟨secondQuantUnitary U (wr r), conjUnitary_mem _ _ hwr_dom⟩ := Subtype.ext hU_eq.symm
    have hconj_val : (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap
        ⟨fockProdEquiv.symm (tmulHilbert (F r) (eVec r)), hmem_conj⟩ =
        secondQuantUnitary U ((dGamma T).toPMap ⟨wr r, hwr_dom⟩) :=
      (congrArg (LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap) harg).trans
        (conjUnitary_apply (secondQuantUnitary U) (dGamma T).toPMap ⟨wr r, hwr_dom⟩)
    rw [← hconj_val]
    have hdG_val : (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap
        ⟨fockProdEquiv.symm (tmulHilbert (F r) (eVec r)), hmem_conj⟩ =
        (dGamma T_prod).toPMap ⟨fockProdEquiv.symm (tmulHilbert (F r) (eVec r)), hmem_T⟩ := by
      have aux : ∀ {A B : SelfAdjointOperator (FockSpace (WithLp 2 (ℌ₁ × ℌ₂)))} (hAB : A = B)
          (h1 : fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) ∈ A.toPMap.domain)
          (h2 : fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) ∈ B.toPMap.domain),
          A.toPMap ⟨_, h1⟩ = B.toPMap ⟨_, h2⟩ := by rintro _ _ rfl _ _; rfl
      exact aux hdG_eq.symm hmem_conj hmem_T
    rw [hdG_val]
    exact hval_T
  -- Lower bound on `Re ⟪w, dGamma T w⟫` using `dGamma T₂ ≥ 0` + finite Gram–Schmidt on `F r`.
  have hdG_ge : ∑ r, (⟪F r, (dGamma T₁).toPMap ⟨F r, hF_dom r⟩⟫_ℂ).re ≤
      (⟪w, (dGamma T).toPMap ⟨w, hw_dom⟩⟫_ℂ).re := by
    have hTw : E_fock ((dGamma T).toPMap ⟨w, hw_dom⟩) =
        ∑ r, (tmulHilbert ((dGamma T₁).toPMap ⟨F r, hF_dom r⟩) (eVec r) +
          tmulHilbert (F r) ((dGamma T₂).toPMap ⟨eVec r, he_dom r⟩)) := by
      have harg : (⟨w, hw_dom⟩ : (dGamma T).toPMap.domain) =
          ∑ r, (⟨wr r, (hdG_wr r).1⟩ : (dGamma T).toPMap.domain) :=
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hw_eq_wr)
      rw [harg, linearPMap_map_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun r _ => (hdG_wr r).2
    have hinner : ⟪w, (dGamma T).toPMap ⟨w, hw_dom⟩⟫_ℂ =
        (∑ r, ⟪F r, (dGamma T₁).toPMap ⟨F r, hF_dom r⟩⟫_ℂ) +
        ∑ r', ∑ r, ⟪F r', F r⟫_ℂ * ⟪eVec r', (dGamma T₂).toPMap ⟨eVec r, he_dom r⟩⟫_ℂ := by
      rw [← E_fock.inner_map_map, hEw, hTw, sum_inner]
      simp_rw [inner_sum, inner_add_right, Finset.sum_add_distrib, inner_tmulHilbert]
      congr 1
      refine Finset.sum_congr rfl fun r' _ => ?_
      simp [he_orthonorm]
    rw [hinner, Complex.add_re, Complex.re_sum]
    have hnn := sum_gram_nonneg_op_re_nonneg (dGamma T₂).toPMap (dGamma_isSemiboundedBelow_zero T₂ hT₂0)
      F (fun r => ⟨eVec r, he_dom r⟩)
    linarith
  -- Field-operator norm identity: `‖fieldOp (f x i) w‖² = ∑ r, ‖fieldOp (f₁ x i) (F r)‖²`.
  have hfield_sq : ∀ x i, ‖fieldOp (f x i) ⟨w, hw_cr x i⟩‖ ^ 2 =
      ∑ r, ‖fieldOp (f₁ x i) ⟨F r, hF_cr r x i⟩‖ ^ 2 := fun x i => by
    have hAw : E_fock (fieldOp (f x i) ⟨w, hw_cr x i⟩) =
        ∑ r, tmulHilbert (fieldOp (f₁ x i) ⟨F r, hF_cr r x i⟩) (eVec r) := by
      have harg : (⟨w, hw_cr x i⟩ : (fieldOp (f x i)).domain) =
          ∑ r, (⟨wr r, hwr_cr r x i⟩ : (fieldOp (f x i)).domain) :=
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hw_eq_wr)
      rw [harg, linearPMap_map_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 := secondQuantUnitary_fieldOp U (f x i) ⟨wr r, hwr_cr r x i⟩
      have hU_eq : secondQuantUnitary U (wr r) = fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) :=
        LinearIsometryEquiv.apply_symm_apply _ _
      have hFG' : fockProdEquiv.symm (tmulHilbert (F r) (eVec r)) ∈
          createDomain (WithLp.toLp 2 (f₁ x i, (0 : ℌ₂))) := by
        rw [← hf x i, ← hU_eq]
        exact secondQuantUnitary_mem_createDomain U _ (hwr_cr r x i)
      have hfeq : fieldOp (U (f x i)) ⟨secondQuantUnitary U (wr r), secondQuantUnitary_mem_createDomain U _ (hwr_cr r x i)⟩ =
          fieldOp (WithLp.toLp 2 (f₁ x i, (0 : ℌ₂))) ⟨fockProdEquiv.symm (tmulHilbert (F r) (eVec r)), hFG'⟩ := by
        have aux : ∀ {a b : WithLp 2 (ℌ₁ × ℌ₂)} (hab : a = b) {z₁ z₂ : FockSpace (WithLp 2 (ℌ₁ × ℌ₂))}
            (hz : z₁ = z₂) (h1 : z₁ ∈ createDomain a) (h2 : z₂ ∈ createDomain b),
            fieldOp a ⟨z₁, h1⟩ = fieldOp b ⟨z₂, h2⟩ := by rintro _ _ rfl _ _ rfl _ _; rfl
        exact aux (hf x i) hU_eq _ hFG'
      exact (congrArg fockProdEquiv (h1.trans hfeq)).trans
        (fockProdEquiv_fieldOp_left (f₁ x i) ⟨F r, hF_cr r x i⟩ (eVec r) hFG')
    have h1 : ‖fieldOp (f x i) ⟨w, hw_cr x i⟩‖ ^ 2 =
        (⟪E_fock (fieldOp (f x i) ⟨w, hw_cr x i⟩), E_fock (fieldOp (f x i) ⟨w, hw_cr x i⟩)⟫_ℂ).re := by
      rw [E_fock.inner_map_map, inner_self_re_eq_norm_sq]
    rw [h1, hAw, sum_inner]
    simp_rw [inner_sum, inner_tmulHilbert, he_orthonorm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.re_sum, inner_self_re_eq_norm_sq]
  -- Combine fiberwise bounds and integrate over `x : Vec3`.
  have hint_eq : ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (f x i) ⟨w, hw_cr x i⟩‖ ^ 2 =
      ∑ r, ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (f₁ x i) ⟨F r, hF_cr r x i⟩‖ ^ 2 := by
    have hfun : (fun x : Vec3 => ρ x * ∑ i : Fin 3, ‖fieldOp (f x i) ⟨w, hw_cr x i⟩‖ ^ 2) =
        fun x : Vec3 => ∑ r, ρ x * ∑ i : Fin 3, ‖fieldOp (f₁ x i) ⟨F r, hF_cr r x i⟩‖ ^ 2 := by
      funext x
      simp_rw [hfield_sq x]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hfun]
    exact integral_finsetSum Finset.univ fun r _ => hint₁ ⟨F r, hF_dom r⟩ (hF_cr r)
  have hsum_lower : ∑ r, c * ‖F r‖ ^ 2 ≤
      (∑ r, (⟪F r, (dGamma T₁).toPMap ⟨F r, hF_dom r⟩⟫_ℂ).re) +
      g * ∑ r, ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (f₁ x i) ⟨F r, hF_cr r x i⟩‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => hlower₁ ⟨F r, hF_dom r⟩ (hF_cr r)
  rw [hnorm_sq, Finset.mul_sum, hint_eq]
  linarith

/-! #### 4.4 Band Form, Q-Space Tonelli Identity, and Orthogonal Split of `BallFieldSpace` -/

private lemma norm_fieldOp_smul_real_sq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (f : ℌ) (t : ℝ) {w : FockSpace ℌ}
    (hw1 : (t : ℂ) • w ∈ createDomain f) (hw2 : w ∈ createDomain f) :
    ‖fieldOp f ⟨(t : ℂ) • w, hw1⟩‖ ^ 2 = t ^ 2 * ‖fieldOp f ⟨w, hw2⟩‖ ^ 2 := by
  have hmap : fieldOp f ⟨(t : ℂ) • w, hw1⟩ = (t : ℂ) • fieldOp f ⟨w, hw2⟩ :=
    (congrArg (fieldOp f) (Subtype.ext rfl)).trans ((fieldOp f).map_smul (t : ℂ) ⟨w, hw2⟩)
  rw [hmap, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma fieldOp_sub_eq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (f : ℌ) {w z : FockSpace ℌ}
    (hw : w ∈ createDomain f) (hz : z ∈ createDomain f) (hwz : w - z ∈ createDomain f) :
    fieldOp f ⟨w, hw⟩ - fieldOp f ⟨z, hz⟩ = fieldOp f ⟨w - z, hwz⟩ := by
  have hsub : (⟨w, hw⟩ : (fieldOp f).domain) - ⟨z, hz⟩ = ⟨w - z, hwz⟩ := Subtype.ext rfl
  rw [← hsub]
  exact ((fieldOp f).map_sub ⟨w, hw⟩ ⟨z, hz⟩).symm

private lemma fieldOp_congr_arg_norm_sq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (f : ℌ) {w₁ w₂ : FockSpace ℌ} (heq : w₁ = w₂)
    (h1 : w₁ ∈ createDomain f) (h2 : w₂ ∈ createDomain f) :
    ‖fieldOp f ⟨w₁, h1⟩‖ ^ 2 = ‖fieldOp f ⟨w₂, h2⟩‖ ^ 2 := by
  subst heq; rfl

private lemma continuous_form_eval_on_formSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : SemiboundedForm H) (hγ : q.IsCoerciveShift 1) :
    Continuous (fun z : SemiboundedForm.FormSpace q 1 hγ => q.eval z.val) := by
  have heq : (fun z : SemiboundedForm.FormSpace q 1 hγ => q.eval z.val) =
      fun z => ‖z‖ ^ 2 - ‖SemiboundedForm.FormSpace.toHilbert q 1 hγ z‖ ^ 2 := by
    funext z
    rw [SemiboundedForm.FormSpace.norm_sq_eq]
    change q.eval z.val = (q.eval z.val + 1 * ‖z.val.1‖ ^ 2) - ‖z.val.1‖ ^ 2
    ring
  rw [heq]
  exact (continuous_norm.pow 2).sub (((SemiboundedForm.FormSpace.toHilbert q 1 hγ).continuous.norm).pow 2)

private lemma qSpace_fieldOp_norm_sq_lintegral {ℌ ι : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ m : ι, J.toEquiv (b m) = b m)
    (f : ℌ) (hf : J.IsReal f) (φ : Lp ℂ 2 (qMeasure ι))
    (g_real : QSpace ι → ℝ)
    (hg_ae : (fun q => (g_real q : ℂ)) =ᵐ[qMeasure ι] (qField b f : QSpace ι → ℂ))
    (hψ : (wisEquiv J b hb).symm φ ∈ createDomain f) :
    ∫⁻ q, ENNReal.ofReal ((g_real q) ^ 2 * ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι =
      ENNReal.ofReal (‖fieldOp f ⟨(wisEquiv J b hb).symm φ, hψ⟩‖ ^ 2) := by
  let U := wisEquiv J b hb
  let wLp : Lp ℂ 2 (qMeasure ι) := U (fieldOp f ⟨U.symm φ, hψ⟩)
  have hnorm_w : ‖wLp‖ ^ 2 = ‖fieldOp f ⟨U.symm φ, hψ⟩‖ ^ 2 := by rw [U.norm_map]
  have hae_w : (fun q => ENNReal.ofReal ((g_real q) ^ 2 * ‖(φ : QSpace ι → ℂ) q‖ ^ 2)) =ᵐ[qMeasure ι]
      fun q => ENNReal.ofReal (‖(wLp : QSpace ι → ℂ) q‖ ^ 2) := by
    have hwis := wisEquiv_fieldOp_real_coeFn J b hb hf ⟨U.symm φ, hψ⟩
    rw [U.apply_symm_apply] at hwis
    filter_upwards [hwis, hg_ae] with q h1 h2
    congr 1
    have h1' : (wLp : QSpace ι → ℂ) q = (qField b f : QSpace ι → ℂ) q * (φ : QSpace ι → ℂ) q := h1
    rw [h1', ← h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [lintegral_congr_ae hae_w, ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp wLp).norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _), ← DirectIntegral.norm_sq_eq_integral, hnorm_w]

private lemma secondQuantIsometry_norm_fieldOp_sq_eq {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (V : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) {F : FockSpace ℌ₁}
    (h1 : F ∈ createDomain f) (h2 : secondQuantIsometry V F ∈ createDomain (V f)) :
    ‖fieldOp f ⟨F, h1⟩‖ ^ 2 = ‖fieldOp (V f) ⟨secondQuantIsometry V F, h2⟩‖ ^ 2 := by
  have heq := secondQuantIsometry_fieldOp V f ⟨F, h1⟩
  have hsub : (⟨secondQuantIsometry V F, secondQuantIsometry_mem_createDomain V f h1⟩ :
      (fieldOp (V f)).domain) = ⟨secondQuantIsometry V F, h2⟩ := Subtype.ext rfl
  rw [hsub] at heq
  have hn := congrArg norm heq
  rw [(secondQuantIsometry V).norm_map] at hn
  exact congrArg (· ^ 2) hn

private lemma secondQuantIsometry_dGamma_eval_eq {ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (V : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (T₁ : SelfAdjointOperator ℌ₁) (T₂ : SelfAdjointOperator ℌ₂)
    (hT₂0 : T₂.toPMap.IsSemiboundedBelow 0) (F : (dGamma T₁).toPMap.domain)
    (hVF_dom : secondQuantIsometry V F.1 ∈ (dGamma T₂).toPMap.domain)
    (hVF_val : (dGamma T₂).toPMap ⟨secondQuantIsometry V F.1, hVF_dom⟩ =
      secondQuantIsometry V ((dGamma T₁).toPMap F))
    (hVF_q : secondQuantIsometry V F.1 ∈ ((dGamma T₂).form (dGamma_bddBelow_of_nonneg T₂ hT₂0)).domain) :
    (⟪F.1, (dGamma T₁).toPMap F⟫_ℂ).re =
      ((dGamma T₂).form (dGamma_bddBelow_of_nonneg T₂ hT₂0)).eval ⟨secondQuantIsometry V F.1, hVF_q⟩ := by
  rw [(dGamma T₂).form_eval_domain _ ⟨secondQuantIsometry V F.1, hVF_dom⟩, hVF_val,
    (secondQuantIsometry V).inner_map_map]

lemma sharpCutoffData_pi_formFactor_ae_eq_band :
    (sharpCutoffData Real.pi Real.pi_pos).formFactor =ᵐ[volume] bandCouplingData.formFactor := by
  have hsphere : volume (Metric.sphere (0 : Vec3) Real.pi) = 0 :=
    Measure.addHaar_sphere volume (0 : Vec3) Real.pi
  have hae : ∀ᵐ k : Vec3 ∂volume, ‖k‖ ≠ Real.pi := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using hsphere
  have hconst : (2 * Real.pi : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi) ^ 3)⁻¹ := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  filter_upwards [hae] with k hk
  change sharpCutoffFormFactor Real.pi k = bandFormFactor k
  unfold sharpCutoffFormFactor bandFormFactor
  by_cases hlt : ‖k‖ < Real.pi
  · rw [ite_eq_left hlt.le, ite_eq_left hlt, hconst]
  · have hnotle : ¬ ‖k‖ ≤ Real.pi := fun hle => hlt (lt_of_le_of_ne hle hk)
    rw [ite_eq_right hnotle, ite_eq_right hlt]

lemma couplingVec_sharpCutoff_pi_eq_band (x : Vec3) (i : Fin 3) :
    couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i = couplingVec bandCouplingData x i :=
  couplingVec_congr_formFactor sharpCutoffData_pi_formFactor_ae_eq_band x i

private lemma ballFormVec_energy_bound (x : Vec3) (i : Fin 3) (h : bandFreqOp.toPMap.domain) :
    ‖⟪ballFormVec x i, (h : BallFieldSpace)⟫_ℂ‖ ^ 2 ≤
      ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 *
        (⟪(h : BallFieldSpace), bandFreqOp.toPMap h⟫_ℂ).re := by
  have hdom_m : h.1.1 ∈ (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap.domain := by
    rw [multOp_mem_domain_iff]
    exact bandFreqOp_mem_domain h.1
  have hinner_eq : ⟪h.1, bandFreqOp.toPMap h⟫_ℂ =
      ⟪h.1.1, (multOp (volume : Measure Vec3) Vec3C continuous_norm.measurable).toPMap ⟨h.1.1, hdom_m⟩⟫_ℂ := by
    change ⟪h.1.1, (bandFreqOp.toPMap h).1⟫_ℂ = _
    refine congrArg (⟪h.1.1, ·⟫_ℂ) ?_
    apply Lp.ext
    filter_upwards [bandFreqOp_coeFn_ae h,
      multOp_coeFn_ae (volume : Measure Vec3) Vec3C continuous_norm.measurable ⟨h.1.1, hdom_m⟩] with k h1 h2
    exact h1.trans h2.symm
  have hnorm_inv : ‖couplingVecInvSqrtOmega bandCouplingData x i‖ =
      ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ := by
    have hsq : ‖couplingVecInvSqrtOmega bandCouplingData x i‖ ^ 2 =
        ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 := by
      change ‖(couplingVecInvSqrtOmega bandCouplingData x i).toLp‖ ^ 2 =
        ‖(couplingVecInvSqrtOmega bandCouplingData 0 i).toLp‖ ^ 2
      rw [DirectIntegral.norm_sq_eq_integral, DirectIntegral.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [couplingVecInvSqrtOmega_coeFn_ae bandCouplingData x i,
        couplingVecInvSqrtOmega_coeFn_ae bandCouplingData 0 i] with k h1 h2
      rw [h1, h2]
      unfold couplingVecInvSqrtOmegaFun couplingVecFun
      have hphase : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero]
      simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
        norm_smul, norm_mul, norm_one, hphase]
    nlinarith [norm_nonneg (couplingVecInvSqrtOmega bandCouplingData x i),
      norm_nonneg (couplingVecInvSqrtOmega bandCouplingData 0 i)]
  rw [hinner_eq, ← hnorm_inv]
  exact multOp_inner_sq_le (volume : Measure Vec3) Vec3C continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k)
    (couplingVec bandCouplingData x i).toLp
    (couplingVecInvSqrtOmega bandCouplingData x i).toLp
    (norm_couplingVec_le_sqrt_mul_invSqrtOmega bandCouplingData x i) ⟨h.1.1, hdom_m⟩

lemma bandFreqOp_form_domain_le_createDomain (x : Vec3) (i : Fin 3) :
    ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain ≤
      createDomain (ballFormVec x i) :=
  dGamma_form_domain_le_createDomain bandFreqOp bandFreqOp_isSemiboundedBelow_zero
    (ballFormVec x i) (ballFormVec_energy_bound x i)

/-- Pointwise norm `‖A_i^{<π}(x) ψ‖` on `Q(dΓ(bandFreqOp))`, encapsulating the `BallFieldSpace`
field operator so `ℝ`-level tactics do not unfold `BallFieldSpace`. -/
def bandFieldNorm (x : Vec3) (i : Fin 3)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) : ℝ :=
  ‖fieldOp (ballFormVec x i) ⟨ψ.1, bandFreqOp_form_domain_le_createDomain x i ψ.2⟩‖

lemma bandFieldNorm_nonneg (x : Vec3) (i : Fin 3)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    0 ≤ bandFieldNorm x i ψ := norm_nonneg _

lemma bandFieldNorm_smul_real_sq (x : Vec3) (i : Fin 3) (t : ℝ)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    bandFieldNorm x i ((t : ℂ) • ψ) ^ 2 = t ^ 2 * bandFieldNorm x i ψ ^ 2 :=
  norm_fieldOp_smul_real_sq (ballFormVec x i) t _ _

lemma abs_bandFieldNorm_sub_le (x : Vec3) (i : Fin 3)
    (w z : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    |bandFieldNorm x i w - bandFieldNorm x i z| ≤ bandFieldNorm x i (w - z) := by
  unfold bandFieldNorm
  have hsub := fieldOp_sub_eq (ballFormVec x i) (bandFreqOp_form_domain_le_createDomain x i w.2)
    (bandFreqOp_form_domain_le_createDomain x i z.2)
    (bandFreqOp_form_domain_le_createDomain x i (w - z).2)
  exact (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm hsub)

lemma bandFieldNorm_congr_sq (x : Vec3) (i : Fin 3)
    {ψ₁ ψ₂ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain}
    (heq : ψ₁.1 = ψ₂.1) :
    bandFieldNorm x i ψ₁ ^ 2 = bandFieldNorm x i ψ₂ ^ 2 :=
  fieldOp_congr_arg_norm_sq (ballFormVec x i) heq _ _

lemma norm_fieldOp_ballFormVec_sq_le (x : Vec3) (i : Fin 3)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    bandFieldNorm x i ψ ^ 2 ≤
      4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 *
        ((dGamma bandFreqOp).form
          (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ +
      2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  unfold bandFieldNorm
  have h := norm_fieldOp_sq_le_dGamma_form bandFreqOp bandFreqOp_isSemiboundedBelow_zero
    (ballFormVec x i) (ballFormVec_energy_bound x i) ψ
  rwa [norm_ballFormVec_eq_zero x i] at h

/-- Band-space quadratic energy `q_{dΓ(ω_{<π})}[ψ] + g ∫ ρ(x) ∑_i ‖A_i(x) ψ‖² dx` on
`Q(dΓ(bandFreqOp))`. -/
def bandFieldEval (g : ℝ) (ρ : Vec3 → ℝ)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) : ℝ :=
  ((dGamma bandFreqOp).form
    (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ +
  g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2

/-- **Q-Space Tonelli Identity on `BallFieldSpace`**: for any `ballFieldConj`-real basis `b`,
`supp ρ ⊆ closedCenteredCube n_e`, and any `φ` with `U.symm φ ∈ Q(dΓ(bandFreqOp))`, the Q-space
potential integral equals `ENNReal.ofReal` of the Fock field-operator integral, and the integrand
`x ↦ ρ x * ∑_i ‖fieldOp (ballFormVec x i) ψ‖²` is integrable on `ℝ³`. -/
private lemma qSpace_rhoPotential_lintegral_eq_bandField {ι : Type*}
    (b : HilbertBasis ι ℂ BallFieldSpace) (hb : ∀ m : ι, ballFieldConj.IsReal (b m))
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (φ : Lp ℂ 2 (qMeasure ι))
    (hψ : (wisEquiv ballFieldConj b hb).symm φ ∈ ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    let ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain :=
      ⟨(wisEquiv ballFieldConj b hb).symm φ, hψ⟩
    Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) volume ∧
    ∫⁻ q, ENNReal.ofReal
        (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
          ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι =
      ENNReal.ofReal (g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) := by
  intro ψ
  -- Measurable nonnegative representatives for Tonelli on `QSpace ι × Vec3`.
  let G_raw : QSpace ι × Vec3 → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (ρ p.2 * ‖bandExtField b n_e hn p.1 p.2‖ ^ 2 * ‖(φ : QSpace ι → ℂ) p.1‖ ^ 2)
  have hG_aemeas : AEMeasurable G_raw ((qMeasure ι).prod (volume : Measure Vec3)) := by
    have hρ_m : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => ρ p.2) ((qMeasure ι).prod volume) :=
      hρ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hA_m : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => bandExtField b n_e hn p.1 p.2)
        ((qMeasure ι).prod volume) :=
      (aestronglyMeasurable_bandExtField b n_e hn).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving
    have hφ_m : AEStronglyMeasurable (fun p : QSpace ι × Vec3 => (φ : QSpace ι → ℂ) p.1)
        ((qMeasure ι).prod volume) :=
      (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hρ_m.mul (hA_m.norm.pow 2)).mul (hφ_m.norm.pow 2)).aemeasurable
  -- Evaluate the `q`-outer / `x`-inner iterated integral.
  have hLHS : ENNReal.ofReal g * ∫⁻ q, (∫⁻ x, G_raw (q, x) ∂volume) ∂qMeasure ι =
      ∫⁻ q, ENNReal.ofReal
        (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
          ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [G_raw]
    have hAeq : ∀ x : Vec3, bandExtField b n_e hn q x =
        aExt n_e hn ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) x := fun _ => rfl
    have hint_q : Integrable (fun x : Vec3 =>
        ρ x * ‖bandExtField b n_e hn q x‖ ^ 2 * ‖(φ : QSpace ι → ℂ) q‖ ^ 2) volume :=
      (integrable_rho_mul_norm_aExt_sq hn hρ_int _).mul_const _
    have hnn_q : ∀ᵐ x ∂volume, 0 ≤ ρ x * ‖bandExtField b n_e hn q x‖ ^ 2 * ‖(φ : QSpace ι → ℂ) q‖ ^ 2 :=
      Eventually.of_forall fun x => mul_nonneg (mul_nonneg (hρ_nn x) (sq_nonneg _)) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_q hnn_q, ← ENNReal.ofReal_mul hg]
    congr 1
    rw [integral_mul_const]
    unfold rhoPotential
    simp_rw [hAeq]; ring
  -- Evaluate the `x`-fiber integral for EVERY `x : Vec3`.
  have hfiber : ∀ x : Vec3,
      ∫⁻ q, G_raw (q, x) ∂qMeasure ι =
        ENNReal.ofReal (ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) := by
    intro x
    by_cases hx : x ∈ closedCenteredCube n_e
    · have hcomp : ∀ i : Fin 3,
          ∫⁻ q, ENNReal.ofReal
              (((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q ⟨x, hx⟩ i) ^ 2 *
                ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι =
            ENNReal.ofReal (bandFieldNorm x i ψ ^ 2) := fun i =>
        qSpace_fieldOp_norm_sq_lintegral ballFieldConj b hb (ballFormVec x i)
          (ballFormVec_isReal x i) φ
          (fun q => (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q ⟨x, hx⟩ i)
          (bandContField_eval_ae b hb n_e hn ⟨x, hx⟩ i)
          (bandFreqOp_form_domain_le_createDomain x i ψ.2)
      let f_i : Fin 3 → QSpace ι → ℝ≥0∞ := fun i q =>
        ENNReal.ofReal
          (((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q ⟨x, hx⟩ i) ^ 2 *
            ‖(φ : QSpace ι → ℂ) q‖ ^ 2)
      have hG_eq : ∀ q, G_raw (q, x) = ENNReal.ofReal (ρ x) * ∑ i : Fin 3, f_i i q := fun q => by
        dsimp only [G_raw, f_i]
        rw [bandExtField_of_mem b hn q hx, EuclideanSpace.norm_sq_eq, mul_assoc, Finset.sum_mul,
          ENNReal.ofReal_mul (hρ_nn x),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      have hae_meas_i : ∀ i : Fin 3, AEMeasurable (f_i i) (qMeasure ι) := fun i => by
        have hev : Continuous (fun a : FieldContSpace n_e => a ⟨x, hx⟩ i) := by
          rw [Metric.continuous_iff]
          intro a ε hε
          refine ⟨ε, hε, fun a' ha' => ?_⟩
          rw [Real.dist_eq]
          have h1 : |a' ⟨x, hx⟩ i - a ⟨x, hx⟩ i| ≤ ‖(a' - a) ⟨x, hx⟩‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((a' - a) ⟨x, hx⟩) i
          have h2 : ‖(a' - a) ⟨x, hx⟩‖ ≤ ‖a' - a‖ := ContinuousMap.norm_coe_le_norm (a' - a) ⟨x, hx⟩
          rw [dist_eq_norm] at ha'
          linarith
        have h1 : AEStronglyMeasurable (fun q : QSpace ι =>
            (bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q ⟨x, hx⟩ i) (qMeasure ι) :=
          hev.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((h1.pow 2).mul ((Lp.aestronglyMeasurable φ).norm.pow 2)).aemeasurable
      calc ∫⁻ q, G_raw (q, x) ∂qMeasure ι
          = ∫⁻ q, ENNReal.ofReal (ρ x) * ∑ i : Fin 3, f_i i q ∂qMeasure ι :=
            lintegral_congr_ae (Eventually.of_forall hG_eq)
        _ = ENNReal.ofReal (ρ x) * ∫⁻ q, ∑ i : Fin 3, f_i i q ∂qMeasure ι :=
            lintegral_const_mul' (ENNReal.ofReal (ρ x)) (fun q => ∑ i : Fin 3, f_i i q)
              ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (ρ x) * ∑ i : Fin 3, ∫⁻ q, f_i i q ∂qMeasure ι := by
            rw [lintegral_finsetSum' Finset.univ fun i _ => hae_meas_i i]
        _ = ENNReal.ofReal (ρ x) * ∑ i : Fin 3, ENNReal.ofReal (bandFieldNorm x i ψ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => hcomp i
        _ = ENNReal.ofReal (ρ x) * ENNReal.ofReal (∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        _ = ENNReal.ofReal (ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) :=
            (ENNReal.ofReal_mul (hρ_nn x)).symm
    · have hρ0 : ρ x = 0 := hρ_supp x hx
      simp [G_raw, hρ0]
  -- Extract `Integrable` of `x ↦ ρ x * ∑_i (bandFieldNorm x i ψ)²` directly from Tonelli measurability + uniform bound!
  have hmeas_rhs : AEMeasurable (fun x : Vec3 =>
      ENNReal.ofReal (ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2)) volume :=
    hG_aemeas.lintegral_prod_left'.congr (Eventually.of_forall hfiber)
  have haesm_rhs : AEStronglyMeasurable (fun x : Vec3 =>
      ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) volume := by
    have hm := (ENNReal.measurable_toReal.comp_aemeasurable hmeas_rhs).aestronglyMeasurable
    refine hm.congr (Eventually.of_forall fun x => ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  set M_ψ : ℝ := (∑ i : Fin 3, 4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2) *
      ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ +
    (∑ i : Fin 3, 2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2) * ‖ψ.1‖ ^ 2
  have hint_rhs : Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) volume := by
    refine (hρ_int.norm.const_mul M_ψ).mono' haesm_rhs (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (hρ_nn x), mul_comm M_ψ]
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nn x)
    calc ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2
        ≤ ∑ i : Fin 3, (4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 *
            ((dGamma bandFreqOp).form
              (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ +
            2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2 * ‖ψ.1‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => norm_fieldOp_ballFormVec_sq_le x i ψ
      _ = M_ψ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  refine ⟨hint_rhs, ?_⟩
  rw [← hLHS, lintegral_lintegral_swap hG_aemeas]
  simp_rw [hfiber]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul hg]

private lemma formSpace_sub_val {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : SemiboundedForm H) (hγ : q.IsCoerciveShift 1)
    (w z : SemiboundedForm.FormSpace q 1 hγ) : (w - z).val = w.val - z.val := rfl

private lemma fieldOp_congr_vec_norm_sq {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] {a b : ℌ} (hab : a = b) {w : FockSpace ℌ}
    (h1 : w ∈ createDomain a) (h2 : w ∈ createDomain b) :
    ‖fieldOp a ⟨w, h1⟩‖ ^ 2 = ‖fieldOp b ⟨w, h2⟩‖ ^ 2 := by
  subst hab; rfl

/-- Generic local-Lipschitz continuity of `z ↦ ∫ ρ(x) ∑_i N(x, i, z)² dx` on any normed group `Z`. -/
private lemma continuous_integral_rho_sum_sq {Z : Type*} [NormedAddCommGroup Z]
    {ρ : Vec3 → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (N : Vec3 → Fin 3 → Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hN_nn : ∀ x i z, 0 ≤ N x i z)
    (hN_bd : ∀ x i z, N x i z ≤ M * ‖z‖)
    (hN_sub : ∀ x i w z, |N x i w - N x i z| ≤ N x i (w - z))
    (hint : ∀ z, Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, N x i z ^ 2) volume) :
    Continuous (fun z : Z => ∫ x : Vec3, ρ x * ∑ i : Fin 3, N x i z ^ 2) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  set Iρ : ℝ := ∫ x : Vec3, ρ x
  have hIρ_nn : 0 ≤ Iρ := integral_nonneg hρ_nn
  set L : ℝ := Iρ * (3 * M ^ 2 * (2 * ‖z‖ + 1)) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ Iρ * (3 * M ^ 2 * (2 * ‖z‖ + 1)) := by positivity
    linarith
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL_pos), fun w hwz => ?_⟩
  have hdist1 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hwz (min_le_left _ _)
  have hdistL : ‖w - z‖ < ε / L := by simpa [dist_eq_norm] using lt_of_lt_of_le hwz (min_le_right _ _)
  have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by linarith [norm_sub_norm_le w z]
  rw [Real.dist_eq, ← integral_sub (hint w) (hint z)]
  have hbound : |∫ x : Vec3, (ρ x * ∑ i : Fin 3, N x i w ^ 2 - ρ x * ∑ i : Fin 3, N x i z ^ 2)| ≤
      Iρ * (3 * M ^ 2 * (2 * ‖z‖ + 1)) * ‖w - z‖ := by
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono ((hint w).sub (hint z)).abs
      (hρ_int.mul_const (3 * M ^ 2 * (2 * ‖z‖ + 1) * ‖w - z‖)) fun x => by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hρ_nn x)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nn x)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin 3, |N x i w ^ 2 - N x i z ^ 2|
          ≤ ∑ _i : Fin 3, M ^ 2 * (2 * ‖z‖ + 1) * ‖w - z‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hN_nn x i w) (hN_nn x i z))]
            have h1 : |N x i w - N x i z| ≤ M * ‖w - z‖ :=
              (hN_sub x i w z).trans (hN_bd x i (w - z))
            have h2 : N x i w + N x i z ≤ M * (2 * ‖z‖ + 1) := by
              have hw1 := hN_bd x i w
              have hz1 := hN_bd x i z
              nlinarith
            calc (N x i w + N x i z) * |N x i w - N x i z|
                ≤ (M * (2 * ‖z‖ + 1)) * (M * ‖w - z‖) :=
                  mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
              _ = M ^ 2 * (2 * ‖z‖ + 1) * ‖w - z‖ := by ring
        _ = 3 * M ^ 2 * (2 * ‖z‖ + 1) * ‖w - z‖ := by simp; ring
    simp only [Pi.sub_apply] at hmono
    rw [integral_mul_const] at hmono
    linarith
  have h1 : Iρ * (3 * M ^ 2 * (2 * ‖z‖ + 1)) * ‖w - z‖ ≤ L * ‖w - z‖ := by
    have : 0 ≤ ‖w - z‖ := norm_nonneg _
    dsimp only [L]; nlinarith
  have h2 : L * ‖w - z‖ < ε := (lt_div_iff₀' hL_pos).mp hdistL
  linarith

private lemma integrable_bandFieldNorm_sq {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) volume := by
  obtain ⟨ι, b, hb⟩ := exists_real_hilbertBasis ballFieldConj
  have hsymm : (wisEquiv ballFieldConj b hb).symm (wisEquiv ballFieldConj b hb ψ.1) ∈
      ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain := by
    rw [LinearIsometryEquiv.symm_apply_apply]; exact ψ.2
  have h := (qSpace_rhoPotential_lintegral_eq_bandField b hb hn hg hρ_nn hρ_int hρ_supp
    (wisEquiv ballFieldConj b hb ψ.1) hsymm).1
  have hfun : (fun x : Vec3 => ρ x * ∑ i : Fin 3,
        bandFieldNorm x i ⟨(wisEquiv ballFieldConj b hb).symm (wisEquiv ballFieldConj b hb ψ.1), hsymm⟩ ^ 2) =
      fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2 := by
    funext x
    exact congrArg (ρ x * ·) (Finset.sum_congr rfl fun i _ =>
      bandFieldNorm_congr_sq x i (LinearIsometryEquiv.symm_apply_apply _ _))
  exact hfun ▸ h

/-- Continuity of `bandFieldEval g ρ` on the form Hilbert space `FormSpace ((dGamma bandFreqOp).form _) 1`. -/
private lemma continuous_bandFieldEval {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (hγ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).IsCoerciveShift 1) :
    Continuous (fun z : SemiboundedForm.FormSpace ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)) 1 hγ =>
      bandFieldEval g ρ z.val) := by
  let q0 := (dGamma bandFreqOp).form
    (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)
  have hint_all : ∀ z : SemiboundedForm.FormSpace q0 1 hγ,
      Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i z.val ^ 2) volume :=
    fun z => integrable_bandFieldNorm_sq hn hg hρ_nn hρ_int hρ_supp z.val
  have hcont_q0 : Continuous (fun z : SemiboundedForm.FormSpace q0 1 hγ => q0.eval z.val) :=
    continuous_form_eval_on_formSpace q0 hγ
  set C1 : ℝ := ∑ j : Fin 3, 4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 j‖ ^ 2
  set C2 : ℝ := ∑ j : Fin 3, 2 * ‖couplingVec bandCouplingData 0 j‖ ^ 2
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => by positivity
  have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => by positivity
  set C_A : ℝ := C1 + C2
  have hCA_nn : 0 ≤ C_A := add_nonneg hC1_nn hC2_nn
  have hA_bd : ∀ (x : Vec3) (i : Fin 3) (z : SemiboundedForm.FormSpace q0 1 hγ),
      bandFieldNorm x i z.val ≤ Real.sqrt C_A * ‖z‖ := fun x i z => by
    have hsq : bandFieldNorm x i z.val ^ 2 ≤ C_A * ‖z‖ ^ 2 := by
      have h1 : bandFieldNorm x i z.val ^ 2 ≤
          4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 * q0.eval z.val +
            2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2 * ‖z.val.1‖ ^ 2 :=
        norm_fieldOp_ballFormVec_sq_le x i z.val
      have hqnn : 0 ≤ q0.eval z.val :=
        dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero z.val
      have hle1 : 4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 ≤ C1 :=
        Finset.single_le_sum (f := fun j : Fin 3 => 4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 j‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hle2 : 2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2 ≤ C2 :=
        Finset.single_le_sum (f := fun j : Fin 3 => 2 * ‖couplingVec bandCouplingData 0 j‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hz_sq : ‖z‖ ^ 2 = q0.eval z.val + ‖z.val.1‖ ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
      calc bandFieldNorm x i z.val ^ 2
          ≤ 4 * ‖couplingVecInvSqrtOmega bandCouplingData 0 i‖ ^ 2 * q0.eval z.val +
              2 * ‖couplingVec bandCouplingData 0 i‖ ^ 2 * ‖z.val.1‖ ^ 2 := h1
        _ ≤ C1 * q0.eval z.val + C2 * ‖z.val.1‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hle1 hqnn)
              (mul_le_mul_of_nonneg_right hle2 (sq_nonneg _))
        _ ≤ (C1 + C2) * (q0.eval z.val + ‖z.val.1‖ ^ 2) := by
            have h12 : 0 ≤ C1 * ‖z.val.1‖ ^ 2 := mul_nonneg hC1_nn (sq_nonneg _)
            have h21 : 0 ≤ C2 * q0.eval z.val := mul_nonneg hC2_nn hqnn
            linarith
        _ = C_A * ‖z‖ ^ 2 := by rw [hz_sq]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (bandFieldNorm_nonneg x i z.val), Real.sqrt_mul hCA_nn,
      Real.sqrt_sq (norm_nonneg z)] at hsqrt
  have hcont_int := continuous_integral_rho_sum_sq (Z := SemiboundedForm.FormSpace q0 1 hγ)
    hρ_nn hρ_int (fun x i z => bandFieldNorm x i z.val) (Real.sqrt C_A) (Real.sqrt_nonneg _)
    (fun x i z => bandFieldNorm_nonneg x i z.val) hA_bd
    (fun x i w z => (abs_bandFieldNorm_sub_le x i w.val z.val).trans_eq
      (congrArg (bandFieldNorm x i) (formSpace_sub_val q0 hγ w z).symm))
    hint_all
  exact hcont_q0.add (continuous_const.mul hcont_int)

/-- Continuity of `(contFieldForm Real.pi ...).eval` on `FormSpace ((Hf 3).form _) 1`. -/
private lemma continuous_contFieldForm_eval {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    Continuous (fun z : SemiboundedForm.FormSpace ((Hf 3).form (Hf_bddBelow 3)) 1
      (Hf_form_isCoerciveShift_one 3) =>
      (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).eval z.val) := by
  let data := sharpCutoffData Real.pi Real.pi_pos
  let q0 := (Hf 3).form (Hf_bddBelow 3)
  let q := contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int
  have hγ0 : q0.IsCoerciveShift 1 := Hf_form_isCoerciveShift_one 3
  have hγ : q.IsCoerciveShift 1 := fun Ψ => by
    rw [contFieldForm_eval]
    have h1 := Hf_form_eval_nonneg Ψ
    have h2 : 0 ≤ g * ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
        ‖fieldOp (couplingVec data x μ) ⟨Ψ.1, Hf_form_domain_le_createDomain_couplingVec data x μ Ψ.2⟩‖ ^ 2 :=
      mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    linarith
  let Iρ : ℝ := ∫ x : Vec3, ρ x
  have hIρ_nn : 0 ≤ Iρ := integral_nonneg hρ_nn
  let C_H : ℝ := g * Iρ * ∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2
  let C_0 : ℝ := g * Iρ * ∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2
  let c₂ : ℝ := 1 + C_H + C_0
  have hCH_nn : 0 ≤ C_H := mul_nonneg (mul_nonneg hg hIρ_nn) (Finset.sum_nonneg fun _ _ => by positivity)
  have hC0_nn : 0 ≤ C_0 := mul_nonneg (mul_nonneg hg hIρ_nn) (Finset.sum_nonneg fun _ _ => by positivity)
  have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; linarith
  have haesm_f : ∀ (z : SemiboundedForm.FormSpace q0 1 hγ0) (μ : Fin 3),
      AEStronglyMeasurable (fun x : Vec3 =>
        fieldOp (couplingVec data x μ) ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩)
        volume := fun z μ => by
    let f : Vec3 → PFFockSpace := fun x =>
      fieldOp (couplingVec data x μ) ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩
    let B : ℕ → Set Vec3 := fun n => Metric.ball (0 : Vec3) ((n : ℝ) + 1)
    have hBm : ∀ n, MeasurableSet (B n) := fun _ => Metric.isOpen_ball.measurableSet
    have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable ((B n).indicator f) volume := fun n => by
      have hfin : volume (B n) < ⊤ := measure_ball_lt_top
      have hg_mem : MemLp ((B n).indicator (fun _ : Vec3 => (1 : ℂ))) 2 (volume : Measure Vec3) :=
        memLp_indicator_const 2 (hBm n).nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne)
      obtain ⟨hdom, hae⟩ := fullFieldMultOp_lpSmulVec data μ (hg_mem.toLp _) z.val
      refine (Lp.aestronglyMeasurable (fullFieldMultOp data μ ⟨_, hdom⟩)).congr ?_
      filter_upwards [hae, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ B n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_smul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_smul]
    refine aestronglyMeasurable_of_tendsto_ae atTop hfn_meas (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    have hx : x ∈ B n := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (Set.indicator_of_mem hx f).symm
  let L : SemiboundedForm.FormSpace q0 1 hγ0 →L[ℂ] SemiboundedForm.FormSpace q 1 hγ :=
    LinearMap.mkContinuous
      ({ toFun := fun z => ⟨z.val⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        SemiboundedForm.FormSpace q0 1 hγ0 →ₗ[ℂ] SemiboundedForm.FormSpace q 1 hγ)
      (Real.sqrt c₂) fun z => by
        change ‖(⟨z.val⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ≤ Real.sqrt c₂ * ‖z‖
        have hsq : ‖(⟨z.val⟩ : SemiboundedForm.FormSpace q 1 hγ)‖ ^ 2 ≤ c₂ * ‖z‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq, contFieldForm_eval]
          have hsum_bd : ∀ x : Vec3,
              ∑ μ : Fin 3, ‖fieldOp (couplingVec data x μ)
                  ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩‖ ^ 2 ≤
                (∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) * q0.eval z.val +
                (∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖z.val.1‖ ^ 2 := fun x => by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun μ _ => norm_fieldOp_couplingVec_sq_le_Hf_form data x μ z.val
          set M : ℝ := (∑ μ : Fin 3, 4 * ‖couplingVecInvSqrtOmega data 0 μ‖ ^ 2) * q0.eval z.val +
            (∑ μ : Fin 3, 2 * ‖couplingVec data 0 μ‖ ^ 2) * ‖z.val.1‖ ^ 2
          have hint_lhs : Integrable (fun x : Vec3 => ρ x * ∑ μ : Fin 3,
              ‖fieldOp (couplingVec data x μ)
                ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩‖ ^ 2) volume := by
            refine (hρ_int.norm.const_mul M).mono'
              (hρ_int.aestronglyMeasurable.mul
                (Finset.aestronglyMeasurable_sum Finset.univ fun μ _ => (haesm_f z μ).norm.pow 2))
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
              Real.norm_eq_abs, abs_of_nonneg (hρ_nn x), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hsum_bd x) (hρ_nn x)
          have hint_le : ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
                ‖fieldOp (couplingVec data x μ)
                  ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩‖ ^ 2 ≤
              Iρ * M := by
            calc ∫ x : Vec3, ρ x * ∑ μ : Fin 3,
                  ‖fieldOp (couplingVec data x μ)
                    ⟨z.val.1, Hf_form_domain_le_createDomain_couplingVec data x μ z.val.2⟩‖ ^ 2
                ≤ ∫ x : Vec3, ρ x * M :=
                  integral_mono hint_lhs (hρ_int.mul_const M) fun x =>
                    mul_le_mul_of_nonneg_left (hsum_bd x) (hρ_nn x)
              _ = Iρ * M := integral_mul_const M ρ
          have hmul := mul_le_mul_of_nonneg_left hint_le hg
          have heq_M : g * (Iρ * M) = C_H * q0.eval z.val + C_0 * ‖z.val.1‖ ^ 2 := by
            dsimp only [C_H, C_0, M]; ring
          rw [heq_M] at hmul
          have hq0_nn := Hf_form_eval_nonneg z.val
          have hN_nn : 0 ≤ ‖z.val.1‖ ^ 2 := sq_nonneg _
          dsimp only [c₂]
          nlinarith
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc₂_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have heq : (fun z : SemiboundedForm.FormSpace q0 1 hγ0 => q.eval z.val) =
      fun z => ‖L z‖ ^ 2 - ‖(SemiboundedForm.FormSpace.toHilbert q0 1 hγ0 z)‖ ^ 2 := by
    funext z
    rw [SemiboundedForm.FormSpace.norm_sq_eq]
    change q.eval z.val = (q.eval z.val + 1 * ‖z.val.1‖ ^ 2) - ‖z.val.1‖ ^ 2
    ring
  rw [heq]
  exact ((L.continuous.norm).pow 2).sub (((SemiboundedForm.FormSpace.toHilbert q0 1 hγ0).continuous.norm).pow 2)

/-- Closed range `R_BT = range ballInclField` of transverse ball modes inside `BallFieldSpace`. -/
private def ballInclRange : Submodule ℂ BallFieldSpace :=
  LinearMap.range ballInclField.toLinearMap

private lemma isClosed_ballInclRange : IsClosed (ballInclRange : Set BallFieldSpace) := by
  have heq : (ballInclRange : Set BallFieldSpace) = Set.range ballInclField := rfl
  rw [heq]
  exact ballInclField.isometry.isClosedEmbedding.isClosed_range

private instance : CompleteSpace ballInclRange :=
  isClosed_ballInclRange.completeSpace_coe

private instance : ballInclRange.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace ballInclRange

private def ballInclRangeEquiv : BallTransverse ≃ₗᵢ[ℂ] ballInclRange :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f => ⟨ballInclField f, ⟨f, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (ballInclField.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (ballInclField.map_smul _ _)
      norm_map' := fun f => ballInclField.norm_map f }
    (fun ⟨_, ⟨f, hf⟩⟩ => ⟨f, Subtype.ext hf⟩)

/-- Orthogonal split `BallFieldSpace ≃ₗᵢ[ℂ] WithLp 2 (BallTransverse × ballInclRangeᗮ)`. -/
private def bandSplitFieldEquiv :
    BallFieldSpace ≃ₗᵢ[ℂ] WithLp 2 (BallTransverse × ballInclRangeᗮ) :=
  (submoduleOrthSplitEquiv ballInclRange).symm.trans
    { toFun := fun p => WithLp.toLp 2 (ballInclRangeEquiv.symm p.ofLp.1, p.ofLp.2)
      invFun := fun p => WithLp.toLp 2 (ballInclRangeEquiv p.ofLp.1, p.ofLp.2)
      left_inv := fun p => by apply WithLp.ofLp_injective; ext1 <;> simp
      right_inv := fun p => by apply WithLp.ofLp_injective; ext1 <;> simp
      map_add' := fun _ _ => by apply WithLp.ofLp_injective; ext1 <;> simp
      map_smul' := fun _ _ => by apply WithLp.ofLp_injective; ext1 <;> simp
      norm_map' := fun p => by
        change ‖WithLp.toLp 2 (ballInclRangeEquiv.symm p.ofLp.1, p.ofLp.2)‖ = ‖p‖
        have hsq : ‖WithLp.toLp 2 (ballInclRangeEquiv.symm p.ofLp.1, p.ofLp.2)‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          change ‖ballInclRangeEquiv.symm p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
          rw [ballInclRangeEquiv.symm.norm_map]
        nlinarith [norm_nonneg (WithLp.toLp 2 (ballInclRangeEquiv.symm p.ofLp.1, p.ofLp.2)), norm_nonneg p] }

private lemma bandSplitFieldEquiv_symm_apply (p : WithLp 2 (BallTransverse × ballInclRangeᗮ)) :
    bandSplitFieldEquiv.symm p = ballInclField p.ofLp.1 + (p.ofLp.2 : BallFieldSpace) := rfl

private lemma bandSplitFieldEquiv_ballIncl (f : BallTransverse) :
    bandSplitFieldEquiv (ballInclField f) = WithLp.toLp 2 (f, (0 : ballInclRangeᗮ)) := by
  apply bandSplitFieldEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, bandSplitFieldEquiv_symm_apply]
  exact (add_zero _).symm

private lemma bandSplitFieldEquiv_ballFormVec (x : Vec3) (i : Fin 3) :
    bandSplitFieldEquiv (ballFormVec x i) = WithLp.toLp 2 (ballCouplingVec x i, (0 : ballInclRangeᗮ)) :=
  bandSplitFieldEquiv_ballIncl (ballCouplingVec x i)

private lemma bandFreqCLM_mem_ballInclRange_orth (v : ballInclRangeᗮ) :
    bandFreqCLM (v : BallFieldSpace) ∈ ballInclRangeᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨f, rfl⟩
  change ⟪ballInclField f, bandFreqCLM (v : BallFieldSpace)⟫_ℂ = 0
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 bandFreqCLM_isSelfAdjoint)
    (ballInclField f) (v : BallFieldSpace)
  change ⟪bandFreqCLM (ballInclField f), (v : BallFieldSpace)⟫_ℂ =
    ⟪ballInclField f, bandFreqCLM (v : BallFieldSpace)⟫_ℂ at hsym
  rw [← hsym]
  have h1 : bandFreqCLM (ballInclField f) = ballInclField (ballTransverseFreqCLM f) :=
    congrArg (fun L => L f) bandFreqCLM_comp_ballInclField
  rw [h1]
  exact (Submodule.mem_orthogonal _ _).1 v.2 _ ⟨ballTransverseFreqCLM f, rfl⟩

private def bandPerpFreqCLM : ballInclRangeᗮ →L[ℂ] ballInclRangeᗮ :=
  LinearMap.mkContinuous
    ({ toFun := fun v => ⟨bandFreqCLM (v : BallFieldSpace), bandFreqCLM_mem_ballInclRange_orth v⟩
       map_add' := fun u v => Subtype.ext (bandFreqCLM.map_add u.1 v.1)
       map_smul' := fun c v => Subtype.ext (bandFreqCLM.map_smul c v.1) } :
      ballInclRangeᗮ →ₗ[ℂ] ballInclRangeᗮ)
    ‖bandFreqCLM‖
    fun v => bandFreqCLM.le_opNorm v.1

private lemma bandPerpFreqCLM_isSelfAdjoint : IsSelfAdjoint bandPerpFreqCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact bandFreqCLM_isSelfAdjoint.isSymmetric u.1 v.1

private def bandPerpFreqOp : SelfAdjointOperator ballInclRangeᗮ :=
  SelfAdjointOperator.ofCLM bandPerpFreqCLM bandPerpFreqCLM_isSelfAdjoint

private lemma bandPerpFreqOp_isSemiboundedBelow_zero :
    bandPerpFreqOp.toPMap.IsSemiboundedBelow 0 := by
  refine ⟨bandPerpFreqOp.isSymmetric, fun v => ?_⟩
  exact bandFreqOp_isSemiboundedBelow_zero.2 ⟨v.1.1, bandFreqOp_mem_domain v.1.1⟩

private lemma bandSplitFieldEquiv_bandFreqOp_apply (u : bandFreqOp.toPMap.domain) :
    bandSplitFieldEquiv (bandFreqOp.toPMap u) = WithLp.toLp 2
      (ballTransverseFreqOp.toPMap ⟨(bandSplitFieldEquiv u.1).ofLp.1, Submodule.mem_top⟩,
       bandPerpFreqOp.toPMap ⟨(bandSplitFieldEquiv u.1).ofLp.2, Submodule.mem_top⟩) := by
  apply bandSplitFieldEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, bandSplitFieldEquiv_symm_apply]
  have hu : u.1 = ballInclField (bandSplitFieldEquiv u.1).ofLp.1 + ((bandSplitFieldEquiv u.1).ofLp.2 : BallFieldSpace) :=
    (bandSplitFieldEquiv.symm_apply_apply u.1).symm
  have hval : bandFreqOp.toPMap u = bandFreqCLM u.1 :=
    congrArg bandFreqOp.toPMap (Subtype.ext rfl)
  have h1 : bandFreqCLM (ballInclField (bandSplitFieldEquiv u.1).ofLp.1) =
      ballInclField (ballTransverseFreqCLM (bandSplitFieldEquiv u.1).ofLp.1) :=
    congrArg (fun L : BallTransverse →L[ℂ] BallFieldSpace => L (bandSplitFieldEquiv u.1).ofLp.1)
      bandFreqCLM_comp_ballInclField
  calc bandFreqOp.toPMap u
      = bandFreqCLM u.1 := hval
    _ = bandFreqCLM (ballInclField (bandSplitFieldEquiv u.1).ofLp.1) +
        bandFreqCLM ((bandSplitFieldEquiv u.1).ofLp.2 : BallFieldSpace) := by
          conv_lhs => rw [hu]
          exact bandFreqCLM.map_add _ _
    _ = ballInclField (ballTransverseFreqCLM (bandSplitFieldEquiv u.1).ofLp.1) +
        bandFreqCLM ((bandSplitFieldEquiv u.1).ofLp.2 : BallFieldSpace) := by rw [h1]
    _ = ballInclField (ballTransverseFreqOp.toPMap ⟨(bandSplitFieldEquiv u.1).ofLp.1, Submodule.mem_top⟩) +
        (bandPerpFreqOp.toPMap ⟨(bandSplitFieldEquiv u.1).ofLp.2, Submodule.mem_top⟩ : BallFieldSpace) := rfl

/-! #### 4.5 Bridge 1B: `hInfGroundEnergy (rhoCoupling ...) = workingContFieldEnergyFock` -/

private lemma bandFieldEval_smul_real {g : ℝ} {ρ : Vec3 → ℝ} (t : ℝ)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    bandFieldEval g ρ ((t : ℂ) • ψ) = t ^ 2 * bandFieldEval g ρ ψ := by
  unfold bandFieldEval
  have hq_sc : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ((t : ℂ) • ψ) =
      t ^ 2 * ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ := by
    rw [SemiboundedForm.eval_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfun : (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ((t : ℂ) • ψ) ^ 2) =
      fun x : Vec3 => t ^ 2 * (ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2) := by
    funext x
    simp_rw [bandFieldNorm_smul_real_sq x _ t ψ, ← Finset.mul_sum]
    ring
  rw [hq_sc, hfun, integral_const_mul]
  ring

/-- Helper for Direction 1: `h^∞(rhoCoupling) * ‖ψ‖² ≤ bandFieldEval g ρ ψ` on `Q(dΓ(bandFreqOp))`. -/
private lemma hInfGroundEnergy_rhoCoupling_le_bandFieldEval
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) :
    hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) * ‖ψ.1‖ ^ 2 ≤
      bandFieldEval g ρ ψ := by
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  have hE : ∃ u : E.dom, u.1 ≠ 0 := ⟨⟨1, Submodule.mem_top⟩, one_ne_zero⟩
  obtain ⟨ι, b, hb⟩ := exists_real_hilbertBasis ballFieldConj
  have hb' : ∀ m : ι, ballFieldConj.toEquiv (b m) = b m := hb
  let U := wisEquiv ballFieldConj b hb'
  by_cases h0 : ψ.1 = 0
  · rw [h0, norm_zero, sq, mul_zero, mul_zero]
    unfold bandFieldEval
    exact add_nonneg (dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero ψ)
      (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  · have hpos : 0 < ‖ψ.1‖ := norm_pos_iff.2 h0
    let ψn : ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain :=
      ((‖ψ.1‖⁻¹ : ℝ) : ℂ) • ψ
    have hψn_norm : ‖ψn.1‖ = 1 := by
      change ‖((‖ψ.1‖⁻¹ : ℝ) : ℂ) • ψ.1‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    let φn : Lp ℂ 2 (qMeasure ι) := U ψn.1
    have hφn_norm : ‖φn‖ = 1 := by rw [U.norm_map, hψn_norm]
    have hsymm : U.symm φn ∈ ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain := by
      rw [U.symm_apply_apply]; exact ψn.2
    have hton := (qSpace_rhoPotential_lintegral_eq_bandField b hb' hn hg hρ_nn hρ_int hρ_supp φn hsymm).2
    have hExt_le : hInfGroundEnergyExt (hn := hn) E ≤
        dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φn +
        ∫⁻ q, ENNReal.ofReal
          (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
            ‖(φn : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
      rw [hInfGroundEnergyExt_eq_ballField E b hb']
      let e := rhoFormHEquiv hn hg hρ_nn hρ_int
      let eSymmCLM : ℂ →L[ℂ] FormH E := e.symm.toLinearIsometry.toContinuousLinearMap
      let Φn : Lp (FormH E) 2 (qMeasure ι) := eSymmCLM.compLp φn
      have hcomp : (formToHilbert E).compLp Φn = φn := by
        apply Lp.ext
        filter_upwards [(formToHilbert E).coeFn_compLp Φn, eSymmCLM.coeFn_compLp φn] with q h1 h2
        rw [h1, h2]; exact e.apply_symm_apply _
      have hΦn : ‖(formToHilbert E).compLp Φn‖ = 1 := by rw [hcomp, hφn_norm]
      refine (iInf₂_le Φn hΦn).trans_eq ?_
      rw [hcomp, dGammaTensorForm_complex]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [eSymmCLM.coeFn_compLp φn] with q hq
      rw [hq, rhoCoupling_evalForm]
      rfl
    have hdG_eq : dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φn =
        ENNReal.ofReal (((dGamma bandFreqOp).form
          (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ⟨U.symm φn, hsymm⟩) := by
      unfold dGammaQExt; rw [dite_eq_left hsymm]
    have hsum_eq : dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φn +
        ∫⁻ q, ENNReal.ofReal
          (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
            ‖(φn : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι =
        ENNReal.ofReal (bandFieldEval g ρ ⟨U.symm φn, hsymm⟩) := by
      rw [hdG_eq, hton, ← ENNReal.ofReal_add
        (dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero _)
        (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))]
      rfl
    rw [hsum_eq, ← ofReal_hInfGroundEnergy E hE] at hExt_le
    have hnn_eval : 0 ≤ bandFieldEval g ρ ⟨U.symm φn, hsymm⟩ :=
      add_nonneg (dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero _)
        (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hreal : hInfGroundEnergy (hn := hn) E ≤ bandFieldEval g ρ ⟨U.symm φn, hsymm⟩ :=
      (ENNReal.ofReal_le_ofReal_iff hnn_eval).1 hExt_le
    have hsub : (⟨U.symm φn, hsymm⟩ : ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain) = ψn :=
      Subtype.ext (U.symm_apply_apply ψn.1)
    rw [hsub, bandFieldEval_smul_real ‖ψ.1‖⁻¹ ψ, inv_pow] at hreal
    have hmul := mul_le_mul_of_nonneg_right hreal (sq_nonneg ‖ψ.1‖)
    rwa [mul_comm ((‖ψ.1‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_pos hpos 2).ne', mul_one] at hmul

/-- Helper for Direction 1: push `F ∈ D(dΓ(ballTransverseFreqOp))` along `secondQuantIsometry ballInclField`. -/
private lemma hInfGroundEnergy_rhoCoupling_le_ballTransverse
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (F : (dGamma ballTransverseFreqOp).toPMap.domain)
    (hF_cr : ∀ x i, F.1 ∈ createDomain (ballCouplingVec x i)) :
    Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2) volume ∧
    hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) * ‖F.1‖ ^ 2 ≤
      (⟪F.1, (dGamma ballTransverseFreqOp).toPMap F⟫_ℂ).re +
        g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2 := by
  obtain ⟨ι, b, hb⟩ := exists_real_hilbertBasis ballFieldConj
  have hb' : ∀ m : ι, ballFieldConj.toEquiv (b m) = b m := hb
  let U := wisEquiv ballFieldConj b hb'
  obtain ⟨hιF_dom, hιF_val⟩ := secondQuantIsometry_ballInclField_dGamma F
  have hιF_q : secondQuantIsometry ballInclField F.1 ∈ ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain :=
    ((dGamma bandFreqOp).form_hasFormCore_domain _).le_domain hιF_dom
  let ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain :=
    ⟨secondQuantIsometry ballInclField F.1, hιF_q⟩
  have hfield_eq : ∀ x i, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2 =
      bandFieldNorm x i ψ ^ 2 := fun x i =>
    secondQuantIsometry_norm_fieldOp_sq_eq ballInclField (ballCouplingVec x i) (hF_cr x i)
      (bandFreqOp_form_domain_le_createDomain x i ψ.2)
  have hfun_eq : (fun x : Vec3 => ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2) =
      fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2 := by
    funext x; congr 1; exact Finset.sum_congr rfl fun i _ => hfield_eq x i
  have hdG_eq : (⟪F.1, (dGamma ballTransverseFreqOp).toPMap F⟫_ℂ).re =
      ((dGamma bandFreqOp).form
        (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ψ :=
    secondQuantIsometry_dGamma_eval_eq ballInclField ballTransverseFreqOp bandFreqOp
      bandFreqOp_isSemiboundedBelow_zero F hιF_dom hιF_val hιF_q
  have hnorm_eq : ‖F.1‖ = ‖ψ.1‖ := ((secondQuantIsometry ballInclField).norm_map F.1).symm
  have hsymm : U.symm (U ψ.1) ∈ ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain := by
    rw [U.symm_apply_apply]; exact ψ.2
  have hint_ψ := (qSpace_rhoPotential_lintegral_eq_bandField b hb' hn hg hρ_nn hρ_int hρ_supp (U ψ.1) hsymm).1
  have hfun_ψ : (fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ⟨U.symm (U ψ.1), hsymm⟩ ^ 2) =
      fun x : Vec3 => ρ x * ∑ i : Fin 3, bandFieldNorm x i ψ ^ 2 := by
    funext x; congr 1
    exact Finset.sum_congr rfl fun i _ => bandFieldNorm_congr_sq x i (U.symm_apply_apply ψ.1)
  refine ⟨hfun_eq.symm ▸ (hfun_ψ ▸ hint_ψ), ?_⟩
  rw [hnorm_eq, hdG_eq, hfun_eq]
  exact hInfGroundEnergy_rhoCoupling_le_bandFieldEval hn hg hρ_nn hρ_int hρ_supp ψ

/-- Helper for Direction 1: lower bound on the exponential core `S_core ⊆ Q(Hf 3)`. -/
private lemma hInfGroundEnergy_rhoCoupling_le_contFieldForm_core
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (w : PFFockSpace)
    (hw : w ∈ Submodule.span ℂ {z : PFFockSpace | ∃ u : (photonEnergyOp 3).toPMap.domain, z = expVec u.1})
    (hw_q : w ∈ (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain) :
    hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) * ‖w‖ ^ 2 ≤
      (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).eval ⟨w, hw_q⟩ := by
  have hBT_bridge := hInfGroundEnergy_rhoCoupling_le_ballTransverse hn hg hρ_nn hρ_int hρ_supp
  have hcore_op := dGamma_hasCore_expVec (photonEnergyOp 3)
  have hw_dom : w ∈ (Hf 3).toPMap.domain := hcore_op.1 hw
  have hw_cr : ∀ x i, w ∈ createDomain (couplingVec bandCouplingData x i) := fun x i => by
    rw [← couplingVec_sharpCutoff_pi_eq_band x i]
    exact Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i hw_q
  have hsplit := fockSplit_quadForm_ge transverseSplitEquiv (photonEnergyOp 3)
    ballTransverseFreqOp outerTransverseFreqOp outerTransverseFreqOp_isSemiboundedBelow_zero
    (fun u => ⟨fun hu => ⟨Submodule.mem_top, (transverseSplitEquiv_photonEnergyOp_mem_iff u).1 hu⟩,
      fun hu => (transverseSplitEquiv_photonEnergyOp_mem_iff u).2 hu.2⟩)
    transverseSplitEquiv_photonEnergyOp_apply
    (fun x i => couplingVec bandCouplingData x i) ballCouplingVec
    (fun x i => transverseSplitEquiv_ball (ballCouplingVec x i))
    hg hρ_nn (fun F hF => (hBT_bridge F hF).1)
    (hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int))
    (fun F hF => (hBT_bridge F hF).2)
    w hw hw_dom hw_cr
  have hdom_eval : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨w, hw_q⟩ =
      (⟪w, (Hf 3).toPMap ⟨w, hw_dom⟩⟫_ℂ).re :=
    (Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨w, hw_dom⟩
  have hint_eq : ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (couplingVec bandCouplingData x i) ⟨w, hw_cr x i⟩‖ ^ 2 =
      ∫ x : Vec3, ρ x * ∑ i : Fin 3,
        ‖fieldOp (couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i)
          ⟨w, Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i hw_q⟩‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact congrArg (ρ x * ·) (Finset.sum_congr rfl fun i _ =>
      fieldOp_congr_vec_norm_sq (couplingVec_sharpCutoff_pi_eq_band x i).symm _ _)
  rw [contFieldForm_eval]
  change _ ≤ ((Hf 3).form (Hf_bddBelow 3)).eval ⟨w, hw_q⟩ + _
  rw [hdom_eval, ← hint_eq]
  exact hsplit

/-- Direction 1 (`h^∞ ≤ E_field_fock^{ℝ³}`) via `fockSplit_quadForm_ge` on `transverseSplitEquiv`
and `secondQuantIsometry ballInclField`. -/
private lemma hInfGroundEnergy_rhoCoupling_le_workingContFieldEnergyFock
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) ≤
      workingContFieldEnergyFock g hg ρ hρ_nn hρ_int := by
  set c := hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int)
  let S_core : Submodule ℂ PFFockSpace :=
    Submodule.span ℂ {z : PFFockSpace | ∃ u : (photonEnergyOp 3).toPMap.domain, z = expVec u.1}
  have hcore_form : ((Hf 3).form (Hf_bddBelow 3)).HasFormCore S_core :=
    hasFormCore_of_hasCore (Hf 3) (Hf_bddBelow 3) (dGamma_hasCore_expVec (photonEnergyOp 3))
  have hall_ge : ∀ Ψ : (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain,
      c * ‖Ψ.1‖ ^ 2 ≤ (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).eval Ψ := fun Ψ => by
    let q0 := (Hf 3).form (Hf_bddBelow 3)
    have hγ0 : q0.IsCoerciveShift 1 := Hf_form_isCoerciveShift_one 3
    let Ψ0 : SemiboundedForm.FormSpace q0 1 hγ0 := ⟨⟨Ψ.1, Ψ.2⟩⟩
    have hcl := hcore_form.2 1 hγ0 Ψ0
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨u, huS, hulim⟩ := hcl
    have hcont_l : Continuous (fun z : SemiboundedForm.FormSpace q0 1 hγ0 => c * ‖z.val.1‖ ^ 2) :=
      continuous_const.mul (((SemiboundedForm.FormSpace.toHilbert q0 1 hγ0).continuous.norm).pow 2)
    have hcont_r := continuous_contFieldForm_eval hg hρ_nn hρ_int
    exact le_of_tendsto_of_tendsto ((hcont_l.tendsto Ψ0).comp hulim)
      ((hcont_r.tendsto Ψ0).comp hulim)
      (Eventually.of_forall fun n =>
        hInfGroundEnergy_rhoCoupling_le_contFieldForm_core hn hg hρ_nn hρ_int hρ_supp
          (u n).val.1 (huS n) (u n).val.2)
  unfold workingContFieldEnergyFock contFieldEnergyFock SemiboundedForm.formInf
  have hvac : vacuum PFPhotonSpace ∈ (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain (vacuum_mem_dGamma' _)
  refine le_csInf ⟨_, ⟨vacuum PFPhotonSpace, hvac⟩, norm_vacuum, rfl⟩ ?_
  rintro r ⟨Ψ, hΨ1, rfl⟩
  have h := hall_ge Ψ
  rwa [hΨ1, one_pow, mul_one] at h

/-- Helper for Direction 2: vacuum tensor lift `F ↦ fockBandSplitEquiv.symm (F ⊗̂ Ω_{≥π})`. -/
private lemma workingContFieldEnergyFock_le_ballTransverse
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0)
    (F : (dGamma ballTransverseFreqOp).toPMap.domain)
    (hF_cr : ∀ x i, F.1 ∈ createDomain (ballCouplingVec x i)) :
    Integrable (fun x : Vec3 => ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2) volume ∧
    workingContFieldEnergyFock g hg ρ hρ_nn hρ_int * ‖F.1‖ ^ 2 ≤
      (⟪F.1, (dGamma ballTransverseFreqOp).toPMap F⟫_ℂ).re +
        g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2 := by
  set c := workingContFieldEnergyFock g hg ρ hρ_nn hρ_int
  let vac : (dGamma outerTransverseFreqOp).toPMap.domain :=
    ⟨vacuum OuterTransverse, vacuum_mem_dGamma' outerTransverseFreqOp⟩
  obtain ⟨hΨ_dom, hΨ_val⟩ := fockBandSplitEquiv_Hf_mem_and_apply F vac
  let Ψ : PFFockSpace := fockBandSplitEquiv.symm (tmulHilbert F.1 (vacuum OuterTransverse))
  have hΨ_q : Ψ ∈ ((Hf 3).form (Hf_bddBelow 3)).domain :=
    ((Hf 3).form_hasFormCore_domain (Hf_bddBelow 3)).le_domain hΨ_dom
  have hΨ_norm : ‖Ψ‖ = ‖F.1‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_tmulHilbert, norm_vacuum, mul_one]
  have hHf_eq : ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, hΨ_q⟩ =
      (⟪F.1, (dGamma ballTransverseFreqOp).toPMap F⟫_ℂ).re := by
    rw [(Hf 3).form_eval_domain (Hf_bddBelow 3) ⟨Ψ, hΨ_dom⟩,
      ← fockBandSplitEquiv.inner_map_map, hΨ_val,
      fockBandSplitEquiv.apply_symm_apply, dGamma_apply_vacuum_eq_zero,
      tmulHilbert_zero_right, add_zero, inner_tmulHilbert,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_vacuum]
    simp
  have hΨ_cr : ∀ x i, Ψ ∈ createDomain (couplingVec bandCouplingData x i) := fun x i => by
    rw [← couplingVec_sharpCutoff_pi_eq_band x i]
    exact Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i hΨ_q
  have hfield_eq : ∀ x i, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2 =
      ‖fieldOp (couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i)
        ⟨Ψ, Hf_form_domain_le_createDomain_couplingVec (sharpCutoffData Real.pi Real.pi_pos) x i hΨ_q⟩‖ ^ 2 := fun x i => by
    have h1 := fockBandSplitEquiv_fieldOp_band x i ⟨F.1, hF_cr x i⟩ (vacuum OuterTransverse) (hΨ_cr x i)
    have h2 := congrArg norm h1
    rw [fockBandSplitEquiv.norm_map, norm_tmulHilbert, norm_vacuum, mul_one] at h2
    have aux : ∀ {a b : PFPhotonSpace} (hab : a = b) (h1 : Ψ ∈ createDomain a) (h2 : Ψ ∈ createDomain b),
        ‖fieldOp a ⟨Ψ, h1⟩‖ = ‖fieldOp b ⟨Ψ, h2⟩‖ := by rintro _ _ rfl _ _; rfl
    exact congrArg (· ^ 2) (h2.symm.trans (aux (couplingVec_sharpCutoff_pi_eq_band x i).symm _ _))
  refine ⟨(hInfGroundEnergy_rhoCoupling_le_ballTransverse hn hg hρ_nn hρ_int hρ_supp F hF_cr).1, ?_⟩
  have hΨ_cf : Ψ ∈ (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain := hΨ_q
  have hcf_eval : (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).eval ⟨Ψ, hΨ_cf⟩ =
      (⟪F.1, (dGamma ballTransverseFreqOp).toPMap F⟫_ℂ).re +
      g * ∫ x : Vec3, ρ x * ∑ i : Fin 3, ‖fieldOp (ballCouplingVec x i) ⟨F.1, hF_cr x i⟩‖ ^ 2 := by
    rw [contFieldForm_eval]
    change ((Hf 3).form (Hf_bddBelow 3)).eval ⟨Ψ, hΨ_q⟩ + _ = _
    rw [hHf_eq]
    congr 1; congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hfield_eq x i).symm
  rw [← hΨ_norm, ← hcf_eval]
  by_cases h0 : Ψ = 0
  · calc c * ‖Ψ‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero, mul_zero]
      _ ≤ (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).eval ⟨Ψ, hΨ_cf⟩ := by
        rw [contFieldForm_eval]
        exact add_nonneg (Hf_form_eval_nonneg _)
          (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  · have hpos : 0 < ‖Ψ‖ := norm_pos_iff.2 h0
    let Ψn : (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain :=
      ((‖Ψ‖⁻¹ : ℝ) : ℂ) • (⟨Ψ, hΨ_cf⟩ : (contFieldForm Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int).domain)
    have hΨn_norm : ‖Ψn.1‖ = 1 := by
      change ‖((‖Ψ‖⁻¹ : ℝ) : ℂ) • Ψ‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := contFieldEnergyFock_le_eval Real.pi Real.pi_pos g hg ρ hρ_nn hρ_int Ψn hΨn_norm
    rw [SemiboundedForm.eval_smul] at hle
    simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_pow] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖Ψ‖)
    rwa [mul_comm ((‖Ψ‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_pos hpos 2).ne', mul_one] at hmul

/-- Direction 2 (`E_field_fock^{ℝ³} ≤ h^∞`) via `fockSplit_quadForm_ge` on `bandSplitFieldEquiv`
and vacuum tensor lift `F ↦ fockBandSplitEquiv.symm (F ⊗̂ Ω_{≥π})`. -/
private lemma workingContFieldEnergyFock_le_hInfGroundEnergy_rhoCoupling
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    workingContFieldEnergyFock g hg ρ hρ_nn hρ_int ≤
      hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) := by
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  have hE : ∃ u : E.dom, u.1 ≠ 0 := ⟨⟨1, Submodule.mem_top⟩, one_ne_zero⟩
  obtain ⟨ι, b, hb⟩ := exists_real_hilbertBasis ballFieldConj
  have hb' : ∀ m : ι, ballFieldConj.toEquiv (b m) = b m := hb
  let U := wisEquiv ballFieldConj b hb'
  set c := workingContFieldEnergyFock g hg ρ hρ_nn hρ_int
  have hBT_bridge := workingContFieldEnergyFock_le_ballTransverse hn hg hρ_nn hρ_int hρ_supp
  -- Step 2: apply `fockSplit_quadForm_ge` on `bandSplitFieldEquiv` to get `c ‖w‖² ≤ bandFieldEval g ρ w` on `S_band`.
  let S_band : Submodule ℂ (FockSpace BallFieldSpace) :=
    Submodule.span ℂ {z : FockSpace BallFieldSpace | ∃ u : bandFreqOp.toPMap.domain, z = expVec u.1}
  have hcore_op : (dGamma bandFreqOp).toPMap.HasCore S_band := dGamma_hasCore_expVec bandFreqOp
  have hcore_form : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).HasFormCore S_band :=
    hasFormCore_of_hasCore (dGamma bandFreqOp)
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero) hcore_op
  have hSband_ge : ∀ w (hw : w ∈ S_band),
      c * ‖w‖ ^ 2 ≤ bandFieldEval g ρ ⟨w, hcore_form.le_domain hw⟩ := fun w hw => by
    have hw_dom : w ∈ (dGamma bandFreqOp).toPMap.domain := hcore_op.1 hw
    have hw_cr : ∀ x i, w ∈ createDomain (ballFormVec x i) := fun x i =>
      bandFreqOp_form_domain_le_createDomain x i (hcore_form.le_domain hw)
    have hsplit := fockSplit_quadForm_ge bandSplitFieldEquiv bandFreqOp
      ballTransverseFreqOp bandPerpFreqOp bandPerpFreqOp_isSemiboundedBelow_zero
      (fun u => ⟨fun _ => ⟨Submodule.mem_top, Submodule.mem_top⟩, fun _ => bandFreqOp_mem_domain u⟩)
      bandSplitFieldEquiv_bandFreqOp_apply
      ballFormVec ballCouplingVec bandSplitFieldEquiv_ballFormVec
      hg hρ_nn (fun F hF => (hBT_bridge F hF).1) c (fun F hF => (hBT_bridge F hF).2)
      w hw hw_dom hw_cr
    unfold bandFieldEval
    rw [(dGamma bandFreqOp).form_eval_domain _ ⟨w, hw_dom⟩]
    exact hsplit
  -- Step 3: extend from `S_band` to all `ψ ∈ Q(dΓ(bandFreqOp))` by continuity on `FormSpace`.
  have hall_ge : ∀ ψ : ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain,
      c * ‖ψ.1‖ ^ 2 ≤ bandFieldEval g ρ ψ := fun ψ => by
    let q0 := (dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)
    have hγ0 : q0.IsCoerciveShift 1 := fun z => by
      have hnn := dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero z
      linarith
    have hcl := hcore_form.2 1 hγ0 ⟨ψ⟩
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨u, huS, hulim⟩ := hcl
    have hcont_l : Continuous (fun z : SemiboundedForm.FormSpace q0 1 hγ0 => c * ‖z.val.1‖ ^ 2) :=
      continuous_const.mul (((SemiboundedForm.FormSpace.toHilbert q0 1 hγ0).continuous.norm).pow 2)
    have hcont_r := continuous_bandFieldEval hn hg hρ_nn hρ_int hρ_supp hγ0
    exact le_of_tendsto_of_tendsto ((hcont_l.tendsto ⟨ψ⟩).comp hulim)
      ((hcont_r.tendsto ⟨ψ⟩).comp hulim)
      (Eventually.of_forall fun n => hSband_ge (u n).val.1 (huS n))
  -- Step 4: conclude `ENNReal.ofReal c ≤ hInfGroundEnergyExt E`.
  suffices hExt : ENNReal.ofReal c ≤ hInfGroundEnergyExt (hn := hn) E by
    rw [← ofReal_hInfGroundEnergy E hE] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff (hInfGroundEnergy_nonneg E)).1 hExt
  rw [hInfGroundEnergyExt_eq_ballField E b hb']
  refine le_iInf fun Φ => le_iInf fun hΦ => ?_
  let φ : Lp ℂ 2 (qMeasure ι) := (formToHilbert E).compLp Φ
  have hφ_norm : ‖φ‖ = 1 := hΦ
  have hterm_eq : dGammaTensorForm ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φ +
        ∫⁻ q, ENNReal.ofReal (E.evalForm ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q)
          ((Φ : QSpace ι → FormH E) q)) ∂qMeasure ι =
      dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φ +
        ∫⁻ q, ENNReal.ofReal
          (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
            ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι := by
    rw [dGammaTensorForm_complex]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(formToHilbert E).coeFn_compLp Φ] with q hq
    have hq' : (φ : QSpace ι → ℂ) q = ((Φ : QSpace ι → FormH E) q).val.1 := hq
    rw [hq', rhoCoupling_evalForm]
  change ENNReal.ofReal c ≤ dGammaTensorForm ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φ + _
  rw [hterm_eq]
  by_cases hψ : U.symm φ ∈ ((dGamma bandFreqOp).form
      (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).domain
  · have hdG : dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φ =
        ENNReal.ofReal (((dGamma bandFreqOp).form
          (dGamma_bddBelow_of_nonneg bandFreqOp bandFreqOp_isSemiboundedBelow_zero)).eval ⟨U.symm φ, hψ⟩) := by
      unfold dGammaQExt; rw [dite_eq_left hψ]
    have hton := (qSpace_rhoPotential_lintegral_eq_bandField b hb' hn hg hρ_nn hρ_int hρ_supp φ hψ).2
    have hsum_eq : dGammaQExt ballFieldConj b hb' bandFreqOp bandFreqOp_isSemiboundedBelow_zero φ +
        ∫⁻ q, ENNReal.ofReal
          (rhoPotential n_e hn g ρ ((bandContField b n_e hn : QSpace ι → FieldContSpace n_e) q) *
            ‖(φ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι =
        ENNReal.ofReal (bandFieldEval g ρ ⟨U.symm φ, hψ⟩) := by
      rw [hdG, hton, ← ENNReal.ofReal_add
        (dGamma_form_eval_nonneg' bandFreqOp bandFreqOp_isSemiboundedBelow_zero _)
        (mul_nonneg hg (integral_nonneg fun x => mul_nonneg (hρ_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))]
      rfl
    rw [hsum_eq]
    apply ENNReal.ofReal_le_ofReal
    have h := hall_ge ⟨U.symm φ, hψ⟩
    have hnorm : ‖U.symm φ‖ = 1 := by rw [U.symm.norm_map, hφ_norm]
    rwa [hnorm, one_pow, mul_one] at h
  · unfold dGammaQExt
    rw [dite_eq_right hψ, top_add]
    exact le_top

/-- **Exact Continuum Field-Energy Bridge (`h^∞(rhoCoupling) = E_field_fock^{ℝ³}`)**:
for every `n_e > 0`, `g ≥ 0`, and nonnegative integrable `ρ` supported in `closedCenteredCube n_e`,
the Q-space continuum ground-state energy of `rhoCoupling` equals `workingContFieldEnergyFock`. -/
theorem hInfGroundEnergy_rhoCoupling_eq_workingContFieldEnergyFock
    {n_e : ℝ} (hn : 0 < n_e) {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    hInfGroundEnergy (hn := hn) (rhoCoupling n_e hn g hg ρ hρ_nn hρ_int) =
      workingContFieldEnergyFock g hg ρ hρ_nn hρ_int :=
  le_antisymm
    (hInfGroundEnergy_rhoCoupling_le_workingContFieldEnergyFock hn hg hρ_nn hρ_int hρ_supp)
    (workingContFieldEnergyFock_le_hInfGroundEnergy_rhoCoupling hn hg hρ_nn hρ_int hρ_supp)

/-! #### 4.6 Paper I, Theorem 5.1(b) Exports -/

/-- **Paper I, Theorem 5.1(b) (`thm:periodization`, Uniform Two-Sided Field-Energy Periodization)**:
for every `δ ∈ (0, 1/2]`, `n_e > 0`, and `g ≥ 0`, there exists `L₀(δ, n_e, g) ≥ 119` depending
ONLY on `(δ, n_e, g)` such that for every `L ≥ L₀` and every nonnegative integrable density `ρ`
with `∫ ρ ≤ 1` and `supp ρ ⊆ closedCenteredCube n_e`,
`((1 - δ) / (1 + δ)) E_field^{𝕋_L}(g, ρ) - δ ≤ E_field^{ℝ³}(g, ρ) ≤ ((1 + δ) / (1 - δ)) E_field^{𝕋_L}(g, ρ) + δ`. -/
theorem paperI_theorem_5_1_b_uniform {δ n_e g : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hn : 0 < n_e) (hg : 0 ≤ g) :
    ∃ L₀ : ℕ, 119 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ (ρ : Vec3 → ℝ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume),
        (∫ x : Vec3, ρ x) ≤ 1 → (∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) →
        ((1 - δ) / (1 + δ)) *
            torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int - δ ≤
          workingContFieldEnergyFock g hg ρ hρ_nn hρ_int ∧
        workingContFieldEnergyFock g hg ρ hρ_nn hρ_int ≤
          ((1 + δ) / (1 - δ)) *
            torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int + δ := by
  obtain ⟨L₀, hL₀, hmain⟩ := paperI_theorem_5_1_two_sided.{0} hδ0 hδ2 hn hg
  refine ⟨L₀, hL₀, fun L hL ρ hρ_nn hρ_int hρ_le1 hρ_supp => ?_⟩
  have hL1 : 1 ≤ L := by omega
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  have hCW : E.C_W ≤ g := by
    change g * ∫ x : Vec3, ρ x ≤ g
    nlinarith
  have hE : ∃ u : E.dom, u.1 ≠ 0 := ⟨⟨1, Submodule.mem_top⟩, one_ne_zero⟩
  have h := hmain L hL E hCW hE
  rw [hTorusGroundEnergy_rhoCoupling_eq_torusFieldEnergy hL1 hn hg hρ_nn hρ_int hρ_supp,
    hInfGroundEnergy_rhoCoupling_eq_workingContFieldEnergyFock hn hg hρ_nn hρ_int hρ_supp] at h
  exact h

/-- **Paper I, Theorem 5.1(b) (`thm:periodization`, Pointwise Field-Energy Limit)**:
for every `n_e > 0`, `g ≥ 0`, and nonnegative integrable `ρ` supported in `closedCenteredCube n_e`,
`E_field^{𝕋_L}(g, ρ) → E_field^{ℝ³}(g, ρ)` as `L → ∞`. -/
theorem tendsto_torusFieldEnergy_workingContFieldEnergyFock {n_e : ℝ} (hn : 0 < n_e)
    {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    Tendsto (fun L : ℕ => torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int)
      atTop (𝓝 (workingContFieldEnergyFock g hg ρ hρ_nn hρ_int)) := by
  let E := rhoCoupling n_e hn g hg ρ hρ_nn hρ_int
  have hE : ∃ u : E.dom, u.1 ≠ 0 := ⟨⟨1, Submodule.mem_top⟩, one_ne_zero⟩
  have ht := tendsto_hTorusGroundEnergy (hn := hn) E hE
  rw [hInfGroundEnergy_rhoCoupling_eq_workingContFieldEnergyFock hn hg hρ_nn hρ_int hρ_supp] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  exact hTorusGroundEnergy_rhoCoupling_eq_torusFieldEnergy hL hn hg hρ_nn hρ_int hρ_supp

/-- Alias for `tendsto_torusFieldEnergy_workingContFieldEnergyFock` (Paper I, Theorem 5.1(b)). -/
theorem paperI_theorem_5_1_b_tendsto {n_e : ℝ} (hn : 0 < n_e)
    {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0) :
    Tendsto (fun L : ℕ => torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int)
      atTop (𝓝 (workingContFieldEnergyFock g hg ρ hρ_nn hρ_int)) :=
  tendsto_torusFieldEnergy_workingContFieldEnergyFock hn hg hρ_nn hρ_int hρ_supp

/-- **Paper I, Theorem 5.1(b) for arbitrary compactly supported densities**:
if `ρ : ℝ³ → ℝ` is nonnegative, integrable, and has compact support, then
`E_field^{𝕋_L}(g, ρ) → E_field^{ℝ³}(g, ρ)` as `L → ∞`. -/
theorem tendsto_torusFieldEnergy_workingContFieldEnergyFock_of_hasCompactSupport
    {g : ℝ} (hg : 0 ≤ g) {ρ : Vec3 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) (hρ_cs : HasCompactSupport ρ) :
    Tendsto (fun L : ℕ => torusFieldEnergy L g hg ρ (Eventually.of_forall hρ_nn) hρ_int)
      atTop (𝓝 (workingContFieldEnergyFock g hg ρ hρ_nn hρ_int)) := by
  obtain ⟨R, hR⟩ := hρ_cs.isBounded.subset_closedBall (0 : Vec3)
  let n_e : ℝ := 2 * max R 1
  have hn : 0 < n_e := by dsimp only [n_e]; positivity
  have hsupp : ∀ x, x ∉ closedCenteredCube n_e → ρ x = 0 := fun x hx => by
    by_contra hne
    have hmem_ts : x ∈ tsupport ρ := subset_tsupport ρ (Function.mem_support.2 hne)
    have hball : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_ts
    apply hx
    intro r
    have hr : |x r| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x r
    dsimp only [n_e]
    linarith [le_max_left R 1]
  exact tendsto_torusFieldEnergy_workingContFieldEnergyFock hn hg hρ_nn hρ_int hsupp

end FieldEnergyPeriodization

end PauliFierzUV.PaperI
