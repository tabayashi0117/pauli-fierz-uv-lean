import PauliFierzUV.Foundations.Gaussian.SubGaussian
import PauliFierzUV.PaperII.PartII.GaussianTails
import PauliFierzUV.PaperII.PartII.MultiplierBridge

/-!
# Paper II, Part II: Concrete Sub-Gaussian Bridge (`stateMeasure` ↔ `lem:subgauss`, `lem:tail`, `cor:agmonquad`)

This module connects the Chernoff–Trotter / Perron–Frobenius sub-Gaussian domination theorems
in `Foundations.Gaussian.SubGaussian` and `Foundations.Gaussian.PositivityDiamagnetic` directly
to the Born state measure `stateMeasure J b hb ψ` (`PaperII.PartII.MultiplierBridge`) and the
quadratic Gaussian tail calculus (`PaperII.PartII.GaussianTails`), formalizing Paper II
(`arXiv:2610.34125`) Lemma E.1 (`lem:subgauss`), Lemma 6.7 (`lem:tail`), and Corollary 6.8
(`cor:agmonquad`) in concrete bosonic Q-space:

1. **Born-measure lintegral identity & measurable field representatives**:
   - `lintegral_stateMeasure_eq`:
     `∫⁻ q, f q ∂(stateMeasure J b hb ψ) = ∫⁻ q, f q * ‖wisEquiv J b hb ψ q‖ₑ ^ 2 ∂(qMeasure ι)`.
   - `qFieldReRep b h`: canonical measurable real representative of `Re (qField b h)` with
     exact linear-combination congruence a.e. under both `qMeasure ι` and `stateMeasure J b hb ψ`.
2. **Real Gram covariance matrix `gramMatrix h`**:
   - `gramMatrix h i j = (⟪h i, h j⟫_ℂ).re` is real symmetric positive semidefinite with
     quadratic form `ξ ⬝ᵥ (gramMatrix h *ᵥ ξ) = ‖∑ m, (ξ m : ℂ) • h m‖²` and
     trace `∑ m, ‖h m‖²`.
3. **Concrete Lemma E.1 (`lem:subgauss`) on `stateMeasure`**:
   - `IsSubGaussianState J b hb ψ` predicate on normalized Fock states.
   - `isSubGaussianState_heatApproxState`: every normalized heat state
     `heatApproxState H₀ hB (vacuum ℌ) t` (`t ≥ 0`) satisfies `IsSubGaussianState`.
   - `isSubGaussianState_ground_state`: the unique zero-momentum fiber ground state `ψ₀`
     satisfies `IsSubGaussianState`.
4. **Concrete Lemma 6.7 (`lem:tail`) on `stateMeasure` (finite-rank and countable)**:
   - `lem_tail_finite_stateMeasure`, `lem_tail_finite_heatApproxState`, `lem_tail_finite_ground_state`.
   - `lem_tail_countable_stateMeasure`, `lem_tail_countable_heatApproxState`,
     `lem_tail_countable_ground_state`.
5. **One-shot Concrete Corollary 6.8 (`cor:agmonquad`) for sub-Gaussian states**:
   - `cor_agmonquad_subgaussian_finite` and `cor_agmonquad_subgaussian_countable`: automatically
     discharge all quadratic-form integrability, expectation, and tail hypotheses of
     `MultiplierBridge.cor_agmonquad_inClassC_approx` from `IsSubGaussianState J b hb ψ`.
   - `cor_agmonquad_heatApproxState_residual_tendsto_zero`: packages the vanishing residual
     `‖H₀ ψ_t - E₀ ψ_t‖ → 0` for `heatApproxState H₀ hB (vacuum ℌ) t`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Matrix
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal NNReal

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### 1. Born-Measure Lintegral Identity and Measurable Linear Field Representatives -/

section LintegralAndFieldRep

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Exact `ENNReal` (`lintegral`) formula for `stateMeasure J b hb ψ` in terms of `qMeasure ι`
and the Q-space wavefunction `wisEquiv J b hb ψ`. -/
theorem lintegral_stateMeasure_eq
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (ψ : FockSpace ℌ) {f : QSpace ι → ℝ≥0∞} (hf : AEMeasurable f (qMeasure ι)) :
    ∫⁻ q : QSpace ι, f q ∂stateMeasure J b hb ψ =
      ∫⁻ q : QSpace ι, f q * ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι := by
  rw [stateMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_stateDensity J b hb ψ).aemeasurable hf]
  refine lintegral_congr_ae ?_
  filter_upwards [stateWaveRep_ae_eq J b hb ψ] with q hq
  dsimp only [Pi.mul_apply, stateDensity]
  rw [← hq, mul_comm]
  congr 1
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

/-- Absolute continuity of `stateMeasure J b hb ψ` with respect to `qMeasure ι`. -/
lemma stateMeasure_absolutelyContinuous
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (ψ : FockSpace ℌ) :
    stateMeasure J b hb ψ ≪ qMeasure ι :=
  withDensity_absolutelyContinuous (qMeasure ι) (stateDensity J b hb ψ)

/-- Canonical measurable real representative of `q ↦ Re (qField b h q)` on `QSpace ι`. -/
def qFieldReRep (b : HilbertBasis ι ℂ ℌ) (h : ℌ) : QSpace ι → ℝ :=
  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b h))).mk _

lemma measurable_qFieldReRep (b : HilbertBasis ι ℂ ℌ) (h : ℌ) :
    Measurable (qFieldReRep b h) :=
  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b h))).measurable_mk

lemma qFieldReRep_ae_eq (b : HilbertBasis ι ℂ ℌ) (h : ℌ) :
    (fun q : QSpace ι => ((qField b h : QSpace ι → ℂ) q).re) =ᵐ[qMeasure ι] qFieldReRep b h :=
  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b h))).ae_eq_mk

lemma qFieldReRep_ae_eq_stateMeasure
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (ψ : FockSpace ℌ) (h : ℌ) :
    (fun q : QSpace ι => ((qField b h : QSpace ι → ℂ) q).re) =ᵐ[stateMeasure J b hb ψ]
      qFieldReRep b h :=
  (stateMeasure_absolutelyContinuous J b hb ψ).ae_eq (qFieldReRep_ae_eq b h)

/-- Almost-everywhere linearity of `qFieldReRep b` on finite real linear combinations. -/
lemma sum_mul_qFieldReRep_ae_eq (b : HilbertBasis ι ℂ ℌ) {M : ℕ}
    (h : Fin M → ℌ) (ξ : Fin M → ℝ) :
    (fun q : QSpace ι => ∑ m : Fin M, ξ m * qFieldReRep b (h m) q) =ᵐ[qMeasure ι]
      fun q : QSpace ι => ((qField b (∑ m : Fin M, (ξ m : ℂ) • h m) : QSpace ι → ℂ) q).re := by
  have hsum_lp : qField b (∑ m : Fin M, (ξ m : ℂ) • h m) =
      ∑ m : Fin M, (ξ m : ℂ) • qField b (h m) := by
    dsimp only [qField]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_smul]
  have hsum_ae : ∀ s : Finset (Fin M),
      ((∑ m ∈ s, (ξ m : ℂ) • qField b (h m) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => ∑ m ∈ s, (ξ m : ℂ) * ((qField b (h m) : QSpace ι → ℂ) q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (qMeasure ι)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((ξ a : ℂ) • qField b (h a)) _,
        Lp.coeFn_smul (ξ a : ℂ) (qField b (h a)), ih] with q h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
  have hall_rep : ∀ᵐ q ∂qMeasure ι, ∀ m : Fin M,
      ((qField b (h m) : QSpace ι → ℂ) q).re = qFieldReRep b (h m) q :=
    ae_all_iff.mpr fun m => qFieldReRep_ae_eq b (h m)
  filter_upwards [hall_rep, hsum_lp ▸ hsum_ae Finset.univ] with q hq hqsum
  rw [hqsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_ofReal_mul, hq m]

omit [CompleteSpace ℌ] in
/-- A real linear combination of `J`-real vectors is `J`-real. -/
lemma isReal_sum_ofReal_smul (J : Conjugation ℌ) {M : ℕ}
    {h : Fin M → ℌ} (hh : ∀ m, J.IsReal (h m)) (ξ : Fin M → ℝ) :
    J.IsReal (∑ m : Fin M, (ξ m : ℂ) • h m) := by
  change J.toEquiv (∑ m : Fin M, (ξ m : ℂ) • h m) = ∑ m : Fin M, (ξ m : ℂ) • h m
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smulₛₗ, Complex.conj_ofReal, hh m]

end LintegralAndFieldRep

/-! ### 2. Real Symmetric Gram Covariance Matrix `gramMatrix` -/

section GramMatrix

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Real Gram covariance matrix `Γ_{ij} = Re ⟪h i, h j⟫` of a finite family `h : Fin M → ℌ`. -/
def gramMatrix {M : ℕ} (h : Fin M → ℌ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => (⟪h i, h j⟫_ℂ).re

@[simp]
lemma gramMatrix_apply {M : ℕ} (h : Fin M → ℌ) (i j : Fin M) :
    gramMatrix h i j = (⟪h i, h j⟫_ℂ).re := rfl

lemma gramMatrix_isHermitian {M : ℕ} (h : Fin M → ℌ) : (gramMatrix h).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply]
  rw [← inner_conj_symm (h i) (h j), Complex.conj_re]

/-- Exact quadratic-form identity `ξ ⬝ᵥ (gramMatrix h *ᵥ ξ) = ‖∑ m, (ξ m : ℂ) • h m‖²`. -/
theorem gramMatrix_quad_eq {M : ℕ} (h : Fin M → ℌ) (ξ : Fin M → ℝ) :
    ξ ⬝ᵥ (gramMatrix h *ᵥ ξ) = ‖∑ m : Fin M, (ξ m : ℂ) • h m‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [RCLike.re_to_complex, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, gramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma gramMatrix_posSemidef {M : ℕ} (h : Fin M → ℌ) : (gramMatrix h).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gramMatrix_isHermitian h, fun x => ?_⟩
  simp only [star_trivial]
  rw [gramMatrix_quad_eq]
  exact sq_nonneg _

lemma gramMatrix_trace {M : ℕ} (h : Fin M → ℌ) :
    (gramMatrix h).trace = ∑ m : Fin M, ‖h m‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, gramMatrix_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (h m)

/-- Real Gram matrix of a `Fin M`-truncation of a sequence `h : ℕ → ℌ`. -/
lemma gramMatrix_nat_eq {h : ℕ → ℌ} (M : ℕ) :
    Matrix.of (fun i j : Fin M => (⟪h i.1, h j.1⟫_ℂ).re) = gramMatrix (fun m : Fin M => h m.1) :=
  rfl

end GramMatrix

/-! ### 3. Concrete Sub-Gaussian States (`lem:subgauss`) on `stateMeasure` -/

section SubGaussianState

variable {d : ℕ} {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- A Fock state `ψ` satisfies free-vacuum sub-Gaussian domination in the `wisEquiv J b hb`
Q-space representation if `E_{P_ψ}[exp(s φ_Q(h))] ≤ exp(s² ‖h‖² / 2)` for every `J`-real `h : ℌ`
and every `s : ℝ`. -/
def IsSubGaussianState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (ψ : FockSpace ℌ) : Prop :=
  ∀ (h : ℌ), J.IsReal h → ∀ s : ℝ,
    ∫⁻ q : QSpace ι, ENNReal.ofReal (Real.exp (s * qFieldReRep b h q))
        ∂stateMeasure J b hb ψ ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2))

/-- Equivalent `qField` form of `IsSubGaussianState` without naming `qFieldReRep`. -/
lemma isSubGaussianState_iff_qField
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (ψ : FockSpace ℌ) :
    IsSubGaussianState J b hb ψ ↔
      ∀ (h : ℌ), J.IsReal h → ∀ s : ℝ,
        ∫⁻ q : QSpace ι,
            ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
              ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
          ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) := by
  constructor <;> intro H h hh s
  · have hmeas : AEMeasurable
        (fun q : QSpace ι => ENNReal.ofReal (Real.exp (s * qFieldReRep b h q))) (qMeasure ι) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_qFieldReRep b h)))).aemeasurable
    have h1 := H h hh s
    rw [lintegral_stateMeasure_eq J b hb ψ hmeas] at h1
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr_ae ?_
    filter_upwards [qFieldReRep_ae_eq b h] with q hq
    rw [hq]
  · have hmeas : AEMeasurable
        (fun q : QSpace ι => ENNReal.ofReal (Real.exp (s * qFieldReRep b h q))) (qMeasure ι) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_qFieldReRep b h)))).aemeasurable
    rw [lintegral_stateMeasure_eq J b hb ψ hmeas]
    refine le_trans (le_of_eq ?_) (H h hh s)
    refine lintegral_congr_ae ?_
    filter_upwards [qFieldReRep_ae_eq b h] with q hq
    rw [hq]

/-- **Paper II, Lemma E.1 (`lem:subgauss`) on heat-semigroup approximate ground states**:
for every `t ≥ 0`, `heatApproxState H₀ hB (vacuum ℌ) t` satisfies `IsSubGaussianState`. -/
theorem isSubGaussianState_heatApproxState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    {t : ℝ} (ht : 0 ≤ t) :
    IsSubGaussianState J b hb (heatApproxState H₀ hB (vacuum ℌ) t) := by
  rw [isSubGaussianState_iff_qField]
  intro h hh s
  exact subgaussian_domination_heatApproxState J b hb hR H₀ hB hchernoff hh s ht

/-- **Paper II, Lemma E.1 (`lem:subgauss`) on the unique zero-momentum fiber ground state**:
the normalized ground state `ψ₀` of `H₀` satisfies `IsSubGaussianState`. -/
theorem isSubGaussianState_ground_state
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    (hvac : vacuum ℌ ∈ H₀.toPMap.domain)
    (hdom : ∀ i : ι, H₀.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup H₀ hB t)))
    (ψ₀ : H₀.toPMap.domain) (hψ₀_norm : ‖(ψ₀ : FockSpace ℌ)‖ = 1)
    (hψ₀_eig : H₀.toPMap ψ₀ = (infSpectrum H₀.toPMap : ℂ) • (ψ₀ : FockSpace ℌ)) :
    IsSubGaussianState J b hb (ψ₀ : FockSpace ℌ) := by
  rw [isSubGaussianState_iff_qField]
  intro h hh s
  exact subgaussian_domination_ground_state J b hb hR H₀ hB hchernoff hvac hdom hpos
    ψ₀ hψ₀_norm hψ₀_eig hh s

/-- Linear-combination sub-Gaussian MGF bound in `stateMeasure J b hb ψ` with Gram covariance
`gramMatrix h`. -/
lemma subgaussian_stateMeasure_linear_MGF
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {ψ : FockSpace ℌ} (hsubg : IsSubGaussianState J b hb ψ)
    {M : ℕ} {h : Fin M → ℌ} (hh : ∀ m, J.IsReal (h m)) (ξ : Fin M → ℝ) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * qFieldReRep b (h m) q))
        ∂stateMeasure J b hb ψ ≤
      ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * (ξ ⬝ᵥ (gramMatrix h *ᵥ ξ)))) := by
  let v : ℌ := ∑ m : Fin M, (ξ m : ℂ) • h m
  have hv_real : J.IsReal v := isReal_sum_ofReal_smul J hh ξ
  have h1 := (isSubGaussianState_iff_qField J b hb ψ).mp hsubg v hv_real 1
  simp only [one_mul, one_pow] at h1
  have hmeas_sum : AEMeasurable
      (fun q : QSpace ι => ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * qFieldReRep b (h m) q)))
      (qMeasure ι) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum Finset.univ fun m _ =>
        measurable_const.mul (measurable_qFieldReRep b (h m))))).aemeasurable
  rw [lintegral_stateMeasure_eq J b hb ψ hmeas_sum]
  have hcongr : (fun q : QSpace ι =>
      ENNReal.ofReal (Real.exp (∑ m : Fin M, ξ m * qFieldReRep b (h m) q)) *
        ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
      fun q : QSpace ι =>
        ENNReal.ofReal (Real.exp (((qField b v : QSpace ι → ℂ) q).re)) *
          ‖(wisEquiv J b hb ψ : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) := by
    filter_upwards [sum_mul_qFieldReRep_ae_eq b h ξ] with q hq
    rw [hq]
  rw [lintegral_congr_ae hcongr, gramMatrix_quad_eq]
  refine h1.trans_eq ?_
  congr 2; ring

end SubGaussianState

/-! ### 4. Concrete Paper II Lemma 6.7 (`lem:tail`) on `stateMeasure` -/

section ConcreteLemmaTail

variable {d : ℕ} {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- **Paper II, Lemma 6.7 (`lem:tail`), finite-rank concrete Q-space form**:
for any normalized sub-Gaussian state `ψ`, any finite family `h : Fin M → ℌ` of `J`-real vectors,
and any operator-norm bound `N > 0` with `‖∑ m, (ξ m : ℂ) • h m‖² ≤ N ∑ m, (ξ m)²`, the quadratic
field observable `W(q) = ∑ m, (qFieldReRep b (h m) q)²` satisfies all four bounds of Lemma 6.7
under `μ = stateMeasure J b hb ψ` with `T = ∑ m, ‖h m‖²`. -/
theorem lem_tail_finite_stateMeasure
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {ψ : FockSpace ℌ} (hψ : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b hb ψ)
    {M : ℕ} {h : Fin M → ℌ} (hh : ∀ m, J.IsReal (h m))
    {N : ℝ} (hN : 0 < N)
    (hN_bound : ∀ ξ : Fin M → ℝ, ‖∑ m : Fin M, (ξ m : ℂ) • h m‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb ψ
    let W : QSpace ι → ℝ := fun q => ∑ m : Fin M, (qFieldReRep b (h m) q) ^ 2
    let T : ℝ := ∑ m : Fin M, ‖h m‖ ^ 2
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) := by
  have : IsProbabilityMeasure (stateMeasure J b hb ψ) := stateMeasure_isProbabilityMeasure J b hb hψ
  have hN_mat : ∀ v : Fin M → ℝ, v ⬝ᵥ (gramMatrix h *ᵥ v) ≤ N * ∑ m : Fin M, (v m) ^ 2 := fun v => by
    rw [gramMatrix_quad_eq]; exact hN_bound v
  have hpkg := lemma_tail_finite (μ := stateMeasure J b hb ψ)
    (X := fun m => qFieldReRep b (h m)) (Γ := gramMatrix h) (N := N)
    (gramMatrix_posSemidef h) hN hN_mat (fun m => measurable_qFieldReRep b (h m))
    (fun ξ => subgaussian_stateMeasure_linear_MGF J b hb hsubg hh ξ)
  simpa only [gramMatrix_trace] using hpkg

/-- **Paper II, Lemma 6.7 (`lem:tail`), finite-rank specialization to `heatApproxState`**:
holds unconditionally for every `t ≥ 0` without assuming existence of an exact ground state. -/
theorem lem_tail_finite_heatApproxState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    {t : ℝ} (ht : 0 ≤ t)
    {M : ℕ} {h : Fin M → ℌ} (hh : ∀ m, J.IsReal (h m))
    {N : ℝ} (hN : 0 < N)
    (hN_bound : ∀ ξ : Fin M → ℝ, ‖∑ m : Fin M, (ξ m : ℂ) • h m‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb (heatApproxState H₀ hB (vacuum ℌ) t)
    let W : QSpace ι → ℝ := fun q => ∑ m : Fin M, (qFieldReRep b (h m) q) ^ 2
    let T : ℝ := ∑ m : Fin M, ‖h m‖ ^ 2
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_finite_stateMeasure J b hb
    (norm_heatApproxState H₀ hB vacuum_ne_zero ht)
    (isSubGaussianState_heatApproxState J b hb hR H₀ hB hchernoff ht)
    hh hN hN_bound

/-- **Paper II, Lemma 6.7 (`lem:tail`), finite-rank specialization to the unique ground state**. -/
theorem lem_tail_finite_ground_state
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    (hvac : vacuum ℌ ∈ H₀.toPMap.domain)
    (hdom : ∀ i : ι, H₀.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup H₀ hB t)))
    (ψ₀ : H₀.toPMap.domain) (hψ₀_norm : ‖(ψ₀ : FockSpace ℌ)‖ = 1)
    (hψ₀_eig : H₀.toPMap ψ₀ = (infSpectrum H₀.toPMap : ℂ) • (ψ₀ : FockSpace ℌ))
    {M : ℕ} {h : Fin M → ℌ} (hh : ∀ m, J.IsReal (h m))
    {N : ℝ} (hN : 0 < N)
    (hN_bound : ∀ ξ : Fin M → ℝ, ‖∑ m : Fin M, (ξ m : ℂ) • h m‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb (ψ₀ : FockSpace ℌ)
    let W : QSpace ι → ℝ := fun q => ∑ m : Fin M, (qFieldReRep b (h m) q) ^ 2
    let T : ℝ := ∑ m : Fin M, ‖h m‖ ^ 2
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_finite_stateMeasure J b hb hψ₀_norm
    (isSubGaussianState_ground_state J b hb hR H₀ hB hchernoff hvac hdom hpos ψ₀ hψ₀_norm hψ₀_eig)
    hh hN hN_bound

omit [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] in
/-- Partial-sum bound for a summable nonnegative sequence of squared norms. -/
lemma sum_fin_norm_sq_le_tsum {h : ℕ → ℌ} (hs : Summable fun m : ℕ => ‖h m‖ ^ 2) (M : ℕ) :
    ∑ m : Fin M, ‖h m.1‖ ^ 2 ≤ ∑' m : ℕ, ‖h m‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖h k‖ ^ 2) M]
  exact hs.sum_le_tsum (Finset.range M) fun _ _ => sq_nonneg _

/-- **Paper II, Lemma 6.7 (`lem:tail`), countable concrete Q-space form**:
for any normalized sub-Gaussian state `ψ`, any countable family `h : ℕ → ℌ` of `J`-real vectors
with partial traces `∑_{m < M} ‖h m‖² ≤ T` and Gram norm `≤ N` (`N > 0`), the monotone limit
`W_enn(q) = ∑' m, ENNReal.ofReal ((qFieldReRep b (h m) q)²)` is a.e. finite and its real value
`W(q) = (W_enn q).toReal` satisfies all five claims of Lemma 6.7 under `stateMeasure J b hb ψ`. -/
theorem lem_tail_countable_stateMeasure
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {ψ : FockSpace ℌ} (hψ : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b hb ψ)
    {h : ℕ → ℌ} (hh : ∀ m, J.IsReal (h m))
    {T N : ℝ} (hN : 0 < N)
    (hT_bound : ∀ M : ℕ, ∑ m : Fin M, ‖h m.1‖ ^ 2 ≤ T)
    (hN_bound : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ‖∑ m : Fin M, (ξ m : ℂ) • h m.1‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb ψ
    let W_enn : QSpace ι → ℝ≥0∞ := fun q => ∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (h m) q) ^ 2)
    let W : QSpace ι → ℝ := fun q => (W_enn q).toReal
    (∀ᵐ q ∂μ, W_enn q ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) := by
  have : IsProbabilityMeasure (stateMeasure J b hb ψ) := stateMeasure_isProbabilityMeasure J b hb hψ
  exact lemma_tail_countable (μ := stateMeasure J b hb ψ)
    (X := fun m => qFieldReRep b (h m)) (Γ := fun i j => (⟪h i, h j⟫_ℂ).re) (T := T) (N := N)
    hN
    (fun M => gramMatrix_posSemidef (fun m : Fin M => h m.1))
    (fun M => by
      change (gramMatrix (fun m : Fin M => h m.1)).trace ≤ T
      rw [gramMatrix_trace]
      exact hT_bound M)
    (fun M v => by
      change v ⬝ᵥ (gramMatrix (fun m : Fin M => h m.1) *ᵥ v) ≤ N * ∑ m : Fin M, (v m) ^ 2
      rw [gramMatrix_quad_eq]
      exact hN_bound M v)
    (fun m => measurable_qFieldReRep b (h m))
    (fun M ξ => subgaussian_stateMeasure_linear_MGF J b hb hsubg (fun m => hh m.1) ξ)

/-- **Paper II, Lemma 6.7 (`lem:tail`), countable specialization to `heatApproxState`**. -/
theorem lem_tail_countable_heatApproxState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    {t : ℝ} (ht : 0 ≤ t)
    {h : ℕ → ℌ} (hh : ∀ m, J.IsReal (h m))
    {T N : ℝ} (hN : 0 < N)
    (hT_bound : ∀ M : ℕ, ∑ m : Fin M, ‖h m.1‖ ^ 2 ≤ T)
    (hN_bound : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ‖∑ m : Fin M, (ξ m : ℂ) • h m.1‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb (heatApproxState H₀ hB (vacuum ℌ) t)
    let W_enn : QSpace ι → ℝ≥0∞ := fun q => ∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (h m) q) ^ 2)
    let W : QSpace ι → ℝ := fun q => (W_enn q).toReal
    (∀ᵐ q ∂μ, W_enn q ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_countable_stateMeasure J b hb
    (norm_heatApproxState H₀ hB vacuum_ne_zero ht)
    (isSubGaussianState_heatApproxState J b hb hR H₀ hB hchernoff ht)
    hh hN hT_bound hN_bound

/-- **Paper II, Lemma 6.7 (`lem:tail`), countable specialization to the unique ground state**. -/
theorem lem_tail_countable_ground_state
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    (hvac : vacuum ℌ ∈ H₀.toPMap.domain)
    (hdom : ∀ i : ι, H₀.toPMap.domain ≤ createDomain (b i))
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup H₀ hB t)))
    (ψ₀ : H₀.toPMap.domain) (hψ₀_norm : ‖(ψ₀ : FockSpace ℌ)‖ = 1)
    (hψ₀_eig : H₀.toPMap ψ₀ = (infSpectrum H₀.toPMap : ℂ) • (ψ₀ : FockSpace ℌ))
    {h : ℕ → ℌ} (hh : ∀ m, J.IsReal (h m))
    {T N : ℝ} (hN : 0 < N)
    (hT_bound : ∀ M : ℕ, ∑ m : Fin M, ‖h m.1‖ ^ 2 ≤ T)
    (hN_bound : ∀ M : ℕ, ∀ ξ : Fin M → ℝ,
      ‖∑ m : Fin M, (ξ m : ℂ) • h m.1‖ ^ 2 ≤ N * ∑ m : Fin M, (ξ m) ^ 2) :
    let μ := stateMeasure J b hb (ψ₀ : FockSpace ℌ)
    let W_enn : QSpace ι → ℝ≥0∞ := fun q => ∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (h m) q) ^ 2)
    let W : QSpace ι → ℝ := fun q => (W_enn q).toReal
    (∀ᵐ q ∂μ, W_enn q ≠ ⊤) ∧
    (Integrable W μ ∧ ∫ q, W q ∂μ ≤ T) ∧
    (∀ s : ℝ, 0 ≤ s → 2 * s * N < 1 →
      Integrable (fun q => Real.exp (s * W q)) μ ∧
      ∫ q, Real.exp (s * W q) ∂μ ≤ Real.exp (s * T / (1 - 2 * s * N))) ∧
    (∀ b2 : ℝ, μ.real {q | b2 < W q} ≤ Real.exp (-(b2 - 2 * T) / (4 * N))) ∧
    (∀ b2 : ℝ, Integrable (fun q => max (W q - b2) 0) μ ∧
      ∫ q, max (W q - b2) 0 ∂μ ≤ 4 * N * Real.exp (-(b2 - 2 * T) / (4 * N))) :=
  lem_tail_countable_stateMeasure J b hb hψ₀_norm
    (isSubGaussianState_ground_state J b hb hR H₀ hB hchernoff hvac hdom hpos ψ₀ hψ₀_norm hψ₀_eig)
    hh hN hT_bound hN_bound

end ConcreteLemmaTail

/-! ### 5. One-Shot Concrete Paper II Corollary 6.8 (`cor:agmonquad`) for Sub-Gaussian States -/

section ConcreteCorAgmonQuad

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Convex-combination excess bound for sub-probability weights (`∑ a_i ≤ 1`, `b2 ≥ 0`):
`∑ i, a_i W_i ≤ b2 + ∑ i, a_i max(W_i - b2, 0)`. -/
lemma sum_mul_le_add_excess_of_sum_le_one {M : ℕ} {a W : Fin M → ℝ} {b2 : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i : Fin M, a i ≤ 1) (hb2 : 0 ≤ b2) :
    ∑ i : Fin M, a i * W i ≤ b2 + ∑ i : Fin M, a i * max (W i - b2) 0 := by
  have h1 : ∑ i : Fin M, a i * W i ≤ (∑ i : Fin M, a i) * b2 +
      ∑ i : Fin M, a i * max (W i - b2) 0 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt : W i ≤ b2 + max (W i - b2) 0 := by linarith [le_max_left (W i - b2) 0]
    have hmul := mul_le_mul_of_nonneg_left hpt (ha i)
    linarith
  have h2 : (∑ i : Fin M, a i) * b2 ≤ b2 := by nlinarith
  linarith

/-- Convex-combination excess bound for probability weights (`∑ a_i = 1`, arbitrary `b2 : ℝ`):
`∑ i, a_i W_i ≤ b2 + ∑ i, a_i max(W_i - b2, 0)`. -/
lemma sum_mul_le_add_excess_of_sum_eq_one {M : ℕ} {a W : Fin M → ℝ} {b2 : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i : Fin M, a i = 1) :
    ∑ i : Fin M, a i * W i ≤ b2 + ∑ i : Fin M, a i * max (W i - b2) 0 := by
  have h1 : ∑ i : Fin M, a i * W i ≤ (∑ i : Fin M, a i) * b2 +
      ∑ i : Fin M, a i * max (W i - b2) 0 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt : W i ≤ b2 + max (W i - b2) 0 := by linarith [le_max_left (W i - b2) 0]
    have hmul := mul_le_mul_of_nonneg_left hpt (ha i)
    linarith
  rw [hsum, one_mul] at h1
  exact h1

/-- **Paper II, Corollary 6.8 (`cor:agmonquad`) in concrete Q-space for finite-rank quadratic
field subtractions**: automatically discharges all `W r i` measurability, integrability,
expectation, and Gaussian tail hypotheses from `IsSubGaussianState J b hb ψ`. -/
theorem cor_agmonquad_subgaussian_finite
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    {R : ℕ} {M : Fin R → ℕ} {K : (r : Fin R) → Fin (M r) → ℕ}
    {V_main L_0 : QSpace ι → ℝ}
    {W_avg : Fin R → QSpace ι → ℝ}
    {hvec : (r : Fin R) → (i : Fin (M r)) → Fin (K r i) → ℌ}
    (hh_real : ∀ r i m, J.IsReal (hvec r i m))
    {a_bar : (r : Fin R) → Fin (M r) → ℝ}
    {κ b2 T N : Fin R → ℝ}
    {c c₀ E m_Ag F F_max : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m_Ag) (hF : 0 < F) (hFmax_nn : 0 ≤ F_max)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max)
    (hγ_nn : ∀ q, 0 ≤ γ q) (hL0_nn : ∀ q, 0 ≤ L_0 q)
    (hκ_nn : ∀ r, 0 ≤ κ r) (hN_pos : ∀ r, 0 < N r)
    (habar_nn : ∀ r i, 0 ≤ a_bar r i)
    (hT_bound : ∀ r i, ∑ m : Fin (K r i), ‖hvec r i m‖ ^ 2 ≤ T r)
    (hN_bound : ∀ r i, ∀ ξ : Fin (K r i) → ℝ,
      ‖∑ m : Fin (K r i), (ξ m : ℂ) • hvec r i m‖ ^ 2 ≤ N r * ∑ m : Fin (K r i), (ξ m) ^ 2)
    (hf_m : Measurable f) (hd_m : ∀ j, Measurable (d j)) (hγ_m : Measurable γ)
    {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b hb ψ)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain)
    (hH_res :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) *
        ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)) (stateMeasure J b hb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)
          ∂stateMeasure J b hb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hWavg_maj : ∀ r q, W_avg r q ≤
      ∑ i : Fin (M r), a_bar r i * ∑ m : Fin (K r i), (qFieldReRep b (hvec r i m) q) ^ 2)
    (hWavg_conv : ∀ r q, W_avg r q ≤
      b2 r + ∑ i : Fin (M r), a_bar r i *
        max ((∑ m : Fin (K r i), (qFieldReRep b (hvec r i m) q) ^ 2) - b2 r) 0)
    (hInt_Vmain_neg : Integrable (fun q => max (E + c₀ - V_main q) 0) (stateMeasure J b hb ψ))
    (hInt_L0 : Integrable L_0 (stateMeasure J b hb ψ))
    (hmargin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      m_Ag + (∑ r : Fin R, κ r * b2 r) - L_0 q ≤
        V_main q - c₀ - E - (1 / 2) * (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)) :
    let μ := stateMeasure J b hb ψ
    let G_Ag : QSpace ι → ℝ := fun q => c * (∑ j : Fin 3, (d j q) ^ 2) + γ q
    let Z : Set (QSpace ι) := {q | 0 < f q ∨ 0 < G_Ag q}
    μ.real {q | F ≤ f q} ≤
      (Real.exp (-(2 * F)) / m_Ag) *
        ((∫ q, max (E + c₀ - V_main q) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
      (Real.exp (2 * (F_max - F)) / m_Ag) *
        ((∫ q in Z, L_0 q ∂μ) +
          (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
            (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
          ‖res‖) := by
  let W : (r : Fin R) → Fin (M r) → QSpace ι → ℝ :=
    fun r i q => ∑ m : Fin (K r i), (qFieldReRep b (hvec r i m) q) ^ 2
  have hW_nn : ∀ r i q, 0 ≤ W r i q := fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_m : ∀ r i, Measurable (W r i) := fun r i =>
    Finset.measurable_sum Finset.univ fun m _ => (measurable_qFieldReRep b (hvec r i m)).pow_const 2
  have hpkg : ∀ r i,
      (Integrable (W r i) (stateMeasure J b hb ψ) ∧
        ∫ q, W r i q ∂stateMeasure J b hb ψ ≤ ∑ m : Fin (K r i), ‖hvec r i m‖ ^ 2) ∧
      (∀ t : ℝ, (stateMeasure J b hb ψ).real {q | t < W r i q} ≤
        Real.exp (-(t - 2 * ∑ m : Fin (K r i), ‖hvec r i m‖ ^ 2) / (4 * N r))) := fun r i => by
    have h := lem_tail_finite_stateMeasure J b hb hψ_norm hsubg (hh_real r i) (hN_pos r) (hN_bound r i)
    exact ⟨h.1, h.2.2.1⟩
  have hW_int : ∀ r i, Integrable (W r i) (stateMeasure J b hb ψ) := fun r i => (hpkg r i).1.1
  have hW_exp : ∀ r i, ∫ q, W r i q ∂stateMeasure J b hb ψ ≤ T r :=
    fun r i => (hpkg r i).1.2.trans (hT_bound r i)
  have hW_tail : ∀ r i, ∀ t : ℝ, b2 r ≤ t →
      (stateMeasure J b hb ψ).real {q | t < W r i q} ≤ Real.exp (-(t - 2 * T r) / (4 * N r)) :=
    fun r i t _ => ((hpkg r i).2 t).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [hT_bound r i]) (mul_nonneg (by norm_num) (hN_pos r).le)))
  exact cor_agmonquad_inClassC_approx (W := W) J b hb hf hX hV_comm hd hD hγ hΓ hc hm hF hFmax_nn
    hf_nn hf_le hγ_nn hL0_nn hκ_nn hN_pos habar_nn hW_nn hf_m hd_m hγ_m hW_m
    hψ_norm hψ_S hψ_V hH_res hInt_V hV_lower hWavg_maj hWavg_conv
    hW_int hW_exp hW_tail hInt_Vmain_neg hInt_L0 hmargin

/-- **Paper II, Corollary 6.8 (`cor:agmonquad`) in concrete Q-space for countable quadratic
field subtractions**: automatically discharges all `W r i` measurability, integrability,
expectation, and Gaussian tail hypotheses from `IsSubGaussianState J b hb ψ`. -/
theorem cor_agmonquad_subgaussian_countable
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {S : SelfAdjointOperator ℌ}
    {U : Fin 3 → ℝ → (FockSpace ℌ ≃ₗᵢ[ℂ] FockSpace ℌ)}
    {V : Fin 3 → FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ}
    {f : QSpace ι → ℝ} (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {G : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ)}
    {D : Fin 3 → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX : InClassC J b hb S U (fockMulOp J b hb (fun q => (f q : ℂ)) hf) G D)
    (hV_comm : ∀ (j : Fin 3) (φ : (V j).domain),
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      ∃ hmem : X_exp φ.1 ∈ (V j).domain,
        V j ⟨X_exp φ.1, hmem⟩ = X_exp (V j φ) - Complex.I • X_exp (D j φ.1))
    {d : Fin 3 → QSpace ι → ℝ} (hd : ∀ j, MemLp (fun q => (d j q : ℂ)) ⊤ (qMeasure ι))
    (hD : ∀ j, D j = fockMulOp J b hb (fun q => (d j q : ℂ)) (hd j))
    {γ : QSpace ι → ℝ} (hγ : MemLp (fun q => (γ q : ℂ)) ⊤ (qMeasure ι))
    (hΓ : carreDuChamp G = fockMulOp J b hb (fun q => (γ q : ℂ)) hγ)
    {R : ℕ} {M : Fin R → ℕ}
    {V_main L_0 : QSpace ι → ℝ}
    {W_avg : Fin R → QSpace ι → ℝ}
    {hvec : (r : Fin R) → Fin (M r) → ℕ → ℌ}
    (hh_real : ∀ r i m, J.IsReal (hvec r i m))
    {a_bar : (r : Fin R) → Fin (M r) → ℝ}
    {κ b2 T N : Fin R → ℝ}
    {c c₀ E m_Ag F F_max : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m_Ag) (hF : 0 < F) (hFmax_nn : 0 ≤ F_max)
    (hf_nn : ∀ q, 0 ≤ f q) (hf_le : ∀ q, f q ≤ F_max)
    (hγ_nn : ∀ q, 0 ≤ γ q) (hL0_nn : ∀ q, 0 ≤ L_0 q)
    (hκ_nn : ∀ r, 0 ≤ κ r) (hN_pos : ∀ r, 0 < N r)
    (habar_nn : ∀ r i, 0 ≤ a_bar r i)
    (hT_bound : ∀ r i (K : ℕ), ∑ m : Fin K, ‖hvec r i m.1‖ ^ 2 ≤ T r)
    (hN_bound : ∀ r i (K : ℕ), ∀ ξ : Fin K → ℝ,
      ‖∑ m : Fin K, (ξ m : ℂ) • hvec r i m.1‖ ^ 2 ≤ N r * ∑ m : Fin K, (ξ m) ^ 2)
    (hf_m : Measurable f) (hd_m : ∀ j, Measurable (d j)) (hγ_m : Measurable γ)
    {ψ res : FockSpace ℌ} (hψ_norm : ‖ψ‖ = 1) (hsubg : IsSubGaussianState J b hb ψ)
    (hψ_S : ψ ∈ (weightedAnnihilate S).domain) (hψ_V : ∀ j : Fin 3, ψ ∈ (V j).domain)
    (hH_res :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h2_S := (hX_exp.malliavin.weightedAnnihilate_sq_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      let h2_V : ∀ j : Fin 3, (X_exp.comp X_exp) ψ ∈ (V j).domain :=
        fun j => (hV_comm j ⟨X_exp ψ, h1_V j⟩).1
      (c / 2) * ∑ j : Fin 3, (⟪V j ⟨(X_exp.comp X_exp) ψ, h2_V j⟩, V j ⟨ψ, hψ_V j⟩⟫_ℂ).re +
        (⟪weightedAnnihilate S ⟨(X_exp.comp X_exp) ψ, h2_S⟩,
          weightedAnnihilate S ⟨ψ, hψ_S⟩⟫_ℂ).re =
      (⟪(X_exp.comp X_exp) ψ, (E : ℂ) • ψ + res⟫_ℂ).re)
    (hInt_V : Integrable (fun q => Real.exp (2 * f q) *
        ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)) (stateMeasure J b hb ψ))
    (hV_lower :
      let X_exp := fockMulOp J b hb (fun q => (Real.exp (f q) : ℂ))
        (memLp_top_comp_real hf Real.continuous_exp)
      let hX_exp := exp_mem_inClassC J b hb hf hX
      let h1_S := (hX_exp.malliavin.weightedAnnihilate_apply J b hb ⟨ψ, hψ_S⟩).1
      let h1_V := fun j => (hV_comm j ⟨ψ, hψ_V j⟩).1
      ∫ q, Real.exp (2 * f q) * ((V_main q - ∑ r : Fin R, κ r * W_avg r q) - c₀)
          ∂stateMeasure J b hb ψ ≤
        (c / 2) * ∑ j : Fin 3, ‖V j ⟨X_exp ψ, h1_V j⟩‖ ^ 2 +
          ‖weightedAnnihilate S ⟨X_exp ψ, h1_S⟩‖ ^ 2)
    (hWavg_maj : ∀ r q, W_avg r q ≤
      ∑ i : Fin (M r), a_bar r i *
        (∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (hvec r i m) q) ^ 2)).toReal)
    (hWavg_conv : ∀ r q, W_avg r q ≤
      b2 r + ∑ i : Fin (M r), a_bar r i *
        max ((∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (hvec r i m) q) ^ 2)).toReal - b2 r) 0)
    (hInt_Vmain_neg : Integrable (fun q => max (E + c₀ - V_main q) 0) (stateMeasure J b hb ψ))
    (hInt_L0 : Integrable L_0 (stateMeasure J b hb ψ))
    (hmargin : ∀ q, 0 < f q ∨ 0 < (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q) →
      m_Ag + (∑ r : Fin R, κ r * b2 r) - L_0 q ≤
        V_main q - c₀ - E - (1 / 2) * (c * (∑ j : Fin 3, (d j q) ^ 2) + γ q)) :
    let μ := stateMeasure J b hb ψ
    let G_Ag : QSpace ι → ℝ := fun q => c * (∑ j : Fin 3, (d j q) ^ 2) + γ q
    let Z : Set (QSpace ι) := {q | 0 < f q ∨ 0 < G_Ag q}
    μ.real {q | F ≤ f q} ≤
      (Real.exp (-(2 * F)) / m_Ag) *
        ((∫ q, max (E + c₀ - V_main q) 0 ∂μ) +
          ∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) * T r) +
      (Real.exp (2 * (F_max - F)) / m_Ag) *
        ((∫ q in Z, L_0 q ∂μ) +
          (∑ r : Fin R, κ r * (∑ i : Fin (M r), a_bar r i) *
            (4 * N r * Real.exp (-(b2 r - 2 * T r) / (4 * N r)))) +
          ‖res‖) := by
  let W : (r : Fin R) → Fin (M r) → QSpace ι → ℝ :=
    fun r i q => (∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (hvec r i m) q) ^ 2)).toReal
  have hW_meas : ∀ r i, Measurable (W r i) := fun r i => by
    refine Measurable.ennreal_toReal ?_
    have heq : (fun q => ∑' m : ℕ, ENNReal.ofReal ((qFieldReRep b (hvec r i m) q) ^ 2)) =
        fun q => ⨆ K : ℕ, ∑ m ∈ Finset.range K, ENNReal.ofReal ((qFieldReRep b (hvec r i m) q) ^ 2) :=
      funext fun q => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun K => Finset.measurable_sum _ fun m _ =>
      ENNReal.measurable_ofReal.comp ((measurable_qFieldReRep b _).pow_const 2)
  have hpkg : ∀ r i,
      (Integrable (W r i) (stateMeasure J b hb ψ) ∧
        ∫ q, W r i q ∂stateMeasure J b hb ψ ≤ T r) ∧
      (∀ t : ℝ, (stateMeasure J b hb ψ).real {q | t < W r i q} ≤
        Real.exp (-(t - 2 * T r) / (4 * N r))) := fun r i => by
    have h := lem_tail_countable_stateMeasure J b hb hψ_norm hsubg (hh_real r i) (hN_pos r)
      (hT_bound r i) (hN_bound r i)
    exact ⟨h.2.1, h.2.2.2.1⟩
  have hW_nn : ∀ r i q, 0 ≤ W r i q := fun _ _ _ => ENNReal.toReal_nonneg
  have hW_int : ∀ r i, Integrable (W r i) (stateMeasure J b hb ψ) := fun r i => (hpkg r i).1.1
  have hW_exp : ∀ r i, ∫ q, W r i q ∂stateMeasure J b hb ψ ≤ T r := fun r i => (hpkg r i).1.2
  have hW_tail : ∀ r i, ∀ t : ℝ, b2 r ≤ t →
      (stateMeasure J b hb ψ).real {q | t < W r i q} ≤ Real.exp (-(t - 2 * T r) / (4 * N r)) :=
    fun r i t _ => (hpkg r i).2 t
  exact cor_agmonquad_inClassC_approx (W := W) J b hb hf hX hV_comm hd hD hγ hΓ hc hm hF hFmax_nn
    hf_nn hf_le hγ_nn hL0_nn hκ_nn hN_pos habar_nn hW_nn hf_m hd_m hγ_m hW_meas
    hψ_norm hψ_S hψ_V hH_res hInt_V hV_lower hWavg_maj hWavg_conv
    hW_int hW_exp hW_tail hInt_Vmain_neg hInt_L0 hmargin

/-- **Heat-Semigroup Approximate Ground-State Package**: for any zero-momentum fiber Hamiltonian
`H₀` with exponential-vector core and positivity-preserving heat semigroup, `ψ_t = heatApproxState H₀ hB Ω t`
is a normalized sub-Gaussian state for every `t > 0`, lies in `D(H₀)`, and has both residual norm
`‖H₀ ψ_t - E₀ ψ_t‖ → 0` and energy defect `Re ⟪ψ_t, H₀ ψ_t⟫ - E₀ → 0` as `t → ∞`. -/
theorem heatApproxState_subgaussian_and_residual_tendsto_zero {d : ℕ}
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    (hpos : ∀ t ≥ 0, IsPositivityPreservingQ (conjQ J b hb (expNegSemigroup H₀ hB t)))
    (V : Submodule ℂ ℌ)
    (hcore : H₀.toPMap.HasCore (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : V, ψ = expVec (h : ℌ)})) :
    (∀ t : ℝ, 0 < t →
      ‖heatApproxState H₀ hB (vacuum ℌ) t‖ = 1 ∧
      heatApproxState H₀ hB (vacuum ℌ) t ∈ H₀.toPMap.domain ∧
      IsSubGaussianState J b hb (heatApproxState H₀ hB (vacuum ℌ) t)) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        ‖H₀.toPMap ⟨heatApproxState H₀ hB (vacuum ℌ) t, heatApproxState_mem_domain H₀ hB (vacuum ℌ) ht⟩ -
          (infSpectrum H₀.toPMap : ℂ) • heatApproxState H₀ hB (vacuum ℌ) t‖
      else 0) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ =>
      if ht : 0 < t then
        (⟪heatApproxState H₀ hB (vacuum ℌ) t,
          H₀.toPMap ⟨heatApproxState H₀ hB (vacuum ℌ) t, heatApproxState_mem_domain H₀ hB (vacuum ℌ) ht⟩⟫_ℂ).re -
          infSpectrum H₀.toPMap
      else 0) atTop (𝓝 0) := by
  have : Nontrivial (FockSpace ℌ) := nontrivial_fockSpace
  have hlog := tendsto_log_norm_sq_div_t_zero_of_expVecCore J b hb H₀ hB hpos V hcore
  have hres := tendsto_heatApproxState_residual_and_energy_zero H₀ hB vacuum_ne_zero hlog
  refine ⟨fun t ht => ⟨norm_heatApproxState H₀ hB vacuum_ne_zero ht.le,
    heatApproxState_mem_domain H₀ hB (vacuum ℌ) ht,
    isSubGaussianState_heatApproxState J b hb hR H₀ hB hchernoff ht.le⟩, hres.1, hres.2⟩

end ConcreteCorAgmonQuad

end PauliFierzUV.PaperII
