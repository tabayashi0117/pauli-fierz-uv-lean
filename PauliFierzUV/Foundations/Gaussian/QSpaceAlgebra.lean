import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.Foundations.Operators.Unbounded

/-!
# Q-Space Bounded Multiplication Algebra and Affiliated Field Operators

This module constructs the maximal abelian von Neumann algebra `𝔄` of bounded multiplication
operators on Gaussian Q-space `L²(QSpace ι, qMeasure ι)` and its pullback along the
Wiener–Itô–Segal isomorphism `wisEquiv J b hb` to `FockSpace ℌ`:

1. **Bounded multiplication operators `qMulOp f hf`** (`f ∈ L^∞(QSpace ι, qMeasure ι)`):
   - Pointwise a.e. formula `(qMulOp f hf g) q = f q * g q`.
   - Exact operator-norm isometry `‖qMulOp f hf‖ = (eLpNorm f ⊤ (qMeasure ι)).toReal`.
   - Commutative `*-algebra` structure (`qMulOp_add`, `qMulOp_mul`, `qMulOp_comm`,
     `qMulOp_adjoint`, `qMulOp_isSelfAdjoint_of_real`, `qMulOp_nonneg_of_real_nonneg`).
   - Strong convergence under dominated convergence (`qMulOp_tendsto_strong`).
   - **Maximal abelianness & WOT-closure** (`qMulOp_of_commute_indicator`, `qMulOp_closed_wot`):
     any bounded operator commuting with all measurable indicator multipliers — in particular
     any weak-operator limit of bounded multipliers — belongs to `𝔄`, preserving reality and
     nonnegativity.
2. **Real `C⁰` / `C¹` functional calculus in `L^∞(Q)`**:
   - Strong continuity of `f ↦ qMulOp (φ ∘ f)` on uniformly bounded real sequences
     (`qMulOp_comp_tendsto_strong`).
   - Norm-differentiability estimate via the Mean Value Theorem (`qMulOp_comp_norm_taylor`).
3. **Fock-space pullback `fockMulOp` & `InFieldAlgebra`**:
   - Pullback along `wisEquiv J b hb` preserving all `*-algebra`, norm, SOT, WOT-closure, and
     functional-calculus properties, with `expField t h ∈ InFieldAlgebra` for every `J`-real `h`.
4. **Affiliated self-adjoint multiplication operators (`realMulOp`, `fieldMulOp`)**:
   - Direct proof that multiplication by any a.e.-measurable real function `w : QSpace ι → ℝ`
     is self-adjoint on its maximal `L²`-domain (`realMulOp_isSelfAdjoint`), extends `fieldOp h`
     for `w = Re (qField b hb h)` (`fieldOp_le_fieldMulOp`), and commutes with every operator in
     `InFieldAlgebra` while preserving its domain (`fockMulOp_mem_fieldMulOp_domain`,
     `fieldMulOp_fockMulOp_comm`).
-/

noncomputable section

open MeasureTheory Filter Topology ENNReal Set
open scoped InnerProductSpace ComplexConjugate BigOperators LinearPMap
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. Bounded Multiplication Operators on `Lp ℂ 2 (qMeasure ι)` -/

section QMulOp

variable {ι : Type*}

/-- Pointwise multiplication by an `L^∞` function preserves `L²(qMeasure ι)`. -/
lemma memLp_mul_of_memLp_top {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (g : Lp ℂ 2 (qMeasure ι)) :
    MemLp (fun q => f q * g q) 2 (qMeasure ι) := by
  have hmeas : AEStronglyMeasurable (fun q => f q * g q) (qMeasure ι) :=
    hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  set C : ℝ := (eLpNorm f ⊤ (qMeasure ι)).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have htop : eLpNorm f ⊤ (qMeasure ι) ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hbd : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ C := by
    have hae := ae_le_eLpNormEssSup (f := f) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    have h1 := ENNReal.toReal_mono htop hq
    simpa [C] using h1
  refine ((Lp.memLp g).const_smul (C : ℂ)).mono hmeas ?_
  filter_upwards [hbd] with q hq
  rw [Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

/-- `L²`-norm bound for multiplication by an `L^∞` function with a.e. bound `C ≥ 0`. -/
lemma norm_toLp_mul_le_of_ae_bound {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ C) (g : Lp ℂ 2 (qMeasure ι)) :
    ‖(memLp_mul_of_memLp_top hf g).toLp (fun q => f q * g q)‖ ≤ C * ‖g‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle : eLpNorm (fun q => f q * g q) 2 (qMeasure ι) ≤
      ENNReal.ofReal C * eLpNorm g 2 (qMeasure ι) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_ 2
    filter_upwards [hfC] with q hq
    change ‖f q * g q‖ ≤ C * ‖g q‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have hfin : ENNReal.ofReal C * eLpNorm g 2 (qMeasure ι) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)
  calc (eLpNorm (fun q => f q * g q) 2 (qMeasure ι)).toReal
      ≤ (ENNReal.ofReal C * eLpNorm g 2 (qMeasure ι)).toReal := ENNReal.toReal_mono hfin hle
    _ = (ENNReal.ofReal C).toReal * (eLpNorm g 2 (qMeasure ι)).toReal := ENNReal.toReal_mul
    _ = C * (eLpNorm g 2 (qMeasure ι)).toReal := by rw [ENNReal.toReal_ofReal hC]

/-- Bounded multiplication operator `M_f : L²(QSpace ι, qMeasure ι) →L[ℂ] L²(QSpace ι, qMeasure ι)`
for any `f ∈ L^∞(QSpace ι, qMeasure ι)`. -/
def qMulOp (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_mul_of_memLp_top hf g).toLp (fun q => f q * g q)
      map_add' := fun g₁ g₂ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_memLp_top hf (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_memLp_top hf g₁).toLp _)
            ((memLp_mul_of_memLp_top hf g₂).toLp _),
          (memLp_mul_of_memLp_top hf g₁).coeFn_toLp,
          (memLp_mul_of_memLp_top hf g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with q h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_memLp_top hf (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_memLp_top hf g).toLp _),
          (memLp_mul_of_memLp_top hf g).coeFn_toLp,
          Lp.coeFn_smul c g] with q h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]
        ring }
    (eLpNorm f ⊤ (qMeasure ι)).toReal
    (fun g => by
      have htop : eLpNorm f ⊤ (qMeasure ι) ≠ ⊤ := hf.eLpNorm_lt_top.ne
      have hbd : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ (eLpNorm f ⊤ (qMeasure ι)).toReal := by
        have hae := ae_le_eLpNormEssSup (f := f) (μ := qMeasure ι)
        rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hae
        filter_upwards [hae] with q hq
        simpa using ENNReal.toReal_mono htop hq
      exact norm_toLp_mul_le_of_ae_bound hf ENNReal.toReal_nonneg hbd g)

/-- Almost-everywhere pointwise action of `qMulOp f hf`. -/
lemma qMulOp_coeFn (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) (g : Lp ℂ 2 (qMeasure ι)) :
    (qMulOp f hf g : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => f q * g q :=
  (memLp_mul_of_memLp_top hf g).coeFn_toLp

/-- `qMulOp` depends only on the a.e.-equivalence class of `f`. -/
lemma qMulOp_congr_ae {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) (h : f₁ =ᵐ[qMeasure ι] f₂) :
    qMulOp f₁ hf₁ = qMulOp f₂ hf₂ := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn f₁ hf₁ g, qMulOp_coeFn f₂ hf₂ g, h] with q h1 h2 hq
  rw [h1, h2, hq]

/-- Operator-norm upper bound from a pointwise a.e. bound `‖f q‖ ≤ C`. -/
lemma norm_qMulOp_le_of_ae_bound {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ C) :
    ‖qMulOp f hf‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun g =>
    norm_toLp_mul_le_of_ae_bound hf hC hfC g

/-- Operator-norm upper bound by the essential supremum `(eLpNorm f ⊤).toReal`. -/
lemma norm_qMulOp_le (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    ‖qMulOp f hf‖ ≤ (eLpNorm f ⊤ (qMeasure ι)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Exact isometry: the operator norm of `qMulOp f hf` equals the essential supremum
`(eLpNorm f ⊤ (qMeasure ι)).toReal`. -/
theorem norm_qMulOp_eq (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    ‖qMulOp f hf‖ = (eLpNorm f ⊤ (qMeasure ι)).toReal := by
  refine le_antisymm (norm_qMulOp_le f hf) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
  have hc_pos : 0 < c := lt_of_le_of_lt (norm_nonneg _) hc_gt
  let f₀ : QSpace ι → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[qMeasure ι] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let s : Set (QSpace ι) := {q | c ≤ ‖f₀ q‖}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const hf₀_meas.norm.measurable
  have hμs_pos : 0 < qMeasure ι s := by
    by_contra h0
    have hzero : qMeasure ι s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hae_le : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ c := by
      have hns : ∀ᵐ q ∂qMeasure ι, q ∉ s := by
        rw [ae_iff]; simpa [s] using hzero
      filter_upwards [hns, hf₀_ae] with q hq hfeq
      rw [hfeq]
      exact le_of_not_ge hq
    have hle : eLpNorm f ⊤ (qMeasure ι) ≤ ENNReal.ofReal c := by
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hae_le
    have htoReal : (eLpNorm f ⊤ (qMeasure ι)).toReal ≤ c := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal hc_pos.le] at h1
    linarith
  let g : Lp ℂ 2 (qMeasure ι) := indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)
  have hg_pos : 0 < ‖g‖ := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, measureReal_def]
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμs_pos.ne' (measure_ne_top _ _)) _
  have hmul_ge : c * ‖g‖ ≤ ‖qMulOp f hf g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have hle : ENNReal.ofReal c * eLpNorm g 2 (qMeasure ι) ≤
        eLpNorm (qMulOp f hf g) 2 (qMeasure ι) := by
      have h1 : eLpNorm (fun q => (c : ℂ) * g q) 2 (qMeasure ι) ≤
          eLpNorm (qMulOp f hf g) 2 (qMeasure ι) := by
        refine eLpNorm_mono_ae ?_ ?_
        · exact aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable g)
        · filter_upwards [qMulOp_coeFn f hf g, indicatorConstLp_coeFn (p := 2) (hs := hs)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)), hf₀_ae] with q hq hgq hfeq
          rw [hq, hfeq, hgq]
          by_cases hqs : q ∈ s
          · simp only [Set.indicator_of_mem hqs, mul_one, Complex.norm_real,
              Real.norm_of_nonneg hc_pos.le]
            exact hqs
          · simp [Set.indicator_of_notMem hqs]
      have h2 : eLpNorm (fun q => (c : ℂ) * g q) 2 (qMeasure ι) =
          ENNReal.ofReal c * eLpNorm g 2 (qMeasure ι) := by
        have hsm := eLpNorm_const_smul (c : ℂ) (g : QSpace ι → ℂ) 2 (qMeasure ι)
        have hfn : (fun q => (c : ℂ) * g q) = (c : ℂ) • (g : QSpace ι → ℂ) := rfl
        rw [hfn, hsm]
        congr 1
        simp [enorm, Complex.nnnorm_real, Real.nnnorm_of_nonneg hc_pos.le,
          ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
      rwa [h2] at h1
    have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (qMulOp f hf g)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at h3
  have hle_op : ‖qMulOp f hf g‖ ≤ ‖qMulOp f hf‖ * ‖g‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hc_le : c ≤ ‖qMulOp f hf‖ := le_of_mul_le_mul_right (hmul_ge.trans hle_op) hg_pos
  linarith

@[simp]
lemma qMulOp_zero :
    qMulOp (0 : QSpace ι → ℂ) (MemLp.zero (p := ⊤) (μ := qMeasure ι)) = 0 := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (0 : QSpace ι → ℂ) (MemLp.zero (p := ⊤) (μ := qMeasure ι)) g,
    Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q h1 h2
  change (qMulOp (0 : QSpace ι → ℂ) (MemLp.zero (p := ⊤) (μ := qMeasure ι)) g : QSpace ι → ℂ) q =
    ((0 : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
  rw [h1, h2]; simp

@[simp]
lemma qMulOp_one :
    qMulOp (fun _ : QSpace ι => (1 : ℂ)) (memLp_const (1 : ℂ)) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (qMeasure ι)) := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (fun _ => 1) (memLp_const 1) g] with q hq
  simp [hq]

lemma qMulOp_const (c : ℂ) :
    qMulOp (fun _ : QSpace ι => c) (memLp_const c) =
      c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (qMeasure ι)) := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (fun _ => c) (memLp_const c) g, Lp.coeFn_smul c g] with q h1 h2
  simp [h1, h2]

lemma qMulOp_add {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    qMulOp (fun q => f₁ q + f₂ q) (hf₁.add hf₂) = qMulOp f₁ hf₁ + qMulOp f₂ hf₂ := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (fun q => f₁ q + f₂ q) (hf₁.add hf₂) g,
    Lp.coeFn_add (qMulOp f₁ hf₁ g) (qMulOp f₂ hf₂ g),
    qMulOp_coeFn f₁ hf₁ g, qMulOp_coeFn f₂ hf₂ g] with q h1 h2 h3 h4
  change (qMulOp (fun q => f₁ q + f₂ q) (hf₁.add hf₂) g : QSpace ι → ℂ) q =
    ((qMulOp f₁ hf₁ g + qMulOp f₂ hf₂ g : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
  rw [h1, h2, Pi.add_apply, h3, h4, add_mul]

lemma qMulOp_sub {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    qMulOp (fun q => f₁ q - f₂ q) (hf₁.sub hf₂) = qMulOp f₁ hf₁ - qMulOp f₂ hf₂ := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (fun q => f₁ q - f₂ q) (hf₁.sub hf₂) g,
    Lp.coeFn_sub (qMulOp f₁ hf₁ g) (qMulOp f₂ hf₂ g),
    qMulOp_coeFn f₁ hf₁ g, qMulOp_coeFn f₂ hf₂ g] with q h1 h2 h3 h4
  change (qMulOp (fun q => f₁ q - f₂ q) (hf₁.sub hf₂) g : QSpace ι → ℂ) q =
    ((qMulOp f₁ hf₁ g - qMulOp f₂ hf₂ g : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
  rw [h1, h2, Pi.sub_apply, h3, h4, sub_mul]

lemma qMulOp_smul (c : ℂ) {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι)) :
    qMulOp (fun q => c * f q) (hf.const_smul c) = c • qMulOp f hf := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn (fun q => c * f q) (hf.const_smul c) g,
    Lp.coeFn_smul c (qMulOp f hf g), qMulOp_coeFn f hf g] with q h1 h2 h3
  change (qMulOp (fun q => c * f q) (hf.const_smul c) g : QSpace ι → ℂ) q =
    ((c • qMulOp f hf g : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, mul_assoc]

/-- Product of two `L^∞` functions is in `L^∞`. -/
lemma memLp_top_mul {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    MemLp (fun q => f₁ q * f₂ q) ⊤ (qMeasure ι) := by
  have h1 : ∀ᵐ q ∂qMeasure ι, ‖f₁ q‖ ≤ (eLpNorm f₁ ⊤ (qMeasure ι)).toReal := by
    have hae := ae_le_eLpNormEssSup (f := f₁) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hf₁.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    simpa using ENNReal.toReal_mono hf₁.eLpNorm_lt_top.ne hq
  have h2 : ∀ᵐ q ∂qMeasure ι, ‖f₂ q‖ ≤ (eLpNorm f₂ ⊤ (qMeasure ι)).toReal := by
    have hae := ae_le_eLpNormEssSup (f := f₂) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hf₂.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    simpa using ENNReal.toReal_mono hf₂.eLpNorm_lt_top.ne hq
  refine memLp_top_of_bound (hf₁.aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
    ((eLpNorm f₁ ⊤ (qMeasure ι)).toReal * (eLpNorm f₂ ⊤ (qMeasure ι)).toReal) ?_
  filter_upwards [h1, h2] with q hq1 hq2
  rw [norm_mul]
  exact mul_le_mul hq1 hq2 (norm_nonneg _) ENNReal.toReal_nonneg

lemma qMulOp_mul {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    qMulOp (fun q => f₁ q * f₂ q) (memLp_top_mul hf₁ hf₂) =
      (qMulOp f₁ hf₁).comp (qMulOp f₂ hf₂) := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn _ (memLp_top_mul hf₁ hf₂) g,
    qMulOp_coeFn f₁ hf₁ (qMulOp f₂ hf₂ g), qMulOp_coeFn f₂ hf₂ g] with q h1 h2 h3
  change (qMulOp (fun q => f₁ q * f₂ q) (memLp_top_mul hf₁ hf₂) g : QSpace ι → ℂ) q =
    (qMulOp f₁ hf₁ (qMulOp f₂ hf₂ g) : QSpace ι → ℂ) q
  rw [h1, h2, h3, mul_assoc]

lemma qMulOp_comm {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    (qMulOp f₁ hf₁).comp (qMulOp f₂ hf₂) = (qMulOp f₂ hf₂).comp (qMulOp f₁ hf₁) := by
  rw [← qMulOp_mul hf₁ hf₂, ← qMulOp_mul hf₂ hf₁]
  exact qMulOp_congr_ae _ _ (Eventually.of_forall fun q => mul_comm (f₁ q) (f₂ q))

/-- Complex conjugation preserves `L^∞`. -/
lemma memLp_top_conj {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι)) :
    MemLp (fun q => starRingEnd ℂ (f q)) ⊤ (qMeasure ι) := by
  have h1 : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ (eLpNorm f ⊤ (qMeasure ι)).toReal := by
    have hae := ae_le_eLpNormEssSup (f := f) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    simpa using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hq
  refine memLp_top_of_bound (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (eLpNorm f ⊤ (qMeasure ι)).toReal ?_
  filter_upwards [h1] with q hq
  simpa [Complex.norm_conj] using hq

/-- Inner-product adjoint identity `⟪qMulOp f hf u, v⟫ = ⟪u, qMulOp (conj ∘ f) _ v⟫`. -/
lemma inner_qMulOp_left {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (u v : Lp ℂ 2 (qMeasure ι)) :
    ⟪qMulOp f hf u, v⟫_ℂ = ⟪u, qMulOp (fun q => starRingEnd ℂ (f q)) (memLp_top_conj hf) v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [qMulOp_coeFn f hf u, qMulOp_coeFn _ (memLp_top_conj hf) v] with q h1 h2
  simp only [h1, h2, RCLike.inner_apply, map_mul]
  ring

/-- Operator adjoint `(qMulOp f hf)† = qMulOp (conj ∘ f) _`. -/
theorem qMulOp_adjoint (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    ContinuousLinearMap.adjoint (qMulOp f hf) =
      qMulOp (fun q => starRingEnd ℂ (f q)) (memLp_top_conj hf) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_qMulOp_left]

/-- Self-adjointness of `qMulOp f hf` for a.e.-real `f`. -/
theorem qMulOp_isSelfAdjoint_of_real {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (hreal : ∀ᵐ q ∂qMeasure ι, (f q).im = 0) :
    ContinuousLinearMap.adjoint (qMulOp f hf) = qMulOp f hf := by
  rw [qMulOp_adjoint]
  refine qMulOp_congr_ae _ _ ?_
  filter_upwards [hreal] with q hq
  exact Complex.conj_eq_iff_im.mpr hq

/-- Symmetry of `qMulOp f hf` for a.e.-real `f`. -/
lemma inner_qMulOp_selfAdjoint {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (hreal : ∀ᵐ q ∂qMeasure ι, (f q).im = 0) (u v : Lp ℂ 2 (qMeasure ι)) :
    ⟪qMulOp f hf u, v⟫_ℂ = ⟪u, qMulOp f hf v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, qMulOp_isSelfAdjoint_of_real hf hreal]

private lemma re_integral_qMeasure {f : QSpace ι → ℂ} (hf : Integrable f (qMeasure ι)) :
    (∫ q, f q ∂qMeasure ι).re = ∫ q, (f q).re ∂qMeasure ι := by
  change Complex.reCLM (∫ q, f q ∂qMeasure ι) = ∫ q, Complex.reCLM (f q) ∂qMeasure ι
  exact (Complex.reCLM.integral_comp_comm hf).symm

private lemma norm_sq_Lp_eq_integral (u : Lp ℂ 2 (qMeasure ι)) :
    ‖u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂qMeasure ι := by
  have hin : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [← Complex.ofReal_pow]
  have hre : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by rw [hin, Complex.ofReal_re]
  rw [hre, L2.inner_def, re_integral_qMeasure (L2.integrable_inner u u)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp [← Complex.ofReal_pow]

/-- Nonnegativity of `Re ⟪u, qMulOp f hf u⟫` for a.e. real nonnegative `f`. -/
theorem qMulOp_nonneg_of_real_nonneg {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (hreal : ∀ᵐ q ∂qMeasure ι, (f q).im = 0 ∧ 0 ≤ (f q).re) (u : Lp ℂ 2 (qMeasure ι)) :
    0 ≤ (⟪u, qMulOp f hf u⟫_ℂ).re := by
  rw [L2.inner_def, re_integral_qMeasure (L2.integrable_inner u (qMulOp f hf u))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [qMulOp_coeFn f hf u, hreal] with q hq ⟨him, hre⟩
  have hfq : f q = ((f q).re : ℂ) := (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)).symm
  change 0 ≤ (⟪u q, (qMulOp f hf u : QSpace ι → ℂ) q⟫_ℂ).re
  rw [hq, hfq, RCLike.inner_apply]
  have hprod : ((f q).re : ℂ) * u q * starRingEnd ℂ (u q) =
      (((f q).re * ‖u q‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hprod, Complex.ofReal_re]
  exact mul_nonneg hre (sq_nonneg _)

/-- Applying `qMulOp f hf` to the constant function `1 ∈ L²(qMeasure ι)` recovers `f` a.e. -/
lemma qMulOp_apply_const_one (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    (qMulOp f hf (Lp.const 2 (qMeasure ι) (1 : ℂ)) : QSpace ι → ℂ) =ᵐ[qMeasure ι] f := by
  filter_upwards [qMulOp_coeFn f hf (Lp.const 2 (qMeasure ι) (1 : ℂ)),
    Lp.coeFn_const (p := 2) (μ := qMeasure ι) (c := (1 : ℂ))] with q h1 h2
  rw [h1, h2]
  simp

/-- Strong convergence of uniformly bounded a.e.-convergent multiplication operators (DCT). -/
theorem qMulOp_tendsto_strong {f_n : ℕ → QSpace ι → ℂ} {f : QSpace ι → ℂ}
    (hf_n : ∀ n, MemLp (f_n n) ⊤ (qMeasure ι)) (hf : MemLp f ⊤ (qMeasure ι))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n, ∀ᵐ q ∂qMeasure ι, ‖f_n n q‖ ≤ C)
    (hlim : ∀ᵐ q ∂qMeasure ι, Tendsto (fun n => f_n n q) atTop (𝓝 (f q)))
    (g : Lp ℂ 2 (qMeasure ι)) :
    Tendsto (fun n => qMulOp (f_n n) (hf_n n) g) atTop (𝓝 (qMulOp f hf g)) := by
  have hfb : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hbd, hlim] with q hq hlimq
    exact le_of_tendsto hlimq.norm (Eventually.of_forall hq)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ∫ q, ‖((qMulOp (f_n n) (hf_n n) g - qMulOp f hf g :
      Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι) atTop (𝓝 0) := by
    have h_eq : ∀ n, ∫ q, ‖((qMulOp (f_n n) (hf_n n) g - qMulOp f hf g :
        Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι =
        ∫ q, ‖(f_n n q - f q) * g q‖ ^ 2 ∂qMeasure ι := fun n => by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (qMulOp (f_n n) (hf_n n) g) (qMulOp f hf g),
        qMulOp_coeFn (f_n n) (hf_n n) g, qMulOp_coeFn f hf g] with q hsub h1 h2
      rw [hsub]
      simp only [Pi.sub_apply, h1, h2, sub_mul]
    simp_rw [h_eq]
    have hbound_int : Integrable (fun q => (2 * C) ^ 2 * ‖g q‖ ^ 2) (qMeasure ι) :=
      ((Lp.memLp g).norm.integrable_sq).const_mul _
    have hlim0 := tendsto_integral_of_dominated_convergence
      (F := fun n q => ‖(f_n n q - f q) * g q‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun q => (2 * C) ^ 2 * ‖g q‖ ^ 2)
      (fun n => (((hf_n n).aestronglyMeasurable.sub hf.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable g)).norm.pow 2)
      hbound_int
      (fun n => by
        filter_upwards [hbd n, hfb] with q h1 h2
        change ‖‖(f_n n q - f q) * g q‖ ^ 2‖ ≤ (2 * C) ^ 2 * ‖g q‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hsub_le : ‖f_n n q - f q‖ ≤ 2 * C := by
          calc ‖f_n n q - f q‖ ≤ ‖f_n n q‖ + ‖f q‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add h1 h2
            _ = 2 * C := by ring
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsub_le) (sq_nonneg _))
      (by
        filter_upwards [hlim] with q hq
        have h1 : Tendsto (fun n => ‖(f_n n q - f q) * g q‖ ^ 2) atTop
            (𝓝 (‖(f q - f q) * g q‖ ^ 2)) :=
          (((hq.sub tendsto_const_nhds).mul tendsto_const_nhds).norm).pow 2
        simpa using h1)
    simpa using hlim0
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  rw [← norm_sq_Lp_eq_integral, Real.sqrt_sq (norm_nonneg _)]

/-! ### 2. Maximal Abelianness and WOT-Closure of `𝔄` -/

/-- Measurable indicator function `1_s : QSpace ι → ℂ` is in `L^∞(qMeasure ι)`. -/
lemma memLp_top_indicator_one {s : Set (QSpace ι)} (hs : MeasurableSet s) :
    MemLp (s.indicator (fun _ : QSpace ι => (1 : ℂ))) ⊤ (qMeasure ι) := by
  refine memLp_top_of_bound (aestronglyMeasurable_const.indicator hs) 1 (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ s
  · simp [Set.indicator_of_mem hq]
  · simp [Set.indicator_of_notMem hq]

/-- Multiplying the constant `1` by `1_s` yields `indicatorConstLp 2 hs _ 1`. -/
lemma qMulOp_indicator_apply_const_one {s : Set (QSpace ι)} (hs : MeasurableSet s) :
    qMulOp (s.indicator (fun _ : QSpace ι => (1 : ℂ))) (memLp_top_indicator_one hs)
      (Lp.const 2 (qMeasure ι) (1 : ℂ)) =
      indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ) := by
  refine Lp.ext ?_
  filter_upwards [qMulOp_apply_const_one _ (memLp_top_indicator_one hs),
    indicatorConstLp_coeFn (p := 2) (μ := qMeasure ι) (hs := hs) (hμs := measure_ne_top _ _)
      (c := (1 : ℂ))] with q h1 h2
  rw [h1, h2]

/-- **Maximal abelianness**: any bounded operator `T` on `L²(qMeasure ι)` commuting with all
measurable indicator multipliers `qMulOp (1_s)` is itself `qMulOp h hh` for `h = T(1)` with
`‖h q‖ ≤ ‖T‖` a.e. -/
theorem qMulOp_of_commute_indicator (T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι))
    (hcomm : ∀ {s : Set (QSpace ι)} (hs : MeasurableSet s),
      T.comp (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs)) =
        (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs)).comp T) :
    ∃ (h : QSpace ι → ℂ) (hh : MemLp h ⊤ (qMeasure ι)),
      T = qMulOp h hh ∧ (∀ᵐ q ∂qMeasure ι, ‖h q‖ ≤ ‖T‖) := by
  let hLp : Lp ℂ 2 (qMeasure ι) := T (Lp.const 2 (qMeasure ι) (1 : ℂ))
  let h : QSpace ι → ℂ := (hLp : QSpace ι → ℂ)
  have hT_ind : ∀ {s : Set (QSpace ι)} (hs : MeasurableSet s),
      T (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)) =
        qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs) hLp := by
    intro s hs
    rw [← qMulOp_indicator_apply_const_one hs]
    exact congrArg (fun L => L (Lp.const 2 (qMeasure ι) (1 : ℂ))) (hcomm hs)
  -- Step 1: `‖h q‖ ≤ ‖T‖` a.e. by testing `T` on `{q | ‖T‖ + 1/(n+1) ≤ ‖h₀ q‖}`
  let h₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable hLp).mk h
  have hh₀_meas : StronglyMeasurable h₀ := (Lp.aestronglyMeasurable hLp).stronglyMeasurable_mk
  have hh₀_ae : h =ᵐ[qMeasure ι] h₀ := (Lp.aestronglyMeasurable hLp).ae_eq_mk
  have hbd_eps : ∀ ε : ℝ, 0 < ε → ∀ᵐ q ∂qMeasure ι, ‖h q‖ < ‖T‖ + ε := by
    intro ε hε
    let s : Set (QSpace ι) := {q | ‖T‖ + ε ≤ ‖h₀ q‖}
    have hs : MeasurableSet s :=
      measurableSet_le measurable_const hh₀_meas.norm.measurable
    let g : Lp ℂ 2 (qMeasure ι) := indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)
    have hge : (‖T‖ + ε) * ‖g‖ ≤ ‖T g‖ := by
      rw [hT_ind hs, Lp.norm_def, Lp.norm_def]
      have hle : ENNReal.ofReal (‖T‖ + ε) * eLpNorm g 2 (qMeasure ι) ≤
          eLpNorm (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs) hLp) 2
            (qMeasure ι) := by
        have h1 : eLpNorm (fun q => ((‖T‖ + ε : ℝ) : ℂ) * g q) 2 (qMeasure ι) ≤
            eLpNorm (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs) hLp) 2
              (qMeasure ι) := by
          refine eLpNorm_mono_ae ?_ ?_
          · exact aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable g)
          · filter_upwards [qMulOp_coeFn _ (memLp_top_indicator_one hs) hLp,
              indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
              hh₀_ae] with q hq hgq hheq
            rw [hq, hgq]
            by_cases hqs : q ∈ s
            · simp only [Set.indicator_of_mem hqs, mul_one, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity : 0 ≤ ‖T‖ + ε)]
              change ‖T‖ + ε ≤ ‖h q‖
              rw [hheq]
              exact hqs
            · simp [Set.indicator_of_notMem hqs]
        have h2 : eLpNorm (fun q => ((‖T‖ + ε : ℝ) : ℂ) * g q) 2 (qMeasure ι) =
            ENNReal.ofReal (‖T‖ + ε) * eLpNorm g 2 (qMeasure ι) := by
          have hnn : 0 ≤ ‖T‖ + ε := by positivity
          have hsm := eLpNorm_const_smul ((‖T‖ + ε : ℝ) : ℂ) (g : QSpace ι → ℂ) 2 (qMeasure ι)
          have hfn : (fun q => ((‖T‖ + ε : ℝ) : ℂ) * g q) =
              ((‖T‖ + ε : ℝ) : ℂ) • (g : QSpace ι → ℂ) := rfl
          rw [hfn, hsm]
          congr 1
          change ((‖((‖T‖ + ε : ℝ) : ℂ)‖₊ : ℝ≥0∞)) = ENNReal.ofReal (‖T‖ + ε)
          rw [Complex.nnnorm_real, Real.nnnorm_of_nonneg hnn, ENNReal.ofReal_eq_coe_nnreal hnn]
        rwa [h2] at h1
      have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    have hle : ‖T g‖ ≤ ‖T‖ * ‖g‖ := ContinuousLinearMap.le_opNorm T g
    have hg_zero : ‖g‖ = 0 := by
      have h0 : ε * ‖g‖ ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h0 hε) (norm_nonneg _)
    have hμs_zero : qMeasure ι s = 0 := by
      by_contra hne
      have hpos : 0 < ‖g‖ := by
        rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, measureReal_def]
        simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
        exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hne (measure_ne_top _ _)) _
      linarith
    have hns : ∀ᵐ q ∂qMeasure ι, q ∉ s := by
      rw [ae_iff]; simpa [s] using hμs_zero
    filter_upwards [hns, hh₀_ae] with q hq hheq
    rw [hheq]
    exact lt_of_not_ge hq
  have hbd : ∀ᵐ q ∂qMeasure ι, ‖h q‖ ≤ ‖T‖ := by
    have hall : ∀ᵐ q ∂qMeasure ι, ∀ n : ℕ, ‖h q‖ < ‖T‖ + 1 / ((n : ℝ) + 1) :=
      ae_all_iff.mpr fun n => hbd_eps (1 / ((n : ℝ) + 1)) (by positivity)
    filter_upwards [hall] with q hq
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hq n).le.trans (by linarith)
  have hh : MemLp h ⊤ (qMeasure ι) := memLp_top_of_bound (Lp.aestronglyMeasurable hLp) ‖T‖ hbd
  -- Step 2: `T = qMulOp h hh` by `Lp.induction`
  refine ⟨h, hh, ?_, hbd⟩
  ext1 u
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun u => T u = qMulOp h hh u)
    (fun c s hs hμs => ?_)
    (fun f₁ f₂ hf₁ hf₂ _ h1 h2 => by rw [map_add, map_add, h1, h2])
    (isClosed_eq T.continuous (qMulOp h hh).continuous) u
  have hind : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp ℂ 2 (qMeasure ι)) =
      c • indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ) := by
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
      Lp.coeFn_smul c (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with q h1 h2 h3
    change (indicatorConstLp 2 hs hμs.ne c : QSpace ι → ℂ) q = _
    simp only [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    by_cases hqs : q ∈ s <;> simp [hqs]
  rw [hind, map_smul, map_smul, hT_ind hs]
  congr 1
  refine Lp.ext ?_
  filter_upwards [qMulOp_coeFn _ (memLp_top_indicator_one hs) hLp,
    qMulOp_coeFn h hh (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with q h1 h2 h3
  rw [h1, h2, h3]
  change s.indicator (fun _ => (1 : ℂ)) q * h q = h q * s.indicator (fun _ => (1 : ℂ)) q
  exact mul_comm _ _

/-- **WOT-closure of `𝔄`**: any bounded operator `T` that is a weak-operator limit of bounded
multiplication operators `qMulOp (f_n)` is itself `qMulOp h hh`. -/
theorem qMulOp_closed_wot {f_n : ℕ → QSpace ι → ℂ} (hf_n : ∀ n, MemLp (f_n n) ⊤ (qMeasure ι))
    (T : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι))
    (hwot : ∀ u v : Lp ℂ 2 (qMeasure ι),
      Tendsto (fun n => ⟪u, qMulOp (f_n n) (hf_n n) v⟫_ℂ) atTop (𝓝 ⟪u, T v⟫_ℂ)) :
    ∃ (h : QSpace ι → ℂ) (hh : MemLp h ⊤ (qMeasure ι)), T = qMulOp h hh := by
  have hcomm : ∀ {s : Set (QSpace ι)} (hs : MeasurableSet s),
      T.comp (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs)) =
        (qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs)).comp T := by
    intro s hs
    let P := qMulOp (s.indicator (fun _ => (1 : ℂ))) (memLp_top_indicator_one hs)
    have hP_real : ∀ᵐ q ∂qMeasure ι, (s.indicator (fun _ : QSpace ι => (1 : ℂ)) q).im = 0 :=
      Eventually.of_forall fun q => by by_cases hq : q ∈ s <;> simp [hq]
    ext1 v
    refine ext_inner_left ℂ fun u => ?_
    have h1 : Tendsto (fun n => ⟪u, qMulOp (f_n n) (hf_n n) (P v)⟫_ℂ) atTop (𝓝 ⟪u, T (P v)⟫_ℂ) :=
      hwot u (P v)
    have h2 : Tendsto (fun n => ⟪P u, qMulOp (f_n n) (hf_n n) v⟫_ℂ) atTop (𝓝 ⟪P u, T v⟫_ℂ) :=
      hwot (P u) v
    have h12 : (fun n => ⟪u, qMulOp (f_n n) (hf_n n) (P v)⟫_ℂ) =
        fun n => ⟪P u, qMulOp (f_n n) (hf_n n) v⟫_ℂ := funext fun n => by
      have hc := congrArg (fun L => L v) (qMulOp_comm (hf_n n) (memLp_top_indicator_one hs))
      change ⟪u, ((qMulOp (f_n n) (hf_n n)).comp P) v⟫_ℂ = _
      rw [hc]
      exact (inner_qMulOp_selfAdjoint (memLp_top_indicator_one hs) hP_real u _).symm
    rw [h12] at h1
    have heq := tendsto_nhds_unique h1 h2
    change ⟪u, T (P v)⟫_ℂ = ⟪u, P (T v)⟫_ℂ
    rw [heq, inner_qMulOp_selfAdjoint (memLp_top_indicator_one hs) hP_real u (T v)]
  obtain ⟨h, hh, hEq, _⟩ := qMulOp_of_commute_indicator T hcomm
  exact ⟨h, hh, hEq⟩

/-- A nonnegative self-adjoint bounded multiplier `qMulOp h hh` has a.e. real nonnegative symbol. -/
theorem ae_real_nonneg_of_qMulOp_nonneg {h : QSpace ι → ℂ} (hh : MemLp h ⊤ (qMeasure ι))
    (hsa : ∀ u v : Lp ℂ 2 (qMeasure ι), ⟪qMulOp h hh u, v⟫_ℂ = ⟪u, qMulOp h hh v⟫_ℂ)
    (hnn : ∀ u : Lp ℂ 2 (qMeasure ι), 0 ≤ (⟪u, qMulOp h hh u⟫_ℂ).re) :
    ∀ᵐ q ∂qMeasure ι, (h q).im = 0 ∧ 0 ≤ (h q).re := by
  have hreal : ∀ᵐ q ∂qMeasure ι, (h q).im = 0 := by
    have hadj : qMulOp (fun q => starRingEnd ℂ (h q)) (memLp_top_conj hh) = qMulOp h hh := by
      rw [← qMulOp_adjoint h hh]
      refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hsa u v]
    have h1 := congrArg (fun L => (L (Lp.const 2 (qMeasure ι) (1 : ℂ)) : QSpace ι → ℂ)) hadj
    filter_upwards [qMulOp_apply_const_one _ (memLp_top_conj hh),
      qMulOp_apply_const_one h hh, EventuallyEq.of_eq h1] with q hq1 hq2 hq3
    have hc : starRingEnd ℂ (h q) = h q := by rw [← hq1, hq3, hq2]
    exact Complex.conj_eq_iff_im.mp hc
  have hre_nn : ∀ᵐ q ∂qMeasure ι, 0 ≤ (h q).re := by
    let h₀ : QSpace ι → ℂ := hh.aestronglyMeasurable.mk h
    have hh₀_meas : StronglyMeasurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk
    have hh₀_ae : h =ᵐ[qMeasure ι] h₀ := hh.aestronglyMeasurable.ae_eq_mk
    have hlt : ∀ n : ℕ, ∀ᵐ q ∂qMeasure ι, -(1 / ((n : ℝ) + 1)) < (h q).re := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let s : Set (QSpace ι) := {q | (h₀ q).re ≤ -ε}
      have hs : MeasurableSet s :=
        measurableSet_le (Complex.continuous_re.measurable.comp hh₀_meas.measurable) measurable_const
      let u : Lp ℂ 2 (qMeasure ι) := indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)
      have h0 : 0 ≤ (⟪u, qMulOp h hh u⟫_ℂ).re := hnn u
      have hle : (⟪u, qMulOp h hh u⟫_ℂ).re ≤ -ε * (qMeasure ι s).toReal := by
        rw [L2.inner_def, re_integral_qMeasure (L2.integrable_inner (𝕜 := ℂ) u (qMulOp h hh u))]
        have heq : ∫ q, (⟪u q, (qMulOp h hh u : QSpace ι → ℂ) q⟫_ℂ).re ∂qMeasure ι =
            ∫ q, s.indicator (fun q => (h₀ q).re) q ∂qMeasure ι := by
          refine integral_congr_ae ?_
          filter_upwards [qMulOp_coeFn h hh u,
            indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
            hh₀_ae] with q h1 h2 h3
          rw [h1, h2, h3]
          by_cases hqs : q ∈ s <;> simp [hqs]
        rw [heq]
        have hint_re : Integrable (s.indicator fun q => (h₀ q).re) (qMeasure ι) := by
          have hmem : MemLp h₀ ⊤ (qMeasure ι) := hh.ae_eq hh₀_ae
          have hbd := hmem.mono_exponent (p := 1) le_top
          exact ((Complex.reCLM.integrable_comp (memLp_one_iff_integrable.mp hbd)).indicator hs)
        have hint_c : Integrable (s.indicator fun _ : QSpace ι => -ε) (qMeasure ι) :=
          (integrable_const (-ε)).indicator hs
        have hmono : ∫ q, s.indicator (fun q => (h₀ q).re) q ∂qMeasure ι ≤
            ∫ q, s.indicator (fun _ => -ε) q ∂qMeasure ι := by
          refine integral_mono_ae hint_re hint_c (Eventually.of_forall fun q => ?_)
          by_cases hqs : q ∈ s
          · rw [Set.indicator_of_mem hqs, Set.indicator_of_mem hqs]
            exact hqs
          · simp [Set.indicator_of_notMem hqs]
        calc ∫ q, s.indicator (fun q => (h₀ q).re) q ∂qMeasure ι
            ≤ ∫ q, s.indicator (fun _ => -ε) q ∂qMeasure ι := hmono
          _ = (qMeasure ι s).toReal * (-ε) := by
              rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def]
          _ = -ε * (qMeasure ι s).toReal := mul_comm _ _
      have hμs0 : (qMeasure ι s).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := qMeasure ι s)]
      have hμs_zero : qMeasure ι s = 0 :=
        (ENNReal.toReal_eq_zero_iff (qMeasure ι s)).mp hμs0 |>.resolve_right (measure_ne_top _ _)
      have hns : ∀ᵐ q ∂qMeasure ι, q ∉ s := by
        rw [ae_iff]; simpa [s] using hμs_zero
      filter_upwards [hns, hh₀_ae] with q hq hheq
      rw [hheq]
      exact lt_of_not_ge hq
    filter_upwards [ae_all_iff.mpr hlt] with q hq
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hq n]
  filter_upwards [hreal, hre_nn] with q h1 h2
  exact ⟨h1, h2⟩

/-! ### 3. Real `C⁰` / `C¹` Functional Calculus in `L^∞(Q)` -/

/-- Strong continuity of continuous functional calculus on uniformly bounded real multipliers:
if `|f_n|, |f| ≤ R` a.e., `qMulOp (f_n) → qMulOp f` strongly, and `φ : ℝ → ℝ` is continuous,
then `qMulOp (φ ∘ f_n) → qMulOp (φ ∘ f)` strongly. -/
theorem qMulOp_comp_tendsto_strong {f_n : ℕ → QSpace ι → ℝ} {f : QSpace ι → ℝ}
    (hf_n : ∀ n, MemLp (fun q => (f_n n q : ℂ)) ⊤ (qMeasure ι))
    (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
    {R : ℝ}
    (hbd_n : ∀ n, ∀ᵐ q ∂qMeasure ι, |f_n n q| ≤ R)
    (hbd : ∀ᵐ q ∂qMeasure ι, |f q| ≤ R)
    (hstrong : ∀ g : Lp ℂ 2 (qMeasure ι),
      Tendsto (fun n => qMulOp (fun q => (f_n n q : ℂ)) (hf_n n) g) atTop
        (𝓝 (qMulOp (fun q => (f q : ℂ)) hf g)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ (hφ_n : ∀ n, MemLp (fun q => (φ (f_n n q) : ℂ)) ⊤ (qMeasure ι))
      (hφ_f : MemLp (fun q => (φ (f q) : ℂ)) ⊤ (qMeasure ι)),
      ∀ g : Lp ℂ 2 (qMeasure ι),
        Tendsto (fun n => qMulOp (fun q => (φ (f_n n q) : ℂ)) (hφ_n n) g) atTop
          (𝓝 (qMulOp (fun q => (φ (f q) : ℂ)) hφ_f g)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn (s := Set.Icc (-R) R))
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hM'_bd : ∀ x ∈ Set.Icc (-R) R, |φ x| ≤ M' := fun x hx => by
    have hx' : |φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact hx'.trans (le_max_left M 1)
  have hmeas_real : ∀ {u : QSpace ι → ℝ}, MemLp (fun q => (u q : ℂ)) ⊤ (qMeasure ι) →
      AEStronglyMeasurable (fun q => (φ (u q) : ℂ)) (qMeasure ι) := fun hu =>
    (Complex.continuous_ofReal.comp (hφ.comp Complex.continuous_re)).comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hφ_n : ∀ n, MemLp (fun q => (φ (f_n n q) : ℂ)) ⊤ (qMeasure ι) := fun n =>
    memLp_top_of_bound (hmeas_real (hf_n n)) M' (by
      filter_upwards [hbd_n n] with q hq
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hM'_bd _ (abs_le.mp hq))
  have hφ_f : MemLp (fun q => (φ (f q) : ℂ)) ⊤ (qMeasure ι) :=
    memLp_top_of_bound (hmeas_real hf) M' (by
      filter_upwards [hbd] with q hq
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hM'_bd _ (abs_le.mp hq))
  refine ⟨hφ_n, hφ_f, fun g => ?_⟩
  -- Step 1: `‖f_n - f‖_{L²} → 0` by evaluating strong convergence on `Lp.const 1`
  have hL2 : Tendsto (fun n => ∫ q, ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 ∂qMeasure ι) atTop (𝓝 0) := by
    have h1 := (hstrong (Lp.const 2 (qMeasure ι) (1 : ℂ)))
    have h2 : Tendsto (fun n => ‖qMulOp (fun q => (f_n n q : ℂ)) (hf_n n)
        (Lp.const 2 (qMeasure ι) (1 : ℂ)) -
        qMulOp (fun q => (f q : ℂ)) hf (Lp.const 2 (qMeasure ι) (1 : ℂ))‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp h1).pow 2)
    refine h2.congr fun n => ?_
    rw [norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (qMulOp (fun q => (f_n n q : ℂ)) (hf_n n) (Lp.const 2 (qMeasure ι) (1 : ℂ)))
        (qMulOp (fun q => (f q : ℂ)) hf (Lp.const 2 (qMeasure ι) (1 : ℂ))),
      qMulOp_apply_const_one _ (hf_n n), qMulOp_apply_const_one _ hf] with q hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]
  -- Step 2: Uniform continuity of `φ` on `[-R, R]` + bounded truncation of `g`
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hφ.continuousOn (s := Set.Icc (-R) R))
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Truncate `g` to a bounded `g_B` with `‖g - g_B‖ < ε / (6 M')`
  have htrunc : ∃ B : ℝ, 0 < B ∧ ∃ gB : Lp ℂ 2 (qMeasure ι),
      (∀ᵐ q ∂qMeasure ι, ‖gB q‖ ≤ B) ∧ ‖g - gB‖ < ε / (6 * M') := by
    let g_k : ℕ → QSpace ι → ℂ := fun k q =>
      if ‖g q‖ ≤ (k : ℝ) + 1 then g q else 0
    have hg_k_mem : ∀ k, MemLp (g_k k) 2 (qMeasure ι) := fun k => by
      have hm : AEStronglyMeasurable (g_k k) (qMeasure ι) := by
        let g₀ := (Lp.aestronglyMeasurable g).mk g
        have hg₀_s := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
        have hg₀_ae := (Lp.aestronglyMeasurable g).ae_eq_mk
        have hs : MeasurableSet {q | ‖g₀ q‖ ≤ (k : ℝ) + 1} :=
          measurableSet_le hg₀_s.norm.measurable measurable_const
        refine (hg₀_s.aestronglyMeasurable.indicator hs).congr ?_
        filter_upwards [hg₀_ae] with q hq
        dsimp only [g_k]
        by_cases hle : ‖g₀ q‖ ≤ (k : ℝ) + 1
        · have hmem : q ∈ {q | ‖g₀ q‖ ≤ (k : ℝ) + 1} := hle
          have hle' : ‖g q‖ ≤ (k : ℝ) + 1 := by rwa [hq]
          rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun hn => absurd hle' hn), hq]
        · have hnmem : q ∉ {q | ‖g₀ q‖ ≤ (k : ℝ) + 1} := hle
          have hle' : ¬ ‖g q‖ ≤ (k : ℝ) + 1 := by rwa [hq]
          rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr (fun hy => absurd hy hle')]
      refine (Lp.memLp g).mono hm (Eventually.of_forall fun q => ?_)
      by_cases hle : ‖g q‖ ≤ (k : ℝ) + 1 <;> simp [g_k, hle]
    have hconv : Tendsto (fun k => ∫ q, ‖g q - g_k k q‖ ^ 2 ∂qMeasure ι) atTop (𝓝 0) := by
      have h1 := tendsto_integral_of_dominated_convergence
        (F := fun k q => ‖g q - g_k k q‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun q => ‖g q‖ ^ 2)
        (fun k => ((Lp.aestronglyMeasurable g).sub (hg_k_mem k).aestronglyMeasurable).norm.pow 2)
        (Lp.memLp g).norm.integrable_sq
        (fun k => Eventually.of_forall fun q => by
          change ‖‖g q - g_k k q‖ ^ 2‖ ≤ ‖g q‖ ^ 2
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hle : ‖g q‖ ≤ (k : ℝ) + 1 <;> simp [g_k, hle])
        (Eventually.of_forall fun q => by
          obtain ⟨K, hK⟩ := exists_nat_gt ‖g q‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk => ?_⟩)
          have hle : ‖g q‖ ≤ (k : ℝ) + 1 := by
            have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          simp [g_k, hle])
      simpa using h1
    have hpos_sq : 0 < (ε / (6 * M')) ^ 2 := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hconv) ((ε / (6 * M')) ^ 2) hpos_sq
    let gB : Lp ℂ 2 (qMeasure ι) := (hg_k_mem K).toLp (g_k K)
    refine ⟨(K : ℝ) + 1, by positivity, gB, ?_, ?_⟩
    · filter_upwards [(hg_k_mem K).coeFn_toLp] with q hq
      rw [hq]
      by_cases hle : ‖g q‖ ≤ (K : ℝ) + 1
      · simp [g_k, hle]
      · simp [g_k, hle]; positivity
    · have hnorm_sq : ‖g - gB‖ ^ 2 = ∫ q, ‖g q - g_k K q‖ ^ 2 ∂qMeasure ι := by
        rw [norm_sq_Lp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g gB, (hg_k_mem K).coeFn_toLp] with q h1 h2
        rw [h1, Pi.sub_apply, h2]
      have hlt := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
      rw [← hnorm_sq] at hlt
      nlinarith [norm_nonneg (g - gB), div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 6) hM'_pos)]
  obtain ⟨B, hB_pos, gB, hgB_bd, hgB_dist⟩ := htrunc
  -- Choose `δ` for uniform continuity with tolerance `ε / (6 * (‖gB‖ + 1))`
  let ε₁ : ℝ := ε / (6 * (‖gB‖ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε₁ hε₁_pos
  -- Choose `N` so `(2 M' B)² * δ⁻² * ‖f_n - f‖_{L²}² < (ε / 6)²`
  let thresh : ℝ := (ε / 6) ^ 2 * δ ^ 2 / ((2 * M' * B) ^ 2 + 1)
  have hthresh_pos : 0 < thresh := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2) thresh hthresh_pos
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  let T_n := qMulOp (fun q => (φ (f_n n q) : ℂ)) (hφ_n n)
  let T := qMulOp (fun q => (φ (f q) : ℂ)) hφ_f
  have hTn_norm : ‖T_n‖ ≤ M' := norm_qMulOp_le_of_ae_bound (hφ_n n) hM'_pos.le (by
    filter_upwards [hbd_n n] with q hq
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hM'_bd _ (abs_le.mp hq))
  have hT_norm : ‖T‖ ≤ M' := norm_qMulOp_le_of_ae_bound hφ_f hM'_pos.le (by
    filter_upwards [hbd] with q hq
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hM'_bd _ (abs_le.mp hq))
  have hsplit : T_n g - T g = T_n (g - gB) + (T_n gB - T gB) - T (g - gB) := by
    simp only [map_sub]; abel
  have h1 : ‖T_n (g - gB)‖ < ε / 6 := calc
    ‖T_n (g - gB)‖ ≤ ‖T_n‖ * ‖g - gB‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M' * ‖g - gB‖ := mul_le_mul_of_nonneg_right hTn_norm (norm_nonneg _)
    _ < M' * (ε / (6 * M')) := mul_lt_mul_of_pos_left hgB_dist hM'_pos
    _ = ε / 6 := by field_simp [hM'_pos.ne']
  have h3 : ‖T (g - gB)‖ < ε / 6 := calc
    ‖T (g - gB)‖ ≤ ‖T‖ * ‖g - gB‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M' * ‖g - gB‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
    _ < M' * (ε / (6 * M')) := mul_lt_mul_of_pos_left hgB_dist hM'_pos
    _ = ε / 6 := by field_simp [hM'_pos.ne']
  have h2 : ‖T_n gB - T gB‖ < ε / 2 := by
    have hnorm_sq : ‖T_n gB - T gB‖ ^ 2 =
        ∫ q, ‖((φ (f_n n q) : ℂ) - (φ (f q) : ℂ)) * gB q‖ ^ 2 ∂qMeasure ι := by
      rw [norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (T_n gB) (T gB), qMulOp_coeFn _ (hφ_n n) gB,
        qMulOp_coeFn _ hφ_f gB] with q hsub ha hb
      rw [hsub, Pi.sub_apply, ha, hb, ← sub_mul]
    have hpw : ∀ᵐ q ∂qMeasure ι,
        ‖((φ (f_n n q) : ℂ) - (φ (f q) : ℂ)) * gB q‖ ^ 2 ≤
          ε₁ ^ 2 * ‖gB q‖ ^ 2 +
            ((2 * M' * B) ^ 2 / δ ^ 2) * ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 := by
      filter_upwards [hbd_n n, hbd, hgB_bd] with q hqn hq hgq
      rw [norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hclose : |f_n n q - f q| < δ
      · have hφd : |φ (f_n n q) - φ (f q)| < ε₁ := by
          simpa [Real.dist_eq] using hδ (f_n n q) (abs_le.mp hqn) (f q) (abs_le.mp hq)
            (by simpa [Real.dist_eq] using hclose)
        have hle1 : |φ (f_n n q) - φ (f q)| ^ 2 * ‖gB q‖ ^ 2 ≤ ε₁ ^ 2 * ‖gB q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (abs_nonneg _) hε₁_pos.le).mpr hφd.le) (sq_nonneg _)
        have hnn2 : 0 ≤ ((2 * M' * B) ^ 2 / δ ^ 2) * ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 := by
          positivity
        linarith
      · have hfar : δ ≤ |f_n n q - f q| := not_lt.mp hclose
        have hratio : 1 ≤ ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 / δ ^ 2 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_le_div (by positivity)]
          exact (sq_le_sq₀ hδ_pos.le (abs_nonneg _)).mpr hfar
        have hdiff_le : |φ (f_n n q) - φ (f q)| ≤ 2 * M' := by
          calc |φ (f_n n q) - φ (f q)| ≤ |φ (f_n n q)| + |φ (f q)| := abs_sub _ _
            _ ≤ M' + M' := add_le_add (hM'_bd _ (abs_le.mp hqn)) (hM'_bd _ (abs_le.mp hq))
            _ = 2 * M' := by ring
        have hprod_le : |φ (f_n n q) - φ (f q)| * ‖gB q‖ ≤ 2 * M' * B :=
          mul_le_mul hdiff_le hgq (norm_nonneg _) (by positivity)
        have hsq_le : |φ (f_n n q) - φ (f q)| ^ 2 * ‖gB q‖ ^ 2 ≤ (2 * M' * B) ^ 2 := by
          rw [← mul_pow]
          exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)).mpr hprod_le
        have hle2 : |φ (f_n n q) - φ (f q)| ^ 2 * ‖gB q‖ ^ 2 ≤
            ((2 * M' * B) ^ 2 / δ ^ 2) * ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 := by
          calc |φ (f_n n q) - φ (f q)| ^ 2 * ‖gB q‖ ^ 2
              ≤ (2 * M' * B) ^ 2 * 1 := by linarith
            _ ≤ (2 * M' * B) ^ 2 * (‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 / δ ^ 2) :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = ((2 * M' * B) ^ 2 / δ ^ 2) * ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 := by ring
        linarith [mul_nonneg (sq_nonneg ε₁) (sq_nonneg ‖gB q‖)]
    have hintL : Integrable (fun q => ‖((φ (f_n n q) : ℂ) - (φ (f q) : ℂ)) * gB q‖ ^ 2)
        (qMeasure ι) := by
      have hm := ((hφ_n n).sub hφ_f)
      exact (memLp_mul_of_memLp_top hm gB).norm.integrable_sq
    have hintR1 : Integrable (fun q => ε₁ ^ 2 * ‖gB q‖ ^ 2) (qMeasure ι) :=
      (Lp.memLp gB).norm.integrable_sq.const_mul _
    have hintR2 : Integrable (fun q => ((2 * M' * B) ^ 2 / δ ^ 2) *
        ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2) (qMeasure ι) :=
      (((hf_n n).sub hf).mono_exponent (p := 2) le_top).norm.integrable_sq.const_mul _
    have hintR : Integrable (fun q => ε₁ ^ 2 * ‖gB q‖ ^ 2 +
        ((2 * M' * B) ^ 2 / δ ^ 2) * ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2) (qMeasure ι) :=
      hintR1.add hintR2
    have hint_le := integral_mono_ae hintL hintR hpw
    rw [integral_add hintR1 hintR2, integral_const_mul, integral_const_mul] at hint_le
    have hgB_sq : ∫ q, ‖gB q‖ ^ 2 ∂qMeasure ι = ‖gB‖ ^ 2 :=
      (norm_sq_Lp_eq_integral gB).symm
    have hL2_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hL2_n
    have hterm1 : ε₁ ^ 2 * ‖gB‖ ^ 2 ≤ (ε / 6) ^ 2 := by
      have hgb : ‖gB‖ ≤ ‖gB‖ + 1 := by linarith
      have h1' : ε₁ * ‖gB‖ ≤ ε / 6 := by
        dsimp only [ε₁]
        calc ε / (6 * (‖gB‖ + 1)) * ‖gB‖
            ≤ ε / (6 * (‖gB‖ + 1)) * (‖gB‖ + 1) :=
              mul_le_mul_of_nonneg_left hgb (by positivity)
          _ = ε / 6 := by field_simp [show (‖gB‖ + 1 : ℝ) ≠ 0 by positivity]
      rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hε₁_pos.le (norm_nonneg _)) (by positivity)).mpr h1'
    have hterm2 : ((2 * M' * B) ^ 2 / δ ^ 2) *
        ∫ q, ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 ∂qMeasure ι < (ε / 6) ^ 2 := by
      calc ((2 * M' * B) ^ 2 / δ ^ 2) * ∫ q, ‖(f_n n q : ℂ) - (f q : ℂ)‖ ^ 2 ∂qMeasure ι
          ≤ ((2 * M' * B) ^ 2 / δ ^ 2) * thresh :=
            mul_le_mul_of_nonneg_left hL2_n.le (by positivity)
        _ < ((2 * M' * B) ^ 2 + 1) / δ ^ 2 * thresh := by
            have hlt : (2 * M' * B) ^ 2 / δ ^ 2 < ((2 * M' * B) ^ 2 + 1) / δ ^ 2 :=
              div_lt_div_of_pos_right (by linarith) (by positivity)
            exact mul_lt_mul_of_pos_right hlt hthresh_pos
        _ = (ε / 6) ^ 2 := by
            dsimp only [thresh]
            field_simp [hδ_pos.ne', show ((2 * M' * B) ^ 2 + 1 : ℝ) ≠ 0 by positivity]
    have htot_sq : ‖T_n gB - T gB‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [hnorm_sq]
      rw [hgB_sq] at hint_le
      nlinarith
    nlinarith [norm_nonneg (T_n gB - T gB)]
  calc ‖T_n g - T g‖
      = ‖T_n (g - gB) + (T_n gB - T gB) - T (g - gB)‖ := by rw [hsplit]
    _ ≤ ‖T_n (g - gB) + (T_n gB - T gB)‖ + ‖T (g - gB)‖ := norm_sub_le _ _
    _ ≤ (‖T_n (g - gB)‖ + ‖T_n gB - T gB‖) + ‖T (g - gB)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 6 + ε / 2 + ε / 6 := by linarith
    _ < ε := by linarith

/-- Operator-norm Taylor/MVT remainder bound for `C¹` functional calculus on bounded real
multipliers: for `φ : ℝ → ℝ` with continuous derivative `φ'` on `[-R, R]` and any `ε > 0`,
there exists `δ > 0` such that whenever `|f|, |g| ≤ R` a.e. and `‖M_g - M_f‖ < δ`,
`‖M_{φ ∘ g} - M_{φ ∘ f} - M_{φ' ∘ f} (M_g - M_f)‖ ≤ ε ‖M_g - M_f‖`. -/
theorem qMulOp_comp_norm_taylor {R : ℝ} {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (-R) R, HasDerivAt φ (φ' x) x)
    (hcont' : ContinuousOn φ' (Set.Icc (-R) R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {f g : QSpace ι → ℝ}
        (hf : MemLp (fun q => (f q : ℂ)) ⊤ (qMeasure ι))
        (hg : MemLp (fun q => (g q : ℂ)) ⊤ (qMeasure ι)),
        (∀ᵐ q ∂qMeasure ι, |f q| ≤ R) →
        (∀ᵐ q ∂qMeasure ι, |g q| ≤ R) →
        ∀ (hφf : MemLp (fun q => (φ (f q) : ℂ)) ⊤ (qMeasure ι))
          (hφg : MemLp (fun q => (φ (g q) : ℂ)) ⊤ (qMeasure ι))
          (hφ'f : MemLp (fun q => (φ' (f q) : ℂ)) ⊤ (qMeasure ι)),
        ‖qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf‖ < δ →
        ‖qMulOp (fun q => (φ (g q) : ℂ)) hφg - qMulOp (fun q => (φ (f q) : ℂ)) hφf -
            (qMulOp (fun q => (φ' (f q) : ℂ)) hφ'f).comp
              (qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf)‖ ≤
          ε * ‖qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf‖ := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨δ, hδ_pos, fun {f g} hf hg hfR hgR hφf hφg hφ'f hnorm_lt => ?_⟩
  let D : ℝ := ‖qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf‖
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hsub_mem : MemLp (fun q => (g q : ℂ) - (f q : ℂ)) ⊤ (qMeasure ι) := hg.sub hf
  have hsub_eq : qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf =
      qMulOp (fun q => (g q : ℂ) - (f q : ℂ)) hsub_mem := (qMulOp_sub hg hf).symm
  have hae_D : ∀ᵐ q ∂qMeasure ι, |g q - f q| ≤ D := by
    have hD_eq : D = (eLpNorm (fun q => (g q : ℂ) - (f q : ℂ)) ⊤ (qMeasure ι)).toReal := by
      dsimp only [D]; rw [hsub_eq, norm_qMulOp_eq]
    have hae := ae_le_eLpNormEssSup (f := fun q => (g q : ℂ) - (f q : ℂ)) (μ := qMeasure ι)
    rw [← eLpNorm_exponent_top hsub_mem.aestronglyMeasurable] at hae
    filter_upwards [hae] with q hq
    have h1 := ENNReal.toReal_mono hsub_mem.eLpNorm_lt_top.ne hq
    rw [← hD_eq, toReal_enorm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  let rem : QSpace ι → ℂ := fun q =>
    ((φ (g q) - φ (f q) - φ' (f q) * (g q - f q) : ℝ) : ℂ)
  have hrem_mem : MemLp rem ⊤ (qMeasure ι) := by
    have h1 : MemLp (fun q => (φ (g q) : ℂ) - (φ (f q) : ℂ) -
        (φ' (f q) : ℂ) * ((g q : ℂ) - (f q : ℂ))) ⊤ (qMeasure ι) :=
      (hφg.sub hφf).sub (memLp_top_mul hφ'f hsub_mem)
    refine h1.ae_eq (Eventually.of_forall fun q => ?_)
    simp [rem]
  have hop_eq : qMulOp (fun q => (φ (g q) : ℂ)) hφg - qMulOp (fun q => (φ (f q) : ℂ)) hφf -
      (qMulOp (fun q => (φ' (f q) : ℂ)) hφ'f).comp
        (qMulOp (fun q => (g q : ℂ)) hg - qMulOp (fun q => (f q : ℂ)) hf) =
      qMulOp rem hrem_mem := by
    rw [hsub_eq, ← qMulOp_mul hφ'f hsub_mem, ← qMulOp_sub hφg hφf, ← qMulOp_sub]
    exact qMulOp_congr_ae _ _ (Eventually.of_forall fun q => by simp [rem])
  rw [hop_eq]
  refine norm_qMulOp_le_of_ae_bound hrem_mem (mul_nonneg hε.le hD_nn) ?_
  filter_upwards [hfR, hgR, hae_D] with q hfq hgq hDq
  rw [Complex.norm_real, Real.norm_eq_abs]
  -- Apply MVT to `ψ(t) = φ(t) - φ'(f q) * t` on `uIcc (f q) (g q) ⊆ [-R, R]`
  let ψ : ℝ → ℝ := fun t => φ t - φ' (f q) * t
  have hsub_Icc : Set.uIcc (f q) (g q) ⊆ Set.Icc (-R) R :=
    Set.uIcc_subset_Icc (abs_le.mp hfq) (abs_le.mp hgq)
  have hderiv_ψ : ∀ t ∈ Set.uIcc (f q) (g q), HasDerivWithinAt ψ (φ' t - φ' (f q))
      (Set.uIcc (f q) (g q)) t := fun t ht => by
    have h1 := (hderiv t (hsub_Icc ht)).fun_sub ((hasDerivAt_id t).const_mul (φ' (f q)))
    simpa [ψ] using h1.hasDerivWithinAt
  have hbd_ψ : ∀ t ∈ Set.uIcc (f q) (g q), ‖φ' t - φ' (f q)‖ ≤ ε := fun t ht => by
    have ht_dist : dist t (f q) < δ := by
      rw [Real.dist_eq]
      have hle : |t - f q| ≤ |g q - f q| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      exact (hle.trans hDq).trans_lt hnorm_lt
    exact (hδ t (hsub_Icc ht) (f q) (abs_le.mp hfq) ht_dist).le
  have hmvt := (convex_uIcc (f q) (g q)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv_ψ hbd_ψ Set.left_mem_uIcc Set.right_mem_uIcc
  have hψ_sub : ψ (g q) - ψ (f q) = φ (g q) - φ (f q) - φ' (f q) * (g q - f q) := by
    dsimp only [ψ]; ring
  rw [hψ_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left hDq hε.le)

end QMulOp

/-! ### 4. Pullback Algebra `fockMulOp` / `InFieldAlgebra` on `FockSpace ℌ` -/

section FockMulOp

variable {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- Pullback of a Q-space bounded multiplication operator to `FockSpace ℌ` along `wisEquiv`. -/
def fockMulOp (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    FockSpace ℌ →L[ℂ] FockSpace ℌ :=
  (wisEquiv J b hb).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((qMulOp f hf).comp (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap)

/-- The commutative Q-space multiplication algebra `𝔄` inside `B(FockSpace ℌ)`. -/
def InFieldAlgebra (X : FockSpace ℌ →L[ℂ] FockSpace ℌ) : Prop :=
  ∃ (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)), X = fockMulOp J b hb f hf

lemma wisEquiv_fockMulOp (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) (ψ : FockSpace ℌ) :
    wisEquiv J b hb (fockMulOp J b hb f hf ψ) = qMulOp f hf (wisEquiv J b hb ψ) := by
  simp [fockMulOp]

lemma fockMulOp_congr_ae {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) (h : f₁ =ᵐ[qMeasure ι] f₂) :
    fockMulOp J b hb f₁ hf₁ = fockMulOp J b hb f₂ hf₂ := by
  simp only [fockMulOp, qMulOp_congr_ae hf₁ hf₂ h]

lemma norm_fockMulOp_eq (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    ‖fockMulOp J b hb f hf‖ = (eLpNorm f ⊤ (qMeasure ι)).toReal := by
  rw [← norm_qMulOp_eq f hf]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
    change ‖(wisEquiv J b hb).symm (qMulOp f hf (wisEquiv J b hb ψ))‖ ≤ _
    rw [(wisEquiv J b hb).symm.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [(wisEquiv J b hb).norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fockMulOp J b hb f hf)) fun g => ?_
    have h1 : qMulOp f hf g = wisEquiv J b hb (fockMulOp J b hb f hf ((wisEquiv J b hb).symm g)) := by
      rw [wisEquiv_fockMulOp, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, (wisEquiv J b hb).norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [(wisEquiv J b hb).symm.norm_map])

lemma norm_fockMulOp_le_of_ae_bound {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ᵐ q ∂qMeasure ι, ‖f q‖ ≤ C) :
    ‖fockMulOp J b hb f hf‖ ≤ C := by
  rw [norm_fockMulOp_eq, ← norm_qMulOp_eq]
  exact norm_qMulOp_le_of_ae_bound hf hC hfC

@[simp]
lemma fockMulOp_zero :
    fockMulOp J b hb (0 : QSpace ι → ℂ) (MemLp.zero (p := ⊤) (μ := qMeasure ι)) = 0 := by
  ext1 ψ; simp [fockMulOp]

@[simp]
lemma fockMulOp_one :
    fockMulOp J b hb (fun _ => (1 : ℂ)) (memLp_const (1 : ℂ)) =
      ContinuousLinearMap.id ℂ (FockSpace ℌ) := by
  ext1 ψ; simp [fockMulOp]

lemma fockMulOp_add {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    fockMulOp J b hb (fun q => f₁ q + f₂ q) (hf₁.add hf₂) =
      fockMulOp J b hb f₁ hf₁ + fockMulOp J b hb f₂ hf₂ := by
  ext1 ψ; apply (wisEquiv J b hb).injective
  rw [wisEquiv_fockMulOp, add_apply, map_add, wisEquiv_fockMulOp,
    wisEquiv_fockMulOp, qMulOp_add hf₁ hf₂]
  rfl

lemma fockMulOp_sub {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    fockMulOp J b hb (fun q => f₁ q - f₂ q) (hf₁.sub hf₂) =
      fockMulOp J b hb f₁ hf₁ - fockMulOp J b hb f₂ hf₂ := by
  ext1 ψ; apply (wisEquiv J b hb).injective
  rw [wisEquiv_fockMulOp, sub_apply, map_sub, wisEquiv_fockMulOp,
    wisEquiv_fockMulOp, qMulOp_sub hf₁ hf₂]
  rfl

lemma fockMulOp_smul (c : ℂ) {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι)) :
    fockMulOp J b hb (fun q => c * f q) (hf.const_smul c) = c • fockMulOp J b hb f hf := by
  ext1 ψ; apply (wisEquiv J b hb).injective
  rw [wisEquiv_fockMulOp, smul_apply, map_smul, wisEquiv_fockMulOp,
    qMulOp_smul c hf]
  rfl

lemma fockMulOp_mul {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    fockMulOp J b hb (fun q => f₁ q * f₂ q) (memLp_top_mul hf₁ hf₂) =
      (fockMulOp J b hb f₁ hf₁).comp (fockMulOp J b hb f₂ hf₂) := by
  ext1 ψ; apply (wisEquiv J b hb).injective
  rw [wisEquiv_fockMulOp, ContinuousLinearMap.comp_apply, wisEquiv_fockMulOp,
    wisEquiv_fockMulOp, qMulOp_mul hf₁ hf₂]
  rfl

lemma fockMulOp_comm {f₁ f₂ : QSpace ι → ℂ} (hf₁ : MemLp f₁ ⊤ (qMeasure ι))
    (hf₂ : MemLp f₂ ⊤ (qMeasure ι)) :
    (fockMulOp J b hb f₁ hf₁).comp (fockMulOp J b hb f₂ hf₂) =
      (fockMulOp J b hb f₂ hf₂).comp (fockMulOp J b hb f₁ hf₁) := by
  rw [← fockMulOp_mul, ← fockMulOp_mul]
  exact fockMulOp_congr_ae J b hb _ _ (Eventually.of_forall fun q => mul_comm _ _)

lemma fockMulOp_adjoint (f : QSpace ι → ℂ) (hf : MemLp f ⊤ (qMeasure ι)) :
    ContinuousLinearMap.adjoint (fockMulOp J b hb f hf) =
      fockMulOp J b hb (fun q => starRingEnd ℂ (f q)) (memLp_top_conj hf) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← (wisEquiv J b hb).inner_map_map, ← (wisEquiv J b hb).inner_map_map,
    wisEquiv_fockMulOp, wisEquiv_fockMulOp, inner_qMulOp_left]

lemma fockMulOp_isSelfAdjoint_of_real {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (hreal : ∀ᵐ q ∂qMeasure ι, (f q).im = 0) :
    ContinuousLinearMap.adjoint (fockMulOp J b hb f hf) = fockMulOp J b hb f hf := by
  rw [fockMulOp_adjoint]
  refine fockMulOp_congr_ae J b hb _ _ ?_
  filter_upwards [hreal] with q hq
  exact Complex.conj_eq_iff_im.mpr hq

lemma inner_fockMulOp_selfAdjoint {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (hreal : ∀ᵐ q ∂qMeasure ι, (f q).im = 0) (u v : FockSpace ℌ) :
    ⟪fockMulOp J b hb f hf u, v⟫_ℂ = ⟪u, fockMulOp J b hb f hf v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, fockMulOp_isSelfAdjoint_of_real J b hb hf hreal]

lemma fockMulOp_tendsto_strong {f_n : ℕ → QSpace ι → ℂ} {f : QSpace ι → ℂ}
    (hf_n : ∀ n, MemLp (f_n n) ⊤ (qMeasure ι)) (hf : MemLp f ⊤ (qMeasure ι))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ n, ∀ᵐ q ∂qMeasure ι, ‖f_n n q‖ ≤ C)
    (hlim : ∀ᵐ q ∂qMeasure ι, Tendsto (fun n => f_n n q) atTop (𝓝 (f q)))
    (ψ : FockSpace ℌ) :
    Tendsto (fun n => fockMulOp J b hb (f_n n) (hf_n n) ψ) atTop (𝓝 (fockMulOp J b hb f hf ψ)) := by
  have hq := qMulOp_tendsto_strong hf_n hf hC hbd hlim (wisEquiv J b hb ψ)
  have h1 := ((wisEquiv J b hb).symm.continuous.tendsto _).comp hq
  exact h1

/-- **WOT-closure of `InFieldAlgebra J b hb`**. -/
theorem inFieldAlgebra_closed_wot {X_n : ℕ → FockSpace ℌ →L[ℂ] FockSpace ℌ}
    (hX_n : ∀ n, InFieldAlgebra J b hb (X_n n)) (T : FockSpace ℌ →L[ℂ] FockSpace ℌ)
    (hwot : ∀ u v : FockSpace ℌ, Tendsto (fun n => ⟪u, X_n n v⟫_ℂ) atTop (𝓝 ⟪u, T v⟫_ℂ)) :
    InFieldAlgebra J b hb T := by
  choose f_n hf_n hEq_n using hX_n
  let Tq : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι) :=
    (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.comp
      (T.comp (wisEquiv J b hb).symm.toLinearIsometry.toContinuousLinearMap)
  have hwot_q : ∀ u v : Lp ℂ 2 (qMeasure ι),
      Tendsto (fun n => ⟪u, qMulOp (f_n n) (hf_n n) v⟫_ℂ) atTop (𝓝 ⟪u, Tq v⟫_ℂ) := by
    intro u v
    have h := hwot ((wisEquiv J b hb).symm u) ((wisEquiv J b hb).symm v)
    have hT : ⟪(wisEquiv J b hb).symm u, T ((wisEquiv J b hb).symm v)⟫_ℂ = ⟪u, Tq v⟫_ℂ := by
      rw [← (wisEquiv J b hb).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [hT] at h
    refine h.congr fun n => ?_
    rw [hEq_n n, ← (wisEquiv J b hb).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      wisEquiv_fockMulOp, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨h, hh, hTq⟩ := qMulOp_closed_wot hf_n Tq hwot_q
  refine ⟨h, hh, ?_⟩
  ext1 ψ
  apply (wisEquiv J b hb).injective
  have h1 := congrArg (fun L => L (wisEquiv J b hb ψ)) hTq
  simpa [Tq, wisEquiv_fockMulOp] using h1

include hb in
/-- For `J`-real `h`, `q ↦ exp (i t qField b h q)` has modulus `1` a.e., hence lies in `L^∞`. -/
lemma memLp_top_cexp_qField (t : ℝ) {h : ℌ} (hh : J.IsReal h) :
    MemLp (fun q : QSpace ι => Complex.exp (Complex.I * (t : ℂ) * qField b h q)) ⊤ (qMeasure ι) := by
  refine memLp_top_of_bound
    (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (qField b h)))) 1 ?_
  filter_upwards [qField_real_im_zero hb hh] with q hq
  rw [Complex.norm_exp]
  have hre : (Complex.I * (t : ℂ) * qField b h q).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, hq]
  rw [hre, Real.exp_zero]

/-- Exact Q-space multiplier realization of `expField t h` for `J`-real `h`. -/
theorem expField_eq_fockMulOp (t : ℝ) {h : ℌ} (hh : J.IsReal h) :
    (expField t h).toLinearIsometry.toContinuousLinearMap =
      fockMulOp J b hb (fun q => Complex.exp (Complex.I * (t : ℂ) * qField b h q))
        (memLp_top_cexp_qField J b hb t hh) := by
  ext1 ψ
  apply (wisEquiv J b hb).injective
  rw [wisEquiv_fockMulOp]
  refine Lp.ext ?_
  filter_upwards [wisEquiv_expField_real_coeFn J b hb t hh ψ,
    qMulOp_coeFn _ (memLp_top_cexp_qField J b hb t hh) (wisEquiv J b hb ψ)] with q h1 h2
  exact h1.trans h2.symm

/-- Every `expField t h` (`J`-real `h`) belongs to `InFieldAlgebra J b hb`. -/
theorem expField_mem_inFieldAlgebra (t : ℝ) {h : ℌ} (hh : J.IsReal h) :
    InFieldAlgebra J b hb (expField t h).toLinearIsometry.toContinuousLinearMap :=
  ⟨_, memLp_top_cexp_qField J b hb t hh, expField_eq_fockMulOp J b hb t hh⟩

end FockMulOp

/-! ### 5. Affiliated Self-Adjoint Multiplication Operators (`realMulOp`, `fieldMulOp`) -/

section AffiliatedMul

variable {ι : Type*}

/-- Maximal domain `{ F ∈ L²(qMeasure ι) | (w · F) ∈ L²(qMeasure ι) }` of pointwise
multiplication by a real function `w : QSpace ι → ℝ`. -/
def realMulDomain (w : QSpace ι → ℝ) : Submodule ℂ (Lp ℂ 2 (qMeasure ι)) where
  carrier := { F | MemLp (fun q => (w q : ℂ) * F q) 2 (qMeasure ι) }
  zero_mem' := by
    change MemLp (fun q => (w q : ℂ) * (0 : Lp ℂ 2 (qMeasure ι)) q) 2 (qMeasure ι)
    refine (MemLp.zero (p := 2) (μ := qMeasure ι)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq
    change (0 : ℂ) = (w q : ℂ) * ((0 : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
    rw [hq]; simp
  add_mem' := by
    intro F G hF hG
    change MemLp (fun q => (w q : ℂ) * (F + G) q) 2 (qMeasure ι)
    refine (hF.add hG).ae_eq ?_
    filter_upwards [Lp.coeFn_add F G] with q hq
    change (w q : ℂ) * F q + (w q : ℂ) * G q =
      (w q : ℂ) * ((F + G : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
    rw [hq, Pi.add_apply, mul_add]
  smul_mem' := by
    intro c F hF
    change MemLp (fun q => (w q : ℂ) * (c • F) q) 2 (qMeasure ι)
    refine (hF.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c F] with q hq
    change c * ((w q : ℂ) * F q) =
      (w q : ℂ) * ((c • F : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q
    rw [hq, Pi.smul_apply, smul_eq_mul]
    ring

/-- Unbounded multiplication operator `M_w` on `Lp ℂ 2 (qMeasure ι)` for a real function `w`. -/
def realMulOp (w : QSpace ι → ℝ) : Lp ℂ 2 (qMeasure ι) →ₗ.[ℂ] Lp ℂ 2 (qMeasure ι) where
  domain := realMulDomain w
  toFun :=
    { toFun := fun F => F.2.toLp (fun q => (w q : ℂ) * F.1 q)
      map_add' := fun F G => by
        refine Lp.ext ?_
        filter_upwards [(F + G).2.coeFn_toLp,
          Lp.coeFn_add (F.2.toLp _) (G.2.toLp _), F.2.coeFn_toLp, G.2.coeFn_toLp,
          Lp.coeFn_add F.1 G.1] with q h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, Submodule.coe_add, h5, mul_add]
      map_smul' := fun c F => by
        refine Lp.ext ?_
        filter_upwards [(c • F).2.coeFn_toLp,
          Lp.coeFn_smul c (F.2.toLp _), F.2.coeFn_toLp, Lp.coeFn_smul c F.1] with q h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, Submodule.coe_smul, h4]
        ring }

lemma realMulOp_coeFn (w : QSpace ι → ℝ) (F : (realMulOp w).domain) :
    (realMulOp w F : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (w q : ℂ) * F.1 q :=
  F.2.coeFn_toLp

/-- Every bounded multiplier `qMulOp f hf` preserves `(realMulOp w).domain`. -/
lemma qMulOp_mem_realMulDomain (w : QSpace ι → ℝ) {f : QSpace ι → ℂ}
    (hf : MemLp f ⊤ (qMeasure ι)) {F : Lp ℂ 2 (qMeasure ι)} (hF : F ∈ (realMulOp w).domain) :
    qMulOp f hf F ∈ (realMulOp w).domain := by
  change MemLp (fun q => (w q : ℂ) * (qMulOp f hf F : QSpace ι → ℂ) q) 2 (qMeasure ι)
  have h1 : MemLp (fun q => f q * (realMulOp w ⟨F, hF⟩ : QSpace ι → ℂ) q) 2 (qMeasure ι) :=
    memLp_mul_of_memLp_top hf (realMulOp w ⟨F, hF⟩)
  refine h1.ae_eq ?_
  filter_upwards [qMulOp_coeFn f hf F, realMulOp_coeFn w ⟨F, hF⟩] with q hq1 hq2
  rw [hq1, hq2]
  ring

/-- Every bounded multiplier `qMulOp f hf` commutes with `realMulOp w` on `(realMulOp w).domain`. -/
lemma realMulOp_qMulOp_comm (w : QSpace ι → ℝ) {f : QSpace ι → ℂ}
    (hf : MemLp f ⊤ (qMeasure ι)) (F : (realMulOp w).domain) :
    realMulOp w ⟨qMulOp f hf F.1, qMulOp_mem_realMulDomain w hf F.2⟩ =
      qMulOp f hf (realMulOp w F) := by
  refine Lp.ext ?_
  filter_upwards [realMulOp_coeFn w ⟨qMulOp f hf F.1, qMulOp_mem_realMulDomain w hf F.2⟩,
    qMulOp_coeFn f hf (realMulOp w F), qMulOp_coeFn f hf F.1, realMulOp_coeFn w F] with q h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- Symmetry of `realMulOp w`. -/
lemma realMulOp_isSymmetric (w : QSpace ι → ℝ) : (realMulOp w).IsSymmetric := by
  intro F G
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [realMulOp_coeFn w F, realMulOp_coeFn w G] with q h1 h2
  simp only [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Dense domain of `realMulOp w` for any a.e.-measurable real function `w`. -/
lemma realMulOp_isDenselyDefined {w : QSpace ι → ℝ} (hw : AEMeasurable w (qMeasure ι)) :
    (realMulOp w).IsDenselyDefined := by
  let w₀ : QSpace ι → ℝ := hw.mk w
  have hw₀_meas : Measurable w₀ := hw.measurable_mk
  have hw₀_ae : w =ᵐ[qMeasure ι] w₀ := hw.ae_eq_mk
  rw [LinearPMap.IsDenselyDefined, Metric.dense_iff]
  intro G r hr
  let s : ℕ → Set (QSpace ι) := fun n => {q | |w₀ q| ≤ (n : ℝ)}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le (continuous_abs.measurable.comp hw₀_meas) measurable_const
  let χ : ℕ → QSpace ι → ℂ := fun n => (s n).indicator (fun _ => (1 : ℂ))
  have hχ_mem : ∀ n, MemLp (χ n) ⊤ (qMeasure ι) := fun n => memLp_top_indicator_one (hs n)
  have hlim : Tendsto (fun n => qMulOp (χ n) (hχ_mem n) G) atTop (𝓝 G) := by
    have h1 := qMulOp_tendsto_strong hχ_mem (memLp_const (1 : ℂ)) zero_le_one
      (fun n => Eventually.of_forall fun q => by by_cases hq : q ∈ s n <;> simp [χ, hq])
      (Eventually.of_forall fun q => by
        obtain ⟨N, hN⟩ := exists_nat_ge |w₀ q|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hmem : q ∈ s n := hN.trans (Nat.cast_le.mpr hn)
        simp [χ, hmem])
      G
    simpa [qMulOp_one] using h1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) r hr
  refine ⟨qMulOp (χ N) (hχ_mem N) G, hN N le_rfl, ?_⟩
  change MemLp (fun q => (w q : ℂ) * (qMulOp (χ N) (hχ_mem N) G : QSpace ι → ℂ) q) 2 (qMeasure ι)
  have hwχ_mem : MemLp (fun q => (w₀ q : ℂ) * χ N q) ⊤ (qMeasure ι) := by
    refine memLp_top_of_bound
      ((Complex.continuous_ofReal.measurable.comp hw₀_meas).aestronglyMeasurable.mul
        (hχ_mem N).aestronglyMeasurable) (N : ℝ) (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ s N
    · simp only [χ, Set.indicator_of_mem hq, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hq
    · simp [χ, Set.indicator_of_notMem hq]
  refine (memLp_mul_of_memLp_top hwχ_mem G).ae_eq ?_
  filter_upwards [qMulOp_coeFn (χ N) (hχ_mem N) G, hw₀_ae] with q h1 h2
  rw [h1, h2]
  ring

/-- **Self-adjointness of `realMulOp w`**: multiplication by any a.e.-measurable real function
`w : QSpace ι → ℝ` is self-adjoint on its maximal `L²`-domain `realMulDomain w`. -/
theorem realMulOp_isSelfAdjoint {w : QSpace ι → ℝ} (hw : AEMeasurable w (qMeasure ι)) :
    IsSelfAdjoint (realMulOp w) := by
  have hD : (realMulOp w).IsDenselyDefined := realMulOp_isDenselyDefined hw
  have hsym : (realMulOp w).IsSymmetric := realMulOp_isSymmetric w
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hD)
  -- Show `(realMulOp w)† ≤ realMulOp w` via bounded cutoffs `χ_n = 1_{|w₀| ≤ n}`
  let w₀ : QSpace ι → ℝ := hw.mk w
  have hw₀_meas : Measurable w₀ := hw.measurable_mk
  have hw₀_ae : w =ᵐ[qMeasure ι] w₀ := hw.ae_eq_mk
  have hsub : ∀ G : ((realMulOp w)†).domain,
      ∃ hG : G.1 ∈ (realMulOp w).domain, (realMulOp w)† G = realMulOp w ⟨G.1, hG⟩ := by
    intro G
    set H : Lp ℂ 2 (qMeasure ι) := (realMulOp w)† G
    have hcut : ∀ n : ℕ,
        ∀ᵐ q ∂qMeasure ι, |w₀ q| ≤ (n : ℝ) → (H : QSpace ι → ℂ) q = (w₀ q : ℂ) * G.1 q := by
      intro n
      let s : Set (QSpace ι) := {q | |w₀ q| ≤ (n : ℝ)}
      have hs : MeasurableSet s :=
        measurableSet_le (continuous_abs.measurable.comp hw₀_meas) measurable_const
      let χ : QSpace ι → ℂ := s.indicator (fun _ => (1 : ℂ))
      have hχ_mem : MemLp χ ⊤ (qMeasure ι) := memLp_top_indicator_one hs
      have hχ_real : ∀ᵐ q ∂qMeasure ι, (χ q).im = 0 :=
        Eventually.of_forall fun q => by by_cases hq : q ∈ s <;> simp [χ, hq]
      let wχ : QSpace ι → ℂ := fun q => (w₀ q : ℂ) * χ q
      have hwχ_mem : MemLp wχ ⊤ (qMeasure ι) := by
        refine memLp_top_of_bound
          ((Complex.continuous_ofReal.measurable.comp hw₀_meas).aestronglyMeasurable.mul
            hχ_mem.aestronglyMeasurable) (n : ℝ) (Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ s
        · simp only [wχ, χ, Set.indicator_of_mem hq, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hq
        · simp [wχ, χ, Set.indicator_of_notMem hq]
      have hwχ_real : ∀ᵐ q ∂qMeasure ι, (wχ q).im = 0 :=
        Eventually.of_forall fun q => by by_cases hq : q ∈ s <;> simp [wχ, χ, hq]
      have hEq_Lp : qMulOp χ hχ_mem H = qMulOp wχ hwχ_mem G.1 := by
        refine ext_inner_right ℂ fun F => ?_
        have hF_dom : qMulOp χ hχ_mem F ∈ (realMulOp w).domain := by
          change MemLp (fun q => (w q : ℂ) * (qMulOp χ hχ_mem F : QSpace ι → ℂ) q) 2 (qMeasure ι)
          refine (memLp_mul_of_memLp_top hwχ_mem F).ae_eq ?_
          filter_upwards [qMulOp_coeFn χ hχ_mem F, hw₀_ae] with q h1 h2
          simp [wχ, h1, h2, mul_assoc]
        have hF_apply : realMulOp w ⟨qMulOp χ hχ_mem F, hF_dom⟩ = qMulOp wχ hwχ_mem F := by
          refine Lp.ext ?_
          filter_upwards [realMulOp_coeFn w ⟨qMulOp χ hχ_mem F, hF_dom⟩,
            qMulOp_coeFn wχ hwχ_mem F, qMulOp_coeFn χ hχ_mem F, hw₀_ae] with q h1 h2 h3 h4
          rw [h1, h2, h3, h4]; simp [wχ, mul_assoc]
        have hadj := LinearPMap.adjoint_isFormalAdjoint hD G ⟨qMulOp χ hχ_mem F, hF_dom⟩
        rw [inner_qMulOp_selfAdjoint hχ_mem hχ_real, hadj, hF_apply,
          inner_qMulOp_selfAdjoint hwχ_mem hwχ_real]
      filter_upwards [qMulOp_coeFn χ hχ_mem H, qMulOp_coeFn wχ hwχ_mem G.1,
        EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (qMeasure ι) => (u : QSpace ι → ℂ)) hEq_Lp)]
        with q h1 h2 h3 hle
      have hqs : q ∈ s := hle
      have h1' : (qMulOp χ hχ_mem H : QSpace ι → ℂ) q = H q := by
        rw [h1]; simp [χ, Set.indicator_of_mem hqs]
      have h2' : (qMulOp wχ hwχ_mem G.1 : QSpace ι → ℂ) q = (w₀ q : ℂ) * G.1 q := by
        rw [h2]; simp [wχ, χ, Set.indicator_of_mem hqs]
      rw [← h1', h3, h2']
    have hae : (H : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (w q : ℂ) * G.1 q := by
      filter_upwards [ae_all_iff.mpr hcut, hw₀_ae] with q hq hwq
      obtain ⟨n, hn⟩ := exists_nat_ge |w₀ q|
      rw [hwq]
      exact hq n hn
    have hG_dom : G.1 ∈ (realMulOp w).domain := (Lp.memLp H).ae_eq hae
    refine ⟨hG_dom, Lp.ext ?_⟩
    filter_upwards [hae, realMulOp_coeFn w ⟨G.1, hG_dom⟩] with q h1 h2
    exact h1.trans h2.symm
  refine ⟨fun G hG => (hsub ⟨G, hG⟩).1, ?_⟩
  intro x y hxy
  have h1 := (hsub x).2
  have hxy' : (⟨x.1, (hsub x).1⟩ : (realMulOp w).domain) = y := Subtype.ext hxy
  rwa [hxy'] at h1

section FieldMulOp

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)

/-- Self-adjoint field operator `Φ_cl(h)` on `FockSpace ℌ` for `J`-real `h`, realized via
`wisEquiv` as multiplication by `q ↦ Re (qField b h q)` on `Lp ℂ 2 (qMeasure ι)`. -/
def fieldMulOp (h : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  LinearPMap.conjUnitary (wisEquiv J b hb).symm
    (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re))

/-- `fieldMulOp J b hb h` is self-adjoint (hence closed). -/
theorem fieldMulOp_isSelfAdjoint (h : ℌ) : IsSelfAdjoint (fieldMulOp J b hb h) := by
  have hw : AEMeasurable (fun q : QSpace ι => ((qField b h : QSpace ι → ℂ) q).re) (qMeasure ι) :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b h))).aemeasurable
  exact conjUnitary_isSelfAdjoint (wisEquiv J b hb).symm (realMulOp_isSelfAdjoint hw)

/-- `ψ ∈ (fieldMulOp J b hb h).domain` iff `wisEquiv J b hb ψ ∈ (realMulOp _).domain`. -/
lemma mem_fieldMulOp_domain_iff (h : ℌ) (ψ : FockSpace ℌ) :
    ψ ∈ (fieldMulOp J b hb h).domain ↔
      wisEquiv J b hb ψ ∈ (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)).domain := by
  constructor
  · intro hψ
    rcases Submodule.mem_map.mp hψ with ⟨F, hF, hFψ⟩
    have hEq : wisEquiv J b hb ψ = F := by
      have h1 : (wisEquiv J b hb).symm F = ψ := hFψ
      rw [← h1, LinearIsometryEquiv.apply_symm_apply]
    rwa [hEq]
  · intro hψ
    have h1 := conjUnitary_mem (wisEquiv J b hb).symm
      (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)) hψ
    simpa [fieldMulOp] using h1

/-- `fieldMulOp J b hb h` extends `fieldOp h` (on `createDomain h`) for every `J`-real `h`. -/
theorem fieldOp_le_fieldMulOp {h : ℌ} (hh : J.IsReal h) :
    fieldOp h ≤ fieldMulOp J b hb h := by
  have hmem : ∀ ψ : createDomain h,
      wisEquiv J b hb ψ.1 ∈ (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)).domain := by
    intro ψ
    change MemLp (fun q => ((((qField b h : QSpace ι → ℂ) q).re : ℝ) : ℂ) *
      (wisEquiv J b hb ψ.1 : QSpace ι → ℂ) q) 2 (qMeasure ι)
    refine (Lp.memLp (wisEquiv J b hb (fieldOp h ψ))).ae_eq ?_
    filter_upwards [wisEquiv_fieldOp_real_coeFn J b hb hh ψ, qField_real_im_zero hb hh] with q h1 h2
    have hfq : (qField b h : QSpace ι → ℂ) q = (((qField b h : QSpace ι → ℂ) q).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h2)).symm
    rw [h1, ← hfq]
  refine ⟨fun ψ hψ => (mem_fieldMulOp_domain_iff J b hb h ψ).mpr (hmem ⟨ψ, hψ⟩), ?_⟩
  intro x y hxy
  have hEq : wisEquiv J b hb (fieldOp h x) =
      realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)
        ⟨wisEquiv J b hb x.1, hmem x⟩ := by
    refine Lp.ext ?_
    filter_upwards [wisEquiv_fieldOp_real_coeFn J b hb hh x,
      realMulOp_coeFn _ ⟨wisEquiv J b hb x.1, hmem x⟩, qField_real_im_zero hb hh] with q h1 h2 h3
    have hfq : (qField b h : QSpace ι → ℂ) q = (((qField b h : QSpace ι → ℂ) q).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h3)).symm
    rw [h1, h2, ← hfq]
  apply (wisEquiv J b hb).injective
  rw [hEq]
  have hy_eq : fieldMulOp J b hb h y =
      (wisEquiv J b hb).symm (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)
        ⟨wisEquiv J b hb x.1, hmem x⟩) := by
    have hy' : y = ⟨(wisEquiv J b hb).symm (wisEquiv J b hb x.1),
        conjUnitary_mem (wisEquiv J b hb).symm _ (hmem x)⟩ :=
      Subtype.ext (by simp [hxy])
    rw [hy']
    exact conjUnitary_apply (wisEquiv J b hb).symm
      (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)) ⟨wisEquiv J b hb x.1, hmem x⟩
  rw [hy_eq, LinearIsometryEquiv.apply_symm_apply]

/-- Every bounded field multiplier `fockMulOp` preserves `(fieldMulOp J b hb h).domain`. -/
lemma fockMulOp_mem_fieldMulOp_domain (h : ℌ) {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    {ψ : FockSpace ℌ} (hψ : ψ ∈ (fieldMulOp J b hb h).domain) :
    fockMulOp J b hb f hf ψ ∈ (fieldMulOp J b hb h).domain := by
  rw [mem_fieldMulOp_domain_iff, wisEquiv_fockMulOp]
  exact qMulOp_mem_realMulDomain _ hf ((mem_fieldMulOp_domain_iff J b hb h ψ).mp hψ)

/-- Every bounded field multiplier `fockMulOp` commutes with `fieldMulOp J b hb h`. -/
theorem fieldMulOp_fockMulOp_comm (h : ℌ) {f : QSpace ι → ℂ} (hf : MemLp f ⊤ (qMeasure ι))
    (ψ : (fieldMulOp J b hb h).domain) :
    fieldMulOp J b hb h ⟨fockMulOp J b hb f hf ψ.1,
        fockMulOp_mem_fieldMulOp_domain J b hb h hf ψ.2⟩ =
      fockMulOp J b hb f hf (fieldMulOp J b hb h ψ) := by
  have hψ' : wisEquiv J b hb ψ.1 ∈
      (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)).domain :=
    (mem_fieldMulOp_domain_iff J b hb h ψ.1).mp ψ.2
  have hLHS : fieldMulOp J b hb h ⟨fockMulOp J b hb f hf ψ.1,
        fockMulOp_mem_fieldMulOp_domain J b hb h hf ψ.2⟩ =
      (wisEquiv J b hb).symm (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)
        ⟨qMulOp f hf (wisEquiv J b hb ψ.1), qMulOp_mem_realMulDomain _ hf hψ'⟩) := by
    have harg : (⟨fockMulOp J b hb f hf ψ.1,
        fockMulOp_mem_fieldMulOp_domain J b hb h hf ψ.2⟩ : (fieldMulOp J b hb h).domain) =
        ⟨(wisEquiv J b hb).symm (qMulOp f hf (wisEquiv J b hb ψ.1)),
          conjUnitary_mem (wisEquiv J b hb).symm _ (qMulOp_mem_realMulDomain _ hf hψ')⟩ :=
      Subtype.ext (by simp [fockMulOp])
    rw [harg]
    exact conjUnitary_apply (wisEquiv J b hb).symm
      (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re))
      ⟨qMulOp f hf (wisEquiv J b hb ψ.1), qMulOp_mem_realMulDomain _ hf hψ'⟩
  have hRHS : fieldMulOp J b hb h ψ =
      (wisEquiv J b hb).symm (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)
        ⟨wisEquiv J b hb ψ.1, hψ'⟩) := by
    have harg : ψ = ⟨(wisEquiv J b hb).symm (wisEquiv J b hb ψ.1),
        conjUnitary_mem (wisEquiv J b hb).symm _ hψ'⟩ :=
      Subtype.ext (by simp)
    conv_lhs => rw [harg]
    exact conjUnitary_apply (wisEquiv J b hb).symm
      (realMulOp (fun q => ((qField b h : QSpace ι → ℂ) q).re)) ⟨wisEquiv J b hb ψ.1, hψ'⟩
  apply (wisEquiv J b hb).injective
  rw [hLHS, wisEquiv_fockMulOp, hRHS, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact realMulOp_qMulOp_comm _ hf ⟨wisEquiv J b hb ψ.1, hψ'⟩

end FieldMulOp

end AffiliatedMul

end PauliFierzUV.Foundations.Gaussian
