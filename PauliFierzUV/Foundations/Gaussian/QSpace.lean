import PauliFierzUV.Foundations.Gaussian.Hermite1D
import PauliFierzUV.Foundations.Fock.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Infinite-Dimensional Gaussian Q-Space and Wiener–Itô–Segal Isomorphism

This module constructs the canonical Gaussian probability space `(QSpace ι, qMeasure ι)` as the
infinite product of standard 1D Gaussian measures `stdGauss1D = gaussianReal 0 1` over an
arbitrary index type `ι` (covering both finite-dimensional `Fin d` and countably infinite `ℕ`):

* `QSpace ι := ι → ℝ` and `qMeasure ι := Measure.infinitePi (fun _ : ι => stdGauss1D)`.
* Finite-product integration and `L²` membership lemmas (`integral_finset_prod_qMeasure`,
  `memLp_finset_prod_qMeasure`).
* Orthonormal coordinate functions `coordLp i` and the isometric Gaussian field map
  `gaussField : lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι)`.
* Finite-support Wick exponentials `wickExpFin c` and their totality in `Lp ℂ 2 (qMeasure ι)` via
  square-cylinder π-λ induction (`dense_span_wickExpFin`).
* Canonical Wiener–Itô–Segal unitary equivalence
  `wisEquivLp ι : FockSpace (lp (fun _ : ι => ℂ) 2) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι)` and
  `wisEquivOfBasis b : FockSpace ℌ ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι)` along any Hilbert basis `b`.
* General `ℓ²` Wick exponentials `wickExp z`, inner-product identity `⟪wickExp z, wickExp w⟫ = exp ⟪z, w⟫`,
  and continuity.
* Positivity cone `IsNonnegQ` in `Lp ℂ 2 (qMeasure ι)` with inner-product duality, closedness,
  and adjoint preservation.
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Filter Topology PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. Gaussian Product Space `QSpace ι` and Measure `qMeasure ι` -/

/-- Canonical Q-space indexed by `ι`: the product space `ι → ℝ`. -/
abbrev QSpace (ι : Type*) := ι → ℝ

/-- The standard product Gaussian probability measure on `QSpace ι`. -/
def qMeasure (ι : Type*) : Measure (QSpace ι) :=
  Measure.infinitePi (fun _ : ι => stdGauss1D)

instance instIsProbabilityMeasureQMeasure (ι : Type*) : IsProbabilityMeasure (qMeasure ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ι => stdGauss1D)))

lemma qMeasure_map_restrict {ι : Type*} (s : Finset ι) :
    (qMeasure ι).map s.restrict = Measure.pi (fun _ : s => stdGauss1D) :=
  Measure.infinitePi_map_restrict (fun _ : ι => stdGauss1D)

lemma qMeasure_map_eval {ι : Type*} (i : ι) :
    (qMeasure ι).map (fun q : QSpace ι => q i) = stdGauss1D :=
  Measure.infinitePi_map_eval (fun _ : ι => stdGauss1D) i

lemma measurePreserving_eval_qMeasure {ι : Type*} (i : ι) :
    MeasurePreserving (Function.eval i) (qMeasure ι) stdGauss1D :=
  measurePreserving_eval_infinitePi (fun _ : ι => stdGauss1D) i

lemma qMeasure_eq_pi {ι : Type*} [Fintype ι] :
    qMeasure ι = Measure.pi (fun _ : ι => stdGauss1D) :=
  Measure.infinitePi_eq_pi (fun _ : ι => stdGauss1D)

lemma measurePreserving_restrict_qMeasure {ι : Type*} (s : Finset ι) :
    MeasurePreserving s.restrict (qMeasure ι) (Measure.pi (fun _ : s => stdGauss1D)) where
  measurable := Finset.measurable_restrict s
  map_eq := qMeasure_map_restrict s

private lemma integral_comp_measurePreserving {α β G : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure α} {ν : Measure β} {φ : α → β} {g : β → G}
    (hmp : MeasurePreserving φ μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-! ### 2. Finite-Product Integrability, `L²` Membership, and Factorization -/

lemma integrable_finset_prod_qMeasure {ι : Type*} {𝕜 : Type*} [NormedCommRing 𝕜]
    (s : Finset ι) (f : ι → ℝ → 𝕜) (hf : ∀ i ∈ s, Integrable (f i) stdGauss1D) :
    Integrable (fun q : QSpace ι => ∏ i ∈ s, f i (q i)) (qMeasure ι) := by
  have hpi : Integrable (fun y : (i : s) → ℝ => ∏ i : s, f i.1 (y i))
      (Measure.pi (fun _ : s => stdGauss1D)) :=
    Integrable.fintype_prod (fun i : s => hf i.1 i.2)
  have hcomp : Integrable ((fun y : (i : s) → ℝ => ∏ i : s, f i.1 (y i)) ∘ s.restrict)
      (qMeasure ι) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hpi).comp_measurePreserving
        (measurePreserving_restrict_qMeasure s))
  refine hcomp.congr (ae_of_all _ fun q => ?_)
  simp [Function.comp_apply, Finset.restrict]

theorem integral_finset_prod_qMeasure {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (f : ι → ℝ → 𝕜) (hf : ∀ i ∈ s, Integrable (f i) stdGauss1D) :
    ∫ q : QSpace ι, (∏ i ∈ s, f i (q i)) ∂qMeasure ι =
      ∏ i ∈ s, ∫ x : ℝ, f i x ∂stdGauss1D := by
  have hpi : Integrable (fun y : (i : s) → ℝ => ∏ i : s, f i.1 (y i))
      (Measure.pi (fun _ : s => stdGauss1D)) :=
    Integrable.fintype_prod (fun i : s => hf i.1 i.2)
  have heq : (fun q : QSpace ι => ∏ i ∈ s, f i (q i)) =
      fun q => (fun y : (i : s) → ℝ => ∏ i : s, f i.1 (y i)) (s.restrict q) := by
    ext q
    simp [Finset.restrict]
  dsimp only [qMeasure]
  rw [heq, integral_restrict_infinitePi (μ := fun _ : ι => stdGauss1D) hpi.aestronglyMeasurable,
    integral_fintype_prod_eq_prod]
  exact Finset.prod_coe_sort s (fun i => ∫ x : ℝ, f i x ∂stdGauss1D)

lemma memLp_finset_prod_qMeasure {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 stdGauss1D) :
    MemLp (fun q : QSpace ι => ∏ i ∈ s, f i (q i)) 2 (qMeasure ι) := by
  have haesm : AEStronglyMeasurable (fun q : QSpace ι => ∏ i ∈ s, f i (q i)) (qMeasure ι) := by
    have hpi : ∀ i : s, AEStronglyMeasurable (fun q : QSpace ι => f i.1 (q i.1)) (qMeasure ι) :=
      fun i => (hf i.1 i.2).aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_eval_qMeasure i.1)
    have hprod := Finset.aestronglyMeasurable_fun_prod (s := Finset.univ)
      (f := fun (i : s) (q : QSpace ι) => f i.1 (q i.1)) (fun i _ => hpi i)
    refine hprod.congr (ae_of_all _ fun q => ?_)
    exact Finset.prod_coe_sort s (fun i => f i (q i))
  refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
  have hsq : ∀ i ∈ s, Integrable (fun x : ℝ => ‖f i x‖ ^ 2) stdGauss1D :=
    fun i hi => (memLp_two_iff_integrable_sq_norm (hf i hi).aestronglyMeasurable).1 (hf i hi)
  have hint := integrable_finset_prod_qMeasure s (fun i x => ‖f i x‖ ^ 2) hsq
  refine hint.congr (ae_of_all _ fun q => ?_)
  dsimp only
  rw [norm_prod, Finset.prod_pow]

/-- Embed a finite product of 1D `L²(stdGauss1D)` functions into `Lp ℂ 2 (qMeasure ι)`. -/
def prodLp {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 stdGauss1D) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_finset_prod_qMeasure s (fun i x => (f i : ℝ → ℂ) x) (fun i _ => Lp.memLp (f i))).toLp
    (fun q => ∏ i ∈ s, (f i : ℝ → ℂ) (q i))

lemma prodLp_coeFn {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 stdGauss1D) :
    (prodLp s f : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => ∏ i ∈ s, (f i : ℝ → ℂ) (q i) :=
  MemLp.coeFn_toLp _

lemma inner_prodLp {ι : Type*} (s : Finset ι) (f g : ι → Lp ℂ 2 stdGauss1D) :
    ⟪prodLp s f, prodLp s g⟫_ℂ = ∏ i ∈ s, ⟪f i, g i⟫_ℂ := by
  rw [L2.inner_def]
  have hcongr : (fun q : QSpace ι => ⟪(prodLp s f : QSpace ι → ℂ) q, (prodLp s g : QSpace ι → ℂ) q⟫_ℂ)
      =ᵐ[qMeasure ι] fun q => ∏ i ∈ s, ⟪(f i : ℝ → ℂ) (q i), (g i : ℝ → ℂ) (q i)⟫_ℂ := by
    filter_upwards [prodLp_coeFn s f, prodLp_coeFn s g] with q hqf hqg
    rw [hqf, hqg, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply]
  have hint : ∀ i ∈ s, Integrable (fun x : ℝ => ⟪(f i : ℝ → ℂ) x, (g i : ℝ → ℂ) x⟫_ℂ) stdGauss1D :=
    fun i _ => L2.integrable_inner (f i) (g i)
  rw [integral_congr_ae hcongr, integral_finset_prod_qMeasure s _ hint]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [L2.inner_def]

lemma norm_prodLp {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 stdGauss1D) :
    ‖prodLp s f‖ = ∏ i ∈ s, ‖f i‖ := by
  have hsq : ‖prodLp s f‖ ^ 2 = (∏ i ∈ s, ‖f i‖) ^ 2 := by
    have hre : (⟪prodLp s f, prodLp s f⟫_ℂ).re = ‖prodLp s f‖ ^ 2 := by
      have h0 : ⟪prodLp s f, prodLp s f⟫_ℂ = ((‖prodLp s f‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h0, Complex.ofReal_re]
    have hprod_re : (∏ i ∈ s, ⟪f i, f i⟫_ℂ).re = ∏ i ∈ s, ‖f i‖ ^ 2 := by
      have h1 : (∏ i ∈ s, ⟪f i, f i⟫_ℂ) = ((∏ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, Complex.ofReal_re]
    rw [← hre, inner_prodLp, hprod_re, Finset.prod_pow]
  have hL : 0 ≤ ‖prodLp s f‖ := norm_nonneg _
  have hR : 0 ≤ ∏ i ∈ s, ‖f i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  nlinarith

/-! ### 3. Coordinate Functions and Linear Gaussian Field `gaussField` -/

private lemma memLp_coord {ι : Type*} (i : ι) :
    MemLp (fun q : QSpace ι => (q i : ℂ)) 2 (qMeasure ι) := by
  have h1 : MemLp (fun x : ℝ => (x : ℂ)) 2 stdGauss1D := by
    simpa using memLp_aeval_stdGauss1D Polynomial.X
  exact h1.comp_measurePreserving (measurePreserving_eval_qMeasure i)

/-- The `i`-th coordinate function `q ↦ (q i : ℂ)` in `Lp ℂ 2 (qMeasure ι)`. -/
def coordLp {ι : Type*} (i : ι) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_coord i).toLp (fun q : QSpace ι => (q i : ℂ))

lemma coordLp_coeFn {ι : Type*} (i : ι) :
    (coordLp i : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q : QSpace ι => (q i : ℂ) :=
  MemLp.coeFn_toLp _

lemma inner_coordLp {ι : Type*} [DecidableEq ι] (i j : ι) :
    ⟪coordLp i, coordLp j⟫_ℂ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun q : QSpace ι => ⟪(coordLp i : QSpace ι → ℂ) q, (coordLp j : QSpace ι → ℂ) q⟫_ℂ)
      =ᵐ[qMeasure ι] fun q => (q i : ℂ) * (q j : ℂ) := by
    filter_upwards [coordLp_coeFn i, coordLp_coeFn j] with q hqi hqj
    rw [hqi, hqj, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [integral_congr_ae hcongr]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [integral_comp_measurePreserving (measurePreserving_eval_qMeasure i)
      (g := fun x : ℝ => (x : ℂ) * (x : ℂ))
      (Complex.continuous_ofReal.mul Complex.continuous_ofReal).aestronglyMeasurable]
    have hreal : ∫ x : ℝ, (x : ℂ) * (x : ℂ) ∂stdGauss1D =
        ((∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite 1) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite 1) : ℝ) ∂stdGauss1D : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext x; simp
    rw [hreal, integral_hermite_mul_hermite 1 1]
    simp
  · simp only [hij, ↓reduceIte]
    let f : ι → ℝ → ℂ := fun _ x => (x : ℂ)
    have hprod : (fun q : QSpace ι => (q i : ℂ) * (q j : ℂ)) =
        fun q => ∏ k ∈ ({i, j} : Finset ι), f k (q k) := by
      ext q
      rw [Finset.prod_pair hij]
    have hint : ∀ k ∈ ({i, j} : Finset ι), Integrable (f k) stdGauss1D := fun _ _ => by
      have h1 : MemLp (fun x : ℝ => (x : ℂ)) 2 stdGauss1D := by
        simpa using memLp_aeval_stdGauss1D Polynomial.X
      exact h1.integrable one_le_two
    rw [hprod, integral_finset_prod_qMeasure {i, j} f hint, Finset.prod_pair hij]
    have hmean : ∫ x : ℝ, (x : ℂ) ∂stdGauss1D = 0 := by
      rw [integral_complex_ofReal, integral_id_gaussianReal, Complex.ofReal_zero]
    simp [f, hmean]

/-- Orthonormality of the coordinate functions `coordLp i` in `Lp ℂ 2 (qMeasure ι)`. -/
lemma orthonormal_coordLp (ι : Type*) : Orthonormal ℂ (coordLp (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  exact inner_coordLp

private lemma dense_span_lp_single (ι : Type*) [DecidableEq ι] :
    (Submodule.span ℂ (Set.range (fun i : ι => lp.single 2 i (1 : ℂ)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.eq_top_iff']
  intro x
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy0 : y = 0 := by
    ext i
    have hmem : lp.single 2 i (1 : ℂ) ∈ Submodule.span ℂ (Set.range (fun j : ι => lp.single 2 j (1 : ℂ))) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp hy _ hmem
    have hinner : ⟪lp.single 2 i (1 : ℂ), y⟫_ℂ = y i := by
      rw [lp.inner_eq_tsum]
      rw [tsum_eq_single i]
      · simp
      · intro j hj
        simp [lp.single_apply, Pi.single_eq_of_ne hj]
    rwa [hinner] at h0
  simp [hy0]

/-- Isometric linear Gaussian field map `φ_Q : ℓ²(ι; ℂ) →ₗᵢ[ℂ] L²(QSpace ι, qMeasure ι)`
mapping the `i`-th standard basis vector `lp.single 2 i 1` to `coordLp i`. -/
def gaussField (ι : Type*) : lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) := by
  classical
  refine linearIsometryOfInner (fun i : ι => lp.single 2 i (1 : ℂ)) (coordLp (ι := ι))
    (dense_span_lp_single ι) ?_
  intro i j
  rw [inner_coordLp, lp.inner_eq_tsum, tsum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, lp.single_apply]
  · intro k hk
    simp [lp.single_apply, Pi.single_eq_of_ne hk]

lemma gaussField_single {ι : Type*} [hdec_inst : DecidableEq ι] (i : ι) :
    gaussField ι (lp.single 2 i (1 : ℂ)) = coordLp i := by
  obtain rfl : hdec_inst = Classical.decEq ι := Subsingleton.elim _ _
  dsimp [gaussField]
  exact linearIsometryOfInner_apply _ _ _ _ i

/-! ### 4. Finite-Support Wick Exponentials and Totality in `L²(QSpace ι, qMeasure ι)` -/

/-- Pointwise finite-support Wick exponential `E_c(q) = ∏_{i ∈ supp c} exp(c_i q_i - c_i² / 2)`. -/
def wickExpFinFun {ι : Type*} (c : ι →₀ ℂ) (q : QSpace ι) : ℂ :=
  ∏ i ∈ c.support, wickExp1DFun (c i) (q i)

lemma wickExpFinFun_eq_prod_of_subset {ι : Type*} {c : ι →₀ ℂ} {s : Finset ι}
    (hs : c.support ⊆ s) (q : QSpace ι) :
    wickExpFinFun c q = ∏ i ∈ s, wickExp1DFun (c i) (q i) := by
  rw [wickExpFinFun]
  refine Finset.prod_subset hs fun i _ hi => ?_
  have hc0 : c i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [hc0, wickExp1DFun]

lemma memLp_wickExpFinFun {ι : Type*} (c : ι →₀ ℂ) :
    MemLp (wickExpFinFun c) 2 (qMeasure ι) :=
  memLp_finset_prod_qMeasure c.support (fun i => wickExp1DFun (c i))
    (fun i _ => memLp_wickExp1DFun (c i))

/-- Finite-support Wick exponential in `Lp ℂ 2 (qMeasure ι)`. -/
def wickExpFin {ι : Type*} (c : ι →₀ ℂ) : Lp ℂ 2 (qMeasure ι) :=
  (memLp_wickExpFinFun c).toLp (wickExpFinFun c)

lemma wickExpFin_coeFn {ι : Type*} (c : ι →₀ ℂ) :
    (wickExpFin c : QSpace ι → ℂ) =ᵐ[qMeasure ι] wickExpFinFun c :=
  MemLp.coeFn_toLp (memLp_wickExpFinFun c)

lemma wickExpFin_eq_prodLp {ι : Type*} {c : ι →₀ ℂ} {s : Finset ι} (hs : c.support ⊆ s) :
    wickExpFin c = prodLp s (fun i => wickExp1D (c i)) := by
  apply Lp.ext
  have hprod : (fun q : QSpace ι => ∏ i ∈ s, (wickExp1D (c i) : ℝ → ℂ) (q i)) =ᵐ[qMeasure ι]
      fun q => ∏ i ∈ s, wickExp1DFun (c i) (q i) := by
    have hcoord : ∀ i ∈ s, ∀ᵐ q ∂qMeasure ι, (wickExp1D (c i) : ℝ → ℂ) (q i) = wickExp1DFun (c i) (q i) :=
      fun i _ => (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (wickExp1D_coeFn (c i))
    have hall : ∀ᵐ q ∂qMeasure ι, ∀ i ∈ s, (wickExp1D (c i) : ℝ → ℂ) (q i) = wickExp1DFun (c i) (q i) :=
      (ae_ball_iff s.countable_toSet).mpr hcoord
    filter_upwards [hall] with q hq
    exact Finset.prod_congr rfl fun i hi => hq i hi
  filter_upwards [wickExpFin_coeFn c, prodLp_coeFn s (fun i => wickExp1D (c i)), hprod] with q h1 h2 h3
  rw [h1, h2, h3, wickExpFinFun_eq_prod_of_subset hs q]

/-- Inner product of finite-support Wick exponentials. -/
theorem inner_wickExpFin {ι : Type*} [DecidableEq ι] (c d : ι →₀ ℂ) :
    ⟪wickExpFin c, wickExpFin d⟫_ℂ =
      Complex.exp (∑ i ∈ c.support ∪ d.support, starRingEnd ℂ (c i) * d i) := by
  rw [wickExpFin_eq_prodLp Finset.subset_union_left,
    wickExpFin_eq_prodLp Finset.subset_union_right, inner_prodLp]
  simp_rw [inner_wickExp1D]
  rw [Complex.exp_sum]

/-- Embed a finitely supported sequence `c : ι →₀ ℂ` into `lp (fun _ : ι => ℂ) 2`. -/
def ofFinsuppLp {ι : Type*} (c : ι →₀ ℂ) : lp (fun _ : ι => ℂ) 2 :=
  ⟨⇑c, by
    apply memℓp_gen
    refine summable_of_ne_finset_zero (s := c.support) fun i hi => ?_
    have hc0 : c i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hc0]⟩

@[simp]
lemma ofFinsuppLp_apply {ι : Type*} (c : ι →₀ ℂ) (i : ι) :
    (ofFinsuppLp c : ι → ℂ) i = c i := rfl

lemma inner_ofFinsuppLp {ι : Type*} [DecidableEq ι] (c d : ι →₀ ℂ) :
    ⟪ofFinsuppLp c, ofFinsuppLp d⟫_ℂ =
      ∑ i ∈ c.support ∪ d.support, starRingEnd ℂ (c i) * d i := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := c.support ∪ d.support)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ofFinsuppLp_apply, RCLike.inner_apply, mul_comm]
  · intro i hi
    have hc0 : c i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (Finset.mem_union_left _ h))
    simp [ofFinsuppLp_apply, hc0]

lemma dense_range_ofFinsuppLp (ι : Type*) :
    Dense (Set.range (ofFinsuppLp (ι := ι))) := by
  classical
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum : Summable (fun i : ι => ‖z i‖ ^ 2) := by
    have h := lp.memℓp z
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
    simpa using h
  have hhas : Tendsto (fun t : Finset ι => ∑ i ∈ t, ‖z i‖ ^ 2) atTop (𝓝 (∑' i, ‖z i‖ ^ 2)) :=
    hsum.hasSum
  obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hhas (ε ^ 2) (by positivity)
  let c : ι →₀ ℂ := Finsupp.onFinset t (fun i => if i ∈ t then z i else 0) (fun i hi => by
    by_contra hnot; exact hi (by simp [hnot]))
  refine ⟨ofFinsuppLp c, ⟨c, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hnorm_sq : ‖z - ofFinsuppLp c‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖z - ofFinsuppLp c‖ ^ 2 = ∑' i, ‖(z - ofFinsuppLp c) i‖ ^ 2 := by
      have hre : (⟪z - ofFinsuppLp c, z - ofFinsuppLp c⟫_ℂ).re = ‖z - ofFinsuppLp c‖ ^ 2 := by
        have h0 : ⟪z - ofFinsuppLp c, z - ofFinsuppLp c⟫_ℂ = ((‖z - ofFinsuppLp c‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h0, Complex.ofReal_re]
      rw [← hre, lp.inner_eq_tsum]
      have hterm : ∀ i, ⟪(z - ofFinsuppLp c) i, (z - ofFinsuppLp c) i⟫_ℂ =
          ((‖(z - ofFinsuppLp c) i‖ ^ 2 : ℝ) : ℂ) := fun i => by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      simp_rw [hterm]
      rw [Complex.re_tsum]
      · exact tsum_congr fun _ => Complex.ofReal_re _
      · have hm := lp.memℓp (z - ofFinsuppLp c)
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
        have hsr : Summable (fun i => ‖(z - ofFinsuppLp c) i‖ ^ 2) := by simpa using hm
        exact Complex.ofRealCLM.summable hsr
    rw [h1]
    have hsplit : ∑' i, ‖z i‖ ^ 2 = (∑ i ∈ t, ‖z i‖ ^ 2) + ∑' i, ‖(z - ofFinsuppLp c) i‖ ^ 2 := by
      have hdif : ∀ i, ‖(z - ofFinsuppLp c) i‖ ^ 2 = if i ∈ t then 0 else ‖z i‖ ^ 2 := fun i => by
        by_cases hi : i ∈ t
        · simp [ofFinsuppLp_apply, c, hi]
        · simp [ofFinsuppLp_apply, c, hi]
      simp_rw [hdif]
      have hsub := hsum.sum_add_tsum_compl (s := t)
      rw [← hsub]
      congr 1
      have hcompl : (∑' x : (tᶜ : Set ι), ‖(z : ι → ℂ) x.1‖ ^ 2) =
          ∑' i : ι, if i ∈ t then (0 : ℝ) else ‖(z : ι → ℂ) i‖ ^ 2 := by
        rw [tsum_subtype (tᶜ : Set ι) (fun i => ‖(z : ι → ℂ) i‖ ^ 2)]
        refine tsum_congr fun i => ?_
        by_cases hi : i ∈ t <;> simp [Set.indicator, hi]
      exact hcompl
    have hdist := ht t le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at hdist
    · linarith
    · linarith [h1 ▸ sq_nonneg ‖z - ofFinsuppLp c‖]
  nlinarith [norm_nonneg (z - ofFinsuppLp c)]

/-- In 1D, the span of imaginary Wick exponentials `wickExp1D (i r)` is dense in `L²(stdGauss1D)`. -/
lemma dense_span_wickExp1D :
    (Submodule.span ℂ (Set.range (fun r : ℝ => wickExp1D (Complex.I * (r : ℂ))))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.eq_top_iff']
  intro x
  rw [Submodule.mem_orthogonal]
  intro f hf
  have hf0 : f = 0 := by
    have hchar : ∀ t : ℝ, ∫ y : ℝ, Complex.exp (Complex.I * t * y) * (f : ℝ → ℂ) y ∂stdGauss1D = 0 := by
      intro t
      have horth : ⟪wickExp1D (Complex.I * (-t : ℝ)), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨-t, rfl⟩)
      rw [L2.inner_def] at horth
      have hcongr : (fun y : ℝ => ⟪(wickExp1D (Complex.I * (-t : ℝ)) : ℝ → ℂ) y, (f : ℝ → ℂ) y⟫_ℂ)
          =ᵐ[stdGauss1D] fun y => Complex.exp ((t ^ 2 / 2 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (f : ℝ → ℂ) y) := by
        filter_upwards [wickExp1D_coeFn (Complex.I * (-t : ℝ))] with y hy
        rw [hy, RCLike.inner_apply, mul_comm, wickExp1DFun, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
        congr 1
        congr 1
        simp only [map_sub, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
          map_ofNat]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [integral_congr_ae hcongr, integral_const_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_left (Complex.exp_ne_zero _)
    have hae0 := ae_eq_zero_of_forall_integral_cexp_mul_eq_zero
      ((Lp.memLp f).integrable one_le_two) hchar
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 stdGauss1D).symm)
  simp [hf0]

/-- Every finite product `prodLp s g` lies in the closure of `span {wickExpFin c}`. -/
lemma prodLp_mem_closure_span_wickExpFin {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 stdGauss1D) :
    prodLp s g ∈ (Submodule.span ℂ (Set.range (wickExpFin (ι := ι)))).topologicalClosure := by
  classical
  -- Stronger induction hypothesis: `prodLp s g` lies in the closure of `span {wickExpFin c | c.support ⊆ s}`.
  let S (t : Finset ι) : Submodule ℂ (Lp ℂ 2 (qMeasure ι)) :=
    Submodule.span ℂ {w : Lp ℂ 2 (qMeasure ι) | ∃ c : ι →₀ ℂ, c.support ⊆ t ∧ w = wickExpFin c}
  suffices hstrong : ∀ (t : Finset ι), prodLp t g ∈ (S t).topologicalClosure by
    refine Submodule.topologicalClosure_mono ?_ (hstrong s)
    refine Submodule.span_mono ?_
    rintro w ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, Finset.empty_subset _, ?_⟩)
    apply Lp.ext
    filter_upwards [prodLp_coeFn ∅ g, wickExpFin_coeFn 0] with q h1 h2
    simp [h1, h2, wickExpFinFun]
  | insert a t ha ih =>
    -- Prove `prodLp (insert a t) g` is in the closure of `S (insert a t)` via `Metric.mem_closure_iff`.
    change prodLp (insert a t) g ∈ closure (S (insert a t) : Set (Lp ℂ 2 (qMeasure ι)))
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M : ℝ := ∏ i ∈ t, ‖g i‖
    have hM_nonneg : 0 ≤ M := Finset.prod_nonneg fun i _ => norm_nonneg _
    -- Step 1: Approximate `g a` in 1D by a finite linear combination of `wickExp1D (I * r)`
    have hga_cl : g a ∈ closure (Submodule.span ℂ
        (Set.range (fun r : ℝ => wickExp1D (Complex.I * (r : ℂ)))) : Set (Lp ℂ 2 stdGauss1D)) := by
      change g a ∈ (Submodule.span ℂ
        (Set.range (fun r : ℝ => wickExp1D (Complex.I * (r : ℂ))))).topologicalClosure
      rw [dense_span_wickExp1D]; trivial
    obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hga_cl (ε / (2 * (M + 1))) (by positivity)
    -- Step 2: Approximate `prodLp t g` by an element `v ∈ S t`
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp ih (ε / (2 * (‖u‖ + 1))) (by positivity)
    -- Product of `u' ∈ span {wickExp1D}` (in coordinate `a`) and `v' ∈ S t` lands in `S (insert a t)`
    have hprod_S : ∀ u' ∈ Submodule.span ℂ (Set.range (fun r : ℝ => wickExp1D (Complex.I * (r : ℂ)))),
        ∀ v' ∈ S t, ∃ z ∈ S (insert a t),
          (z : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => (u' : ℝ → ℂ) (q a) * (v' : QSpace ι → ℂ) q := by
      intro u' hu' v' hv'
      induction hu' using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨r, rfl⟩
        induction hv' using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨c, hcs, rfl⟩
          let c' : ι →₀ ℂ := Finsupp.single a (Complex.I * (r : ℂ)) + c
          have hc'_supp : c'.support ⊆ insert a t := by
            refine Finsupp.support_add.trans (Finset.union_subset ?_ (hcs.trans (Finset.subset_insert a t)))
            exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a t))
          refine ⟨wickExpFin c', Submodule.subset_span ⟨c', hc'_supp, rfl⟩, ?_⟩
          have hae_a : (fun q : QSpace ι => (wickExp1D (Complex.I * (r : ℂ)) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
              fun q => wickExp1DFun (Complex.I * (r : ℂ)) (q a) :=
            (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (wickExp1D_coeFn _)
          filter_upwards [wickExpFin_coeFn c', wickExpFin_coeFn c, hae_a] with q h1 h2 h3
          rw [h1, h2, h3, wickExpFinFun_eq_prod_of_subset hc'_supp, Finset.prod_insert ha,
            wickExpFinFun_eq_prod_of_subset hcs]
          have hca : c a = 0 := Finsupp.notMem_support_iff.mp (fun h => ha (hcs h))
          simp only [c', Finsupp.add_apply, Finsupp.single_eq_same, hca, add_zero]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia.symm]
        | zero =>
          refine ⟨0, Submodule.zero_mem _, ?_⟩
          filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq
          rw [hq]; simp
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨z₁, hz₁, hze₁⟩
          rcases ih₂ with ⟨z₂, hz₂, hze₂⟩
          refine ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, ?_⟩
          filter_upwards [Lp.coeFn_add z₁ z₂, Lp.coeFn_add y₁ y₂, hze₁, hze₂] with q h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, mul_add]
        | smul α y _ ihy =>
          rcases ihy with ⟨z, hz, hze⟩
          refine ⟨α • z, Submodule.smul_mem _ α hz, ?_⟩
          filter_upwards [Lp.coeFn_smul α z, Lp.coeFn_smul α y, hze] with q h1 h2 h3
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply, smul_eq_mul, h3]; ring
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        have hae0 : (fun q : QSpace ι => ((0 : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι] 0 :=
          (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_zero ℂ 2 stdGauss1D)
        filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι), hae0] with q h1 h2
        rw [h1, Pi.zero_apply, h2, Pi.zero_apply, zero_mul]
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨z₁, hz₁, hze₁⟩
        rcases ih₂ with ⟨z₂, hz₂, hze₂⟩
        refine ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, ?_⟩
        have hae_add : (fun q : QSpace ι => ((x₁ + x₂ : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
            fun q => (x₁ : ℝ → ℂ) (q a) + (x₂ : ℝ → ℂ) (q a) :=
          (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_add x₁ x₂)
        filter_upwards [Lp.coeFn_add z₁ z₂, hze₁, hze₂, hae_add] with q h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4, add_mul]
      | smul α x _ ihx =>
        rcases ihx with ⟨z, hz, hze⟩
        refine ⟨α • z, Submodule.smul_mem _ α hz, ?_⟩
        have hae_sm : (fun q : QSpace ι => ((α • x : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
            fun q => α * (x : ℝ → ℂ) (q a) :=
          (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_smul α x)
        filter_upwards [Lp.coeFn_smul α z, hze, hae_sm] with q h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
    obtain ⟨z, hz_mem, hz_ae⟩ := hprod_S u hu_mem v hv_mem
    refine ⟨z, hz_mem, ?_⟩
    -- Compute `‖prodLp (insert a t) g - z‖` via triangle inequality with intermediate `prodLp (insert a t) (update g a u)`
    let g' : ι → Lp ℂ 2 stdGauss1D := Function.update g a u
    have h1_norm : ‖prodLp (insert a t) g - prodLp (insert a t) g'‖ = ‖g a - u‖ * M := by
      have heq : prodLp (insert a t) g - prodLp (insert a t) g' =
          prodLp (insert a t) (Function.update g a (g a - u)) := by
        apply Lp.ext
        have hae_sub : (fun q : QSpace ι => ((g a - u : Lp ℂ 2 stdGauss1D) : ℝ → ℂ) (q a)) =ᵐ[qMeasure ι]
            fun q => (g a : ℝ → ℂ) (q a) - (u : ℝ → ℂ) (q a) :=
          (measurePreserving_eval_qMeasure a).quasiMeasurePreserving.ae (Lp.coeFn_sub (g a) u)
        filter_upwards [Lp.coeFn_sub (prodLp (insert a t) g) (prodLp (insert a t) g'),
          prodLp_coeFn (insert a t) g, prodLp_coeFn (insert a t) g',
          prodLp_coeFn (insert a t) (Function.update g a (g a - u)), hae_sub] with q h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h3, h4, Finset.prod_insert ha, Finset.prod_insert ha,
          Finset.prod_insert ha]
        simp only [g', Function.update_self, h5]
        have hrest1 : ∏ i ∈ t, (Function.update g a u i : ℝ → ℂ) (q i) =
            ∏ i ∈ t, (g i : ℝ → ℂ) (q i) :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
        have hrest2 : ∏ i ∈ t, (Function.update g a (g a - u) i : ℝ → ℂ) (q i) =
            ∏ i ∈ t, (g i : ℝ → ℂ) (q i) :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
        rw [hrest1, hrest2, sub_mul]
      rw [heq, norm_prodLp, Finset.prod_insert ha, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
    -- Norm of `prodLp (insert a t) g' - z`: independent product of `u(q a)` and `(prodLp t g - v)(q_t)`
    have h2_norm : ‖prodLp (insert a t) g' - z‖ = ‖u‖ * ‖prodLp t g - v‖ := by
      let μt : Measure ((i : t) → ℝ) := Measure.pi (fun _ : t => stdGauss1D)
      have hv_dep_all : ∀ v' ∈ S t, ∃ vf : ((i : t) → ℝ) → ℂ, MemLp vf 2 μt ∧
          (v' : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => vf (t.restrict q) := by
        intro v' hv'
        induction hv' using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨c, hcs, rfl⟩
          refine ⟨fun y => ∏ i : t, wickExp1DFun (c i.1) (y i), ?_, ?_⟩
          · have haesm : AEStronglyMeasurable (fun y : (i : t) → ℝ => ∏ i : t, wickExp1DFun (c i.1) (y i)) μt :=
              Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ =>
                (memLp_wickExp1DFun (c i.1)).aestronglyMeasurable.comp_measurePreserving
                  (measurePreserving_eval (fun _ : t => stdGauss1D) i)
            refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
            have hsq : ∀ i : t, Integrable (fun x : ℝ => ‖wickExp1DFun (c i.1) x‖ ^ 2) stdGauss1D :=
              fun i => (memLp_two_iff_integrable_sq_norm (memLp_wickExp1DFun (c i.1)).aestronglyMeasurable).1
                (memLp_wickExp1DFun (c i.1))
            refine (Integrable.fintype_prod hsq).congr (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_prod, Finset.prod_pow]
          · filter_upwards [wickExpFin_coeFn c] with q hq
            rw [hq, wickExpFinFun_eq_prod_of_subset hcs, ← Finset.prod_coe_sort t]
            rfl
        | zero =>
          refine ⟨0, memLp_const 0, Lp.coeFn_zero ℂ 2 (qMeasure ι)⟩
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨f₁, hf₁, hae₁⟩
          rcases ih₂ with ⟨f₂, hf₂, hae₂⟩
          refine ⟨fun y => f₁ y + f₂ y, hf₁.add hf₂, ?_⟩
          filter_upwards [Lp.coeFn_add y₁ y₂, hae₁, hae₂] with q h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3]
        | smul α y _ ihy =>
          rcases ihy with ⟨f₁, hf₁, hae₁⟩
          refine ⟨fun y => α * f₁ y, hf₁.const_mul α, ?_⟩
          filter_upwards [Lp.coeFn_smul α y, hae₁] with q h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      obtain ⟨vf, hvf_lp, hvf_ae⟩ := hv_dep_all v hv_mem
      let gf : ((i : t) → ℝ) → ℂ := fun y => ∏ i : t, (g i.1 : ℝ → ℂ) (y i)
      have hgf_lp : MemLp gf 2 μt := by
        have haesm : AEStronglyMeasurable gf μt :=
          Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ =>
            (Lp.aestronglyMeasurable (g i.1)).comp_measurePreserving
              (measurePreserving_eval (fun _ : t => stdGauss1D) i)
        refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
        have hsq : ∀ i : t, Integrable (fun x : ℝ => ‖(g i.1 : ℝ → ℂ) x‖ ^ 2) stdGauss1D :=
          fun i => (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i.1))).1 (Lp.memLp (g i.1))
        refine (Integrable.fintype_prod hsq).congr (ae_of_all _ fun y => ?_)
        dsimp only [gf]
        rw [norm_prod, Finset.prod_pow]
      let wf : ((i : t) → ℝ) → ℂ := fun y => gf y - vf y
      have hwf_lp : MemLp wf 2 μt := hgf_lp.sub hvf_lp
      -- Measurable split `q ↦ (q a, t.restrict q)` is measure-preserving from `qMeasure ι` to `stdGauss1D × μt`
      let t' : Finset ι := insert a t
      let splitMap : QSpace ι → ℝ × ((i : t) → ℝ) := fun q => (q a, t.restrict q)
      have hmp_split : MeasurePreserving splitMap (qMeasure ι) (stdGauss1D.prod μt) := by
        refine ⟨(measurable_pi_apply a).prodMk (Finset.measurable_restrict t), ?_⟩
        symm
        refine Measure.prod_eq fun A B hA hB => ?_
        have hpre : splitMap ⁻¹' (A ×ˢ B) =
            t'.restrict ⁻¹'
              {y : (i : t') → ℝ | y ⟨a, Finset.mem_insert_self a t⟩ ∈ A ∧
                (fun i : t => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ∈ B} := by
          ext q; rfl
        rw [Measure.map_apply ((measurable_pi_apply a).prodMk (Finset.measurable_restrict t)) (hA.prod hB),
          hpre, ← Measure.map_apply (Finset.measurable_restrict t')]
        · rw [qMeasure_map_restrict t']
          -- Identify `Measure.pi t'` with `stdGauss1D.prod μt` via the measurable equiv
          let e : ((i : t') → ℝ) ≃ᵐ ℝ × ((i : t) → ℝ) :=
            { toFun := fun y => (y ⟨a, Finset.mem_insert_self a t⟩,
                fun i : t => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
              invFun := fun p i =>
                if h : i.1 = a then p.1
                else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
              left_inv := fun y => by
                ext ⟨i, hi⟩
                by_cases hia : i = a
                · subst hia; simp
                · simp [hia]
              right_inv := fun ⟨x, y⟩ => by
                ext
                · simp
                · rename_i i
                  have hia : i.1 ≠ a := fun h => ha (h ▸ i.2)
                  simp [hia]
              measurable_toFun :=
                (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
              measurable_invFun := measurable_pi_iff.mpr fun i => by
                change Measurable (fun p : ℝ × ((j : t) → ℝ) =>
                  if h' : i.1 = a then p.1
                  else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩)
                by_cases h : i.1 = a
                · have heq : (fun p : ℝ × ((j : t) → ℝ) =>
                      if h' : i.1 = a then p.1
                      else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩) = Prod.fst :=
                    funext fun p => by simp [h]
                  rw [heq]; exact measurable_fst
                · have heq : (fun p : ℝ × ((j : t) → ℝ) =>
                      if h' : i.1 = a then p.1
                      else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩) =
                      (Function.eval ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) ∘ Prod.snd :=
                    funext fun p => by simp [h]
                  rw [heq]; exact (measurable_pi_apply _).comp measurable_snd }
          have he_map : (Measure.pi (fun _ : t' => stdGauss1D)).map e = stdGauss1D.prod μt := by
            have hsymm : (stdGauss1D.prod μt).map e.symm = Measure.pi (fun _ : t' => stdGauss1D) := by
              symm
              refine Measure.pi_eq fun U hU => ?_
              rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hU)]
              have hpreU : e.symm ⁻¹' (Set.univ.pi U) =
                  U ⟨a, Finset.mem_insert_self a t⟩ ×ˢ
                    Set.univ.pi (fun i : t => U ⟨i.1, Finset.mem_insert_of_mem i.2⟩) := by
                ext ⟨x, y⟩
                simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
                constructor
                · intro h
                  refine ⟨by simpa using h ⟨a, Finset.mem_insert_self a t⟩, fun i => ?_⟩
                  have hia : i.1 ≠ a := fun h' => ha (h' ▸ i.2)
                  simpa [hia] using h ⟨i.1, Finset.mem_insert_of_mem i.2⟩
                · rintro ⟨hx, hy⟩ ⟨i, hi⟩
                  by_cases hia : i = a
                  · subst hia; simpa using hx
                  · simpa [hia] using hy ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩
              rw [hpreU, Measure.prod_prod, Measure.pi_pi]
              have hprod : ∏ i : t', stdGauss1D (U i) =
                  stdGauss1D (U ⟨a, Finset.mem_insert_self a t⟩) *
                    ∏ i : t, stdGauss1D (U ⟨i.1, Finset.mem_insert_of_mem i.2⟩) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun i : t' => stdGauss1D (U i))
                  (Finset.mem_univ ⟨a, Finset.mem_insert_self a t⟩)]
                congr 1
                refine Finset.prod_bij
                  (fun (i : t') (hi : i ∈ Finset.univ.erase ⟨a, Finset.mem_insert_self a t⟩) =>
                    (⟨i.1, (Finset.mem_insert.mp i.2).resolve_left (fun hEq =>
                      (Finset.mem_erase.mp hi).1 (Subtype.ext hEq))⟩ : t))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : t => x.1) h))
                  (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have hj : j.1 = a := congrArg (fun x : t' => x.1) h
                      exact ha (hj ▸ j.2), Finset.mem_univ _⟩,
                    rfl⟩)
                  (fun _ _ => rfl)
              exact hprod.symm
            rw [← hsymm, Measure.map_map e.measurable e.symm.measurable,
              MeasurableEquiv.self_comp_symm, Measure.map_id]
          have hset : {y : (i : t') → ℝ | y ⟨a, Finset.mem_insert_self a t⟩ ∈ A ∧
              (fun i : t => y ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ∈ B} = e ⁻¹' (A ×ˢ B) := rfl
          rw [hset, ← Measure.map_apply e.measurable (hA.prod hB), he_map, Measure.prod_prod]
        · exact (hA.preimage (measurable_pi_apply _)).inter
            (hB.preimage (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
      -- Compute `‖prodLp (insert a t) g' - z‖² = ‖u‖² * ‖prodLp t g - v‖²` via `integral_prod_mul`!
      have hsq_L : ‖prodLp (insert a t) g' - z‖ ^ 2 =
          ∫ q : QSpace ι, ‖(u : ℝ → ℂ) (q a)‖ ^ 2 * ‖wf (t.restrict q)‖ ^ 2 ∂qMeasure ι := by
        have hre : ‖prodLp (insert a t) g' - z‖ ^ 2 =
            ∫ q : QSpace ι, ‖((prodLp (insert a t) g' - z : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
          have h1 : (⟪prodLp (insert a t) g' - z, prodLp (insert a t) g' - z⟫_ℂ).re =
              ‖prodLp (insert a t) g' - z‖ ^ 2 := by
            have h0 : ⟪prodLp (insert a t) g' - z, prodLp (insert a t) g' - z⟫_ℂ =
                ((‖prodLp (insert a t) g' - z‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
            rw [h0, Complex.ofReal_re]
          rw [← h1, L2.inner_def]
          have h2 : (fun q : QSpace ι => ⟪((prodLp (insert a t) g' - z : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q,
              ((prodLp (insert a t) g' - z : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q⟫_ℂ) =
              fun q => ((‖((prodLp (insert a t) g' - z : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
            ext q; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [h2, integral_complex_ofReal, Complex.ofReal_re]
        rw [hre]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (prodLp (insert a t) g') z, prodLp_coeFn (insert a t) g',
          prodLp_coeFn t g, hz_ae, hvf_ae] with q h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h4, Finset.prod_insert ha]
        simp only [g', Function.update_self]
        have hrest : ∏ i ∈ t, (Function.update g a u i : ℝ → ℂ) (q i) = gf (t.restrict q) := by
          rw [← Finset.prod_coe_sort t]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Function.update_of_ne (by rintro h; exact ha (h ▸ i.2))]; rfl
        rw [hrest, h5, ← mul_sub, norm_mul, mul_pow]
      have hsq_R : ‖prodLp t g - v‖ ^ 2 = ∫ y : (i : t) → ℝ, ‖wf y‖ ^ 2 ∂μt := by
        have hre : ‖prodLp t g - v‖ ^ 2 =
            ∫ q : QSpace ι, ‖wf (t.restrict q)‖ ^ 2 ∂qMeasure ι := by
          have h1 : (⟪prodLp t g - v, prodLp t g - v⟫_ℂ).re = ‖prodLp t g - v‖ ^ 2 := by
            have h0 : ⟪prodLp t g - v, prodLp t g - v⟫_ℂ = ((‖prodLp t g - v‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
            rw [h0, Complex.ofReal_re]
          rw [← h1, L2.inner_def]
          have h2 : (fun q : QSpace ι => ⟪((prodLp t g - v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q,
              ((prodLp t g - v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q⟫_ℂ) =ᵐ[qMeasure ι]
              fun q => ((‖wf (t.restrict q)‖ ^ 2 : ℝ) : ℂ) := by
            filter_upwards [Lp.coeFn_sub (prodLp t g) v, prodLp_coeFn t g, hvf_ae] with q h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
            have hgf_q : ∏ i ∈ t, (g i : ℝ → ℂ) (q i) = gf (t.restrict q) := by
              rw [← Finset.prod_coe_sort t]; rfl
            rw [hgf_q]; change (((‖wf (t.restrict q)‖ : ℂ)) ^ 2) = _; norm_cast
          rw [integral_congr_ae h2, integral_complex_ofReal, Complex.ofReal_re]
        rw [hre]
        exact integral_comp_measurePreserving (measurePreserving_restrict_qMeasure t)
          (hwf_lp.aestronglyMeasurable.norm.pow 2)
      have hsq_u : ‖u‖ ^ 2 = ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 ∂stdGauss1D := by
        have h1 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
          have h0 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [h0, Complex.ofReal_re]
        rw [← h1, L2.inner_def]
        have h2 : (fun x : ℝ => ⟪(u : ℝ → ℂ) x, (u : ℝ → ℂ) x⟫_ℂ) =
            fun x => ((‖(u : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h2, integral_complex_ofReal, Complex.ofReal_re]
      have hsq_eq : ‖prodLp (insert a t) g' - z‖ ^ 2 = (‖u‖ * ‖prodLp t g - v‖) ^ 2 := by
        rw [hsq_L, mul_pow, hsq_u, hsq_R, ← integral_prod_mul]
        have haesm_prod : AEStronglyMeasurable
            (fun p : ℝ × ((i : t) → ℝ) => ‖(u : ℝ → ℂ) p.1‖ ^ 2 * ‖wf p.2‖ ^ 2)
            (stdGauss1D.prod μt) :=
          ((Lp.aestronglyMeasurable u).norm.pow 2).comp_fst.mul
            (hwf_lp.aestronglyMeasurable.norm.pow 2).comp_snd
        exact integral_comp_measurePreserving hmp_split haesm_prod
      nlinarith [norm_nonneg (prodLp (insert a t) g' - z),
        mul_nonneg (norm_nonneg u) (norm_nonneg (prodLp t g - v))]
    calc dist (prodLp (insert a t) g) z
        = ‖prodLp (insert a t) g - z‖ := dist_eq_norm _ _
      _ = ‖(prodLp (insert a t) g - prodLp (insert a t) g') + (prodLp (insert a t) g' - z)‖ := by
          congr 1; abel
      _ ≤ ‖prodLp (insert a t) g - prodLp (insert a t) g'‖ + ‖prodLp (insert a t) g' - z‖ :=
          norm_add_le _ _
      _ = ‖g a - u‖ * M + ‖u‖ * ‖prodLp t g - v‖ := by rw [h1_norm, h2_norm]
      _ < (ε / (2 * (M + 1))) * (M + 1) + (‖u‖ + 1) * (ε / (2 * (‖u‖ + 1))) := by
          have h1 : ‖g a - u‖ * M < (ε / (2 * (M + 1))) * (M + 1) := by
            rw [← dist_eq_norm] at *
            calc dist (g a) u * M ≤ dist (g a) u * (M + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
              _ < (ε / (2 * (M + 1))) * (M + 1) :=
                  mul_lt_mul_of_pos_right hu_dist (by linarith)
          have h2 : ‖u‖ * ‖prodLp t g - v‖ < (‖u‖ + 1) * (ε / (2 * (‖u‖ + 1))) := by
            rw [← dist_eq_norm] at *
            calc ‖u‖ * dist (prodLp t g) v ≤ (‖u‖ + 1) * dist (prodLp t g) v :=
                  mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
              _ < (‖u‖ + 1) * (ε / (2 * (‖u‖ + 1))) :=
                  mul_lt_mul_of_pos_left hv_dist (by linarith [norm_nonneg u])
          linarith
      _ = ε := by
          have hM1 : M + 1 ≠ 0 := by linarith
          have hu1 : ‖u‖ + 1 ≠ 0 := by linarith [norm_nonneg u]
          field_simp [hM1, hu1]; ring

/-- Totality of finite-support Wick exponentials in `Lp ℂ 2 (qMeasure ι)`. -/
theorem dense_span_wickExpFin (ι : Type*) :
    (Submodule.span ℂ (Set.range (wickExpFin (ι := ι)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.eq_top_iff']
  intro x
  rw [Submodule.mem_orthogonal]
  intro F hF
  have hF0 : F = 0 := by
    have hF_orth_cl : ∀ G ∈ (Submodule.span ℂ (Set.range (wickExpFin (ι := ι)))).topologicalClosure,
        ⟪G, F⟫_ℂ = 0 := by
      intro G hG
      have hmem : F ∈ ((Submodule.span ℂ (Set.range (wickExpFin (ι := ι)))).topologicalClosure)ᗮ := by
        rwa [Submodule.orthogonal_closure]
      exact (Submodule.mem_orthogonal _ _).mp hmem G hG
    -- For every square cylinder `A = Set.pi s t`, `∫_A F = 0`
    have hbox : ∀ A ∈ squareCylinders (fun _ : ι => {S : Set ℝ | MeasurableSet S}),
        ∫ q in A, (F : QSpace ι → ℂ) q ∂qMeasure ι = 0 := by
      rintro A ⟨s, t, ht, rfl⟩
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
      let g : ι → Lp ℂ 2 stdGauss1D := fun i =>
        (MemLp.indicator (ht i).nullMeasurableSet (memLp_const (1 : ℂ))).toLp
          ((t i).indicator fun _ => (1 : ℂ))
      have hG_mem := prodLp_mem_closure_span_wickExpFin s g
      have horth := hF_orth_cl (prodLp s g) hG_mem
      rw [L2.inner_def] at horth
      have hprod_ind : (prodLp s g : QSpace ι → ℂ) =ᵐ[qMeasure ι]
          ((s : Set ι).pi t).indicator (fun _ => (1 : ℂ)) := by
        have hcoord : ∀ i ∈ s, ∀ᵐ q ∂qMeasure ι,
            (g i : ℝ → ℂ) (q i) = (t i).indicator (fun _ => (1 : ℂ)) (q i) :=
          fun i _ => (measurePreserving_eval_qMeasure i).quasiMeasurePreserving.ae (MemLp.coeFn_toLp _)
        have hall := (ae_ball_iff s.countable_toSet).mpr hcoord
        filter_upwards [prodLp_coeFn s g, hall] with q h1 h2
        rw [h1]
        have hprod_eq : ∏ i ∈ s, (g i : ℝ → ℂ) (q i) =
            ∏ i ∈ s, (t i).indicator (fun _ => (1 : ℂ)) (q i) :=
          Finset.prod_congr rfl fun i hi => h2 i hi
        rw [hprod_eq]
        by_cases hmem : q ∈ (s : Set ι).pi t
        · rw [Set.indicator_of_mem hmem]
          refine Finset.prod_eq_one fun i hi => ?_
          exact Set.indicator_of_mem (hmem i hi) _
        · rw [Set.indicator_of_notMem hmem]
          simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hmem
          rcases hmem with ⟨i, hi, hnot⟩
          exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hnot _)
      have hint_eq : ∫ q in (s : Set ι).pi t, (F : QSpace ι → ℂ) q ∂qMeasure ι =
          ∫ q, ⟪(prodLp s g : QSpace ι → ℂ) q, (F : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι := by
        rw [← integral_indicator (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
        refine integral_congr_ae ?_
        filter_upwards [hprod_ind] with q hq
        rw [hq, RCLike.inner_apply]
        by_cases hmem : q ∈ (s : Set ι).pi t <;> simp [hmem]
      rw [hint_eq, horth]
    -- π-λ induction from `squareCylinders` to all measurable sets in `MeasurableSpace.pi`
    have hall_meas : ∀ A : Set (QSpace ι), MeasurableSet A →
        ∫ q in A, (F : QSpace ι → ℂ) q ∂qMeasure ι = 0 := by
      have hF_int : Integrable (F : QSpace ι → ℂ) (qMeasure ι) := (Lp.memLp F).integrable one_le_two
      refine MeasurableSpace.induction_on_inter
        (C := fun A _ => ∫ q in A, (F : QSpace ι → ℂ) q ∂qMeasure ι = 0)
        (generateFrom_squareCylinders (α := fun _ : ι => ℝ)).symm
        (isPiSystem_squareCylinders
          (fun _ => fun s hs t ht _ => Set.mem_ofPred_eq.mpr
            ((Set.mem_ofPred_eq.mp hs).inter (Set.mem_ofPred_eq.mp ht)))
          (fun _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ))
        ?_ ?_ ?_ ?_
      · simp
      · exact fun A hA => hbox A hA
      · intro A hA hIA
        have hcomp : ∫ q in A, (F : QSpace ι → ℂ) q ∂qMeasure ι +
            ∫ q in Aᶜ, (F : QSpace ι → ℂ) q ∂qMeasure ι =
            ∫ q, (F : QSpace ι → ℂ) q ∂qMeasure ι :=
          integral_add_compl hA hF_int
        have huniv : ∫ q, (F : QSpace ι → ℂ) q ∂qMeasure ι = 0 := by
          have huniv_mem : Set.univ ∈ squareCylinders (fun _ : ι => {S : Set ℝ | MeasurableSet S}) :=
            ⟨∅, fun _ => Set.univ, fun _ _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩
          simpa using hbox Set.univ huniv_mem
        rw [hIA, zero_add, huniv] at hcomp
        exact hcomp
      · intro A hdisj hAm hIA
        rw [integral_iUnion hAm hdisj hF_int.integrableOn]
        simp [hIA]
    have hae0 : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] 0 :=
      Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero ((Lp.memLp F).integrable one_le_two)
        (fun A hA _ => hall_meas A hA)
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 (qMeasure ι)).symm)
  simp [hF0]

/-! ### 5. Wiener–Itô–Segal Unitary Equivalence and General `ℓ²` Wick Exponentials -/

private lemma dense_span_expVec_ofFinsuppLp (ι : Type*) :
    (Submodule.span ℂ (Set.range (fun c : ι →₀ ℂ => expVec (ofFinsuppLp c)))).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (Set.range (expVec (ℌ := lp (fun _ : ι => ℂ) 2))) ≤
      (Submodule.span ℂ (Set.range (fun c : ι →₀ ℂ => expVec (ofFinsuppLp c)))).topologicalClosure := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    change expVec z ∈ closure (Submodule.span ℂ (Set.range (fun c : ι →₀ ℂ => expVec (ofFinsuppLp c))) :
      Set (FockSpace (lp (fun _ : ι => ℂ) 2)))
    have hcl : z ∈ closure (Set.range (ofFinsuppLp (ι := ι))) := dense_range_ofFinsuppLp ι z
    have himg : expVec z ∈ closure (expVec '' Set.range (ofFinsuppLp (ι := ι))) :=
      image_closure_subset_closure_image continuous_expVec ⟨z, hcl, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨c, rfl⟩
  rw [eq_top_iff, ← dense_span_expVec (lp (fun _ : ι => ℂ) 2)]
  intro x hx
  exact closure_minimal hle isClosed_closure hx

/-- Canonical Wiener–Itô–Segal unitary equivalence on `lp (fun _ : ι => ℂ) 2`:
`FockSpace (ℓ²(ι; ℂ)) ≃ₗᵢ[ℂ] L²(QSpace ι, qMeasure ι)`, mapping `expVec (ofFinsuppLp c)` to
`wickExpFin c`. -/
def wisEquivLp (ι : Type*) :
    FockSpace (lp (fun _ : ι => ℂ) 2) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) := by
  classical
  refine unitaryOfInner
    (fun c : ι →₀ ℂ => expVec (ofFinsuppLp c))
    (wickExpFin (ι := ι))
    (dense_span_expVec_ofFinsuppLp ι)
    (dense_span_wickExpFin ι) ?_
  intro c d
  rw [inner_wickExpFin, inner_expVec, inner_ofFinsuppLp]

/-- General `ℓ²` Wick exponential `wickExp z := wisEquivLp ι (expVec z)`. -/
def wickExp {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) : Lp ℂ 2 (qMeasure ι) :=
  wisEquivLp ι (expVec z)

@[simp]
lemma wickExp_ofFinsuppLp {ι : Type*} (c : ι →₀ ℂ) :
    wickExp (ofFinsuppLp c) = wickExpFin c := by
  classical
  dsimp [wickExp, wisEquivLp]
  exact unitaryOfInner_apply _ _ _ _ _ c

@[simp]
lemma wickExp_zero (ι : Type*) : wickExp (0 : lp (fun _ : ι => ℂ) 2) = wickExpFin (0 : ι →₀ ℂ) := by
  have h0 : (0 : lp (fun _ : ι => ℂ) 2) = ofFinsuppLp (0 : ι →₀ ℂ) := by
    ext i; simp [ofFinsuppLp_apply]
  rw [h0, wickExp_ofFinsuppLp]

/-- Inner product of general `ℓ²` Wick exponentials: `⟪E_z, E_w⟫ = exp ⟪z, w⟫`. -/
theorem inner_wickExp {ι : Type*} (z w : lp (fun _ : ι => ℂ) 2) :
    ⟪wickExp z, wickExp w⟫_ℂ = Complex.exp ⟪z, w⟫_ℂ := by
  rw [wickExp, wickExp, (wisEquivLp ι).inner_map_map, inner_expVec]

lemma continuous_wickExp (ι : Type*) : Continuous (wickExp (ι := ι)) :=
  (wisEquivLp ι).continuous.comp continuous_expVec

theorem dense_span_wickExp (ι : Type*) :
    (Submodule.span ℂ (Set.range (wickExp (ι := ι)))).topologicalClosure = ⊤ := by
  have hsub : Set.range (wickExpFin (ι := ι)) ⊆ Set.range (wickExp (ι := ι)) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨ofFinsuppLp c, wickExp_ofFinsuppLp c⟩
  exact eq_top_iff.mpr <| (dense_span_wickExpFin ι).symm.le.trans
    (Submodule.topologicalClosure_mono (Submodule.span_mono hsub))

/-- Wiener–Itô–Segal unitary equivalence along any Hilbert basis `b : HilbertBasis ι ℂ ℌ`:
`FockSpace ℌ ≃ₗᵢ[ℂ] L²(QSpace ι, qMeasure ι)`. -/
def wisEquivOfBasis {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) :
    FockSpace ℌ ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) :=
  (secondQuantUnitary b.repr).trans (wisEquivLp ι)

@[simp]
lemma wisEquivOfBasis_expVec {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (f : ℌ) :
    wisEquivOfBasis b (expVec f) = wickExp (b.repr f) := by
  simp [wisEquivOfBasis, wickExp, expVec_apply_secondQuantUnitary]

@[simp]
lemma wisEquivOfBasis_vacuum {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) :
    wisEquivOfBasis b (vacuum ℌ) = wickExpFin (0 : ι →₀ ℂ) := by
  rw [← expVec_zero, wisEquivOfBasis_expVec, map_zero, wickExp_zero]

/-! ### 6. Positivity Cone `IsNonnegQ` in `L²(QSpace ι, qMeasure ι)` -/

/-- The closed convex cone of real-valued nonnegative functions in `Lp ℂ 2 (qMeasure ι)`. -/
def IsNonnegQ {ι : Type*} (F : Lp ℂ 2 (qMeasure ι)) : Prop :=
  (∀ᵐ q ∂qMeasure ι, 0 ≤ ((F : QSpace ι → ℂ) q).re) ∧
  (∀ᵐ q ∂qMeasure ι, ((F : QSpace ι → ℂ) q).im = 0)

lemma isNonnegQ_zero (ι : Type*) : IsNonnegQ (0 : Lp ℂ 2 (qMeasure ι)) := by
  constructor
  · filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq; rw [hq]; simp
  · filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq; rw [hq]; simp

lemma isNonnegQ_indicator {ι : Type*} {A : Set (QSpace ι)} (hA : MeasurableSet A) :
    IsNonnegQ ((MemLp.indicator hA.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι))).toLp
      (A.indicator fun _ => (1 : ℂ))) := by
  constructor
  · filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι)))] with q hq
    rw [hq]
    by_cases h : q ∈ A <;> simp [h]
  · filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι)))] with q hq
    rw [hq]
    by_cases h : q ∈ A <;> simp [h]

/-- Self-duality of `IsNonnegQ`: `F ≥ 0` a.e. iff `⟪G, F⟫ ∈ ℝ≥0` for all `G ≥ 0` a.e. -/
theorem isNonnegQ_iff_forall_inner {ι : Type*} (F : Lp ℂ 2 (qMeasure ι)) :
    IsNonnegQ F ↔ ∀ G : Lp ℂ 2 (qMeasure ι), IsNonnegQ G →
      0 ≤ (⟪G, F⟫_ℂ).re ∧ (⟪G, F⟫_ℂ).im = 0 := by
  constructor
  · rintro ⟨hFre, hFim⟩ G ⟨hGre, hGim⟩
    rw [L2.inner_def]
    have hcongr : (fun q : QSpace ι => ⟪(G : QSpace ι → ℂ) q, (F : QSpace ι → ℂ) q⟫_ℂ) =ᵐ[qMeasure ι]
        fun q => ((((G : QSpace ι → ℂ) q).re * ((F : QSpace ι → ℂ) q).re : ℝ) : ℂ) := by
      filter_upwards [hFre, hFim, hGre, hGim] with q _ hfi _ hgi
      rw [RCLike.inner_apply]
      apply Complex.ext <;> simp [hfi, hgi, mul_comm]
    rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨integral_nonneg_of_ae ?_, rfl⟩
    filter_upwards [hFre, hGre] with q hfr hgr
    exact mul_nonneg hgr hfr
  · intro h
    let f₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable F).mk F
    have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable F).measurable_mk
    have hf₀_ae : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] f₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
    have hF_int : Integrable f₀ (qMeasure ι) := ((Lp.memLp F).integrable one_le_two).congr hf₀_ae
    have hind_inner : ∀ {A : Set (QSpace ι)} (hA : MeasurableSet A),
        0 ≤ (∫ q in A, (f₀ q).re ∂qMeasure ι) ∧ ∫ q in A, (f₀ q).im ∂qMeasure ι = 0 := by
      intro A hA
      let G : Lp ℂ 2 (qMeasure ι) :=
        (MemLp.indicator hA.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι))).toLp
          (A.indicator fun _ => (1 : ℂ))
      have hG := h G (isNonnegQ_indicator hA)
      have hinner : ⟪G, F⟫_ℂ = ∫ q in A, f₀ q ∂qMeasure ι := by
        rw [L2.inner_def, ← integral_indicator hA]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (memLp_const (1 : ℂ) (μ := qMeasure ι))),
          hf₀_ae] with q hq1 hq2
        rw [hq1, hq2, RCLike.inner_apply]
        by_cases hmem : q ∈ A <;> simp [hmem]
      rw [hinner] at hG
      have hre : (∫ q in A, f₀ q ∂qMeasure ι).re = ∫ q in A, (f₀ q).re ∂qMeasure ι := by
        simpa using (Complex.reCLM.integral_comp_comm hF_int.integrableOn).symm
      have him : (∫ q in A, f₀ q ∂qMeasure ι).im = ∫ q in A, (f₀ q).im ∂qMeasure ι := by
        simpa using (Complex.imCLM.integral_comp_comm hF_int.integrableOn).symm
      rwa [hre, him] at hG
    constructor
    · -- Show `0 ≤ (f₀ q).re` a.e. by testing on `A = {q | (f₀ q).re < 0}`
      have hre_nonneg : ∀ᵐ q ∂qMeasure ι, 0 ≤ (f₀ q).re :=
        ae_nonneg_of_forall_setIntegral_nonneg hF_int.re fun A hA _ => (hind_inner hA).1
      filter_upwards [hf₀_ae, hre_nonneg] with q hq1 hq2
      rwa [hq1]
    · -- Show `(f₀ q).im = 0` a.e. by testing on all measurable sets
      have him_zero : (fun q => (f₀ q).im) =ᵐ[qMeasure ι] 0 :=
        Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hF_int.im fun A hA _ => (hind_inner hA).2
      filter_upwards [hf₀_ae, him_zero] with q hq1 hq2
      rw [hq1]; exact hq2

/-- The positivity cone `IsNonnegQ` is closed in `Lp ℂ 2 (qMeasure ι)`. -/
theorem isClosed_isNonnegQ (ι : Type*) :
    IsClosed {F : Lp ℂ 2 (qMeasure ι) | IsNonnegQ F} := by
  have heq : {F : Lp ℂ 2 (qMeasure ι) | IsNonnegQ F} =
      ⋂ (G : {G : Lp ℂ 2 (qMeasure ι) // IsNonnegQ G}),
        ({F | 0 ≤ (⟪G.1, F⟫_ℂ).re} ∩ {F | (⟪G.1, F⟫_ℂ).im = 0}) := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [isNonnegQ_iff_forall_inner F]
    exact ⟨fun h ⟨G, hG⟩ => h G hG, fun h G hG => h ⟨G, hG⟩⟩
  rw [heq]
  refine isClosed_iInter fun G => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.inner continuous_id))
  · exact isClosed_eq (Complex.continuous_im.comp (continuous_const.inner continuous_id)) continuous_const

/-- If a bounded operator `T` preserves `IsNonnegQ`, then so does its adjoint `T†`. -/
theorem adjoint_preserves_isNonnegQ {ι₁ ι₂ : Type*}
    (T : Lp ℂ 2 (qMeasure ι₁) →L[ℂ] Lp ℂ 2 (qMeasure ι₂))
    (hT : ∀ F, IsNonnegQ F → IsNonnegQ (T F)) :
    ∀ G, IsNonnegQ G → IsNonnegQ (ContinuousLinearMap.adjoint T G) := by
  intro G hG
  rw [isNonnegQ_iff_forall_inner]
  intro F hF
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (isNonnegQ_iff_forall_inner G).mp hG (T F) (hT F hF)

end PauliFierzUV.Foundations.Gaussian
