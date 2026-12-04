import PauliFierzUV.Foundations.Gaussian.QSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Positivity Preservation on Gaussian Q-Space

This module proves the core positivity-preserving theorems on the infinite-dimensional Gaussian
space `(QSpace ι, qMeasure ι)`:

1. **Pointwise Wick exponential formula (`wickExp_coeFn`)**: for every `z ∈ ℓ²(ι; ℂ)`,
   `(wickExp z)(q) = exp((gaussField ι z)(q) - ⟪conjLp z, z⟫ / 2)` for `qMeasure ι`-a.e. `q`,
   together with the characteristic function identity
   `∫ exp(i (gaussField ι v)(q)) d(qMeasure ι) = exp(-‖v‖² / 2)` for real `v ∈ ℓ²(ι; ℂ)`.
2. **Cameron–Martin shift (`cmShiftQ`)**: unitary Weyl shift on `Lp ℂ 2 (qMeasure ι)` satisfying
   `cmShiftQ h (wickExp z) = exp(-‖h‖² / 2 - ⟪h, z⟫) • wickExp (z + h)`, which preserves the
   positivity cone `IsNonnegQ` whenever `conjLp h = h` (`cmShiftQ_positivityPreserving`).
3. **Real isometry second quantization (`gammaQIsometry_positivityPreserving`)**: for any linear
   isometry `U : ℓ²(ι₁; ℂ) →ₗᵢ ℓ²(ι₂; ℂ)` commuting with coordinatewise conjugation, the
   Q-space representation of `Γ(U)` is the Koopman pullback `F ↦ F ∘ koopmanMap U` of a
   measure-preserving map `koopmanMap U : QSpace ι₂ → QSpace ι₁`, and hence preserves `IsNonnegQ`.
4. **Real contraction second quantization (`gammaQContraction_positivityPreserving`)**: using an
   elementary algebraic binomial series `sqrtOneSub B = ∑' n, b_n B^n` (with `(sqrtOneSub B)² = 1 - B`
   proved purely algebraically via the Cauchy-product recurrence) and Halmos dilation
   `C = V₁† W` into `ℓ²(ι₂ ⊕ ι₁; ℂ)`, the Q-space representation of `Γ(C)` preserves `IsNonnegQ`
   for every contraction `C` (`‖C‖ ≤ 1`) commuting with coordinatewise conjugation.
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Filter Topology PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. Coordinatewise Conjugation, Pointwise Wick Exponentials, and Characteristic Function -/

/-- Coordinatewise complex conjugation on `lp (fun _ : ι => ℂ) 2`. -/
def conjLp {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) : lp (fun _ : ι => ℂ) 2 :=
  ⟨fun i => starRingEnd ℂ (z i), by
    apply memℓp_gen
    have h := lp.memℓp z
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
    refine h.congr fun i => ?_
    simp⟩

@[simp]
lemma conjLp_apply {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) (i : ι) :
    (conjLp z : ι → ℂ) i = starRingEnd ℂ (z i) := rfl

@[simp]
lemma conjLp_conjLp {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) : conjLp (conjLp z) = z := by
  ext i; simp

@[simp]
lemma conjLp_add {ι : Type*} (z w : lp (fun _ : ι => ℂ) 2) :
    conjLp (z + w) = conjLp z + conjLp w := by
  ext i; simp

@[simp]
lemma conjLp_sub {ι : Type*} (z w : lp (fun _ : ι => ℂ) 2) :
    conjLp (z - w) = conjLp z - conjLp w := by
  ext i; simp

@[simp]
lemma conjLp_smul {ι : Type*} (α : ℂ) (z : lp (fun _ : ι => ℂ) 2) :
    conjLp (α • z) = starRingEnd ℂ α • conjLp z := by
  ext i; simp

@[simp]
lemma conjLp_zero {ι : Type*} : conjLp (0 : lp (fun _ : ι => ℂ) 2) = 0 := by
  ext i; simp

lemma norm_conjLp {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) : ‖conjLp z‖ = ‖z‖ := by
  have hsq : ‖conjLp z‖ ^ 2 = ‖z‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (conjLp z)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    refine tsum_congr fun i => ?_
    simp
  nlinarith [norm_nonneg (conjLp z), norm_nonneg z]

lemma continuous_conjLp (ι : Type*) : Continuous (conjLp (ι := ι)) := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [dist_eq_norm, ← conjLp_sub, norm_conjLp, ← dist_eq_norm]
  exact hw

lemma inner_conjLp_conjLp {ι : Type*} (z w : lp (fun _ : ι => ℂ) 2) :
    ⟪conjLp z, conjLp w⟫_ℂ = starRingEnd ℂ ⟪z, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change ∑' i, ⟪(conjLp z : ι → ℂ) i, (conjLp w : ι → ℂ) i⟫_ℂ =
    Complex.conjCLE (∑' i, ⟪(z : ι → ℂ) i, (w : ι → ℂ) i⟫_ℂ)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun i => ?_
  simp [RCLike.inner_apply, mul_comm]

lemma inner_conjLp_swap {ι : Type*} (z w : lp (fun _ : ι => ℂ) 2) :
    ⟪z, conjLp w⟫_ℂ = ⟪w, conjLp z⟫_ℂ := by
  rw [← inner_conj_symm z (conjLp w), ← inner_conjLp_conjLp, conjLp_conjLp]

lemma inner_real_im_zero {ι : Type*} {z w : lp (fun _ : ι => ℂ) 2}
    (hz : conjLp z = z) (hw : conjLp w = w) : (⟪z, w⟫_ℂ).im = 0 := by
  have h : starRingEnd ℂ ⟪z, w⟫_ℂ = ⟪z, w⟫_ℂ := by
    rw [← inner_conjLp_conjLp, hz, hw]
  exact Complex.conj_eq_iff_im.mp h

lemma inner_real_symm {ι : Type*} {z w : lp (fun _ : ι => ℂ) 2}
    (hz : conjLp z = z) (hw : conjLp w = w) : ⟪z, w⟫_ℂ = ⟪w, z⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_conjLp_conjLp, hz, hw]

lemma inner_conjLp_ofFinsuppLp {ι : Type*} (c : ι →₀ ℂ) :
    ⟪conjLp (ofFinsuppLp c), ofFinsuppLp c⟫_ℂ = ∑ i ∈ c.support, (c i) ^ 2 := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := c.support)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply, sq]
  · intro i hi
    have hc0 : c i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hc0]

lemma ofFinsuppLp_eq_sum_single {ι : Type*} [DecidableEq ι] (c : ι →₀ ℂ) :
    ofFinsuppLp c = ∑ i ∈ c.support, c i • lp.single 2 i (1 : ℂ) := by
  ext j
  rw [ofFinsuppLp_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases hj : j ∈ c.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [lp.single_apply, Pi.single_eq_of_ne hij.symm]
    · intro hnot; exact absurd hj hnot
  · have hc0 : c j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [hc0, eq_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : j ≠ i := fun h => hj (h ▸ hi)
    simp [lp.single_apply, Pi.single_eq_of_ne hij]

lemma gaussField_ofFinsuppLp {ι : Type*} (c : ι →₀ ℂ) :
    (gaussField ι (ofFinsuppLp c) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => ∑ i ∈ c.support, c i * (q i : ℂ) := by
  classical
  rw [ofFinsuppLp_eq_sum_single c, map_sum]
  have hterm : ∀ i ∈ c.support,
      (gaussField ι (c i • lp.single 2 i (1 : ℂ)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => c i * (q i : ℂ) := by
    intro i _
    rw [map_smul, gaussField_single]
    filter_upwards [Lp.coeFn_smul (c i) (coordLp i), coordLp_coeFn i] with q h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hsum_ae : ∀ (s : Finset ι) (f : ι → Lp ℂ 2 (qMeasure ι)) (g : ι → QSpace ι → ℂ),
      (∀ i ∈ s, (f i : QSpace ι → ℂ) =ᵐ[qMeasure ι] g i) →
      ((∑ i ∈ s, f i : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => ∑ i ∈ s, g i q := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι)] with q hq
      rw [hq]; simp
    | insert a t ha ih =>
      have hsub : ∀ i ∈ t, (f i : QSpace ι → ℂ) =ᵐ[qMeasure ι] g i :=
        fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), hfg a (Finset.mem_insert_self a t),
        ih hsub] with q h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
  exact hsum_ae c.support _ _ hterm

lemma wickExpFin_coeFn_eq_exp_gaussField {ι : Type*} (c : ι →₀ ℂ) :
    (wickExp (ofFinsuppLp c) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => Complex.exp ((gaussField ι (ofFinsuppLp c) : QSpace ι → ℂ) q -
        ⟪conjLp (ofFinsuppLp c), ofFinsuppLp c⟫_ℂ / 2) := by
  rw [wickExp_ofFinsuppLp, inner_conjLp_ofFinsuppLp]
  filter_upwards [wickExpFin_coeFn c, gaussField_ofFinsuppLp c] with q h1 h2
  rw [h1, h2, wickExpFinFun]
  simp only [wickExp1DFun]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_div]

private lemma exists_seq_ofFinsuppLp_tendsto {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) :
    ∃ c : ℕ → (ι →₀ ℂ), Tendsto (fun n => ofFinsuppLp (c n)) atTop (𝓝 z) := by
  have hcl : z ∈ closure (Set.range (ofFinsuppLp (ι := ι))) := dense_range_ofFinsuppLp ι z
  have hchoose : ∀ n : ℕ, ∃ c : ι →₀ ℂ, dist z (ofFinsuppLp c) < (1 : ℝ) / (n + 1 : ℝ) := by
    intro n
    obtain ⟨w, ⟨c, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hcl (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨c, hw⟩
  choose c hc using hchoose
  refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm]
  calc dist z (ofFinsuppLp (c n)) < 1 / (n + 1 : ℝ) := hc n
    _ ≤ 1 / (N + 1 : ℝ) := by gcongr
    _ < ε := hN

private lemma exists_seq_ofFinsuppLp_real_tendsto {ι : Type*} {z : lp (fun _ : ι => ℂ) 2}
    (hz : conjLp z = z) :
    ∃ c : ℕ → (ι →₀ ℂ), (∀ n, conjLp (ofFinsuppLp (c n)) = ofFinsuppLp (c n)) ∧
      Tendsto (fun n => ofFinsuppLp (c n)) atTop (𝓝 z) := by
  obtain ⟨d, hd⟩ := exists_seq_ofFinsuppLp_tendsto z
  let c : ℕ → (ι →₀ ℂ) := fun n =>
    (d n).mapRange (fun w => ((w.re : ℝ) : ℂ)) (by simp)
  have hc_real : ∀ n, conjLp (ofFinsuppLp (c n)) = ofFinsuppLp (c n) := fun n => by
    ext i; simp [c]
  have hc_eq : ∀ n, ofFinsuppLp (c n) = ((1 / 2 : ℂ) • (ofFinsuppLp (d n) + conjLp (ofFinsuppLp (d n)))) := by
    intro n; ext i
    simp only [ofFinsuppLp_apply, lp.coeFn_smul, lp.coeFn_add, conjLp_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, c, Finsupp.mapRange_apply]
    rw [Complex.add_conj]
    push_cast
    ring
  refine ⟨c, hc_real, ?_⟩
  simp_rw [hc_eq]
  have h1 : Tendsto (fun n => conjLp (ofFinsuppLp (d n))) atTop (𝓝 (conjLp z)) :=
    (continuous_conjLp ι).continuousAt.tendsto.comp hd
  have h2 := (hd.add h1).const_smul (1 / 2 : ℂ)
  rw [hz] at h2
  have hz_eq : (1 / 2 : ℂ) • (z + z) = z := by
    ext i
    rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rwa [hz_eq] at h2

/-- Pointwise formula for general `ℓ²` Wick exponentials:
`(wickExp z)(q) = exp((gaussField ι z)(q) - ⟪conjLp z, z⟫ / 2)` for a.e. `q`. -/
theorem wickExp_coeFn {ι : Type*} (z : lp (fun _ : ι => ℂ) 2) :
    (wickExp z : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => Complex.exp ((gaussField ι z : QSpace ι → ℂ) q - ⟪conjLp z, z⟫_ℂ / 2) := by
  obtain ⟨c, hc⟩ := exists_seq_ofFinsuppLp_tendsto z
  have hw_tend : Tendsto (fun n => wickExp (ofFinsuppLp (c n))) atTop (𝓝 (wickExp z)) :=
    (continuous_wickExp ι).continuousAt.tendsto.comp hc
  have hg_tend : Tendsto (fun n => gaussField ι (ofFinsuppLp (c n))) atTop (𝓝 (gaussField ι z)) :=
    (gaussField ι).continuous.continuousAt.tendsto.comp hc
  have htm_w := tendstoInMeasure_of_tendsto_Lp hw_tend
  obtain ⟨ns₁, hns₁_mono, hae_w₁⟩ := htm_w.exists_seq_tendsto_ae
  have hg_tend₁ : Tendsto (fun k => gaussField ι (ofFinsuppLp (c (ns₁ k)))) atTop (𝓝 (gaussField ι z)) :=
    hg_tend.comp hns₁_mono.tendsto_atTop
  have htm_g := tendstoInMeasure_of_tendsto_Lp hg_tend₁
  obtain ⟨ns₂, hns₂_mono, hae_g⟩ := htm_g.exists_seq_tendsto_ae
  have hae_w : ∀ᵐ q ∂qMeasure ι,
      Tendsto (fun k => (wickExp (ofFinsuppLp (c (ns₁ (ns₂ k)))) : QSpace ι → ℂ) q) atTop
        (𝓝 ((wickExp z : QSpace ι → ℂ) q)) := by
    filter_upwards [hae_w₁] with q hq
    exact hq.comp hns₂_mono.tendsto_atTop
  have hae_eq : ∀ᵐ q ∂qMeasure ι, ∀ k : ℕ,
      (wickExp (ofFinsuppLp (c (ns₁ (ns₂ k)))) : QSpace ι → ℂ) q =
        Complex.exp ((gaussField ι (ofFinsuppLp (c (ns₁ (ns₂ k)))) : QSpace ι → ℂ) q -
          ⟪conjLp (ofFinsuppLp (c (ns₁ (ns₂ k)))), ofFinsuppLp (c (ns₁ (ns₂ k)))⟫_ℂ / 2) :=
    ae_all_iff.mpr fun k => wickExpFin_coeFn_eq_exp_gaussField (c (ns₁ (ns₂ k)))
  have hinner_tend : Tendsto
      (fun k => ⟪conjLp (ofFinsuppLp (c (ns₁ (ns₂ k)))), ofFinsuppLp (c (ns₁ (ns₂ k)))⟫_ℂ / 2)
      atTop (𝓝 (⟪conjLp z, z⟫_ℂ / 2)) := by
    have hcomp := hc.comp (hns₁_mono.comp hns₂_mono).tendsto_atTop
    exact ((((continuous_conjLp ι).continuousAt.tendsto.comp hcomp).inner hcomp).div_const 2)
  filter_upwards [hae_w, hae_g, hae_eq] with q hqw hqg hqeq
  have hlim_rhs : Tendsto
      (fun k => Complex.exp ((gaussField ι (ofFinsuppLp (c (ns₁ (ns₂ k)))) : QSpace ι → ℂ) q -
        ⟪conjLp (ofFinsuppLp (c (ns₁ (ns₂ k)))), ofFinsuppLp (c (ns₁ (ns₂ k)))⟫_ℂ / 2))
      atTop (𝓝 (Complex.exp ((gaussField ι z : QSpace ι → ℂ) q - ⟪conjLp z, z⟫_ℂ / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hqg.sub hinner_tend)
  have hlim_lhs : Tendsto
      (fun k => Complex.exp ((gaussField ι (ofFinsuppLp (c (ns₁ (ns₂ k)))) : QSpace ι → ℂ) q -
        ⟪conjLp (ofFinsuppLp (c (ns₁ (ns₂ k)))), ofFinsuppLp (c (ns₁ (ns₂ k)))⟫_ℂ / 2))
      atTop (𝓝 ((wickExp z : QSpace ι → ℂ) q)) := by
    simpa only [← hqeq] using hqw
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- If `z ∈ ℓ²(ι; ℂ)` is real (`conjLp z = z`), then `(gaussField ι z)(q)` is real-valued a.e. -/
lemma gaussField_real_im_zero {ι : Type*} {z : lp (fun _ : ι => ℂ) 2} (hz : conjLp z = z) :
    ∀ᵐ q ∂qMeasure ι, ((gaussField ι z : QSpace ι → ℂ) q).im = 0 := by
  obtain ⟨c, hc_real, hc_tend⟩ := exists_seq_ofFinsuppLp_real_tendsto hz
  have hg_tend : Tendsto (fun n => gaussField ι (ofFinsuppLp (c n))) atTop (𝓝 (gaussField ι z)) :=
    (gaussField ι).continuous.continuousAt.tendsto.comp hc_tend
  obtain ⟨ns, _, hae_g⟩ := (tendstoInMeasure_of_tendsto_Lp hg_tend).exists_seq_tendsto_ae
  have hae_im : ∀ᵐ q ∂qMeasure ι, ∀ k : ℕ,
      ((gaussField ι (ofFinsuppLp (c (ns k))) : QSpace ι → ℂ) q).im = 0 := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [gaussField_ofFinsuppLp (c (ns k))] with q hq
    rw [hq, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have him : (c (ns k) i).im = 0 := by
      have hconj : starRingEnd ℂ (c (ns k) i) = c (ns k) i :=
        congrArg (fun u : lp (fun _ : ι => ℂ) 2 => u i) (hc_real (ns k))
      exact Complex.conj_eq_iff_im.mp hconj
    simp [him]
  filter_upwards [hae_g, hae_im] with q hqg hqim
  have h1 : Tendsto (fun k => ((gaussField ι (ofFinsuppLp (c (ns k))) : QSpace ι → ℂ) q).im)
      atTop (𝓝 (((gaussField ι z : QSpace ι → ℂ) q).im)) :=
    Complex.continuous_im.continuousAt.tendsto.comp hqg
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  simp_rw [hqim] at h1
  exact tendsto_nhds_unique h1 h0

/-- Characteristic function of the Gaussian field `gaussField ι v` for any real `v ∈ ℓ²(ι; ℂ)`:
`∫ exp(i (gaussField ι v)(q)) d(qMeasure ι) = exp(-‖v‖² / 2)`. -/
theorem integral_cexp_I_mul_gaussField {ι : Type*} {v : lp (fun _ : ι => ℂ) 2}
    (hv : conjLp v = v) :
    ∫ q : QSpace ι, Complex.exp (Complex.I * (gaussField ι v : QSpace ι → ℂ) q) ∂qMeasure ι =
      Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ)) := by
  have hinner : ⟪wickExp (0 : lp (fun _ : ι => ℂ) 2), wickExp (Complex.I • v)⟫_ℂ = 1 := by
    rw [inner_wickExp, inner_zero_left, Complex.exp_zero]
  have hvv : ⟪conjLp (Complex.I • v), Complex.I • v⟫_ℂ = -((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [conjLp_smul, Complex.conj_I, hv, inner_smul_left, inner_smul_right]
    have hnorm : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hnorm, map_neg, Complex.conj_I, neg_neg]
    calc Complex.I * (Complex.I * ((‖v‖ ^ 2 : ℝ) : ℂ))
        = (Complex.I * Complex.I) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = -((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [L2.inner_def] at hinner
  have hcongr : (fun q : QSpace ι =>
      ⟪(wickExp (0 : lp (fun _ : ι => ℂ) 2) : QSpace ι → ℂ) q,
        (wickExp (Complex.I • v) : QSpace ι → ℂ) q⟫_ℂ) =ᵐ[qMeasure ι]
      fun q => Complex.exp ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (gaussField ι v : QSpace ι → ℂ) q) := by
    have h0 : (wickExp (0 : lp (fun _ : ι => ℂ) 2) : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun _ => 1 := by
      rw [wickExp_zero]
      filter_upwards [wickExpFin_coeFn (0 : ι →₀ ℂ)] with q hq
      simp [hq, wickExpFinFun]
    have hsm : (gaussField ι (Complex.I • v) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
        fun q => Complex.I * (gaussField ι v : QSpace ι → ℂ) q := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul Complex.I (gaussField ι v)] with q hq
      rw [hq, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h0, wickExp_coeFn (Complex.I • v), hsm] with q hq0 hqw hqsm
    rw [hq0, hqw, hqsm, hvv, RCLike.inner_apply, map_one, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae hcongr, integral_const_mul] at hinner
  have hexp_ne : Complex.exp ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  calc ∫ q : QSpace ι, Complex.exp (Complex.I * (gaussField ι v : QSpace ι → ℂ) q) ∂qMeasure ι
      = (Complex.exp ((‖v‖ ^ 2 / 2 : ℝ) : ℂ))⁻¹ *
          (Complex.exp ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) *
            ∫ q : QSpace ι, Complex.exp (Complex.I * (gaussField ι v : QSpace ι → ℂ) q) ∂qMeasure ι) := by
        rw [inv_mul_cancel_left₀ hexp_ne]
    _ = (Complex.exp ((‖v‖ ^ 2 / 2 : ℝ) : ℂ))⁻¹ * 1 := by rw [hinner]
    _ = Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ)) := by
        rw [mul_one, ← Complex.exp_neg]

/-! ### 2. Cameron–Martin Shift `cmShiftQ` and Positivity Preservation -/

/-- Unitary Cameron–Martin / Weyl shift operator `cmShiftQ h` on `Lp ℂ 2 (qMeasure ι)`
defined on Wick exponentials by
`cmShiftQ h (wickExp z) = exp(-‖h‖² / 2 - ⟪h, z⟫) • wickExp (z + h)`. -/
def cmShiftQ {ι : Type*} (h : lp (fun _ : ι => ℂ) 2) :
    Lp ℂ 2 (qMeasure ι) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) := by
  let w : lp (fun _ : ι => ℂ) 2 → Lp ℂ 2 (qMeasure ι) := fun z =>
    Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪h, z⟫_ℂ) • wickExp (z + h)
  have hdense_w : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤ := by
    have hle : Submodule.span ℂ (Set.range (wickExp (ι := ι))) ≤
        Submodule.span ℂ (Set.range w) := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      have hu : wickExp u =
          Complex.exp (((‖h‖ ^ 2 / 2 : ℝ) : ℂ) + ⟪h, u - h⟫_ℂ) • w (u - h) := by
        dsimp only [w]
        rw [smul_smul, ← Complex.exp_add, sub_add_cancel]
        have hzero : (((‖h‖ ^ 2 / 2 : ℝ) : ℂ) + ⟪h, u - h⟫_ℂ) +
            (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪h, u - h⟫_ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero, one_smul]
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u - h, rfl⟩)
    exact eq_top_iff.mpr <| (dense_span_wickExp ι).symm.le.trans (Submodule.topologicalClosure_mono hle)
  refine unitaryOfInner (wickExp (ι := ι)) w (dense_span_wickExp ι) hdense_w ?_
  intro z₁ z₂
  dsimp only [w]
  rw [inner_smul_left, inner_smul_right, inner_wickExp, inner_wickExp,
    ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hhh : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [inner_add_left, inner_add_right, inner_add_right, hhh]
  simp only [map_sub, map_neg, Complex.conj_ofReal, inner_conj_symm]
  push_cast
  ring

@[simp]
theorem cmShiftQ_wickExp {ι : Type*} (h z : lp (fun _ : ι => ℂ) 2) :
    cmShiftQ h (wickExp z) =
      Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪h, z⟫_ℂ) • wickExp (z + h) :=
  unitaryOfInner_apply _ _ _ _ _ z

lemma cmShiftQ_zero {ι : Type*} (F : Lp ℂ 2 (qMeasure ι)) :
    cmShiftQ (0 : lp (fun _ : ι => ℂ) 2) F = F := by
  have hcl : IsClosed {G : Lp ℂ 2 (qMeasure ι) | cmShiftQ 0 G = G} :=
    isClosed_eq (cmShiftQ 0).continuous continuous_id
  have hspan : (Submodule.span ℂ (Set.range (wickExp (ι := ι))) : Set (Lp ℂ 2 (qMeasure ι))) ⊆
      {G | cmShiftQ 0 G = G} := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, rfl⟩
      simp [cmShiftQ_wickExp]
    | zero => simp
    | add x y _ _ hx hy => simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
    | smul α x _ hx => simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
  have hmem : F ∈ closure (Submodule.span ℂ (Set.range (wickExp (ι := ι))) : Set _) := by
    change F ∈ (Submodule.span ℂ (Set.range (wickExp (ι := ι)))).topologicalClosure
    rw [dense_span_wickExp ι]; trivial
  exact hcl.closure_subset_iff.mpr hspan hmem

/-- Group law of `cmShiftQ` on real sequences `conjLp h₁ = h₁`, `conjLp h₂ = h₂`. -/
lemma cmShiftQ_add_real {ι : Type*} {h₁ h₂ : lp (fun _ : ι => ℂ) 2}
    (hh₁ : conjLp h₁ = h₁) (hh₂ : conjLp h₂ = h₂) (F : Lp ℂ 2 (qMeasure ι)) :
    cmShiftQ (h₁ + h₂) F = cmShiftQ h₁ (cmShiftQ h₂ F) := by
  have hcl : IsClosed {G : Lp ℂ 2 (qMeasure ι) | cmShiftQ (h₁ + h₂) G = cmShiftQ h₁ (cmShiftQ h₂ G)} :=
    isClosed_eq (cmShiftQ (h₁ + h₂)).continuous ((cmShiftQ h₁).continuous.comp (cmShiftQ h₂).continuous)
  have hspan : (Submodule.span ℂ (Set.range (wickExp (ι := ι))) : Set (Lp ℂ 2 (qMeasure ι))) ⊆
      {G | cmShiftQ (h₁ + h₂) G = cmShiftQ h₁ (cmShiftQ h₂ G)} := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, rfl⟩
      change cmShiftQ (h₁ + h₂) (wickExp z) = cmShiftQ h₁ (cmShiftQ h₂ (wickExp z))
      rw [cmShiftQ_wickExp, cmShiftQ_wickExp, map_smul, cmShiftQ_wickExp, smul_smul, ← Complex.exp_add]
      have hnorm : ((‖h₁ + h₂‖ ^ 2 : ℝ) : ℂ) =
          ((‖h₁‖ ^ 2 : ℝ) : ℂ) + ((‖h₂‖ ^ 2 : ℝ) : ℂ) + 2 * ⟪h₁, h₂⟫_ℂ := by
        have h12 : ⟪h₁ + h₂, h₁ + h₂⟫_ℂ = ((‖h₁ + h₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        have h1 : ⟪h₁, h₁⟫_ℂ = ((‖h₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        have h2 : ⟪h₂, h₂⟫_ℂ = ((‖h₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [← h12, inner_add_left, inner_add_right, inner_add_right, h1, h2, inner_real_symm hh₂ hh₁]
        ring
      have harg : z + (h₁ + h₂) = z + h₂ + h₁ := by abel
      rw [harg]
      congr 2
      rw [inner_add_left, inner_add_right]
      push_cast at hnorm ⊢
      rw [hnorm]
      ring
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
    | smul α x _ hx =>
      simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
  have hmem : F ∈ closure (Submodule.span ℂ (Set.range (wickExp (ι := ι))) : Set _) := by
    change F ∈ (Submodule.span ℂ (Set.range (wickExp (ι := ι)))).topologicalClosure
    rw [dense_span_wickExp ι]; trivial
  exact hcl.closure_subset_iff.mpr hspan hmem

/-- Strong continuity of `h ↦ cmShiftQ h F` for every `F ∈ Lp ℂ 2 (qMeasure ι)`. -/
theorem continuous_cmShiftQ_apply {ι : Type*} (F : Lp ℂ 2 (qMeasure ι)) :
    Continuous (fun h : lp (fun _ : ι => ℂ) 2 => cmShiftQ h F) := by
  have hspan_cont : ∀ G ∈ Submodule.span ℂ (Set.range (wickExp (ι := ι))),
      Continuous (fun h : lp (fun _ : ι => ℂ) 2 => cmShiftQ h G) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, rfl⟩
      simp_rw [cmShiftQ_wickExp]
      have hsc : Continuous (fun h : lp (fun _ : ι => ℂ) 2 =>
          Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪h, z⟫_ℂ)) := by
        refine Complex.continuous_exp.comp ?_
        exact (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).div_const 2)).neg.sub
          (continuous_id.inner continuous_const)
      exact hsc.smul ((continuous_wickExp ι).comp (continuous_const.add continuous_id))
    | zero => simpa using continuous_const
    | add x y _ _ hx hy =>
      simp_rw [map_add]
      exact hx.add hy
    | smul α x _ hx =>
      simp_rw [map_smul]
      exact (continuous_const : Continuous (fun _ : lp (fun _ : ι => ℂ) 2 => α)).smul hx
  rw [continuous_iff_continuousAt]
  intro h₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hF_cl : F ∈ closure (Submodule.span ℂ (Set.range (wickExp (ι := ι))) : Set _) := by
    change F ∈ (Submodule.span ℂ (Set.range (wickExp (ι := ι)))).topologicalClosure
    rw [dense_span_wickExp ι]; trivial
  obtain ⟨G, hG_mem, hG_dist⟩ := Metric.mem_closure_iff.mp hF_cl (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hG_cont⟩ := Metric.continuousAt_iff.mp
    ((hspan_cont G hG_mem).continuousAt (x := h₀)) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have h1 : dist (cmShiftQ h F) (cmShiftQ h G) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (cmShiftQ h).norm_map, ← dist_eq_norm]
    exact hG_dist
  have h2 : dist (cmShiftQ h G) (cmShiftQ h₀ G) < ε / 3 := hG_cont hh
  have h3 : dist (cmShiftQ h₀ G) (cmShiftQ h₀ F) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub, (cmShiftQ h₀).norm_map, ← dist_eq_norm]
    exact hG_dist
  calc dist (cmShiftQ h F) (cmShiftQ h₀ F)
      ≤ dist (cmShiftQ h F) (cmShiftQ h G) + dist (cmShiftQ h G) (cmShiftQ h₀ F) := dist_triangle _ _ _
    _ ≤ dist (cmShiftQ h F) (cmShiftQ h G) +
        (dist (cmShiftQ h G) (cmShiftQ h₀ G) + dist (cmShiftQ h₀ G) (cmShiftQ h₀ F)) := by
      gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Measurable single-coordinate splitting `QSpace ι ≃ᵐ ℝ × QSpace {j : ι // j ≠ a}`. -/
def splitCoordEquiv {ι : Type*} [DecidableEq ι] (a : ι) :
    QSpace ι ≃ᵐ ℝ × QSpace {j : ι // j ≠ a} where
  toFun q := (q a, fun j => q j.1)
  invFun p i := if h : i = a then p.1 else p.2 ⟨i, h⟩
  left_inv q := by
    ext i
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]
  measurable_toFun :=
    (measurable_pi_apply a).prodMk (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun i => by
    change Measurable (fun p : ℝ × QSpace {j : ι // j ≠ a} =>
      if h : i = a then p.1 else p.2 ⟨i, h⟩)
    by_cases h : i = a
    · have heq : (fun p : ℝ × QSpace {j : ι // j ≠ a} =>
          if h' : i = a then p.1 else p.2 ⟨i, h'⟩) = Prod.fst :=
        funext fun p => by simp [h]
      rw [heq]; exact measurable_fst
    · have heq : (fun p : ℝ × QSpace {j : ι // j ≠ a} =>
          if h' : i = a then p.1 else p.2 ⟨i, h'⟩) =
          (Function.eval ⟨i, h⟩) ∘ Prod.snd :=
        funext fun p => by simp [h]
      rw [heq]; exact (measurable_pi_apply _).comp measurable_snd

/-- `splitCoordEquiv a` pushes `qMeasure ι` forward to `stdGauss1D.prod (qMeasure {j // j ≠ a})`. -/
lemma measurePreserving_splitCoordEquiv {ι : Type*} [DecidableEq ι] (a : ι) :
    MeasurePreserving (splitCoordEquiv a) (qMeasure ι)
      (stdGauss1D.prod (qMeasure {j : ι // j ≠ a})) := by
  have hsymm : MeasurePreserving (splitCoordEquiv a).symm
      (stdGauss1D.prod (qMeasure {j : ι // j ≠ a})) (qMeasure ι) := by
    refine ⟨(splitCoordEquiv a).symm.measurable, ?_⟩
    dsimp only [qMeasure]
    refine Measure.eq_infinitePi (fun _ : ι => stdGauss1D) fun s t ht => ?_
    rw [Measure.map_apply (splitCoordEquiv a).symm.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    let s' : Finset {j : ι // j ≠ a} :=
      (s.erase a).attach.map
        ⟨fun (x : {u // u ∈ s.erase a}) => (⟨x.1, (Finset.mem_erase.mp x.2).1⟩ : {j : ι // j ≠ a}),
        fun _ _ h => Subtype.ext (congrArg (fun u : {j : ι // j ≠ a} => u.1) h)⟩
    have hs'_mem : ∀ j : {j : ι // j ≠ a}, j ∈ s' ↔ j.1 ∈ s := fun j => by
      simp only [s', Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨x, hx⟩, hEq⟩
        have hxj : x = j.1 := congrArg Subtype.val hEq
        exact hxj ▸ (Finset.mem_erase.mp hx).2
      · intro hjs
        exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨j.2, hjs⟩⟩, rfl⟩
    let A : Set ℝ := if a ∈ s then t a else Set.univ
    let B : Set (QSpace {j : ι // j ≠ a}) := (s' : Set {j : ι // j ≠ a}).pi (fun j => t j.1)
    have hpre : (splitCoordEquiv a).symm ⁻¹' ((s : Set ι).pi t) = A ×ˢ B := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B,
        splitCoordEquiv]
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · by_cases ha : a ∈ s
          · simpa [ha] using h a ha
          · simp [ha]
        · have hjs : j.1 ∈ s := (hs'_mem j).mp hj
          simpa [j.2] using h j.1 hjs
      · rintro ⟨hx, hy⟩ i hi
        by_cases hia : i = a
        · subst hia; simpa [hi] using hx
        · have hj : (⟨i, hia⟩ : {j : ι // j ≠ a}) ∈ s' := (hs'_mem ⟨i, hia⟩).mpr hi
          simpa [hia] using hy ⟨i, hia⟩ hj
    rw [hpre, Measure.prod_prod]
    have hB_meas : qMeasure {j : ι // j ≠ a} B = ∏ j ∈ s', stdGauss1D (t j.1) := by
      dsimp only [qMeasure, B]
      rw [Measure.infinitePi_pi _ fun j _ => ht j.1]
    change stdGauss1D A * qMeasure {j : ι // j ≠ a} B = ∏ i ∈ s, stdGauss1D (t i)
    rw [hB_meas]
    have hprod_s' : ∏ j ∈ s', stdGauss1D (t j.1) = ∏ i ∈ s.erase a, stdGauss1D (t i) := by
      refine Finset.prod_bij (fun j _ => j.1)
        (fun j hj => Finset.mem_erase.mpr ⟨j.2, (hs'_mem j).mp hj⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩,
          (hs'_mem ⟨i, (Finset.mem_erase.mp hi).1⟩).mpr (Finset.mem_erase.mp hi).2, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_s']
    by_cases ha : a ∈ s
    · simp only [A, ha, ↓reduceIte]
      exact Finset.mul_prod_erase s (fun i => stdGauss1D (t i)) ha
    · simp only [A, ha, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem ha]
  exact hsymm.symm

/-- Single-coordinate shift `q ↦ update q a (q a - 2 t)`. -/
private def qShiftCoord {ι : Type*} [DecidableEq ι] (a : ι) (t : ℝ) (q : QSpace ι) : QSpace ι :=
  Function.update q a (q a - 2 * t)

private lemma quasiMeasurePreserving_sub_right_stdGauss1D (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ => x - c) stdGauss1D stdGauss1D := by
  refine ⟨measurable_id.sub_const c, ?_⟩
  have h1 : stdGauss1D.map (fun x : ℝ => x - c) ≪ volume.map (fun x : ℝ => x - c) :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).map (measurable_id.sub_const c)
  have h2 : volume.map (fun x : ℝ => x - c) = volume :=
    (measurePreserving_sub_right volume c).map_eq
  rw [h2] at h1
  exact h1.trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)

private lemma quasiMeasurePreserving_qShiftCoord {ι : Type*} [DecidableEq ι] (a : ι) (t : ℝ) :
    QuasiMeasurePreserving (qShiftCoord a t) (qMeasure ι) (qMeasure ι) := by
  have hcomp : qShiftCoord a t =
      (splitCoordEquiv a).symm ∘ Prod.map (fun x : ℝ => x - 2 * t) id ∘ splitCoordEquiv a := by
    ext q i
    by_cases h : i = a
    · subst h; simp [qShiftCoord, splitCoordEquiv]
    · simp [qShiftCoord, splitCoordEquiv, h]
  rw [hcomp]
  have h1 := (measurePreserving_splitCoordEquiv a).quasiMeasurePreserving
  have h2 : QuasiMeasurePreserving (Prod.map (fun x : ℝ => x - 2 * t) (id : QSpace {j : ι // j ≠ a} → _))
      (stdGauss1D.prod (qMeasure {j : ι // j ≠ a}))
      (stdGauss1D.prod (qMeasure {j : ι // j ≠ a})) :=
    (quasiMeasurePreserving_sub_right_stdGauss1D (2 * t)).prodMap
      (QuasiMeasurePreserving.id (qMeasure {j : ι // j ≠ a}))
  have h3 := (measurePreserving_splitCoordEquiv a).symm.quasiMeasurePreserving
  exact h3.comp (h2.comp h1)

/-- Single-coordinate Cameron–Martin shift preserves `IsNonnegQ`. -/
private lemma cmShiftQ_single_real_positivityPreserving {ι : Type*} [DecidableEq ι]
    (a : ι) (t : ℝ) (F : Lp ℂ 2 (qMeasure ι)) (hF : IsNonnegQ F) :
    IsNonnegQ (cmShiftQ (lp.single 2 a (t : ℂ)) F) := by
  -- Construct the explicit single-coordinate shift isometry on `Lp ℂ 2 (qMeasure ι)`
  let shiftFun (G : QSpace ι → ℂ) (q : QSpace ι) : ℂ :=
    Complex.exp ((t * q a - t ^ 2 : ℝ) : ℂ) * G (qShiftCoord a t q)
  have hshift_eLpNorm : ∀ (G : QSpace ι → ℂ), AEStronglyMeasurable G (qMeasure ι) →
      eLpNorm (shiftFun G) 2 (qMeasure ι) = eLpNorm G 2 (qMeasure ι) := by
    intro G hG
    have hshift_aesm : AEStronglyMeasurable (shiftFun G) (qMeasure ι) := by
      have hexp : Measurable (fun q : QSpace ι => Complex.exp ((t * q a - t ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_exp.measurable.comp
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (measurable_pi_apply a)).sub measurable_const))
      exact hexp.aestronglyMeasurable.mul
        (hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_qShiftCoord a t))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hshift_aesm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    let e := splitCoordEquiv a
    let ν := stdGauss1D.prod (qMeasure {j : ι // j ≠ a})
    have hmp := measurePreserving_splitCoordEquiv a
    let G' : ℝ × QSpace {j : ι // j ≠ a} → ℂ := fun p => G (e.symm p)
    have hG'_aesm : AEStronglyMeasurable G' ν :=
      hG.comp_measurePreserving hmp.symm
    have hL : ∫⁻ q, ‖shiftFun G q‖ₑ ^ (2 : ℝ) ∂qMeasure ι =
        ∫⁻ p, ‖cmShift1DFun t (fun x => G' (x, p.2)) p.1‖ₑ ^ (2 : ℝ) ∂ν := by
      dsimp only [ν]
      rw [← hmp.map_eq, lintegral_map_equiv _ e]
      refine lintegral_congr fun q => ?_
      have harg : qShiftCoord a t q = e.symm (q a - 2 * t, (e q).2) := by
        ext i
        by_cases h : i = a
        · subst h; simp [qShiftCoord, e, splitCoordEquiv]
        · simp [qShiftCoord, e, splitCoordEquiv, h]
      simp only [shiftFun, cmShift1DFun, G', e, splitCoordEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, harg]
    have hR : ∫⁻ q, ‖G q‖ₑ ^ (2 : ℝ) ∂qMeasure ι =
        ∫⁻ p, ‖G' p‖ₑ ^ (2 : ℝ) ∂ν := by
      dsimp only [ν]
      rw [← hmp.map_eq, lintegral_map_equiv _ e]
      refine lintegral_congr fun q => ?_
      simp [G']
    rw [hL, hR]
    have hmeasL : AEMeasurable
        (fun p : ℝ × QSpace {j : ι // j ≠ a} => ‖cmShift1DFun t (fun x => G' (x, p.2)) p.1‖ₑ ^ (2 : ℝ))
        ν := by
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × QSpace {j : ι // j ≠ a} => cmShift1DFun t (fun x => G' (x, p.2)) p.1) ν := by
        have hcomp : AEStronglyMeasurable (fun p : ℝ × QSpace {j : ι // j ≠ a} => G' (p.1 - 2 * t, p.2)) ν :=
          hG'_aesm.comp_quasiMeasurePreserving
            ((quasiMeasurePreserving_sub_right_stdGauss1D (2 * t)).prodMap
              (QuasiMeasurePreserving.id (qMeasure {j : ι // j ≠ a})))
        exact (Complex.continuous_exp.measurable.comp
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul measurable_fst).sub measurable_const))).aestronglyMeasurable.mul hcomp
      exact h1.enorm.pow_const (2 : ℝ)
    have hmeasR : AEMeasurable
        (fun p : ℝ × QSpace {j : ι // j ≠ a} => ‖G' p‖ₑ ^ (2 : ℝ)) ν :=
      hG'_aesm.enorm.pow_const (2 : ℝ)
    rw [lintegral_prod_symm _ hmeasL, lintegral_prod_symm _ hmeasR]
    refine lintegral_congr fun q' => ?_
    -- 1D Cameron–Martin lintegral invariance (holds without slice measurability!)
    simp only [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable
        volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable
        volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have hpoint : ∀ x : ℝ,
        (gaussianPDF 0 1 * fun y => ‖cmShift1DFun t (fun u => G' (u, q')) y‖ₑ ^ (2 : ℝ)) x =
        (gaussianPDF 0 1 * fun y => ‖G' (y, q')‖ₑ ^ (2 : ℝ)) (x - 2 * t) := by
      intro x
      simp only [Pi.mul_apply, cmShift1DFun, enorm_mul]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
      congr 1
      rw [gaussianPDF, gaussianPDF, stdGauss1D_pdf, stdGauss1D_pdf]
      have hexp_norm : ‖Complex.exp ((t * x - t ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (Real.exp (2 * t * x - 2 * t ^ 2)) := by
        rw [← Complex.ofReal_exp, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.exp_mul]
        congr 2; ring
      rw [hexp_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hpoint]
    exact lintegral_sub_right_eq_self (gaussianPDF 0 1 * fun y => ‖G' (y, q')‖ₑ ^ (2 : ℝ)) (2 * t)
  have hshift_memLp : ∀ (G : Lp ℂ 2 (qMeasure ι)), MemLp (shiftFun G) 2 (qMeasure ι) := fun G => by
    rw [MemLp, hshift_eLpNorm G (Lp.aestronglyMeasurable G)]
    exact Lp.memLp G
  let T : Lp ℂ 2 (qMeasure ι) →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) :=
    { toFun := fun G => (hshift_memLp G).toLp (shiftFun G)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        have hae : (fun q => ((G₁ + G₂ : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) (qShiftCoord a t q)) =ᵐ[qMeasure ι]
            fun q => (G₁ : QSpace ι → ℂ) (qShiftCoord a t q) + (G₂ : QSpace ι → ℂ) (qShiftCoord a t q) :=
          (quasiMeasurePreserving_qShiftCoord a t).ae (Lp.coeFn_add G₁ G₂)
        filter_upwards [MemLp.coeFn_toLp (hshift_memLp (G₁ + G₂)),
          Lp.coeFn_add ((hshift_memLp G₁).toLp (shiftFun G₁)) ((hshift_memLp G₂).toLp (shiftFun G₂)),
          MemLp.coeFn_toLp (hshift_memLp G₁), MemLp.coeFn_toLp (hshift_memLp G₂), hae] with q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        dsimp only [shiftFun]
        rw [h5, mul_add]
      map_smul' := fun α G => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have hae : (fun q => ((α • G : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) (qShiftCoord a t q)) =ᵐ[qMeasure ι]
            fun q => α * (G : QSpace ι → ℂ) (qShiftCoord a t q) :=
          (quasiMeasurePreserving_qShiftCoord a t).ae (Lp.coeFn_smul α G)
        filter_upwards [MemLp.coeFn_toLp (hshift_memLp (α • G)),
          Lp.coeFn_smul α ((hshift_memLp G).toLp (shiftFun G)),
          MemLp.coeFn_toLp (hshift_memLp G), hae] with q h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        dsimp only [shiftFun]
        rw [h4]; ring
      norm_map' := fun G => by
        change ‖(hshift_memLp G).toLp (shiftFun G)‖ = ‖G‖
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hshift_memLp G)),
          hshift_eLpNorm G (Lp.aestronglyMeasurable G)] }
  have hT_coe : ∀ G, (T G : QSpace ι → ℂ) =ᵐ[qMeasure ι] shiftFun G :=
    fun G => MemLp.coeFn_toLp (hshift_memLp G)
  -- Identify `T = cmShiftQ (lp.single 2 a t)` on the dense span of `wickExpFin c`
  have hTeq : T F = cmShiftQ (lp.single 2 a (t : ℂ)) F := by
    have hcl : IsClosed {G : Lp ℂ 2 (qMeasure ι) | T G = cmShiftQ (lp.single 2 a (t : ℂ)) G} :=
      isClosed_eq T.continuous (cmShiftQ _).continuous
    have hspan : (Submodule.span ℂ (Set.range (wickExpFin (ι := ι))) : Set (Lp ℂ 2 (qMeasure ι))) ⊆
        {G | T G = cmShiftQ (lp.single 2 a (t : ℂ)) G} := by
      intro G hG
      induction hG using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨c, rfl⟩
        change T (wickExpFin c) = cmShiftQ (lp.single 2 a (t : ℂ)) (wickExpFin c)
        conv_rhs => rw [← wickExp_ofFinsuppLp c]
        rw [cmShiftQ_wickExp]
        let c' : ι →₀ ℂ := c + Finsupp.single a (t : ℂ)
        have hc' : ofFinsuppLp c + lp.single 2 a (t : ℂ) = ofFinsuppLp c' := by
          ext i
          by_cases h : i = a
          · subst h; simp [c']
          · simp [c', lp.single_apply, Ne.symm h]
        have hnorm_s : ‖lp.single (E := fun _ : ι => ℂ) 2 a (t : ℂ)‖ = |t| := by
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; simp
        have hinner_s : ⟪lp.single (E := fun _ : ι => ℂ) 2 a (t : ℂ), ofFinsuppLp c⟫_ℂ = (t : ℂ) * c a := by
          rw [lp.inner_eq_tsum, tsum_eq_single a]
          · simp [RCLike.inner_apply, mul_comm]
          · intro j hj; simp [lp.single_apply, Pi.single_eq_of_ne hj]
        rw [hc', wickExp_ofFinsuppLp c', hnorm_s, sq_abs, hinner_s]
        apply Lp.ext
        have hae_sh : (fun q => (wickExpFin c : QSpace ι → ℂ) (qShiftCoord a t q)) =ᵐ[qMeasure ι]
            fun q => wickExpFinFun c (qShiftCoord a t q) :=
          (quasiMeasurePreserving_qShiftCoord a t).ae (wickExpFin_coeFn c)
        filter_upwards [hT_coe (wickExpFin c),
          Lp.coeFn_smul (Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) - (t : ℂ) * c a)) (wickExpFin c'),
          wickExpFin_coeFn c', hae_sh] with q h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        dsimp only [shiftFun]
        rw [h4]
        let s : Finset ι := insert a c.support
        have hcs : c.support ⊆ s := Finset.subset_insert a c.support
        have hc's : c'.support ⊆ s :=
          Finsupp.support_add.trans (Finset.union_subset hcs
            (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a _))))
        rw [wickExpFinFun_eq_prod_of_subset hcs, wickExpFinFun_eq_prod_of_subset hc's]
        have hrest : ∀ i ∈ s.erase a,
            wickExp1DFun (c i) (qShiftCoord a t q i) = wickExp1DFun (c' i) (q i) := by
          intro i hi
          have hia : i ≠ a := (Finset.mem_erase.mp hi).1
          simp [qShiftCoord, c', Function.update_of_ne hia, hia.symm]
        rw [← Finset.mul_prod_erase s _ (Finset.mem_insert_self a _),
          ← Finset.mul_prod_erase s _ (Finset.mem_insert_self a _),
          ← mul_assoc, ← mul_assoc, Finset.prod_congr rfl hrest]
        congr 1
        simp only [qShiftCoord, Function.update_self, c', Finsupp.add_apply, Finsupp.single_eq_same,
          wickExp1DFun]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      | zero => simp
      | add x y _ _ hx hy => simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
      | smul α x _ hx => simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
    have hmem : F ∈ closure (Submodule.span ℂ (Set.range (wickExpFin (ι := ι))) : Set _) := by
      change F ∈ (Submodule.span ℂ (Set.range (wickExpFin (ι := ι)))).topologicalClosure
      rw [dense_span_wickExpFin ι]; trivial
    exact hcl.closure_subset_iff.mpr hspan hmem
  rw [← hTeq]
  rcases hF with ⟨hFre, hFim⟩
  have hre' := (quasiMeasurePreserving_qShiftCoord a t).ae hFre
  have him' := (quasiMeasurePreserving_qShiftCoord a t).ae hFim
  constructor
  · filter_upwards [hT_coe F, hre', him'] with q hq hrx _
    rw [hq]
    dsimp only [shiftFun]
    rw [← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) hrx
  · filter_upwards [hT_coe F, him'] with q hq hix
    rw [hq]
    dsimp only [shiftFun]
    rw [← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, hix, mul_zero, add_zero]

/-- **Cameron–Martin positivity preservation**: for any real `h ∈ ℓ²(ι; ℂ)` (`conjLp h = h`),
`cmShiftQ h` preserves the positivity cone `IsNonnegQ`. -/
theorem cmShiftQ_positivityPreserving {ι : Type*} {h : lp (fun _ : ι => ℂ) 2}
    (hh : conjLp h = h) (F : Lp ℂ 2 (qMeasure ι)) (hF : IsNonnegQ F) :
    IsNonnegQ (cmShiftQ h F) := by
  classical
  -- Step 1: Positivity preservation for finitely supported real sequences by Finset induction.
  have hfin : ∀ (c : ι →₀ ℂ), conjLp (ofFinsuppLp c) = ofFinsuppLp c →
      ∀ G, IsNonnegQ G → IsNonnegQ (cmShiftQ (ofFinsuppLp c) G) := by
    intro c hc
    have hreal_i : ∀ i, c i = ((c i).re : ℂ) := fun i => by
      have hconj : starRingEnd ℂ (c i) = c i :=
        congrArg (fun u : lp (fun _ : ι => ℂ) 2 => u i) hc
      have him : (c i).im = 0 := Complex.conj_eq_iff_im.mp hconj
      exact Complex.ext rfl (by simp [him])
    rw [ofFinsuppLp_eq_sum_single c]
    have hsum : ∀ (s : Finset ι), ∀ G, IsNonnegQ G →
        IsNonnegQ (cmShiftQ (∑ i ∈ s, c i • lp.single 2 i (1 : ℂ)) G) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro G hG; simpa [cmShiftQ_zero] using hG
      | insert a t ha ih =>
        intro G hG
        rw [Finset.sum_insert ha]
        have h1_real : conjLp (c a • lp.single 2 a (1 : ℂ)) = c a • lp.single 2 a (1 : ℂ) := by
          ext i
          by_cases h : i = a
          · subst h; rw [conjLp_apply]; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
              lp.single_apply_self, mul_one]; rw [hreal_i i]; simp
          · simp [lp.single_apply, Pi.single_eq_of_ne h]
        have h2_real : conjLp (∑ i ∈ t, c i • lp.single 2 i (1 : ℂ)) =
            ∑ i ∈ t, c i • lp.single 2 i (1 : ℂ) := by
          ext i
          rw [conjLp_apply, lp.coeFn_sum, Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · subst h; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
              mul_one]; rw [hreal_i i]; simp
          · simp [lp.single_apply, Pi.single_eq_of_ne h]
        rw [cmShiftQ_add_real h1_real h2_real]
        have hsingle : c a • lp.single (E := fun _ : ι => ℂ) 2 a (1 : ℂ) =
            lp.single (E := fun _ : ι => ℂ) 2 a (((c a).re : ℝ) : ℂ) := by
          ext i
          by_cases h : i = a
          · subst h; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
              mul_one]; exact hreal_i i
          · simp [lp.single_apply, Pi.single_eq_of_ne h]
        rw [hsingle]
        exact cmShiftQ_single_real_positivityPreserving a (c a).re _ (ih G hG)
    exact hsum c.support
  -- Step 2: Density of finitely supported real sequences + closedness of `IsNonnegQ`.
  obtain ⟨c, hc_real, hc_tend⟩ := exists_seq_ofFinsuppLp_real_tendsto hh
  have htend : Tendsto (fun n => cmShiftQ (ofFinsuppLp (c n)) F) atTop (𝓝 (cmShiftQ h F)) :=
    (continuous_cmShiftQ_apply F).continuousAt.tendsto.comp hc_tend
  exact (isClosed_isNonnegQ ι).mem_of_tendsto htend (Eventually.of_forall fun n =>
    hfin (c n) (hc_real n) F hF)

/-! ### 3. Real Isometry Second Quantization via Koopman Pullback -/

/-- Q-space realization of the multiplicative second quantization `Γ(U)` of an isometry
`U : ℓ²(ι₁; ℂ) →ₗᵢ ℓ²(ι₂; ℂ)`. -/
def gammaQIsometry {ι₁ ι₂ : Type*}
    (U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2) :
    Lp ℂ 2 (qMeasure ι₁) →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
  (wisEquivLp ι₂).toLinearIsometry.comp
    ((secondQuantIsometry U).comp (wisEquivLp ι₁).symm.toLinearIsometry)

@[simp]
lemma gammaQIsometry_wickExp {ι₁ ι₂ : Type*}
    (U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2)
    (z : lp (fun _ : ι₁ => ℂ) 2) :
    gammaQIsometry U (wickExp z) = wickExp (U z) := by
  change wisEquivLp ι₂ (secondQuantIsometry U ((wisEquivLp ι₁).symm (wisEquivLp ι₁ (expVec z)))) =
    wisEquivLp ι₂ (expVec (U z))
  rw [(wisEquivLp ι₁).symm_apply_apply]
  congr 1
  exact expVec_apply_secondQuantContraction U.toContinuousLinearMap U.norm_toContinuousLinearMap_le z

/-- Measurable Gaussian coordinate map `T_U : QSpace ι₂ → QSpace ι₁` associated with a
real linear isometry `U : ℓ²(ι₁; ℂ) →ₗᵢ ℓ²(ι₂; ℂ)`. -/
def koopmanMap {ι₁ ι₂ : Type*}
    (U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2)
    (q₂ : QSpace ι₂) (i : ι₁) : ℝ := by
  classical
  exact ((Lp.aestronglyMeasurable (gaussField ι₂ (U (lp.single 2 i (1 : ℂ))))).mk _ q₂).re

lemma measurable_koopmanMap {ι₁ ι₂ : Type*}
    (U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2) :
    Measurable (koopmanMap U) := by
  classical
  refine measurable_pi_iff.mpr fun i => ?_
  exact Complex.continuous_re.measurable.comp
    (Lp.aestronglyMeasurable (gaussField ι₂ (U (lp.single 2 i (1 : ℂ))))).measurable_mk

lemma koopmanMap_coord_ae {ι₁ ι₂ : Type*} [hdec : DecidableEq ι₁]
    {U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hU : ∀ z, U (conjLp z) = conjLp (U z)) (i : ι₁) :
    (fun q₂ : QSpace ι₂ => (koopmanMap U q₂ i : ℂ)) =ᵐ[qMeasure ι₂]
      (gaussField ι₂ (U (lp.single 2 i (1 : ℂ))) : QSpace ι₂ → ℂ) := by
  obtain rfl : hdec = Classical.decEq ι₁ := Subsingleton.elim _ _
  classical
  have he_real : conjLp (lp.single (E := fun _ : ι₁ => ℂ) 2 i (1 : ℂ)) =
      lp.single (E := fun _ : ι₁ => ℂ) 2 i (1 : ℂ) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [lp.single_apply, Pi.single_eq_of_ne h]
  have hUe_real : conjLp (U (lp.single (E := fun _ : ι₁ => ℂ) 2 i (1 : ℂ))) =
      U (lp.single (E := fun _ : ι₁ => ℂ) 2 i (1 : ℂ)) := by
    rw [← hU, he_real]
  have hmk := (Lp.aestronglyMeasurable (gaussField ι₂ (U (lp.single 2 i (1 : ℂ))))).ae_eq_mk
  have him := gaussField_real_im_zero hUe_real
  filter_upwards [hmk, him] with q₂ h1 h2
  dsimp only [koopmanMap]
  rw [← h1]
  exact Complex.ext rfl (by simp [h2])

private lemma charFunDual_stdGauss1D (M : StrongDual ℝ ℝ) :
    charFunDual stdGauss1D M = Complex.exp (-((M 1) ^ 2 / 2 : ℝ)) := by
  rw [charFunDual_apply]
  have hcongr : (fun x : ℝ => Complex.exp ((M x : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp ((Complex.I * (M 1 : ℂ)) * (x : ℂ)) := by
    ext x
    have hMx : M x = x * M 1 := by
      have := M.map_smul x (1 : ℝ)
      simpa [smul_eq_mul] using this
    rw [hMx]; congr 1; push_cast; ring
  rw [hcongr, integral_cexp_mul_stdGauss1D]
  congr 1
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- `koopmanMap U` is measure-preserving from `qMeasure ι₂` to `qMeasure ι₁` whenever `U`
is a real linear isometry (`U ∘ conjLp = conjLp ∘ U`). -/
theorem measurePreserving_koopmanMap {ι₁ ι₂ : Type*}
    {U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hU : ∀ z, U (conjLp z) = conjLp (U z)) :
    MeasurePreserving (koopmanMap U) (qMeasure ι₂) (qMeasure ι₁) := by
  classical
  refine ⟨measurable_koopmanMap U, ?_⟩
  show (qMeasure ι₂).map (koopmanMap U) = Measure.infinitePi (fun _ : ι₁ => stdGauss1D)
  refine Measure.eq_infinitePi (fun _ : ι₁ => stdGauss1D) fun s t ht => ?_
  -- Check the pushforward to finite coordinates `s` via `charFunDual_eq_pi_iff`.
  have hmap_s : ((qMeasure ι₂).map (koopmanMap U)).map s.restrict =
      Measure.pi (fun _ : s => stdGauss1D) := by
    rw [Measure.map_map (Finset.measurable_restrict s) (measurable_koopmanMap U)]
    have : IsFiniteMeasure ((qMeasure ι₂).map (s.restrict ∘ koopmanMap U)) :=
      Measure.isFiniteMeasure_map _ _
    rw [← charFunDual_eq_pi_iff]
    intro L
    let t_vec : s → ℝ := fun i => L (Pi.single i 1)
    have hL_eval : ∀ y : (i : s) → ℝ, L y = ∑ i : s, t_vec i * y i := by
      intro y
      have hy : y = ∑ i : s, y i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- RHS: product of 1D Gaussian characteristic functions
    have hRHS : (∏ i : s, charFunDual stdGauss1D (L.comp (.single ℝ (fun _ : s => ℝ) i))) =
        Complex.exp (-((∑ i : s, (t_vec i) ^ 2) / 2 : ℝ)) := by
      have hfac : ∀ i : s, charFunDual stdGauss1D (L.comp (.single ℝ (fun _ : s => ℝ) i)) =
          Complex.exp (-((t_vec i) ^ 2 / 2 : ℝ)) := fun i => by
        rw [charFunDual_stdGauss1D]
        rfl
      simp_rw [hfac, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    -- LHS: characteristic function of `gaussField ι₂ (U v)`
    let c : ι₁ →₀ ℂ := ∑ i : s, Finsupp.single i.1 ((t_vec i : ℝ) : ℂ)
    let v : lp (fun _ : ι₂ => ℂ) 2 := U (ofFinsuppLp c)
    have hc_real : conjLp (ofFinsuppLp c) = ofFinsuppLp c := by
      ext j
      rw [conjLp_apply]
      simp only [ofFinsuppLp_apply, c, Finsupp.finsetSum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : j = i.1
      · subst h; simp
      · simp [Ne.symm h]
    have hv_real : conjLp v = v := by rw [← hU, hc_real]
    have hv_norm : ‖v‖ ^ 2 = ∑ i : s, (t_vec i) ^ 2 := by
      rw [U.norm_map]
      have hre : (⟪ofFinsuppLp c, ofFinsuppLp c⟫_ℂ).re = ‖ofFinsuppLp c‖ ^ 2 := by
        have h0 : ⟪ofFinsuppLp c, ofFinsuppLp c⟫_ℂ = ((‖ofFinsuppLp c‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h0, Complex.ofReal_re]
      rw [← hre, lp.inner_eq_tsum, tsum_eq_sum (s := s)]
      · have hci : ∀ i : s, c i.1 = ((t_vec i : ℝ) : ℂ) := fun i => by
          simp only [c, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [← Finset.sum_coe_sort s, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [ofFinsuppLp_apply, hci i, sq]
      · intro j hj
        have hcj : c j = 0 := by
          simp only [c, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.1 ≠ j := fun h => hj (h ▸ i.2)
          simp [hne]
        simp [ofFinsuppLp_apply, hcj]
    have hL_ae : (fun q₂ : QSpace ι₂ => (L ((s.restrict ∘ koopmanMap U) q₂) : ℂ)) =ᵐ[qMeasure ι₂]
        (gaussField ι₂ v : QSpace ι₂ → ℂ) := by
      have hv_eq : v = ∑ i : s, ((t_vec i : ℝ) : ℂ) • U (lp.single 2 i.1 (1 : ℂ)) := by
        dsimp only [v]
        have hof : ofFinsuppLp c = ∑ i : s, ((t_vec i : ℝ) : ℂ) • lp.single 2 i.1 (1 : ℂ) := by
          ext j
          rw [ofFinsuppLp_apply, lp.coeFn_sum, Finset.sum_apply]
          simp only [c, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
          by_cases h : j = i.1
          · subst h; simp
          · simp [Ne.symm h]
        rw [hof, map_sum]
        refine Finset.sum_congr rfl fun i _ => map_smul U _ _
      rw [hv_eq, map_sum]
      have hterm : ∀ i : s, (fun q₂ : QSpace ι₂ => ((t_vec i : ℝ) : ℂ) * (koopmanMap U q₂ i.1 : ℂ)) =ᵐ[qMeasure ι₂]
          (gaussField ι₂ (((t_vec i : ℝ) : ℂ) • U (lp.single 2 i.1 (1 : ℂ))) : QSpace ι₂ → ℂ) := by
        intro i
        rw [map_smul]
        filter_upwards [koopmanMap_coord_ae hU i.1,
          Lp.coeFn_smul ((t_vec i : ℝ) : ℂ) (gaussField ι₂ (U (lp.single 2 i.1 (1 : ℂ))))] with q₂ h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul]
      have hsum_ae : ∀ (u : Finset s) (f : s → Lp ℂ 2 (qMeasure ι₂)) (g : s → QSpace ι₂ → ℂ),
          (∀ i ∈ u, g i =ᵐ[qMeasure ι₂] (f i : QSpace ι₂ → ℂ)) →
          (fun q₂ => ∑ i ∈ u, g i q₂) =ᵐ[qMeasure ι₂]
            ((∑ i ∈ u, f i : Lp ℂ 2 (qMeasure ι₂)) : QSpace ι₂ → ℂ) := by
        intro u f g hfg
        induction u using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι₂)] with q₂ hq
          rw [hq]; simp
        | insert x r hx ih =>
          rw [Finset.sum_insert hx]
          filter_upwards [hfg x (Finset.mem_insert_self x r),
            ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)),
            Lp.coeFn_add (f x) (∑ i ∈ r, f i)] with q₂ h1 h2 h3
          rw [Finset.sum_insert hx, h1, h2, h3, Pi.add_apply]
      have hall := hsum_ae Finset.univ _ _ (fun i _ => hterm i)
      filter_upwards [hall] with q₂ hq₂
      rw [Function.comp_apply, hL_eval, Complex.ofReal_sum]
      simpa [Finset.restrict] using hq₂
    have hmeas_char : AEStronglyMeasurable
        (fun y : (i : s) → ℝ => Complex.exp ((L y : ℂ) * Complex.I))
        ((qMeasure ι₂).map (s.restrict ∘ koopmanMap U)) := by
      have hcont : Continuous (fun y : (i : s) → ℝ => Complex.exp ((L y : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
      exact hcont.aestronglyMeasurable
    rw [charFunDual_apply,
      integral_map ((Finset.measurable_restrict s).comp (measurable_koopmanMap U)).aemeasurable hmeas_char]
    have hcongr_int : (fun q₂ : QSpace ι₂ => Complex.exp ((L ((s.restrict ∘ koopmanMap U) q₂) : ℂ) * Complex.I)) =ᵐ[qMeasure ι₂]
        fun q₂ => Complex.exp (Complex.I * (gaussField ι₂ v : QSpace ι₂ → ℂ) q₂) := by
      filter_upwards [hL_ae] with q₂ hq₂
      rw [hq₂, mul_comm]
    rw [integral_congr_ae hcongr_int, integral_cexp_I_mul_gaussField hv_real, hv_norm, hRHS]
  have hpre : (s : Set ι₁).pi t = s.restrict ⁻¹' Set.univ.pi (fun i : s => t i.1) := by
    ext q; simp [Set.mem_pi, Finset.restrict]
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s)
    (MeasurableSet.univ_pi fun i : s => ht i.1), hmap_s, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i => stdGauss1D (t i))

/-- Pointwise Koopman identity: `(gammaQIsometry U F)(q₂) = F (koopmanMap U q₂)` a.e. -/
theorem gammaQIsometry_coeFn {ι₁ ι₂ : Type*}
    {U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hU : ∀ z, U (conjLp z) = conjLp (U z)) (F : Lp ℂ 2 (qMeasure ι₁)) :
    (gammaQIsometry U F : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂]
      fun q₂ => (F : QSpace ι₁ → ℂ) (koopmanMap U q₂) := by
  classical
  have hmp := measurePreserving_koopmanMap hU
  let K : Lp ℂ 2 (qMeasure ι₁) →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
    { toFun := fun G => ((Lp.memLp G).comp_measurePreserving hmp).toLp ((G : QSpace ι₁ → ℂ) ∘ koopmanMap U)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (G₁ + G₂)).comp_measurePreserving hmp),
          Lp.coeFn_add (((Lp.memLp G₁).comp_measurePreserving hmp).toLp _)
            (((Lp.memLp G₂).comp_measurePreserving hmp).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp G₁).comp_measurePreserving hmp),
          MemLp.coeFn_toLp ((Lp.memLp G₂).comp_measurePreserving hmp),
          hmp.quasiMeasurePreserving.ae (Lp.coeFn_add G₁ G₂)] with q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        exact h5
      map_smul' := fun α G => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (α • G)).comp_measurePreserving hmp),
          Lp.coeFn_smul α (((Lp.memLp G).comp_measurePreserving hmp).toLp _),
          MemLp.coeFn_toLp ((Lp.memLp G).comp_measurePreserving hmp),
          hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul α G)] with q h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        exact h4
      norm_map' := fun G => by
        change ‖((Lp.memLp G).comp_measurePreserving hmp).toLp _‖ = ‖G‖
        rw [Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp G).comp_measurePreserving hmp)),
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable G) hmp] }
  have hK_coe : ∀ G, (K G : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂] ((G : QSpace ι₁ → ℂ) ∘ koopmanMap U) :=
    fun G => MemLp.coeFn_toLp ((Lp.memLp G).comp_measurePreserving hmp)
  have hKeq : gammaQIsometry U F = K F := by
    have hcl : IsClosed {G : Lp ℂ 2 (qMeasure ι₁) | gammaQIsometry U G = K G} :=
      isClosed_eq (gammaQIsometry U).continuous K.continuous
    have hspan : (Submodule.span ℂ (Set.range (wickExpFin (ι := ι₁))) : Set (Lp ℂ 2 (qMeasure ι₁))) ⊆
        {G | gammaQIsometry U G = K G} := by
      intro G hG
      induction hG using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨c, rfl⟩
        change gammaQIsometry U (wickExpFin c) = K (wickExpFin c)
        have hLHS : gammaQIsometry U (wickExpFin c) = wickExp (U (ofFinsuppLp c)) := by
          rw [← wickExp_ofFinsuppLp c, gammaQIsometry_wickExp]
        rw [hLHS]
        apply Lp.ext
        have hUc_inner : ⟪conjLp (U (ofFinsuppLp c)), U (ofFinsuppLp c)⟫_ℂ =
            ∑ i ∈ c.support, (c i) ^ 2 := by
          rw [← hU (ofFinsuppLp c), U.inner_map_map, inner_conjLp_ofFinsuppLp]
        have hgauss_eq : (gaussField ι₂ (U (ofFinsuppLp c)) : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂]
            fun q₂ => ∑ i ∈ c.support, c i * (koopmanMap U q₂ i : ℂ) := by
          rw [ofFinsuppLp_eq_sum_single c, map_sum, map_sum]
          have hterm : ∀ i ∈ c.support,
              (gaussField ι₂ (U (c i • lp.single 2 i (1 : ℂ))) : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂]
                fun q₂ => c i * (koopmanMap U q₂ i : ℂ) := by
            intro i _
            rw [map_smul, map_smul]
            filter_upwards [Lp.coeFn_smul (c i) (gaussField ι₂ (U (lp.single 2 i (1 : ℂ)))),
              koopmanMap_coord_ae hU i] with q₂ h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul, h2]
          have hsum_ae : ∀ (s : Finset ι₁) (f : ι₁ → Lp ℂ 2 (qMeasure ι₂)) (g : ι₁ → QSpace ι₂ → ℂ),
              (∀ i ∈ s, (f i : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂] g i) →
              ((∑ i ∈ s, f i : Lp ℂ 2 (qMeasure ι₂)) : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂]
                fun q₂ => ∑ i ∈ s, g i q₂ := by
            intro s f g hfg
            induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              filter_upwards [Lp.coeFn_zero ℂ 2 (qMeasure ι₂)] with q₂ hq; rw [hq]; simp
            | insert a t ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i),
                hfg a (Finset.mem_insert_self a t),
                ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))] with q₂ h1 h2 h3
              rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
          exact hsum_ae c.support _ _ hterm
        filter_upwards [wickExp_coeFn (U (ofFinsuppLp c)),
          hK_coe (wickExpFin c),
          hmp.quasiMeasurePreserving.ae (wickExpFin_coeFn c), hgauss_eq] with q₂ h1 h2 h3 h4
        rw [h1, h2, Function.comp_apply, h3, h4, hUc_inner, wickExpFinFun]
        simp only [wickExp1DFun]
        rw [← Complex.exp_sum, Finset.sum_sub_distrib, Finset.sum_div]
      | zero => simp
      | add x y _ _ hx hy => simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
      | smul α x _ hx => simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]
    have hmem : F ∈ closure (Submodule.span ℂ (Set.range (wickExpFin (ι := ι₁))) : Set _) := by
      change F ∈ (Submodule.span ℂ (Set.range (wickExpFin (ι := ι₁)))).topologicalClosure
      rw [dense_span_wickExpFin ι₁]; trivial
    exact hcl.closure_subset_iff.mpr hspan hmem
  rw [hKeq]
  exact MemLp.coeFn_toLp ((Lp.memLp F).comp_measurePreserving hmp)

/-- **Real isometry second quantization preserves `IsNonnegQ`**. -/
theorem gammaQIsometry_positivityPreserving {ι₁ ι₂ : Type*}
    {U : lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hU : ∀ z, U (conjLp z) = conjLp (U z))
    (F : Lp ℂ 2 (qMeasure ι₁)) (hF : IsNonnegQ F) :
    IsNonnegQ (gammaQIsometry U F) := by
  have hmp := measurePreserving_koopmanMap hU
  rcases hF with ⟨hFre, hFim⟩
  constructor
  · filter_upwards [gammaQIsometry_coeFn hU F, hmp.quasiMeasurePreserving.ae hFre] with q₂ h1 h2
    rwa [h1]
  · filter_upwards [gammaQIsometry_coeFn hU F, hmp.quasiMeasurePreserving.ae hFim] with q₂ h1 h2
    rwa [h1]

/-! ### 4. Algebraic Binomial Square Root `√(1 - B)` and Contraction Positivity Preservation -/

/-- Coefficients `b_n` of `√(1 - t) = ∑_{n=0}^∞ b_n t^n`:
`b_0 = 1`, `b_{n+1} = b_n * (2n - 1) / (2n + 2)`. -/
def binomSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => binomSqrtCoeff n * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)

lemma binomSqrtCoeff_zero : binomSqrtCoeff 0 = 1 := rfl
lemma binomSqrtCoeff_one : binomSqrtCoeff 1 = -(1 / 2 : ℝ) := by
  norm_num [binomSqrtCoeff]

lemma binomSqrtCoeff_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * binomSqrtCoeff (n + 1) = ((n : ℝ) - 1 / 2) * binomSqrtCoeff n := by
  have hden : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  simp only [binomSqrtCoeff]
  field_simp [hden]

lemma binomSqrtCoeff_nonpos_succ (n : ℕ) : binomSqrtCoeff (n + 1) ≤ 0 := by
  induction n with
  | zero => rw [binomSqrtCoeff_one]; norm_num
  | succ k ih =>
    simp only [binomSqrtCoeff]
    have hnum : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hden : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ih hnum) hden

lemma summable_norm_binomSqrtCoeff : Summable (fun n : ℕ => ‖binomSqrtCoeff n‖) := by
  -- For `k ≥ 1`, let `c k := -binomSqrtCoeff k ≥ 0` and `a k := 2 k * c k ≥ 0`.
  -- Then `c k = a k - a (k + 1)`, so partial sums telescope and stay `≤ 1`.
  let c : ℕ → ℝ := fun k => -binomSqrtCoeff (k + 1)
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k => neg_nonneg.mpr (binomSqrtCoeff_nonpos_succ k)
  let a : ℕ → ℝ := fun k => 2 * ((k + 1 : ℕ) : ℝ) * c k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => mul_nonneg (by positivity) (hc_nonneg k)
  have htele : ∀ k, c k = a k - a (k + 1) := fun k => by
    dsimp only [a, c]
    have hrec := binomSqrtCoeff_recurrence (k + 1)
    push_cast at hrec ⊢
    linarith
  have hsum_c : Summable c := by
    refine summable_of_sum_range_le hc_nonneg (c := 1) fun N => ?_
    have htel : ∑ k ∈ Finset.range N, c k = a 0 - a N := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, htele m]; ring
    have ha0 : a 0 = 1 := by
      dsimp only [a, c]
      rw [binomSqrtCoeff_one]; norm_num
    linarith [ha_nonneg N]
  rw [← summable_nat_add_iff 1]
  refine hsum_c.congr fun k => ?_
  dsimp only [c]
  rw [Real.norm_eq_abs, abs_of_nonpos (binomSqrtCoeff_nonpos_succ k)]

/-- Purely algebraic Cauchy-product identity for `binomSqrtCoeff`:
`∑_{i=0}^k b_i b_{k-i}` equals `1` at `k = 0`, `-1` at `k = 1`, and `0` for `k ≥ 2`. -/
lemma binomSqrtCoeff_cauchy_product (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), binomSqrtCoeff i * binomSqrtCoeff (k - i) =
      if k = 0 then 1 else if k = 1 then -1 else 0 := by
  let conv : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), binomSqrtCoeff i * binomSqrtCoeff (m - i)
  let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), (i : ℝ) * binomSqrtCoeff i * binomSqrtCoeff (m - i)
  have h2S : ∀ m : ℕ, 2 * S m = (m : ℝ) * conv m := fun m => by
    have hrev : S m = ∑ i ∈ Finset.range (m + 1),
        ((m - i : ℕ) : ℝ) * binomSqrtCoeff (m - i) * binomSqrtCoeff i := by
      dsimp only [S]
      rw [← Finset.sum_range_reflect (fun i => (i : ℝ) * binomSqrtCoeff i * binomSqrtCoeff (m - i)) (m + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - 1 - i = m - i := by omega
      have hsub2 : m - (m - i) = i := by omega
      rw [hsub, hsub2]
    have hadd : S m + S m = (m : ℝ) * conv m := by
      conv_lhs => rhs; rw [hrev]
      dsimp only [S, conv]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.cast_sub him]
      ring
    linarith
  have hS_step : ∀ m : ℕ, S (m + 1) = S m - (1 / 2 : ℝ) * conv m := fun m => by
    dsimp only [S, conv]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    have hrec := binomSqrtCoeff_recurrence j
    calc ((j : ℝ) + 1) * binomSqrtCoeff (j + 1) * binomSqrtCoeff (m - j)
        = (((j : ℝ) - 1 / 2) * binomSqrtCoeff j) * binomSqrtCoeff (m - j) := by rw [hrec]
      _ = (j : ℝ) * binomSqrtCoeff j * binomSqrtCoeff (m - j) -
          (1 / 2 : ℝ) * (binomSqrtCoeff j * binomSqrtCoeff (m - j)) := by ring
  have hconv_step : ∀ m : ℕ, ((m : ℝ) + 1) * conv (m + 1) = ((m : ℝ) - 1) * conv m := fun m => by
    have h1 := h2S (m + 1)
    have h2 := h2S m
    have h3 := hS_step m
    push_cast at h1
    linarith
  change conv k = _
  match k with
  | 0 => simp [conv, binomSqrtCoeff_zero]
  | 1 =>
    have h0 : conv 0 = 1 := by simp [conv, binomSqrtCoeff_zero]
    have h1 := hconv_step 0
    simp only [Nat.cast_zero, zero_add, zero_sub, one_mul, h0] at h1
    simp [h1]
  | n + 2 =>
    have h2 : conv 2 = 0 := by
      have hstep := hconv_step 1
      simp only [Nat.cast_one] at hstep
      linarith
    have hvan : ∀ r : ℕ, conv (r + 2) = 0 := fun r => by
      induction r with
      | zero => exact h2
      | succ s ih =>
        have hstep := hconv_step (s + 2)
        rw [ih, mul_zero] at hstep
        have hpos : (0 : ℝ) < (((s + 2 : ℕ) : ℝ) + 1) := by positivity
        exact (mul_eq_zero.mp hstep).resolve_left hpos.ne'
    simp [hvan n]

/-- Elementary operator square root `√(1 - B) = ∑'_{n=0}^∞ b_n B^n` for any bounded operator
`B : E →L[ℂ] E` with `‖B‖ ≤ 1`. -/
def sqrtOneSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' n : ℕ, (binomSqrtCoeff n : ℂ) • B ^ n

lemma summable_norm_sqrtOneSub_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) :
    Summable (fun n : ℕ => ‖(binomSqrtCoeff n : ℂ) • B ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) summable_norm_binomSqrtCoeff
  rw [norm_smul, Complex.norm_real]
  have hpow : ‖B ^ n‖ ≤ 1 := by
    cases n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ m =>
      exact (norm_pow_le' B (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg B) hB)
  calc ‖binomSqrtCoeff n‖ * ‖B ^ n‖ ≤ ‖binomSqrtCoeff n‖ * 1 := by gcongr
    _ = ‖binomSqrtCoeff n‖ := mul_one _

/-- `(sqrtOneSub B)² = 1 - B` for every contraction `B : E →L[ℂ] E` (`‖B‖ ≤ 1`). -/
theorem sqrtOneSub_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) :
    sqrtOneSub B * sqrtOneSub B = 1 - B := by
  let f : ℕ → (E →L[ℂ] E) := fun n => (binomSqrtCoeff n : ℂ) • B ^ n
  have hf_norm : Summable (fun n => ‖f n‖) := summable_norm_sqrtOneSub_term hB
  have hf_sum : Summable f := hf_norm.of_norm
  let S : ℕ → (E →L[ℂ] E) := fun N => ∑ n ∈ Finset.range (N + 1), f n
  have hS_tend : Tendsto S atTop (𝓝 (sqrtOneSub B)) :=
    (hf_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hmul_tend : Tendsto (fun N => S N * S N) atTop (𝓝 (sqrtOneSub B * sqrtOneSub B)) :=
    hS_tend.mul hS_tend
  have hsmul_mul : ∀ (a b : ℂ) (P Q : E →L[ℂ] E), (a • P) * (b • Q) = (a * b) • (P * Q) := by
    intro a b P Q
    refine ContinuousLinearMap.ext fun x => ?_
    change a • P (b • Q x) = (a * b) • P (Q x)
    rw [map_smul, smul_smul]
  have hpow_le : ∀ n : ℕ, ‖B ^ n‖ ≤ 1 := fun n => by
    cases n with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m => exact (norm_pow_le' B (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg B) hB)
  -- Show `S (2 * M + 1) * S (2 * M + 1) → 1 - B` as `M → ∞`.
  have hlim_sub : Tendsto (fun M : ℕ => S (2 * M + 1) * S (2 * M + 1)) atTop (𝓝 (1 - B)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Csum : ℝ := ∑' n : ℕ, ‖binomSqrtCoeff n‖
    have hCsum_nonneg : 0 ≤ Csum := tsum_nonneg fun _ => norm_nonneg _
    have htail_tend : Tendsto (fun M : ℕ => ∑' k : ℕ, ‖binomSqrtCoeff (k + M)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (∑' n : ℕ, ‖binomSqrtCoeff n‖) -
          ∑ n ∈ Finset.range M, ‖binomSqrtCoeff n‖) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, ‖binomSqrtCoeff n‖)).sub
          summable_norm_binomSqrtCoeff.hasSum.tendsto_sum_nat
      refine h1.congr fun M => ?_
      have hsplit := summable_norm_binomSqrtCoeff.sum_add_tsum_nat_add M
      linarith
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htail_tend (ε / (2 * (Csum + 1))) (by positivity)
    refine ⟨M₀, fun M hM => ?_⟩
    set N : ℕ := 2 * M + 1
    -- Split `range (N+1) × range (N+1)` into `p.1 + p.2 ≤ N` and `N < p.1 + p.2`
    let P : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    let P_le : Finset (ℕ × ℕ) := P.filter fun p => p.1 + p.2 ≤ N
    let P_gt : Finset (ℕ × ℕ) := P.filter fun p => ¬(p.1 + p.2 ≤ N)
    have hS_prod : S N * S N = ∑ p ∈ P, f p.1 * f p.2 := by
      dsimp only [S, P]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit_P : ∑ p ∈ P, f p.1 * f p.2 = (∑ p ∈ P_le, f p.1 * f p.2) + ∑ p ∈ P_gt, f p.1 * f p.2 :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 + p.2 ≤ N) (fun p => f p.1 * f p.2)).symm
    have hlow : ∑ p ∈ P_le, f p.1 * f p.2 = 1 - B := by
      have hgroup : ∑ p ∈ P_le, f p.1 * f p.2 =
          ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), f i * f (k - i) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hle⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩
        · intro p₁ _ p₂ _ h
          have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
          have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
          exact Prod.ext h2 (by omega)
        · intro ⟨k, i⟩ hki
          rcases Finset.mem_sigma.mp hki with ⟨hk, hi⟩
          have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, ?_⟩
          exact Sigma.ext (by dsimp only; omega) (by simp)
        · intro p _
          have hsub : p.1 + p.2 - p.1 = p.2 := by omega
          simp [hsub]
      rw [hgroup]
      have hterm : ∀ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), f i * f (k - i) =
          if k = 0 then (1 : E →L[ℂ] E) else if k = 1 then -B else 0 := by
        intro k _
        have hcomb : ∑ i ∈ Finset.range (k + 1), f i * f (k - i) =
            ((∑ i ∈ Finset.range (k + 1), binomSqrtCoeff i * binomSqrtCoeff (k - i) : ℝ) : ℂ) • B ^ k := by
          rw [Complex.ofReal_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          dsimp only [f]
          rw [hsmul_mul, ← pow_add, Nat.add_sub_of_le hik, Complex.ofReal_mul]
        rw [hcomb, binomSqrtCoeff_cauchy_product k]
        match k with
        | 0 => simp
        | 1 => simp
        | m + 2 => simp
      rw [Finset.sum_congr rfl hterm]
      have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset h01]
      · simp [sub_eq_add_neg]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    rw [dist_eq_norm, hS_prod, hsplit_P, hlow, add_sub_cancel_left]
    -- Bound `‖∑ p ∈ P_gt, f p.1 * f p.2‖`
    have hnorm_p : ∀ p : ℕ × ℕ, ‖f p.1 * f p.2‖ ≤ ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ := fun p => by
      dsimp only [f]
      rw [hsmul_mul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real]
      calc ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ * ‖B ^ p.1 * B ^ p.2‖
          ≤ ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ * (1 * 1) := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul (hpow_le p.1) (hpow_le p.2) (norm_nonneg _) zero_le_one)
        _ = ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ := by ring
    have hgt_le : ∑ p ∈ P_gt, ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ ≤
        2 * (Csum * ∑' k : ℕ, ‖binomSqrtCoeff (k + M)‖) := by
      -- For `p ∈ P_gt`, `p.1 + p.2 ≥ 2M + 2`, so either `p.1 ≥ M` or `p.2 ≥ M`.
      let T : Finset ℕ := Finset.Ico M (N + 1)
      have hsub_gt : P_gt ⊆ (T ×ˢ Finset.range (N + 1)) ∪ (Finset.range (N + 1) ×ˢ T) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hgt⟩
        rcases Finset.mem_product.mp hpP with ⟨h1, h2⟩
        have h1' : p.1 < N + 1 := Finset.mem_range.mp h1
        have h2' : p.2 < N + 1 := Finset.mem_range.mp h2
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
        by_cases hm : M ≤ p.1
        · exact Or.inl ⟨Finset.mem_Ico.mpr ⟨hm, h1'⟩, h2⟩
        · exact Or.inr ⟨h1, Finset.mem_Ico.mpr ⟨by omega, h2'⟩⟩
      have hT_le : ∑ i ∈ T, ‖binomSqrtCoeff i‖ ≤ ∑' k : ℕ, ‖binomSqrtCoeff (k + M)‖ := by
        have hshift : ∑ i ∈ T, ‖binomSqrtCoeff i‖ =
            ∑ k ∈ Finset.range (N + 1 - M), ‖binomSqrtCoeff (k + M)‖ := by
          refine Finset.sum_bij (fun i _ => i - M) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega)
          · intro i₁ hi₁ i₂ hi₂ h; have := Finset.mem_Ico.mp hi₁; have := Finset.mem_Ico.mp hi₂; omega
          · intro k hk; refine ⟨k + M, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
          · intro i hi; have := Finset.mem_Ico.mp hi; have heq : i - M + M = i := (by omega); rw [heq]
        rw [hshift]
        exact Summable.sum_le_tsum (Finset.range (N + 1 - M)) (fun _ _ => norm_nonneg _)
          ((summable_nat_add_iff M).mpr summable_norm_binomSqrtCoeff)
      have hR_le : ∑ i ∈ Finset.range (N + 1), ‖binomSqrtCoeff i‖ ≤ Csum :=
        Summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => norm_nonneg _) summable_norm_binomSqrtCoeff
      have hunion_le : ∑ p ∈ (T ×ˢ Finset.range (N + 1)) ∪ (Finset.range (N + 1) ×ˢ T),
            ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ ≤
          (∑ p ∈ T ×ˢ Finset.range (N + 1), ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖) +
          (∑ p ∈ Finset.range (N + 1) ×ˢ T, ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖) := by
        have h1 := Finset.sum_union_inter
          (s₁ := T ×ˢ Finset.range (N + 1)) (s₂ := Finset.range (N + 1) ×ˢ T)
          (f := fun p : ℕ × ℕ => ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖)
        have h2 : 0 ≤ ∑ p ∈ (T ×ˢ Finset.range (N + 1)) ∩ (Finset.range (N + 1) ×ˢ T),
            ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      calc ∑ p ∈ P_gt, ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖
          ≤ ∑ p ∈ (T ×ˢ Finset.range (N + 1)) ∪ (Finset.range (N + 1) ×ˢ T),
              ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_gt fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ ≤ (∑ p ∈ T ×ˢ Finset.range (N + 1), ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖) +
            (∑ p ∈ Finset.range (N + 1) ×ˢ T, ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖) := hunion_le
        _ = (∑ i ∈ T, ‖binomSqrtCoeff i‖) * (∑ j ∈ Finset.range (N + 1), ‖binomSqrtCoeff j‖) +
            (∑ i ∈ Finset.range (N + 1), ‖binomSqrtCoeff i‖) * (∑ j ∈ T, ‖binomSqrtCoeff j‖) := by
            rw [Finset.sum_product, Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
        _ ≤ (∑' k, ‖binomSqrtCoeff (k + M)‖) * Csum + Csum * (∑' k, ‖binomSqrtCoeff (k + M)‖) := by
            gcongr
        _ = 2 * (Csum * ∑' k, ‖binomSqrtCoeff (k + M)‖) := by ring
    have htail_lt : ∑' k : ℕ, ‖binomSqrtCoeff (k + M)‖ < ε / (2 * (Csum + 1)) := by
      have hd := hM₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at hd
      exact hd
    calc ‖∑ p ∈ P_gt, f p.1 * f p.2‖
        ≤ ∑ p ∈ P_gt, ‖f p.1 * f p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P_gt, ‖binomSqrtCoeff p.1‖ * ‖binomSqrtCoeff p.2‖ := Finset.sum_le_sum fun p _ => hnorm_p p
      _ ≤ 2 * (Csum * ∑' k, ‖binomSqrtCoeff (k + M)‖) := hgt_le
      _ ≤ 2 * ((Csum + 1) * ∑' k, ‖binomSqrtCoeff (k + M)‖) := by
          gcongr; linarith
      _ < 2 * ((Csum + 1) * (ε / (2 * (Csum + 1)))) := by
          gcongr
      _ = ε := by
          have hpos : (2 * (Csum + 1)) ≠ 0 := by positivity
          field_simp [hpos]
  have hmul_sub : Tendsto (fun M : ℕ => S (2 * M + 1) * S (2 * M + 1)) atTop
      (𝓝 (sqrtOneSub B * sqrtOneSub B)) :=
    hmul_tend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  exact tendsto_nhds_unique hmul_sub hlim_sub

lemma sqrtOneSub_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) (hB_sa : ContinuousLinearMap.adjoint B = B) :
    ContinuousLinearMap.adjoint (sqrtOneSub B) = sqrtOneSub B := by
  have hsum : Summable (fun n : ℕ => (binomSqrtCoeff n : ℂ) • B ^ n) :=
    (summable_norm_sqrtOneSub_term hB).of_norm
  have hpow_sa : ∀ n : ℕ, ContinuousLinearMap.adjoint (B ^ n) = B ^ n := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.adjoint_id
    | succ m ih =>
      conv_lhs =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hB_sa, ih,
          ← ContinuousLinearMap.mul_def, ← pow_succ']
  have hadj_hasSum : HasSum (fun n : ℕ => (binomSqrtCoeff n : ℂ) • B ^ n)
      (ContinuousLinearMap.adjoint (sqrtOneSub B)) := by
    have hcont : Continuous (ContinuousLinearMap.adjoint : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).continuous
    have h1 := hcont.continuousAt.tendsto.comp hsum.hasSum
    refine h1.congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hpow_sa n]
  exact hadj_hasSum.unique hsum.hasSum

lemma sqrtOneSub_comm_conjLp {ι : Type*} {B : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2}
    (hB : ‖B‖ ≤ 1) (hB_real : ∀ z, B (conjLp z) = conjLp (B z)) (z : lp (fun _ : ι => ℂ) 2) :
    sqrtOneSub B (conjLp z) = conjLp (sqrtOneSub B z) := by
  have hsum : Summable (fun n : ℕ => (binomSqrtCoeff n : ℂ) • B ^ n) :=
    (summable_norm_sqrtOneSub_term hB).of_norm
  have hpow_real : ∀ n : ℕ, ∀ w, (B ^ n) (conjLp w) = conjLp ((B ^ n) w) := fun n => by
    induction n with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      change (B ^ m) (B (conjLp w)) = conjLp ((B ^ m) (B w))
      rw [hB_real, ih]
  have heval_hasSum : ∀ w : lp (fun _ : ι => ℂ) 2,
      HasSum (fun n : ℕ => ((binomSqrtCoeff n : ℂ) • B ^ n) w) (sqrtOneSub B w) := fun w => by
    have hcont : Continuous (fun T : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 => T w) :=
      ContinuousLinearMap.apply ℂ _ w |>.continuous
    have h1 := hcont.continuousAt.tendsto.comp hsum.hasSum
    refine h1.congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [FunLike.coe_sum, Finset.sum_apply]
  have h1 := heval_hasSum (conjLp z)
  have h2 := heval_hasSum z
  have h2_conj : HasSum (fun n : ℕ => conjLp (((binomSqrtCoeff n : ℂ) • B ^ n) z))
      (conjLp (sqrtOneSub B z)) := by
    have hc := (continuous_conjLp ι).continuousAt.tendsto.comp h2
    refine hc.congr fun s => ?_
    dsimp only [Function.comp_apply]
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, conjLp_add, ih, Finset.sum_insert ha]
  have heq_fun : (fun n : ℕ => ((binomSqrtCoeff n : ℂ) • B ^ n) (conjLp z)) =
      fun n : ℕ => conjLp (((binomSqrtCoeff n : ℂ) • B ^ n) z) := by
    funext n
    change (binomSqrtCoeff n : ℂ) • (B ^ n) (conjLp z) = conjLp ((binomSqrtCoeff n : ℂ) • (B ^ n) z)
    rw [conjLp_smul, Complex.conj_ofReal, hpow_real n z]
  rw [heq_fun] at h1
  exact h1.unique h2_conj

lemma adjoint_comm_conjLp {ι₁ ι₂ : Type*}
    {C : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hC : ∀ z, C (conjLp z) = conjLp (C z)) (y : lp (fun _ : ι₂ => ℂ) 2) :
    ContinuousLinearMap.adjoint C (conjLp y) = conjLp (ContinuousLinearMap.adjoint C y) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conjLp_swap, ← hC x,
    ← ContinuousLinearMap.adjoint_inner_left, inner_conjLp_swap]

/-- Q-space realization of the multiplicative second quantization `Γ(C)` of a contraction
`C : ℓ²(ι₁; ℂ) →L ℓ²(ι₂; ℂ)` (`‖C‖ ≤ 1`). -/
def gammaQContraction {ι₁ ι₂ : Type*}
    (C : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2) (hC : ‖C‖ ≤ 1) :
    Lp ℂ 2 (qMeasure ι₁) →L[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
  (wisEquivLp ι₂).toLinearIsometry.toContinuousLinearMap.comp
    ((secondQuantContraction C hC).comp (wisEquivLp ι₁).symm.toLinearIsometry.toContinuousLinearMap)

private def pairLp {ι₂ ι₁ : Type*}
    (y : lp (fun _ : ι₂ => ℂ) 2) (x : lp (fun _ : ι₁ => ℂ) 2) :
    lp (fun _ : ι₂ ⊕ ι₁ => ℂ) 2 :=
  ⟨Sum.elim (y : ι₂ → ℂ) (x : ι₁ → ℂ), by
    apply memℓp_gen
    have hy : Summable (fun j : ι₂ => ‖(y : ι₂ → ℂ) j‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
    have hx : Summable (fun i : ι₁ => ‖(x : ι₁ → ℂ) i‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
    exact Summable.sum (fun s : ι₂ ⊕ ι₁ => ‖Sum.elim (y : ι₂ → ℂ) (x : ι₁ → ℂ) s‖ ^ (2 : ℝ≥0∞).toReal)
      hy hx⟩

private lemma pairLp_inl {ι₂ ι₁ : Type*} (y : lp (fun _ : ι₂ => ℂ) 2)
    (x : lp (fun _ : ι₁ => ℂ) 2) (j : ι₂) :
    (pairLp y x : ι₂ ⊕ ι₁ → ℂ) (Sum.inl j) = y j := rfl

private lemma pairLp_inr {ι₂ ι₁ : Type*} (y : lp (fun _ : ι₂ => ℂ) 2)
    (x : lp (fun _ : ι₁ => ℂ) 2) (i : ι₁) :
    (pairLp y x : ι₂ ⊕ ι₁ → ℂ) (Sum.inr i) = x i := rfl

private lemma inner_pairLp {ι₂ ι₁ : Type*}
    (y₁ y₂ : lp (fun _ : ι₂ => ℂ) 2) (x₁ x₂ : lp (fun _ : ι₁ => ℂ) 2) :
    ⟪pairLp y₁ x₁, pairLp y₂ x₂⟫_ℂ = ⟪y₁, y₂⟫_ℂ + ⟪x₁, x₂⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (lp.summable_inner (𝕜 := ℂ) y₁ y₂).tsum_sum (lp.summable_inner (𝕜 := ℂ) x₁ x₂)

private def halmosInl (ι₂ ι₁ : Type*) :
    lp (fun _ : ι₂ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ ⊕ ι₁ => ℂ) 2 where
  toFun y := pairLp y 0
  map_add' y₁ y₂ := by
    ext s; cases s with
    | inl j => rfl
    | inr i => change (0 : ℂ) = 0 + 0; ring
  map_smul' α y := by
    ext s; cases s with
    | inl j => rfl
    | inr i => change (0 : ℂ) = α * 0; ring
  norm_map' y := by
    let z0 : lp (fun _ : ι₁ => ℂ) 2 := 0
    change ‖pairLp y z0‖ = ‖y‖
    have hsq : ‖pairLp y z0‖ ^ 2 = ‖y‖ ^ 2 := by
      have h1 : (⟪pairLp y z0, pairLp y z0⟫_ℂ).re = ‖pairLp y z0‖ ^ 2 := by
        have h0 : ⟪pairLp y z0, pairLp y z0⟫_ℂ = ((‖pairLp y z0‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h0, Complex.ofReal_re]
      have h2 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
        have h0 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h0, Complex.ofReal_re]
      rw [← h1, ← h2, inner_pairLp, inner_zero_right, add_zero]
    nlinarith [norm_nonneg (pairLp y z0), norm_nonneg y]

private def halmosLift {ι₁ ι₂ : Type*}
    (C : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2) (hC : ‖C‖ ≤ 1) :
    lp (fun _ : ι₁ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ ⊕ ι₁ => ℂ) 2 :=
  let B : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₁ => ℂ) 2 :=
    (ContinuousLinearMap.adjoint C).comp C
  have hB_norm : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖ContinuousLinearMap.adjoint C‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖C‖ * ‖C‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul hC hC (norm_nonneg C) zero_le_one
      _ = 1 := one_mul 1
  have hB_sa : ContinuousLinearMap.adjoint B = B := by
    dsimp only [B]; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  let D := sqrtOneSub B
  { toFun := fun x => pairLp (C x) (D x)
    map_add' := fun x₁ x₂ => by
      ext s; cases s with
      | inl j => change C (x₁ + x₂) j = C x₁ j + C x₂ j; rw [map_add]; rfl
      | inr i => change D (x₁ + x₂) i = D x₁ i + D x₂ i; rw [map_add]; rfl
    map_smul' := fun α x => by
      ext s; cases s with
      | inl j => change C (α • x) j = α * C x j; rw [map_smul]; rfl
      | inr i => change D (α • x) i = α * D x i; rw [map_smul]; rfl
    norm_map' := fun x => by
      change ‖pairLp (C x) (D x)‖ = ‖x‖
      have hsq : ‖pairLp (C x) (D x)‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 : (⟪pairLp (C x) (D x), pairLp (C x) (D x)⟫_ℂ).re = ‖pairLp (C x) (D x)‖ ^ 2 := by
          have h0 : ⟪pairLp (C x) (D x), pairLp (C x) (D x)⟫_ℂ = ((‖pairLp (C x) (D x)‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [h0, Complex.ofReal_re]
        have h2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
          have h0 : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [h0, Complex.ofReal_re]
        have hinner_eq : ⟪C x, C x⟫_ℂ + ⟪D x, D x⟫_ℂ = ⟪x, x⟫_ℂ := by
          have hC_in : ⟪C x, C x⟫_ℂ = ⟪x, B x⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
          have hD_in : ⟪D x, D x⟫_ℂ = ⟪x, (1 - B) x⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, sqrtOneSub_adjoint hB_norm hB_sa]
            change ⟪x, (D * D) x⟫_ℂ = ⟪x, (1 - B) x⟫_ℂ
            rw [sqrtOneSub_sq hB_norm]
          rw [hC_in, hD_in, ← inner_add_right]; simp
        rw [← h1, ← h2, inner_pairLp, hinner_eq]
      nlinarith [norm_nonneg (pairLp (C x) (D x)), norm_nonneg x] }

/-- **Halmos Contraction Positivity Preservation**: for every contraction
`C : ℓ²(ι₁; ℂ) →L ℓ²(ι₂; ℂ)` (`‖C‖ ≤ 1`) commuting with coordinatewise conjugation `conjLp`,
the Q-space second quantization `gammaQContraction C hC` preserves `IsNonnegQ`. -/
theorem gammaQContraction_positivityPreserving {ι₁ ι₂ : Type*}
    {C : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2}
    (hC : ‖C‖ ≤ 1) (hC_real : ∀ z, C (conjLp z) = conjLp (C z))
    (F : Lp ℂ 2 (qMeasure ι₁)) (hF : IsNonnegQ F) :
    IsNonnegQ (gammaQContraction C hC F) := by
  let B : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₁ => ℂ) 2 :=
    (ContinuousLinearMap.adjoint C).comp C
  have hB_norm : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖ContinuousLinearMap.adjoint C‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖C‖ * ‖C‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul hC hC (norm_nonneg C) zero_le_one
      _ = 1 := one_mul 1
  have hB_real : ∀ z, B (conjLp z) = conjLp (B z) := fun z => by
    dsimp only [B, ContinuousLinearMap.comp_apply]
    rw [hC_real z, adjoint_comm_conjLp hC_real]
  let V₁ := halmosInl ι₂ ι₁
  let W := halmosLift C hC
  have hV₁_real : ∀ y, V₁ (conjLp y) = conjLp (V₁ y) := fun y => by
    ext s; cases s with
    | inl j => rfl
    | inr i => change (0 : ℂ) = starRingEnd ℂ 0; simp
  have hW_real : ∀ x, W (conjLp x) = conjLp (W x) := fun x => by
    ext s; cases s with
    | inl j => change C (conjLp x) j = starRingEnd ℂ (C x j); rw [hC_real x]; rfl
    | inr i => change sqrtOneSub B (conjLp x) i = starRingEnd ℂ (sqrtOneSub B x i)
               rw [sqrtOneSub_comm_conjLp hB_norm hB_real x]; rfl
  -- Factor `C = V₁† ∘ W`
  have hfactor : C = (ContinuousLinearMap.adjoint V₁.toContinuousLinearMap).comp W.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x => ?_
    refine ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪y, C x⟫_ℂ = ⟪pairLp y 0, pairLp (C x) (sqrtOneSub B x)⟫_ℂ
    rw [inner_pairLp, inner_zero_left, add_zero]
  -- Factor `gammaQContraction C hC = (gammaQIsometry V₁)† ∘ (gammaQIsometry W)`
  have hQfactor : gammaQContraction C hC =
      (ContinuousLinearMap.adjoint (gammaQIsometry V₁).toContinuousLinearMap).comp
        (gammaQIsometry W).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun G => ?_
    refine ext_inner_left ℂ fun H => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪H, wisEquivLp ι₂ (secondQuantContraction C hC ((wisEquivLp ι₁).symm G))⟫_ℂ =
      ⟪wisEquivLp (ι₂ ⊕ ι₁) (secondQuantIsometry V₁ ((wisEquivLp ι₂).symm H)),
        wisEquivLp (ι₂ ⊕ ι₁) (secondQuantIsometry W ((wisEquivLp ι₁).symm G))⟫_ℂ
    rw [(wisEquivLp (ι₂ ⊕ ι₁)).inner_map_map]
    have hL : ⟪H, wisEquivLp ι₂ (secondQuantContraction C hC ((wisEquivLp ι₁).symm G))⟫_ℂ =
        ⟪(wisEquivLp ι₂).symm H, secondQuantContraction C hC ((wisEquivLp ι₁).symm G)⟫_ℂ := by
      conv_lhs => rw [← (wisEquivLp ι₂).apply_symm_apply H]
      exact (wisEquivLp ι₂).inner_map_map _ _
    rw [hL]
    have hV₁_norm : ‖V₁.toContinuousLinearMap‖ ≤ 1 := V₁.norm_toContinuousLinearMap_le
    have hW_norm : ‖W.toContinuousLinearMap‖ ≤ 1 := W.norm_toContinuousLinearMap_le
    have hV₁adj_norm : ‖ContinuousLinearMap.adjoint V₁.toContinuousLinearMap‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hV₁_norm
    have hsq_eq : secondQuantContraction C hC =
        (ContinuousLinearMap.adjoint (secondQuantIsometry V₁).toContinuousLinearMap).comp
          (secondQuantIsometry W).toContinuousLinearMap := by
      have h1 := secondQuantContraction_comp (ContinuousLinearMap.adjoint V₁.toContinuousLinearMap)
        hV₁adj_norm W.toContinuousLinearMap hW_norm
      have h2 := secondQuantContraction_adjoint V₁.toContinuousLinearMap hV₁_norm
      ext ψ n
      have hCeq : secondQuantContraction C hC ψ n =
          secondQuantContraction
            ((ContinuousLinearMap.adjoint V₁.toContinuousLinearMap).comp W.toContinuousLinearMap)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul hV₁adj_norm hW_norm (norm_nonneg _) zero_le_one).trans (by norm_num))) ψ n := by
        simp only [secondQuantContraction_apply, hfactor]
      rw [hCeq, h1, ← h2]
      rfl
    rw [hsq_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hQfactor, ContinuousLinearMap.comp_apply]
  exact adjoint_preserves_isNonnegQ (gammaQIsometry V₁).toContinuousLinearMap
    (gammaQIsometry_positivityPreserving hV₁_real) _
    (gammaQIsometry_positivityPreserving hW_real F hF)

end PauliFierzUV.Foundations.Gaussian
