import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert-Space and Banach-Space Versions of Gaussian Fields

This file constructs measurable Hilbert-space and Banach-space versions of centered Gaussian
fields on `(QSpace ι, qMeasure ι)`:

1. **Coordinate-weighted vectors (`coordSmulLp`)**: for any `i : ι` and `v : E` in a complex
   Hilbert space `E`, `coordSmulLp i v : Lp E 2 (qMeasure ι)` represents `q ↦ (q i : ℂ) • v`,
   satisfying exact orthogonality `⟪coordSmulLp i v, coordSmulLp j w⟫ = δ_{ij} ⟪v, w⟫`.
2. **Hilbert-space Gaussian series (`hilbertGaussianSeries`)**: for any square-summable family
   `c : ι → E` (`Summable fun i => ‖c i‖ ^ 2`), the orthogonal series `∑' i, coordSmulLp i (c i)`
   converges in `Lp E 2 (qMeasure ι)` with exact isometry
   `‖hilbertGaussianSeries c hc‖² = ∑' i, ‖c i‖²`, linearity (`A_q = Ã_q + R_q`), and exact
   intertwining with every continuous linear functional `L : E →L[ℂ] ℂ`:
   `L.compLp (hilbertGaussianSeries c hc) = gaussField ι ⟨fun i => L (c i), _⟩`.
3. **Banach-space / smooth versions (`banachFieldVersion`)**: composing `hilbertGaussianSeries`
   with any bounded linear embedding `T : E →L[ℂ] F` into a complex Banach space `F` (such as
   the Sobolev embedding `H^{j+2}(B) ↪ C^j(B̄)`) produces an `Lp F 2 (qMeasure ι)` version whose
   composition with every continuous linear functional `φ : F →L[ℂ] ℂ` (such as point evaluation
   `ev_x` or partial derivative `∂^γ_x`) agrees a.e. with `gaussField` (and hence with the
   corresponding Segal field `qField`), and which preserves linear decompositions `A_q = Ã_q + R_q`
   simultaneously in `F` for `qMeasure ι`-a.e. `q`.
4. **Concrete `L²(B)` field version (`l2FieldVersion`)**: specializing `E = Lp 𝔎 2 ν` (for any
   measure space `(B, ν)` and finite-dimensional or separable Hilbert fiber `𝔎`, e.g. `ℂ` or
   `EuclideanSpace ℂ (Fin 3)`), requires no Sobolev embedding and provides almost-sure `L²(B)`
   convergence of finite-rank orthonormal-basis projections `Π_N(1_B A) → 1_B A`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace PauliFierzUV.Foundations.Gaussian

open PauliFierzUV.Foundations.Fock

/-! ### 1. Coordinate-Weighted Hilbert-Valued `L²` Vectors -/

section HilbertSeries

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Single Gaussian coordinate multiplied by a vector `v : E`, as an element of
`Lp E 2 (qMeasure ι)` representing `q ↦ (q i : ℂ) • v`. -/
def coordSmulLp (i : ι) (v : E) : Lp E 2 (qMeasure ι) :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp (coordLp i)

lemma coordSmulLp_coeFn (i : ι) (v : E) :
    (coordSmulLp (ι := ι) i v : QSpace ι → E) =ᵐ[qMeasure ι] fun q => (q i : ℂ) • v := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp (coordLp i),
    coordLp_coeFn i] with q h1 h2
  change ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp (coordLp i) : QSpace ι → E) q = _
  rw [h1, ContinuousLinearMap.toSpanSingleton_apply, h2]

lemma coordSmulLp_add (i : ι) (v w : E) :
    coordSmulLp (ι := ι) i (v + w) = coordSmulLp i v + coordSmulLp i w := by
  apply Lp.ext
  filter_upwards [coordSmulLp_coeFn i (v + w), Lp.coeFn_add (coordSmulLp i v) (coordSmulLp i w),
    coordSmulLp_coeFn i v, coordSmulLp_coeFn i w] with q h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, smul_add]

lemma coordSmulLp_smul (i : ι) (α : ℂ) (v : E) :
    coordSmulLp (ι := ι) i (α • v) = α • coordSmulLp i v := by
  apply Lp.ext
  filter_upwards [coordSmulLp_coeFn i (α • v), Lp.coeFn_smul α (coordSmulLp i v),
    coordSmulLp_coeFn i v] with q h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_comm]

/-- Exact orthogonality of `coordSmulLp` in the Hilbert space `Lp E 2 (qMeasure ι)`:
`⟪coordSmulLp i v, coordSmulLp j w⟫ = δ_{ij} ⟪v, w⟫`. -/
theorem inner_coordSmulLp [DecidableEq ι] (i j : ι) (v w : E) :
    ⟪coordSmulLp (ι := ι) i v, coordSmulLp (ι := ι) j w⟫_ℂ =
      if i = j then ⟪v, w⟫_ℂ else 0 := by
  rw [L2.inner_def (𝕜 := ℂ)]
  have hcongr : ∫ q : QSpace ι,
      ⟪(coordSmulLp (ι := ι) i v : QSpace ι → E) q, (coordSmulLp (ι := ι) j w : QSpace ι → E) q⟫_ℂ
        ∂qMeasure ι =
      (∫ q : QSpace ι, ⟪(coordLp (ι := ι) i : QSpace ι → ℂ) q,
        (coordLp (ι := ι) j : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι) * ⟪v, w⟫_ℂ := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [coordSmulLp_coeFn i v, coordSmulLp_coeFn j w, coordLp_coeFn i, coordLp_coeFn j]
      with q h1 h2 h3 h4
    rw [h1, h2, h3, h4, inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  rw [hcongr, ← L2.inner_def (𝕜 := ℂ) (coordLp i) (coordLp j), inner_coordLp]
  split_ifs <;> simp

@[simp]
theorem norm_coordSmulLp (i : ι) (v : E) :
    ‖coordSmulLp (ι := ι) i v‖ = ‖v‖ := by
  classical
  have hsq : ‖coordSmulLp (ι := ι) i v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := inner_coordSmulLp (ι := ι) i i v v
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    exact Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg (coordSmulLp (ι := ι) i v), norm_nonneg v]

/-- Any bounded linear map `T : E →L[ℂ] F` commutes with `coordSmulLp`. -/
lemma compLp_coordSmulLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (i : ι) (v : E) :
    T.compLp (coordSmulLp (ι := ι) i v) =
      (ContinuousLinearMap.toSpanSingleton ℂ (T v)).compLp (coordLp i) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLp (coordSmulLp i v), coordSmulLp_coeFn i v,
    (ContinuousLinearMap.toSpanSingleton ℂ (T v)).coeFn_compLp (coordLp i), coordLp_coeFn i]
    with q h1 h2 h3 h4
  rw [h1, h2, map_smul, h3, ContinuousLinearMap.toSpanSingleton_apply, h4]

/-- For any bounded linear functional `L : E →L[ℂ] ℂ`, `L.compLp (coordSmulLp i v) = L v • coordLp i`. -/
lemma functional_compLp_coordSmulLp (L : E →L[ℂ] ℂ) (i : ι) (v : E) :
    L.compLp (coordSmulLp (ι := ι) i v) = L v • coordLp i := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (coordSmulLp i v), coordSmulLp_coeFn i v,
    Lp.coeFn_smul (L v) (coordLp i), coordLp_coeFn i] with q h1 h2 h3 h4
  rw [h1, h2, map_smul, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, mul_comm]

/-- Finite Pythagorean identity for orthogonal Gaussian sums in `Lp E 2 (qMeasure ι)`. -/
theorem norm_sq_sum_coordSmulLp (s : Finset ι) (c : ι → E) :
    ‖∑ i ∈ s, coordSmulLp (ι := ι) i (c i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have hin : ⟪∑ i ∈ s, coordSmulLp (ι := ι) i (c i), ∑ j ∈ s, coordSmulLp (ι := ι) j (c j)⟫_ℂ =
      ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    have hterm : ∀ i ∈ s,
        ⟪coordSmulLp (ι := ι) i (c i), ∑ j ∈ s, coordSmulLp (ι := ι) j (c j)⟫_ℂ =
          ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i hi => by
      rw [inner_sum]
      simp_rw [inner_coordSmulLp]
      rw [Finset.sum_ite_eq s i (fun j => ⟪c i, c j⟫_ℂ), ite_eq_left hi,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum]
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
  exact Complex.ofReal_injective (by simpa using hin)

/-! ### 2. Orthogonal Gaussian Series in a Complete Hilbert Space `E` -/

variable [CompleteSpace E]

/-- Square-summability of `c : ι → E` implies unconditional summability of
`i ↦ coordSmulLp i (c i)` in `Lp E 2 (qMeasure ι)`. -/
theorem summable_coordSmulLp {c : ι → E} (hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    Summable fun i : ι => coordSmulLp (ι := ι) i (c i) := by
  classical
  rw [summable_iff_cauchySeq_finset]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 4 := by positivity
  have hcauchy := (summable_iff_cauchySeq_finset.mp hc)
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨s₀, hs₀⟩ := hcauchy (ε ^ 2 / 4) hε2
  refine ⟨s₀, fun s hs t ht => ?_⟩
  have hdiff_eq : (∑ i ∈ s, coordSmulLp (ι := ι) i (c i)) - ∑ i ∈ t, coordSmulLp (ι := ι) i (c i) =
      (∑ i ∈ s \ t, coordSmulLp (ι := ι) i (c i)) - ∑ i ∈ t \ s, coordSmulLp (ι := ι) i (c i) := by
    have hs_split : s = (s \ t) ∪ (s ∩ t) := (Finset.sdiff_union_inter s t).symm
    have ht_split : t = (t \ s) ∪ (s ∩ t) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter t s).symm
    have hdisj1 : Disjoint (s \ t) (s ∩ t) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hdisj2 : Disjoint (t \ s) (s ∩ t) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    have h1 : ∑ i ∈ s, coordSmulLp (ι := ι) i (c i) =
        (∑ i ∈ s \ t, coordSmulLp (ι := ι) i (c i)) + ∑ i ∈ s ∩ t, coordSmulLp (ι := ι) i (c i) := by
      rw [← Finset.sum_union hdisj1, ← hs_split]
    have h2 : ∑ i ∈ t, coordSmulLp (ι := ι) i (c i) =
        (∑ i ∈ t \ s, coordSmulLp (ι := ι) i (c i)) + ∑ i ∈ s ∩ t, coordSmulLp (ι := ι) i (c i) := by
      rw [← Finset.sum_union hdisj2, ← ht_split]
    rw [h1, h2]
    abel
  have hbound_sdiff : ∀ u v : Finset ι, s₀ ⊆ u → s₀ ⊆ v →
      ‖∑ i ∈ u \ v, coordSmulLp (ι := ι) i (c i)‖ < ε / 2 := by
    intro u v hu hv
    have hdisj : Disjoint (u \ v) s₀ := by
      rw [Finset.disjoint_left]
      intro x hx hxs₀
      exact (Finset.mem_sdiff.mp hx).2 (hv hxs₀)
    have hdist := hs₀ ((u \ v) ∪ s₀) Finset.subset_union_right s₀ le_rfl
    rw [Real.dist_eq, Finset.sum_union hdisj, add_sub_cancel_right,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hdist
    have hsq : ‖∑ i ∈ u \ v, coordSmulLp (ι := ι) i (c i)‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [norm_sq_sum_coordSmulLp]
      linarith
    nlinarith [norm_nonneg (∑ i ∈ u \ v, coordSmulLp (ι := ι) i (c i))]
  rw [dist_eq_norm, hdiff_eq]
  calc ‖(∑ i ∈ s \ t, coordSmulLp (ι := ι) i (c i)) - ∑ i ∈ t \ s, coordSmulLp (ι := ι) i (c i)‖
      ≤ ‖∑ i ∈ s \ t, coordSmulLp (ι := ι) i (c i)‖ + ‖∑ i ∈ t \ s, coordSmulLp (ι := ι) i (c i)‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hbound_sdiff s t hs ht) (hbound_sdiff t s ht hs)
    _ = ε := add_halves ε

/-- The Hilbert-space-valued Gaussian field `∑' i, q_i • c_i ∈ Lp E 2 (qMeasure ι)` associated
to a square-summable coefficient family `c : ι → E`. -/
def hilbertGaussianSeries (c : ι → E) (_hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    Lp E 2 (qMeasure ι) :=
  ∑' i : ι, coordSmulLp (ι := ι) i (c i)

lemma hasSum_hilbertGaussianSeries {c : ι → E} (hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    HasSum (fun i : ι => coordSmulLp (ι := ι) i (c i)) (hilbertGaussianSeries c hc) :=
  (summable_coordSmulLp hc).hasSum

/-- Exact isometry `‖hilbertGaussianSeries c hc‖² = ∑' i, ‖c i‖²`. -/
theorem norm_sq_hilbertGaussianSeries {c : ι → E} (hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    ‖hilbertGaussianSeries c hc‖ ^ 2 = ∑' i : ι, ‖c i‖ ^ 2 := by
  have h1 : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, coordSmulLp (ι := ι) i (c i)‖ ^ 2)
      atTop (𝓝 (‖hilbertGaussianSeries c hc‖ ^ 2)) :=
    (hasSum_hilbertGaussianSeries hc).norm.pow 2
  have h2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖c i‖ ^ 2) atTop (𝓝 (∑' i : ι, ‖c i‖ ^ 2)) :=
    hc.hasSum
  have heq : (fun s : Finset ι => ‖∑ i ∈ s, coordSmulLp (ι := ι) i (c i)‖ ^ 2) =
      fun s : Finset ι => ∑ i ∈ s, ‖c i‖ ^ 2 := funext fun s => norm_sq_sum_coordSmulLp s c
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Linearity of `hilbertGaussianSeries` under addition of coefficient families. -/
theorem hilbertGaussianSeries_add {c₁ c₂ : ι → E}
    (hc₁ : Summable fun i : ι => ‖c₁ i‖ ^ 2) (hc₂ : Summable fun i : ι => ‖c₂ i‖ ^ 2)
    (hc₁₂ : Summable fun i : ι => ‖c₁ i + c₂ i‖ ^ 2) :
    hilbertGaussianSeries (fun i => c₁ i + c₂ i) hc₁₂ =
      hilbertGaussianSeries c₁ hc₁ + hilbertGaussianSeries c₂ hc₂ := by
  have hsum := (hasSum_hilbertGaussianSeries hc₁).add (hasSum_hilbertGaussianSeries hc₂)
  have heq : (fun i : ι => coordSmulLp (ι := ι) i (c₁ i + c₂ i)) =
      fun i => coordSmulLp (ι := ι) i (c₁ i) + coordSmulLp (ι := ι) i (c₂ i) :=
    funext fun i => coordSmulLp_add i (c₁ i) (c₂ i)
  exact (hasSum_hilbertGaussianSeries hc₁₂).unique (heq ▸ hsum)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- Square-summability of a sum of two square-summable families in `E`. -/
lemma summable_norm_sq_add {c₁ c₂ : ι → E}
    (hc₁ : Summable fun i : ι => ‖c₁ i‖ ^ 2) (hc₂ : Summable fun i : ι => ‖c₂ i‖ ^ 2) :
    Summable fun i : ι => ‖c₁ i + c₂ i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hc₁.add hc₂).mul_left 2)
  have htr := norm_add_le (c₁ i) (c₂ i)
  nlinarith [norm_nonneg (c₁ i), norm_nonneg (c₂ i), norm_nonneg (c₁ i + c₂ i),
    sq_nonneg (‖c₁ i‖ - ‖c₂ i‖)]

omit [CompleteSpace E] in
/-- Square-summability of `i ↦ L (c i)` for any bounded linear functional `L : E →L[ℂ] ℂ`. -/
lemma memℓp_functional_comp {c : ι → E} (hc : Summable fun i : ι => ‖c i‖ ^ 2) (L : E →L[ℂ] ℂ) :
    Memℓp (fun i : ι => L (c i)) 2 := by
  refine memℓp_gen ?_
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp_rw [hr, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (hc.mul_left (‖L‖ ^ 2))
  have hb := L.le_opNorm (c i)
  nlinarith [norm_nonneg (L (c i)), norm_nonneg L, norm_nonneg (c i)]

/-- **Functional intertwining**: applying any continuous linear functional `L : E →L[ℂ] ℂ` to
`hilbertGaussianSeries c hc` yields the scalar Gaussian field `gaussField ι ⟨fun i => L (c i), _⟩`. -/
theorem functional_compLp_hilbertGaussianSeries {c : ι → E}
    (hc : Summable fun i : ι => ‖c i‖ ^ 2) (L : E →L[ℂ] ℂ) :
    L.compLp (hilbertGaussianSeries c hc) =
      gaussField ι ⟨fun i : ι => L (c i), memℓp_functional_comp hc L⟩ := by
  classical
  let z : lp (fun _ : ι => ℂ) 2 := ⟨fun i : ι => L (c i), memℓp_functional_comp hc L⟩
  have h1 : HasSum (fun i : ι => L (c i) • coordLp (ι := ι) i)
      (L.compLp (hilbertGaussianSeries c hc)) := by
    have hmap := (hasSum_hilbertGaussianSeries hc).map (L.compLpL 2 (qMeasure ι))
      (L.compLpL 2 (qMeasure ι)).continuous
    refine hmap.congr_fun fun i => ?_
    exact (functional_compLp_coordSmulLp L i (c i)).symm
  have h2 : HasSum (fun i : ι => L (c i) • coordLp (ι := ι) i) (gaussField ι z) := by
    have hz : HasSum (fun i : ι => L (c i) • lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)) z := by
      have hstd := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) z
      refine hstd.congr_fun fun i => ?_
      ext j
      by_cases hji : j = i
      · subst hji; simp [lp.single_apply, z]
      · simp [lp.single_apply, Pi.single_eq_of_ne hji, z]
    have hmap := hz.map (gaussField ι).toLinearMap (gaussField ι).continuous
    refine hmap.congr_fun fun i => ?_
    change L (c i) • coordLp i = gaussField ι (L (c i) • lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ))
    rw [map_smul, gaussField_single]
  exact h1.unique h2

/-- Almost-everywhere pointwise version of `functional_compLp_hilbertGaussianSeries`. -/
theorem functional_apply_hilbertGaussianSeries_ae {c : ι → E}
    (hc : Summable fun i : ι => ‖c i‖ ^ 2) (L : E →L[ℂ] ℂ) :
    (fun q : QSpace ι => L ((hilbertGaussianSeries c hc : QSpace ι → E) q)) =ᵐ[qMeasure ι]
      (gaussField ι ⟨fun i : ι => L (c i), memℓp_functional_comp hc L⟩ : QSpace ι → ℂ) := by
  filter_upwards [L.coeFn_compLp (hilbertGaussianSeries c hc),
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 (qMeasure ι) => (u : QSpace ι → ℂ))
      (functional_compLp_hilbertGaussianSeries hc L))] with q h1 h2
  rw [← h1, h2]

/-! ### 3. Banach-Space and Smooth Field Versions via Bounded Linear Embeddings -/

/-- Pushforward of a Hilbert-space Gaussian series along a continuous linear map `T : E →L[ℂ] F`
into a Banach space `F` (e.g. a Sobolev embedding `H^{j+2}(B) ↪ C^j(B̄)`). -/
def banachFieldVersion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (c : ι → E) (hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    Lp F 2 (qMeasure ι) :=
  T.compLp (hilbertGaussianSeries c hc)

/-- Almost-everywhere evaluation of a Banach-space field version under any continuous linear
functional `φ : F →L[ℂ] ℂ` (e.g. point evaluation `ev_x` or partial derivative `∂^γ_x`) agrees
with the corresponding scalar Gaussian field `gaussField`. -/
theorem banachFieldVersion_functional_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {c : ι → E} (hc : Summable fun i : ι => ‖c i‖ ^ 2) (φ : F →L[ℂ] ℂ) :
    (fun q : QSpace ι => φ ((banachFieldVersion T c hc : QSpace ι → F) q)) =ᵐ[qMeasure ι]
      (gaussField ι ⟨fun i : ι => φ (T (c i)), memℓp_functional_comp hc (φ.comp T)⟩ : QSpace ι → ℂ) := by
  filter_upwards [T.coeFn_compLp (hilbertGaussianSeries c hc),
    functional_apply_hilbertGaussianSeries_ae hc (φ.comp T)] with q h1 h2
  rw [banachFieldVersion]
  change φ ((T.compLp (hilbertGaussianSeries c hc) : QSpace ι → F) q) = _
  rw [h1]
  exact h2

/-- Almost-everywhere additivity of Banach-space field versions (`A_q = Ã_q + R_q` simultaneously
in `F`, e.g. in `C^j(B̄)`, for `qMeasure ι`-a.e. `q`). -/
theorem banachFieldVersion_add_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {c₁ c₂ : ι → E}
    (hc₁ : Summable fun i : ι => ‖c₁ i‖ ^ 2) (hc₂ : Summable fun i : ι => ‖c₂ i‖ ^ 2)
    (hc₁₂ : Summable fun i : ι => ‖c₁ i + c₂ i‖ ^ 2) :
    (banachFieldVersion T (fun i => c₁ i + c₂ i) hc₁₂ : QSpace ι → F) =ᵐ[qMeasure ι]
      fun q => (banachFieldVersion T c₁ hc₁ : QSpace ι → F) q +
        (banachFieldVersion T c₂ hc₂ : QSpace ι → F) q := by
  have heq : banachFieldVersion T (fun i => c₁ i + c₂ i) hc₁₂ =
      banachFieldVersion T c₁ hc₁ + banachFieldVersion T c₂ hc₂ := by
    rw [banachFieldVersion, banachFieldVersion, banachFieldVersion,
      hilbertGaussianSeries_add hc₁ hc₂ hc₁₂]
    exact (T.compLpₗ 2 (qMeasure ι)).map_add _ _
  rw [heq]
  exact Lp.coeFn_add _ _

/-- Almost-sure convergence of a subsequence of finite-mode partial sums in `F` for countable
`ι = ℕ`, giving a concrete Banach-space limit version for `qMeasure ℕ`-a.e. `q`. -/
theorem banachFieldVersion_exists_ae_tendsto_subseq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {c : ℕ → E} (hc : Summable fun n : ℕ => ‖c n‖ ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ q : QSpace ℕ ∂qMeasure ℕ,
        Tendsto (fun k => ∑ n ∈ Finset.range (φ k), (q n : ℂ) • T (c n)) atTop
          (𝓝 ((banachFieldVersion T c hc : QSpace ℕ → F) q)) := by
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (ContinuousLinearMap.toSpanSingleton ℂ (T (c n))).compLp (coordLp n))
      atTop (𝓝 (banachFieldVersion T c hc)) := by
    have h1 := (hasSum_hilbertGaussianSeries hc).tendsto_sum_nat
    have h2 := ((T.compLpL 2 (qMeasure ℕ)).continuous.tendsto _).comp h1
    refine h2.congr fun N => ?_
    change (T.compLpₗ 2 (qMeasure ℕ)) (∑ n ∈ Finset.range N, coordSmulLp n (c n)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => compLp_coordSmulLp T n (c n)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsum).exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_⟩
  have hcoe_N : ∀ N : ℕ,
      ((∑ n ∈ Finset.range N,
          (ContinuousLinearMap.toSpanSingleton ℂ (T (c n))).compLp (coordLp n) : Lp F 2 (qMeasure ℕ)) :
        QSpace ℕ → F) =ᵐ[qMeasure ℕ]
        fun q => ∑ n ∈ Finset.range N, (q n : ℂ) • T (c n) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero F 2 (qMeasure ℕ)
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add
          (∑ n ∈ Finset.range M,
            (ContinuousLinearMap.toSpanSingleton ℂ (T (c n))).compLp (coordLp n))
          ((ContinuousLinearMap.toSpanSingleton ℂ (T (c M))).compLp (coordLp M)),
        ih,
        (ContinuousLinearMap.toSpanSingleton ℂ (T (c M))).coeFn_compLp (coordLp M),
        coordLp_coeFn M] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, ContinuousLinearMap.toSpanSingleton_apply, h4]
  filter_upwards [hφ_ae, ae_all_iff.mpr hcoe_N] with q hq hcoe
  exact hq.congr fun k => hcoe (φ k)

end HilbertSeries

/-! ### 4. Concrete `L²(B)` Field Version and Finite-Rank ONB Projection Convergence -/

section L2FieldVersion

variable {ι B 𝔎 : Type*} [MeasurableSpace B] {ν : Measure B}
variable [NormedAddCommGroup 𝔎] [InnerProductSpace ℂ 𝔎] [CompleteSpace 𝔎]

/-- Concrete `L²(B; 𝔎)`-valued Gaussian field version `A_q ∈ Lp (Lp 𝔎 2 ν) 2 (qMeasure ι)`
associated to a square-summable family of modes `c : ι → Lp 𝔎 2 ν` (requires no Sobolev
embedding). -/
def l2FieldVersion (c : ι → Lp 𝔎 2 ν) (hc : Summable fun i : ι => ‖c i‖ ^ 2) :
    Lp (Lp 𝔎 2 ν) 2 (qMeasure ι) :=
  hilbertGaussianSeries c hc

/-- Pairing `l2FieldVersion c hc` with any test vector `g : Lp 𝔎 2 ν` yields the scalar
Gaussian field `gaussField ι ⟨fun i => ⟪g, c i⟫_ℂ, _⟩` a.e. -/
theorem inner_l2FieldVersion_ae {c : ι → Lp 𝔎 2 ν} (hc : Summable fun i : ι => ‖c i‖ ^ 2)
    (g : Lp 𝔎 2 ν) :
    (fun q : QSpace ι => ⟪g, (l2FieldVersion c hc : QSpace ι → Lp 𝔎 2 ν) q⟫_ℂ) =ᵐ[qMeasure ι]
      (gaussField ι ⟨fun i : ι => ⟪g, c i⟫_ℂ,
        memℓp_functional_comp hc (innerSL ℂ g)⟩ : QSpace ι → ℂ) :=
  functional_apply_hilbertGaussianSeries_ae hc (innerSL ℂ g)

omit [CompleteSpace 𝔎] in
/-- Almost-sure and `L²(qMeasure ι; L²(B))` convergence of finite-rank orthonormal-basis
projections `Π_N(A_q) = ∑_{k < N} ⟪e_k, A_q⟫ e_k → A_q` for any countable Hilbert basis
`e : HilbertBasis ℕ ℂ (Lp 𝔎 2 ν)`. -/
theorem l2FieldVersion_onb_proj_tendsto_ae {c : ι → Lp 𝔎 2 ν}
    (hc : Summable fun i : ι => ‖c i‖ ^ 2) (e : HilbertBasis ℕ ℂ (Lp 𝔎 2 ν)) :
    ∀ᵐ q : QSpace ι ∂qMeasure ι,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
          ⟪e k, (l2FieldVersion c hc : QSpace ι → Lp 𝔎 2 ν) q⟫_ℂ • e k)
        atTop (𝓝 ((l2FieldVersion c hc : QSpace ι → Lp 𝔎 2 ν) q)) :=
  ae_of_all _ fun q => by
    have h := (e.hasSum_repr ((l2FieldVersion c hc : QSpace ι → Lp 𝔎 2 ν) q)).tendsto_sum_nat
    simpa only [e.repr_apply_apply] using h

end L2FieldVersion

end PauliFierzUV.Foundations.Gaussian
