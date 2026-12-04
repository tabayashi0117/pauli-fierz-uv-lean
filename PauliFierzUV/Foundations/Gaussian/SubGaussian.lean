import PauliFierzUV.Foundations.Gaussian.PositivityDiamagnetic

/-!
# Sub-Gaussian Domination for Minimal-Coupling Pauli–Fierz Fiber Hamiltonians

This module proves the free-vacuum sub-Gaussian domination inequality for the zero-momentum
minimal-coupling fiber Hamiltonian `H(0)` directly from the Chernoff–Trotter functional integral
constructed in `ChernoffPF.lean` and the Perron–Frobenius convergence theorem in
`PositivityDiamagnetic.lean`:

1. **Weighted `L²`-Lintegral Lower Semicontinuity (`Section 1`)**:
   - `lintegral_weight_mul_sq_le_of_tendsto_Lp`: passing an `ENNReal` weighted `L²`-moment bound
     through arbitrary `L²`-norm convergence via bounded multiplication operators `qMulOp` and
     monotone convergence (no subsequences required).
2. **Exact Two-Path Gaussian MGF Identity (`Section 2`)**:
   - `norm_wisEquiv_exp_smul_expVec_neg_I_ae`: for `J`-real `α`, the pointwise modulus of
     `wisEquiv (exp(R) • expVec (-i α))` is identically `exp(R + ‖α‖² / 2)` a.e.
   - `integral_exp_qField_mul_wickExp`: exact MGF evaluation
     `∫ exp(s φ_Q(h)) · conj(E_{-i α₁}) · E_{-i α₂} = exp(s² ‖h‖² / 2 + ⟪α₁, α₂⟫ + i s ⟪h, α₁ - α₂⟫)`.
3. **Chernoff Path Representation and Stepwise Sub-Gaussian Bound (`Section 3`)**:
   - Nested Gaussian path space `GaussPath d m` with invariant `R + ‖α‖² / 2 ≤ 0` and `J.IsReal α`.
   - `chernoffStep_pow_vacuum_eq_integral`: exact Bochner-integral representation of
     `(D.chernoffStep 0 τ ^ m) (vacuum ℌ)` as a probability mixture of coherent states with norm `≤ 1`.
   - `subgaussian_domination_chernoff_pow`: exact sub-Gaussian domination for `(D.chernoffStep 0 τ ^ m) Ω`
     via bounded multiplier truncation `qMulOp` and dominated convergence.
4. **Heat Semigroup, Ground State, and Quadratic Tail Bounds (`Section 4`)**:
   - `subgaussian_domination_expNegSemigroup` and `subgaussian_domination_heatApproxState`.
   - `subgaussian_domination_ground_state`: for every `J`-real `h : ℌ` and `s : ℝ`,
     `∫⁻ q, exp(s φ_Q(h)(q)) |wisEquiv ψ₀(q)|² ≤ exp(s² ‖h‖² / 2)`.
   - `subgaussian_quadratic_bound` and `subgaussian_multi_quadratic_bound`: Tonelli Gaussian
     linearization bounds for quadratic field observables `exp(β φ_Q(h)²)` and `exp(β ∑_m φ_Q(h_m)²)`.
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Operators

namespace PauliFierzUV.Foundations.Gaussian

/-! ### Section 1: Lower Semicontinuity of Weighted `L²`-Lintegrals -/

section WeightedLintegralLSC

variable {ι : Type*}

/-- Bounded nonnegative measurable weight `w_N := min w N` satisfies the exact `qMulOp` identity
`∫⁻ q, min (w q) N * ‖F q‖ₑ ^ 2 = ENNReal.ofReal (Re ⟪F, qMulOp (min w N) F⟫)`. -/
private lemma lintegral_min_weight_mul_sq_eq_inner
    {w : QSpace ι → ℝ≥0∞} (hw_meas : AEMeasurable w (qMeasure ι)) (N : ℕ)
    (F : Lp ℂ 2 (qMeasure ι)) :
    let wN : QSpace ι → ℂ := fun q => (((min (w q) (N : ℝ≥0∞)).toReal : ℝ) : ℂ)
    have hwN_lp : MemLp wN ⊤ (qMeasure ι) := by
      refine memLp_top_of_bound
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hw_meas.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable))
        (N : ℝ) (Eventually.of_forall fun q => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : min (w q) (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) := min_le_right _ _
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) hle
    ∫⁻ q : QSpace ι, min (w q) (N : ℝ≥0∞) * ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι =
      ENNReal.ofReal ((⟪F, qMulOp wN hwN_lp F⟫_ℂ).re) := by
  intro wN hwN_lp
  have hreal_nonneg : ∀ᵐ q ∂qMeasure ι, (wN q).im = 0 ∧ 0 ≤ (wN q).re :=
    Eventually.of_forall fun q => ⟨Complex.ofReal_im _, ENNReal.toReal_nonneg⟩
  have hinner_eq : (⟪F, qMulOp wN hwN_lp F⟫_ℂ).re =
      ∫ q : QSpace ι, (min (w q) (N : ℝ≥0∞)).toReal * ‖(F : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner F (qMulOp wN hwN_lp F))]
    refine integral_congr_ae ?_
    filter_upwards [qMulOp_coeFn wN hwN_lp F] with q hq
    change (⟪(F : QSpace ι → ℂ) q, (qMulOp wN hwN_lp F : QSpace ι → ℂ) q⟫_ℂ).re = _
    rw [hq, RCLike.inner_apply]
    have hprod : wN q * (F : QSpace ι → ℂ) q * starRingEnd ℂ ((F : QSpace ι → ℂ) q) =
        (((min (w q) (N : ℝ≥0∞)).toReal * ‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [wN]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hprod, Complex.ofReal_re]
  have hint : Integrable (fun q : QSpace ι =>
      (min (w q) (N : ℝ≥0∞)).toReal * ‖(F : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner F (qMulOp wN hwN_lp F))).congr ?_
    filter_upwards [qMulOp_coeFn wN hwN_lp F] with q hq
    change (⟪(F : QSpace ι → ℂ) q, (qMulOp wN hwN_lp F : QSpace ι → ℂ) q⟫_ℂ).re = _
    rw [hq, RCLike.inner_apply]
    have hprod : wN q * (F : QSpace ι → ℂ) q * starRingEnd ℂ ((F : QSpace ι → ℂ) q) =
        (((min (w q) (N : ℝ≥0∞)).toReal * ‖(F : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [wN]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hprod, Complex.ofReal_re]
  rw [hinner_eq, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun q => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  refine lintegral_congr fun q => ?_
  have hfin : min (w q) (N : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

/-- **Weighted `L²`-Lintegral Lower Semicontinuity**: if `F_a → F` in `Lp ℂ 2 (qMeasure ι)` along
a `NeBot` filter `l`, `C_a → C`, and `∫⁻ q, w q * ‖F_a q‖ₑ ^ 2 ≤ ENNReal.ofReal (C_a)` eventually,
then `∫⁻ q, w q * ‖F q‖ₑ ^ 2 ≤ ENNReal.ofReal C`. -/
theorem lintegral_weight_mul_sq_le_of_tendsto_Lp {α : Type*} {l : Filter α} [NeBot l]
    {w : QSpace ι → ℝ≥0∞} (hw_meas : AEMeasurable w (qMeasure ι))
    (hw_fin : ∀ᵐ q ∂qMeasure ι, w q ≠ ⊤)
    {F_seq : α → Lp ℂ 2 (qMeasure ι)} {F : Lp ℂ 2 (qMeasure ι)}
    (hF : Tendsto F_seq l (𝓝 F))
    {C_seq : α → ℝ} {C : ℝ} (hC : Tendsto C_seq l (𝓝 C))
    (hbd : ∀ᶠ a in l,
      ∫⁻ q : QSpace ι, w q * ‖(F_seq a : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
        ENNReal.ofReal (C_seq a)) :
    ∫⁻ q : QSpace ι, w q * ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal C := by
  have hstep : ∀ N : ℕ,
      ∫⁻ q : QSpace ι, min (w q) (N : ℝ≥0∞) * ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
        ENNReal.ofReal C := by
    intro N
    let wN : QSpace ι → ℂ := fun q => (((min (w q) (N : ℝ≥0∞)).toReal : ℝ) : ℂ)
    have hwN_lp : MemLp wN ⊤ (qMeasure ι) := by
      refine memLp_top_of_bound
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hw_meas.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable))
        (N : ℝ) (Eventually.of_forall fun q => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (min_le_right (w q) (N : ℝ≥0∞))
    have hreal_nn : ∀ᵐ q ∂qMeasure ι, (wN q).im = 0 ∧ 0 ≤ (wN q).re :=
      Eventually.of_forall fun q => ⟨Complex.ofReal_im _, ENNReal.toReal_nonneg⟩
    have hlim : Tendsto (fun a => (⟪F_seq a, qMulOp wN hwN_lp (F_seq a)⟫_ℂ).re) l
        (𝓝 ((⟪F, qMulOp wN hwN_lp F⟫_ℂ).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (hF.inner ((qMulOp wN hwN_lp).continuous.tendsto F |>.comp hF))
    have hev_le : ∀ᶠ a in l, (⟪F_seq a, qMulOp wN hwN_lp (F_seq a)⟫_ℂ).re ≤ max (C_seq a) 0 := by
      filter_upwards [hbd] with a ha
      have hmono : ∫⁻ q : QSpace ι, min (w q) (N : ℝ≥0∞) * ‖(F_seq a : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)
            ∂qMeasure ι ≤
          ∫⁻ q : QSpace ι, w q * ‖(F_seq a : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι :=
        lintegral_mono fun q => mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
      have hle_enn : ENNReal.ofReal ((⟪F_seq a, qMulOp wN hwN_lp (F_seq a)⟫_ℂ).re) ≤
          ENNReal.ofReal (max (C_seq a) 0) := by
        rw [← lintegral_min_weight_mul_sq_eq_inner hw_meas N (F_seq a)]
        refine (hmono.trans ha).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp hle_enn
    have hle_C : (⟪F, qMulOp wN hwN_lp F⟫_ℂ).re ≤ max C 0 :=
      le_of_tendsto_of_tendsto hlim (hC.max tendsto_const_nhds) hev_le
    rw [lintegral_min_weight_mul_sq_eq_inner hw_meas N F]
    have hof_max : ENNReal.ofReal (max C 0) = ENNReal.ofReal C := by
      rcases le_total C 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
      · rw [max_eq_left hge]
    rw [← hof_max]
    exact ENNReal.ofReal_le_ofReal hle_C
  -- Pass `N → ∞` by monotone convergence (`lintegral_iSup`)!
  have hcongr : (fun q : QSpace ι => w q * ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
      fun q => ⨆ N : ℕ, min (w q) (N : ℝ≥0∞) * ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hw_fin] with q hq
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_ge (w q).toReal
    refine le_trans ?_ (le_iSup (fun n : ℕ => min (w q) (n : ℝ≥0∞)) N)
    refine le_min le_rfl ?_
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_natCast N]
    exact ENNReal.ofReal_le_ofReal hN
  rw [lintegral_congr_ae hcongr, lintegral_iSup']
  · exact iSup_le hstep
  · intro N
    exact (hw_meas.min aemeasurable_const).mul ((Lp.aestronglyMeasurable F).enorm.pow_const (2 : ℝ))
  · refine Eventually.of_forall fun q n m hnm => ?_
    exact mul_le_mul_of_nonneg_right (min_le_min_left (w q) (Nat.cast_le.mpr hnm)) zero_le

end WeightedLintegralLSC

/-! ### Section 2: Exact Two-Path Gaussian MGF Identity on Coherent States -/

section GaussianMGF

variable {ι ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- For a `J`-real vector `α : ℌ` and `R : ℝ`, the Q-space image `wisEquiv (exp(R) • expVec (-i α))`
has constant a.e. modulus `exp(R + ‖α‖² / 2)`. -/
lemma norm_wisEquiv_exp_smul_expVec_neg_I_ae
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (R : ℝ) {α : ℌ} (hα : J.IsReal α) :
    ∀ᵐ q ∂qMeasure ι,
      ‖(wisEquiv J b hb (((Real.exp R : ℝ) : ℂ) • expVec (-Complex.I • α)) : QSpace ι → ℂ) q‖ =
        Real.exp (R + ‖α‖ ^ 2 / 2) := by
  let z : lp (fun _ : ι => ℂ) 2 := b.repr α
  have hz_real : conjLp z = z := conjLp_repr_of_isReal hb hα
  have hconj_iz : conjLp (-Complex.I • z) = Complex.I • z := by
    rw [conjLp_smul, map_neg, Complex.conj_I, neg_neg, hz_real]
  have hinner_iz : ⟪conjLp (-Complex.I • z), -Complex.I • z⟫_ℂ = -((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj_iz, inner_smul_left, inner_smul_right, Complex.conj_I]
    have hzz : ⟪z, z⟫_ℂ = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.repr.norm_map]; norm_cast
    rw [hzz]
    linear_combination ((‖α‖ ^ 2 : ℝ) : ℂ) * Complex.I_mul_I
  have hmap : wisEquiv J b hb (((Real.exp R : ℝ) : ℂ) • expVec (-Complex.I • α)) =
      ((Real.exp R : ℝ) : ℂ) • wickExp (-Complex.I • z) := by
    rw [map_smul, wisEquiv_expVec, map_smul]
  have hg_smul : gaussField ι (-Complex.I • z) = (-Complex.I) • gaussField ι z :=
    map_smul (gaussField ι) (-Complex.I) z
  rw [hmap]
  filter_upwards [Lp.coeFn_smul ((Real.exp R : ℝ) : ℂ) (wickExp (-Complex.I • z)),
    wickExp_coeFn (-Complex.I • z), hg_smul ▸ Lp.coeFn_smul (-Complex.I) (gaussField ι z),
    gaussField_real_im_zero hz_real] with q h1 h2 h3 h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, hinner_iz,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re, h4,
    zero_mul, mul_zero, sub_zero, neg_zero, Complex.div_ofNat_re, Complex.ofReal_re]
  ring

/-- For every `J`-real `h : ℌ` and `s : ℝ`, `q ↦ exp(s * (qField b h q).re)` is integrable on
`(QSpace ι, qMeasure ι)` with exact integral `exp(s² * ‖h‖² / 2)`. -/
lemma integrable_exp_qField_real
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {h : ℌ} (hh : J.IsReal h) (s : ℝ) :
    Integrable (fun q : QSpace ι => Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re))
      (qMeasure ι) := by
  let v : lp (fun _ : ι => ℂ) 2 := ((s / 2 : ℝ) : ℂ) • b.repr h
  have hv_real : conjLp v = v := by
    dsimp only [v]
    rw [conjLp_smul, Complex.conj_ofReal, conjLp_repr_of_isReal hb hh]
  have hnorm_v : (⟪conjLp v, v⟫_ℂ).re = s ^ 2 * ‖h‖ ^ 2 / 4 := by
    rw [hv_real, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    dsimp only [v]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, b.repr.norm_map, mul_pow, sq_abs]
    ring
  have hsq : Integrable (fun q : QSpace ι => ‖(wickExp v : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
    (Lp.memLp (wickExp v)).norm.integrable_sq
  have hmap : gaussField ι v = ((s / 2 : ℝ) : ℂ) • qField b h :=
    map_smul (gaussField ι) ((s / 2 : ℝ) : ℂ) (b.repr h)
  refine (hsq.const_mul (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 4))).congr ?_
  filter_upwards [wickExp_coeFn v, hmap ▸ Lp.coeFn_smul ((s / 2 : ℝ) : ℂ) (qField b h)] with q h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofNat_re, hnorm_v]
  push_cast; ring

/-- **Exact Two-Path Gaussian MGF Identity**: for any `J`-real `h, α₁, α₂ : ℌ` and `s : ℝ`,
`∫ exp(s φ_Q(h)) · conj(E_{-i α₁}) · E_{-i α₂} = exp(s² ‖h‖² / 2 + ⟪α₁, α₂⟫ + i s ⟪h, α₁ - α₂⟫)`. -/
theorem integral_exp_qField_mul_wickExp
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {h α₁ α₂ : ℌ} (hh : J.IsReal h) (hα₁ : J.IsReal α₁) (hα₂ : J.IsReal α₂) (s : ℝ) :
    ∫ q : QSpace ι,
        ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ) *
          (starRingEnd ℂ ((wisEquiv J b hb (expVec (-Complex.I • α₁)) : QSpace ι → ℂ) q) *
            ((wisEquiv J b hb (expVec (-Complex.I • α₂)) : QSpace ι → ℂ) q)) ∂qMeasure ι =
      Complex.exp (((s ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) + ⟪α₁, α₂⟫_ℂ +
        Complex.I * ((s * (⟪h, α₁ - α₂⟫_ℂ).re : ℝ) : ℂ)) := by
  let v : lp (fun _ : ι => ℂ) 2 := b.repr h
  let z₁ : lp (fun _ : ι => ℂ) 2 := b.repr α₁
  let z₂ : lp (fun _ : ι => ℂ) 2 := b.repr α₂
  have hv_r : conjLp v = v := conjLp_repr_of_isReal hb hh
  have hz₁_r : conjLp z₁ = z₁ := conjLp_repr_of_isReal hb hα₁
  have hz₂_r : conjLp z₂ = z₂ := conjLp_repr_of_isReal hb hα₂
  -- Inner products of `J`-real vectors are real!
  have hreal_inner : ∀ {x y : ℌ}, J.IsReal x → J.IsReal y →
      ⟪x, y⟫_ℂ = ((⟪x, y⟫_ℂ).re : ℂ) := fun {x y} hx hy => by
    have hconj : starRingEnd ℂ ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
      rw [inner_conj_symm, ← J.inner_map_map x y, hx, hy]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact Complex.conj_eq_iff_im.mp hconj)
  have hinner_lp : ∀ {x y : ℌ}, ⟪b.repr x, b.repr y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun {x y} => b.repr.inner_map_map x y
  let w₁ : lp (fun _ : ι => ℂ) 2 := ((s / 2 : ℝ) : ℂ) • v - Complex.I • z₁
  let w₂ : lp (fun _ : ι => ℂ) 2 := ((s / 2 : ℝ) : ℂ) • v - Complex.I • z₂
  have hcw₁ : conjLp w₁ = ((s / 2 : ℝ) : ℂ) • v + Complex.I • z₁ := by
    dsimp only [w₁]
    rw [conjLp_sub, conjLp_smul, conjLp_smul, Complex.conj_ofReal, Complex.conj_I, hv_r, hz₁_r,
      neg_smul, sub_neg_eq_add]
  have hcw₂ : conjLp w₂ = ((s / 2 : ℝ) : ℂ) • v + Complex.I • z₂ := by
    dsimp only [w₂]
    rw [conjLp_sub, conjLp_smul, conjLp_smul, Complex.conj_ofReal, Complex.conj_I, hv_r, hz₂_r,
      neg_smul, sub_neg_eq_add]
  -- Compute `⟪conjLp w₁, w₁⟫` and `⟪conjLp w₂, w₂⟫` and `⟪w₁, w₂⟫`!
  have hvv : ⟪v, v⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner_lp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hz₁z₁ : ⟪z₁, z₁⟫_ℂ = ((‖α₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner_lp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hz₂z₂ : ⟪z₂, z₂⟫_ℂ = ((‖α₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner_lp, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hvz₁_sym : ⟪z₁, v⟫_ℂ = ⟪v, z₁⟫_ℂ := by
    rw [hinner_lp, hinner_lp, ← J.inner_map_map h α₁, hh, hα₁]
  have hvz₂_sym : ⟪z₂, v⟫_ℂ = ⟪v, z₂⟫_ℂ := by
    rw [hinner_lp, hinner_lp, ← J.inner_map_map h α₂, hh, hα₂]
  have hcw₁w₁ : ⟪conjLp w₁, w₁⟫_ℂ =
      (((s ^ 2 * ‖h‖ ^ 2 / 4 - ‖α₁‖ ^ 2 : ℝ) : ℂ)) - Complex.I * ((s : ℂ) * ⟪v, z₁⟫_ℂ) := by
    rw [hcw₁]; dsimp only [w₁]
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_I, hvv, hz₁z₁, hvz₁_sym]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination ((‖α₁‖ : ℂ) ^ 2) * hI2
  have hcw₂w₂ : ⟪conjLp w₂, w₂⟫_ℂ =
      (((s ^ 2 * ‖h‖ ^ 2 / 4 - ‖α₂‖ ^ 2 : ℝ) : ℂ)) - Complex.I * ((s : ℂ) * ⟪v, z₂⟫_ℂ) := by
    rw [hcw₂]; dsimp only [w₂]
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_I, hvv, hz₂z₂, hvz₂_sym]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination ((‖α₂‖ : ℂ) ^ 2) * hI2
  have hw₁w₂ : ⟪w₁, w₂⟫_ℂ =
      (((s ^ 2 * ‖h‖ ^ 2 / 4 : ℝ) : ℂ)) + ⟪α₁, α₂⟫_ℂ +
        Complex.I * ((s / 2 : ℝ) : ℂ) * (⟪v, z₁⟫_ℂ - ⟪v, z₂⟫_ℂ) := by
    dsimp only [w₁, w₂]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_I, hvv, hvz₁_sym, hinner_lp (x := α₁) (y := α₂)]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -⟪α₁, α₂⟫_ℂ * hI2
  -- Compute the scalar factor `C_fac` relating the integrand to `⟪(wickExp w₁) q, (wickExp w₂) q⟫`!
  let C_fac : ℂ := Complex.exp (((s ^ 2 * ‖h‖ ^ 2 / 4 : ℝ) : ℂ) +
      Complex.I * ((s / 2 : ℝ) : ℂ) * (⟪v, z₁⟫_ℂ - ⟪v, z₂⟫_ℂ))
  have hcw₁_conj : starRingEnd ℂ ⟪conjLp w₁, w₁⟫_ℂ =
      (((s ^ 2 * ‖h‖ ^ 2 / 4 - ‖α₁‖ ^ 2 : ℝ) : ℂ)) + Complex.I * ((s : ℂ) * ⟪v, z₁⟫_ℂ) := by
    rw [hcw₁w₁, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I, map_mul, Complex.conj_ofReal]
    have hvz₁_c : starRingEnd ℂ ⟪v, z₁⟫_ℂ = ⟪v, z₁⟫_ℂ := by
      rw [hinner_lp, hreal_inner hh hα₁, Complex.conj_ofReal]
    rw [hvz₁_c]; ring
  have hcz₁_in : ⟪conjLp (-Complex.I • z₁), -Complex.I • z₁⟫_ℂ = -((‖α₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [conjLp_smul, map_neg, Complex.conj_I, neg_neg, hz₁_r, inner_smul_left, inner_smul_right,
      Complex.conj_I, hz₁z₁]
    linear_combination ((‖α₁‖ ^ 2 : ℝ) : ℂ) * Complex.I_mul_I
  have hcz₂_in : ⟪conjLp (-Complex.I • z₂), -Complex.I • z₂⟫_ℂ = -((‖α₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [conjLp_smul, map_neg, Complex.conj_I, neg_neg, hz₂_r, inner_smul_left, inner_smul_right,
      Complex.conj_I, hz₂z₂]
    linear_combination ((‖α₂‖ ^ 2 : ℝ) : ℂ) * Complex.I_mul_I
  have hcongr : (fun q : QSpace ι =>
      ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ) *
        (starRingEnd ℂ ((wisEquiv J b hb (expVec (-Complex.I • α₁)) : QSpace ι → ℂ) q) *
          ((wisEquiv J b hb (expVec (-Complex.I • α₂)) : QSpace ι → ℂ) q))) =ᵐ[qMeasure ι]
      fun q => C_fac * ⟪(wickExp w₁ : QSpace ι → ℂ) q, (wickExp w₂ : QSpace ι → ℂ) q⟫_ℂ := by
    rw [wisEquiv_expVec, wisEquiv_expVec, map_smul, map_smul]
    have hgw₁ : gaussField ι w₁ = ((s / 2 : ℝ) : ℂ) • gaussField ι v - Complex.I • gaussField ι z₁ := by
      dsimp only [w₁]; rw [map_sub, map_smul (gaussField ι), map_smul (gaussField ι)]
    have hgw₂ : gaussField ι w₂ = ((s / 2 : ℝ) : ℂ) • gaussField ι v - Complex.I • gaussField ι z₂ := by
      dsimp only [w₂]; rw [map_sub, map_smul (gaussField ι), map_smul (gaussField ι)]
    have hgi₁ : gaussField ι (-Complex.I • z₁) = (-Complex.I) • gaussField ι z₁ :=
      map_smul (gaussField ι) (-Complex.I) z₁
    have hgi₂ : gaussField ι (-Complex.I • z₂) = (-Complex.I) • gaussField ι z₂ :=
      map_smul (gaussField ι) (-Complex.I) z₂
    filter_upwards [wickExp_coeFn (-Complex.I • z₁), wickExp_coeFn (-Complex.I • z₂),
      wickExp_coeFn w₁, wickExp_coeFn w₂,
      hgw₁ ▸ Lp.coeFn_sub (((s / 2 : ℝ) : ℂ) • gaussField ι v) (Complex.I • gaussField ι z₁),
      hgw₂ ▸ Lp.coeFn_sub (((s / 2 : ℝ) : ℂ) • gaussField ι v) (Complex.I • gaussField ι z₂),
      Lp.coeFn_smul ((s / 2 : ℝ) : ℂ) (gaussField ι v),
      Lp.coeFn_smul Complex.I (gaussField ι z₁), Lp.coeFn_smul Complex.I (gaussField ι z₂),
      hgi₁ ▸ Lp.coeFn_smul (-Complex.I) (gaussField ι z₁),
      hgi₂ ▸ Lp.coeFn_smul (-Complex.I) (gaussField ι z₂),
      gaussField_real_im_zero hv_r, gaussField_real_im_zero hz₁_r, gaussField_real_im_zero hz₂_r]
      with q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hvr hz1r hz2r
    rw [h1, h2, h3, h4, h5, h6, Pi.sub_apply, Pi.sub_apply, h7, h8, h9, h10, h11,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      RCLike.inner_apply, mul_comm (Complex.exp _), ← Complex.exp_conj, ← Complex.exp_conj,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hfv_c : starRingEnd ℂ ((gaussField ι v : QSpace ι → ℂ) q) = (gaussField ι v : QSpace ι → ℂ) q :=
      Complex.conj_eq_iff_im.mpr hvr
    have hfv_re : (((qField b h : QSpace ι → ℂ) q).re : ℂ) = (gaussField ι v : QSpace ι → ℂ) q := by
      change (((gaussField ι v : QSpace ι → ℂ) q).re : ℂ) = _
      exact Complex.ext rfl (by rw [Complex.ofReal_im, hvr])
    have hfz1_c : starRingEnd ℂ ((gaussField ι z₁ : QSpace ι → ℂ) q) = (gaussField ι z₁ : QSpace ι → ℂ) q :=
      Complex.conj_eq_iff_im.mpr hz1r
    rw [map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, map_div₀, map_div₀,
      Complex.conj_ofReal, Complex.conj_I, map_neg, Complex.conj_I, map_ofNat,
      hfv_c, hfz1_c, hcz₁_in, hcz₂_in, hcw₁_conj, hcw₂w₂]
    simp only [Complex.ofReal_mul, hfv_re, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, ← L2.inner_def, inner_wickExp, hw₁w₂]
  dsimp only [C_fac]
  rw [← Complex.exp_add]
  congr 1
  have hdiff_real : J.IsReal (α₁ - α₂) := by
    change J.toEquiv (α₁ - α₂) = α₁ - α₂
    rw [map_sub, hα₁, hα₂]
  have hdiff_re : ((⟪h, α₁ - α₂⟫_ℂ).re : ℂ) = ⟪v, z₁⟫_ℂ - ⟪v, z₂⟫_ℂ := by
    rw [← hreal_inner hh hdiff_real, inner_sub_right, hinner_lp, hinner_lp]
  rw [Complex.ofReal_mul, hdiff_re]
  push_cast; ring

end GaussianMGF

/-! ### Section 3: Nested Chernoff Path Space and Stepwise Sub-Gaussian Domination -/

section ChernoffPathSubGaussian

variable {d : ℕ} {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Nested Gaussian path space `(Fin d → ℝ)^m` for `m` Chernoff–Trotter steps. -/
private def GaussPath (d : ℕ) : ℕ → Type
  | 0 => Unit
  | m + 1 => (Fin d → ℝ) × GaussPath d m

private instance instMeasurableSpace_GaussPath (d : ℕ) : ∀ m : ℕ, MeasurableSpace (GaussPath d m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | m + 1 =>
    letI := instMeasurableSpace_GaussPath d m
    inferInstanceAs (MeasurableSpace ((Fin d → ℝ) × GaussPath d m))

private instance instPseudoMetricSpace_GaussPath (d : ℕ) :
    ∀ m : ℕ, PseudoMetricSpace (GaussPath d m)
  | 0 => inferInstanceAs (PseudoMetricSpace Unit)
  | m + 1 =>
    letI := instPseudoMetricSpace_GaussPath d m
    inferInstanceAs (PseudoMetricSpace ((Fin d → ℝ) × GaussPath d m))

private instance instSecondCountableTopology_GaussPath (d : ℕ) :
    ∀ m : ℕ, SecondCountableTopology (GaussPath d m)
  | 0 => inferInstanceAs (SecondCountableTopology Unit)
  | m + 1 =>
    letI := instPseudoMetricSpace_GaussPath d m
    letI := instSecondCountableTopology_GaussPath d m
    inferInstanceAs (SecondCountableTopology ((Fin d → ℝ) × GaussPath d m))

private instance instBorelSpace_GaussPath (d : ℕ) : ∀ m : ℕ, BorelSpace (GaussPath d m)
  | 0 => inferInstanceAs (BorelSpace Unit)
  | m + 1 =>
    letI := instMeasurableSpace_GaussPath d m
    letI := instPseudoMetricSpace_GaussPath d m
    letI := instSecondCountableTopology_GaussPath d m
    letI := instBorelSpace_GaussPath d m
    inferInstanceAs (BorelSpace ((Fin d → ℝ) × GaussPath d m))

/-- Product standard Gaussian probability measure on `GaussPath d m`. -/
private def gaussPathMeasure (d : ℕ) : (m : ℕ) → Measure (GaussPath d m)
  | 0 => Measure.dirac ()
  | m + 1 => (stdGaussPi d).prod (gaussPathMeasure d m)

private instance instIsProbabilityMeasure_gaussPathMeasure (d : ℕ) :
    ∀ m : ℕ, IsProbabilityMeasure (gaussPathMeasure d m)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | m + 1 =>
    letI := instIsProbabilityMeasure_gaussPathMeasure d m
    inferInstanceAs (IsProbabilityMeasure ((stdGaussPi d).prod (gaussPathMeasure d m)))

/-- Single-step real coherent-state update `(R, α) ↦ (R', α')` under `D.chernoffStep 0 τ`
at Gaussian draw `w : Fin d → ℝ`. -/
private def stepCoherentParams (D : ChernoffFiberData d ℌ) (τ : ℝ) (w : Fin d → ℝ)
    (p : ℝ × ℌ) : ℝ × ℌ :=
  let z : Fin d → ℝ := fun μ => Real.sqrt (D.c * max τ 0) * w μ
  let H_half : ℌ →L[ℂ] ℌ := expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)
  let β : ℌ := D.shiftU z (H_half p.2)
  let g : ℌ := D.chernoffCoupling z
  (p.1 - ‖g‖ ^ 2 / 2 - (⟪g, β⟫_ℂ).re, H_half (β + g))

/-- Iterative coherent-state parameters `(R_m(p), α_m(p))` along a `GaussPath d m`. -/
private def pathCoherentParams (D : ChernoffFiberData d ℌ) (τ : ℝ) :
    (m : ℕ) → GaussPath d m → ℝ × ℌ
  | 0, _ => (0, 0)
  | m + 1, (w, rest) => stepCoherentParams D τ w (pathCoherentParams D τ m rest)

/-- Coherent vector `Φ_m(p) = exp(R_m(p)) • expVec (-i α_m(p))` along a Chernoff path. -/
private def pathCoherentVec (D : ChernoffFiberData d ℌ) (τ : ℝ) (m : ℕ)
    (p : GaussPath d m) : FockSpace ℌ :=
  let pa := pathCoherentParams D τ m p
  ((Real.exp pa.1 : ℝ) : ℂ) • expVec (-Complex.I • pa.2)

/-- Helper: `RealChernoffData` implies `expNegSemigroup D.ω t` preserves `J.IsReal`. -/
private lemma realChernoff_expNeg_isReal {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) {t : ℝ} (ht : 0 ≤ t) {α : ℌ} (hα : J.IsReal α) :
    J.IsReal (expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ t α) := by
  have hcomm := expNegSemigroup_comm_conjugation D.ω ⟨0, D.hω_nonneg⟩ J
    hR.ω_dom_conj hR.ω_comm_conj ht α
  change J.toEquiv (expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ t α) = _
  rw [← hcomm, hα]

/-- Key path invariant: `J.IsReal α_m(p)` and `R_m(p) + ‖α_m(p)‖² / 2 ≤ 0` for EVERY path `p`! -/
private lemma pathCoherentParams_invariant {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (τ : ℝ) :
    ∀ (m : ℕ) (p : GaussPath d m),
      J.IsReal (pathCoherentParams D τ m p).2 ∧
      (pathCoherentParams D τ m p).1 + ‖(pathCoherentParams D τ m p).2‖ ^ 2 / 2 ≤ 0
  | 0, _ => ⟨by change J.toEquiv 0 = 0; exact map_zero _, by simp [pathCoherentParams]⟩
  | m + 1, (w, rest) => by
    have ⟨hα_r, hinv⟩ := pathCoherentParams_invariant hR τ m rest
    set pa := pathCoherentParams D τ m rest
    set z : Fin d → ℝ := fun μ => Real.sqrt (D.c * max τ 0) * w μ
    set H_half : ℌ →L[ℂ] ℌ := expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)
    set β : ℌ := D.shiftU z (H_half pa.2)
    set g : ℌ := D.chernoffCoupling z
    have hH_norm : ‖H_half‖ ≤ 1 := by
      simpa [Real.exp_zero] using
        norm_expNegSemigroup_le D.ω ⟨0, D.hω_nonneg⟩ D.hω_nonneg (by positivity : 0 ≤ max τ 0 / 2)
    have hβ_r : J.IsReal β := by
      dsimp only [β]
      change J.toEquiv (D.shiftU z (H_half pa.2)) = D.shiftU z (H_half pa.2)
      rw [← hR.shiftU_comm_conj z, realChernoff_expNeg_isReal hR (by positivity) hα_r]
    have hg_r : J.IsReal g := hR.chernoffCoupling_isReal z
    constructor
    · exact realChernoff_expNeg_isReal hR (by positivity)
        (by change J.toEquiv (β + g) = β + g; rw [map_add, hβ_r, hg_r])
    · change pa.1 - ‖g‖ ^ 2 / 2 - (⟪g, β⟫_ℂ).re + ‖H_half (β + g)‖ ^ 2 / 2 ≤ 0
      have h1 : ‖H_half (β + g)‖ ≤ ‖β + g‖ := by
        calc ‖H_half (β + g)‖ ≤ ‖H_half‖ * ‖β + g‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖β + g‖ := mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _)
          _ = ‖β + g‖ := one_mul _
      have h2 : ‖β‖ ≤ ‖pa.2‖ := by
        dsimp only [β]
        rw [(D.shiftU z).norm_map]
        calc ‖H_half pa.2‖ ≤ ‖H_half‖ * ‖pa.2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖pa.2‖ := mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _)
          _ = ‖pa.2‖ := one_mul _
      have hsq1 : ‖H_half (β + g)‖ ^ 2 ≤ ‖β + g‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (H_half (β + g)), norm_nonneg (β + g)]) h1
      have hsq2 : ‖β‖ ^ 2 ≤ ‖pa.2‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg β, norm_nonneg pa.2]) h2
      have hnorm_add : ‖β + g‖ ^ 2 = ‖β‖ ^ 2 + 2 * (⟪g, β⟫_ℂ).re + ‖g‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
        have hsym : (⟪β, g⟫_ℂ).re = (⟪g, β⟫_ℂ).re := by
          rw [← inner_conj_symm g β, Complex.conj_re]
        rw [hsym]
      linarith

/-- Joint continuity `(z, v) ↦ D.shiftU z v` using unitarity `‖D.shiftU z‖ = 1`. -/
private lemma continuous_shiftU_joint (D : ChernoffFiberData d ℌ) :
    Continuous (fun p : (Fin d → ℝ) × ℌ => D.shiftU p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨z₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (D.shiftU_continuous v₀).continuousAt (ε / 2) (by positivity)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (by positivity), fun ⟨z, v⟩ hzv => ?_⟩
  have hz : dist z z₀ < δ₁ := (le_max_left _ _).trans_lt (hzv.trans_le (min_le_left _ _))
  have hv : dist v v₀ < ε / 2 := (le_max_right _ _).trans_lt (hzv.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hv ⊢
  have h1 : ‖D.shiftU z v₀ - D.shiftU z₀ v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ hz
  calc ‖D.shiftU z v - D.shiftU z₀ v₀‖
      = ‖D.shiftU z (v - v₀) + (D.shiftU z v₀ - D.shiftU z₀ v₀)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖D.shiftU z (v - v₀)‖ + ‖D.shiftU z v₀ - D.shiftU z₀ v₀‖ := norm_add_le _ _
    _ = ‖v - v₀‖ + ‖D.shiftU z v₀ - D.shiftU z₀ v₀‖ := by rw [(D.shiftU z).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hv h1
    _ = ε := add_halves ε

/-- Continuity of `p ↦ pathCoherentParams D τ m p`. -/
private lemma continuous_pathCoherentParams (D : ChernoffFiberData d ℌ) (τ : ℝ) :
    ∀ m : ℕ, Continuous (pathCoherentParams D τ m)
  | 0 => continuous_const
  | m + 1 => by
    have ih := continuous_pathCoherentParams D τ m
    set H_half : ℌ →L[ℂ] ℌ := expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)
    have hz : Continuous (fun p : (Fin d → ℝ) × GaussPath d m =>
        fun μ : Fin d => Real.sqrt (D.c * max τ 0) * p.1 μ) :=
      continuous_pi fun μ => continuous_const.mul ((continuous_apply μ).comp continuous_fst)
    have hg : Continuous (fun p : (Fin d → ℝ) × GaussPath d m =>
        D.chernoffCoupling (fun μ => Real.sqrt (D.c * max τ 0) * p.1 μ)) :=
      D.continuous_chernoffCoupling.comp hz
    have hHα : Continuous (fun p : (Fin d → ℝ) × GaussPath d m =>
        H_half (pathCoherentParams D τ m p.2).2) :=
      H_half.continuous.comp (continuous_snd.comp (ih.comp continuous_snd))
    have hβ : Continuous (fun p : (Fin d → ℝ) × GaussPath d m =>
        D.shiftU (fun μ => Real.sqrt (D.c * max τ 0) * p.1 μ)
          (H_half (pathCoherentParams D τ m p.2).2)) :=
      (continuous_shiftU_joint D).comp (hz.prodMk hHα)
    have hR_cont : Continuous (fun p : (Fin d → ℝ) × GaussPath d m =>
        (pathCoherentParams D τ m p.2).1) :=
      continuous_fst.comp (ih.comp continuous_snd)
    refine Continuous.prodMk ?_ (H_half.continuous.comp (hβ.add hg))
    exact (hR_cont.sub ((hg.norm.pow 2).div_const 2)).sub
      (Complex.continuous_re.comp (hg.inner hβ))

private lemma norm_pathCoherentVec_le_one {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (τ : ℝ) (m : ℕ) (p : GaussPath d m) :
    ‖pathCoherentVec D τ m p‖ ≤ 1 := by
  have ⟨_, hinv⟩ := pathCoherentParams_invariant hR τ m p
  dsimp only [pathCoherentVec]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_norm : ‖expVec (-Complex.I • (pathCoherentParams D τ m p).2)‖ =
      Real.exp (‖(pathCoherentParams D τ m p).2‖ ^ 2 / 2) := by
    have hsq : ‖expVec (-Complex.I • (pathCoherentParams D τ m p).2)‖ ^ 2 =
        (Real.exp (‖(pathCoherentParams D τ m p).2‖ ^ 2 / 2)) ^ 2 := by
      have h1 : ‖expVec (-Complex.I • (pathCoherentParams D τ m p).2)‖ ^ 2 =
          (⟪expVec (-Complex.I • (pathCoherentParams D τ m p).2),
            expVec (-Complex.I • (pathCoherentParams D τ m p).2)⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      have hxx : ⟪(pathCoherentParams D τ m p).2, (pathCoherentParams D τ m p).2⟫_ℂ =
          ((‖(pathCoherentParams D τ m p).2‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, inner_expVec, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
        neg_neg, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, hxx,
        ← Complex.ofReal_exp, Complex.ofReal_re, ← Real.exp_nat_mul]
      congr 1; ring
    nlinarith [norm_nonneg (expVec (-Complex.I • (pathCoherentParams D τ m p).2)),
      Real.exp_pos (‖(pathCoherentParams D τ m p).2‖ ^ 2 / 2)]
  rw [hexp_norm, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr hinv

private lemma integrable_pathCoherentVec {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (τ : ℝ) (m : ℕ) :
    Integrable (pathCoherentVec D τ m) (gaussPathMeasure d m) := by
  have hcont : Continuous (pathCoherentVec D τ m) := by
    have hc := continuous_pathCoherentParams D τ m
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.comp hc))).smul
      (continuous_expVec.comp (continuous_const.smul (continuous_snd.comp hc)))
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (norm_pathCoherentVec_le_one hR τ m))

/-- Single-step exact action of `D.chernoffHalfHeat τ ∘ D.chernoffKernel 0 z ∘ D.chernoffHalfHeat τ`
on a coherent state `exp(R) • expVec (-i α)` with `J.IsReal α`. -/
private lemma chernoffHalfHeat_kernel_halfHeat_coherent
    {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (τ : ℝ) (w : Fin d → ℝ) (R : ℝ) {α : ℌ} (hα : J.IsReal α) :
    let z : Fin d → ℝ := fun μ => Real.sqrt (D.c * max τ 0) * w μ
    D.chernoffHalfHeat τ (D.chernoffKernel 0 z (D.chernoffHalfHeat τ
      (((Real.exp R : ℝ) : ℂ) • expVec (-Complex.I • α)))) =
      ((Real.exp (stepCoherentParams D τ w (R, α)).1 : ℝ) : ℂ) •
        expVec (-Complex.I • (stepCoherentParams D τ w (R, α)).2) := by
  intro z
  set H_half : ℌ →L[ℂ] ℌ := expNegSemigroup D.ω ⟨0, D.hω_nonneg⟩ (max τ 0 / 2)
  set β : ℌ := D.shiftU z (H_half α)
  set g : ℌ := D.chernoffCoupling z
  have hβ_r : J.IsReal β := by
    dsimp only [β]
    change J.toEquiv (D.shiftU z (H_half α)) = D.shiftU z (H_half α)
    rw [← hR.shiftU_comm_conj z, realChernoff_expNeg_isReal hR (by positivity) hα]
  have hg_r : J.IsReal g := hR.chernoffCoupling_isReal z
  have hH_exp : ∀ f : ℌ, D.chernoffHalfHeat τ (expVec f) = expVec (H_half f) := fun f =>
    expVec_apply_secondQuantContraction _ _ f
  rw [map_smul, hH_exp, map_smul, D.chernoffKernel_apply 0 z,
    expVec_apply_secondQuantUnitary]
  have hphase0 : Complex.exp (Complex.I * ((∑ μ : Fin d, (0 : Fin d → ℝ) μ * z μ : ℝ) : ℂ)) = 1 := by
    simp
  rw [hphase0, one_smul]
  have harg1 : D.shiftU z (H_half (-Complex.I • α)) = -Complex.I • β := by
    rw [map_smul, map_smul]
  rw [harg1]
  have hexpField : expField (-1) g (expVec (-Complex.I • β)) =
      Complex.exp (-(‖g‖ ^ 2 / 2 : ℂ) - ((⟪g, β⟫_ℂ).re : ℂ)) •
        expVec (-Complex.I • (β + g)) := by
    rw [expField, weylOp_apply_expVec]
    have hnorm_ig : (‖(Complex.I * ((-1 : ℝ) : ℂ)) • g‖ : ℂ) ^ 2 = (‖g‖ : ℂ) ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real]
      norm_num
    have hcoeff : (Complex.I * ((-1 : ℝ) : ℂ)) = -Complex.I := by push_cast; ring
    have hin_real : ⟪g, β⟫_ℂ = ((⟪g, β⟫_ℂ).re : ℂ) := by
      have hconj : starRingEnd ℂ ⟪g, β⟫_ℂ = ⟪g, β⟫_ℂ := by
        rw [inner_conj_symm, ← J.inner_map_map g β, hg_r, hβ_r]
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact Complex.conj_eq_iff_im.mp hconj)
    have hinner_ig : ⟪(Complex.I * ((-1 : ℝ) : ℂ)) • g, -Complex.I • β⟫_ℂ = ((⟪g, β⟫_ℂ).re : ℂ) := by
      rw [hcoeff, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
        ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      exact hin_real
    rw [hnorm_ig, hinner_ig, hcoeff, ← smul_add]
  rw [hexpField, smul_smul, map_smul, hH_exp, map_smul]
  congr 1
  dsimp only [stepCoherentParams, g, β, H_half, z]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **Exact Chernoff Path-Integral Representation**: for `RealChernoffData D J`, `τ ≥ 0`, and `m : ℕ`,
`(D.chernoffStep 0 τ ^ m) (vacuum ℌ) = ∫ p, pathCoherentVec D τ m p ∂(gaussPathMeasure d m)`. -/
private theorem chernoffStep_pow_vacuum_eq_integral
    {D : ChernoffFiberData d ℌ} {J : Conjugation ℌ}
    (hR : RealChernoffData D J) (τ : ℝ) :
    ∀ m : ℕ,
      (D.chernoffStep 0 τ ^ m) (vacuum ℌ) =
        ∫ p, pathCoherentVec D τ m p ∂(gaussPathMeasure d m)
  | 0 => by
    have hconst : pathCoherentVec D τ 0 = fun _ => vacuum ℌ :=
      funext fun _ => by simp [pathCoherentVec, pathCoherentParams, expVec_zero]
    rw [pow_zero, one_apply_eq_self, hconst, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
  | m + 1 => by
    have ih := chernoffStep_pow_vacuum_eq_integral hR τ m
    rw [pow_succ']
    change D.chernoffStep 0 τ ((D.chernoffStep 0 τ ^ m) (vacuum ℌ)) = _
    rw [ih]
    dsimp only [ChernoffFiberData.chernoffStep, ContinuousLinearMap.comp_apply,
      ChernoffFiberData.chernoffQOp_apply]
    have hint_m := integrable_pathCoherentVec hR τ m
    have hH_comm := (D.chernoffHalfHeat τ).integral_comp_comm hint_m
    rw [← hH_comm]
    -- Push `D.chernoffKernel 0 z_w` inside the `m`-step integral!
    have hK_comm : ∀ w : Fin d → ℝ,
        D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
          (∫ p, D.chernoffHalfHeat τ (pathCoherentVec D τ m p) ∂(gaussPathMeasure d m)) =
        ∫ p, D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
          (D.chernoffHalfHeat τ (pathCoherentVec D τ m p)) ∂(gaussPathMeasure d m) := fun w =>
      ((D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
        ((D.chernoffHalfHeat τ).integrable_comp hint_m)).symm
    simp_rw [hK_comm]
    -- Push outer `D.chernoffHalfHeat τ` inside the `w`-integral and then inside the `p`-integral!
    have hint_w : Integrable (fun w : Fin d → ℝ =>
        ∫ p, D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
          (D.chernoffHalfHeat τ (pathCoherentVec D τ m p)) ∂(gaussPathMeasure d m)) (stdGaussPi d) := by
      have hback : (fun w : Fin d → ℝ =>
          ∫ p, D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
            (D.chernoffHalfHeat τ (pathCoherentVec D τ m p)) ∂(gaussPathMeasure d m)) =
          fun w => D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
            (D.chernoffHalfHeat τ ((D.chernoffStep 0 τ ^ m) (vacuum ℌ))) :=
        funext fun w => by rw [← hK_comm w, hH_comm, ih]
      rw [hback]
      exact D.integrable_chernoffKernel_apply 0 τ _
    rw [← (D.chernoffHalfHeat τ).integral_comp_comm hint_w]
    have hstep_inner : ∀ w : Fin d → ℝ,
        D.chernoffHalfHeat τ (∫ p, D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
          (D.chernoffHalfHeat τ (pathCoherentVec D τ m p)) ∂(gaussPathMeasure d m)) =
        ∫ p, pathCoherentVec D τ (m + 1) (w, p) ∂(gaussPathMeasure d m) := fun w => by
      have hint_Kp : Integrable (fun p =>
          D.chernoffKernel 0 (fun μ => Real.sqrt (D.c * max τ 0) * w μ)
            (D.chernoffHalfHeat τ (pathCoherentVec D τ m p))) (gaussPathMeasure d m) :=
        (D.chernoffKernel 0 _).toLinearIsometry.toContinuousLinearMap.integrable_comp
          ((D.chernoffHalfHeat τ).integrable_comp hint_m)
      rw [← (D.chernoffHalfHeat τ).integral_comp_comm hint_Kp]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have ⟨hα_r, _⟩ := pathCoherentParams_invariant hR τ m p
      exact chernoffHalfHeat_kernel_halfHeat_coherent hR τ w (pathCoherentParams D τ m p).1 hα_r
    simp_rw [hstep_inner]
    change ∫ w, (∫ p, pathCoherentVec D τ (m + 1) (w, p) ∂(gaussPathMeasure d m)) ∂(stdGaussPi d) =
      ∫ q, pathCoherentVec D τ (m + 1) q ∂((stdGaussPi d).prod (gaussPathMeasure d m))
    exact (integral_prod (pathCoherentVec D τ (m + 1)) (integrable_pathCoherentVec hR τ (m + 1))).symm

/-- **Stepwise Sub-Gaussian Domination for Chernoff–Trotter Powers**:
for `RealChernoffData D J`, every `J`-real `h : ℌ`, every `s : ℝ`, `τ : ℝ`, and `m : ℕ`,
with `ψ_m := (D.chernoffStep 0 τ ^ m) (vacuum ℌ)`:
`∫⁻ q, exp(s φ_Q(h)(q)) * ‖wisEquiv ψ_m(q)‖ₑ ^ 2 ≤ exp(s² ‖h‖² / 2) * ‖ψ_m‖²`. -/
theorem subgaussian_domination_chernoff_pow
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    {h : ℌ} (hh : J.IsReal h) (s τ : ℝ) (m : ℕ) :
    let ψ_m := (D.chernoffStep 0 τ ^ m) (vacuum ℌ)
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
          ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖ψ_m‖ ^ 2) := by
  intro ψ_m
  let μ := gaussPathMeasure d m
  let Φ : GaussPath d m → FockSpace ℌ := pathCoherentVec D τ m
  let F : GaussPath d m → Lp ℂ 2 (qMeasure ι) := fun p => wisEquiv J b hb (Φ p)
  have hΦ_int : Integrable Φ μ := integrable_pathCoherentVec hR τ m
  have hF_int : Integrable F μ :=
    (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integrable_comp hΦ_int
  have hψ_eq : ψ_m = ∫ p, Φ p ∂μ := chernoffStep_pow_vacuum_eq_integral hR τ m
  have hF_eq : wisEquiv J b hb ψ_m = ∫ p, F p ∂μ := by
    rw [hψ_eq]
    exact ((wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.integral_comp_comm hΦ_int).symm
  -- Helper: double Bochner-integral identity for any bounded operator `A` on `Lp ℂ 2 (qMeasure ι)`.
  have hbilin : ∀ (A : Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)),
      ⟪wisEquiv J b hb ψ_m, A (wisEquiv J b hb ψ_m)⟫_ℂ =
        ∫ p₁, (∫ p₂, ⟪F p₁, A (F p₂)⟫_ℂ ∂μ) ∂μ := by
    intro A
    have hAF_int : Integrable (fun p => A (F p)) μ := A.integrable_comp hF_int
    have hA_eq : A (wisEquiv J b hb ψ_m) = ∫ p, A (F p) ∂μ := by
      rw [hF_eq]; exact (A.integral_comp_comm hF_int).symm
    rw [hA_eq, hF_eq]
    -- Pull the outer integral out of the conjugate-linear first slot via `inner_conj_symm`!
    have houter : ⟪∫ p₁, F p₁ ∂μ, ∫ p₂, A (F p₂) ∂μ⟫_ℂ =
        ∫ p₁, ⟪F p₁, ∫ p₂, A (F p₂) ∂μ⟫_ℂ ∂μ := by
      rw [← inner_conj_symm]
      have h1 := ((innerSL ℂ (∫ p₂, A (F p₂) ∂μ)).integral_comp_comm hF_int).symm
      change starRingEnd ℂ ((innerSL ℂ (∫ p₂, A (F p₂) ∂μ)) (∫ p₁, F p₁ ∂μ)) = _
      rw [h1]
      change starRingEnd ℂ (∫ p₁, ⟪∫ p₂, A (F p₂) ∂μ, F p₁⟫_ℂ ∂μ) = _
      have hconj := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((innerSL ℂ (∫ p₂, A (F p₂) ∂μ)).integrable_comp hF_int)).symm
      exact hconj.trans (integral_congr_ae (Eventually.of_forall fun p₁ =>
        inner_conj_symm (F p₁) (∫ p₂, A (F p₂) ∂μ)))
    rw [houter]
    refine integral_congr_ae (Eventually.of_forall fun p₁ => ?_)
    exact ((innerSL ℂ (F p₁)).integral_comp_comm hAF_int).symm
  -- Exact `s = 0` identity: `‖ψ_m‖² = ∫ p₁, ∫ p₂, exp(R₁ + R₂ + Re ⟪α₁, α₂⟫)`.
  have hnorm_sq_eq : ‖ψ_m‖ ^ 2 =
      ∫ p₁, (∫ p₂, Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
        (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) ∂μ) ∂μ := by
    have h1 := hbilin (ContinuousLinearMap.id ℂ (Lp ℂ 2 (qMeasure ι)))
    simp only [ContinuousLinearMap.id_apply] at h1
    have hsq : (⟪wisEquiv J b hb ψ_m, wisEquiv J b hb ψ_m⟫_ℂ).re = ‖ψ_m‖ ^ 2 := by
      rw [(wisEquiv J b hb).inner_map_map, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [← hsq, h1]
    have hint_inner : ∀ p₁, Integrable (fun p₂ => ⟪F p₁, F p₂⟫_ℂ) μ := fun p₁ =>
      (innerSL ℂ (F p₁)).integrable_comp hF_int
    have hint_outer : Integrable (fun p₁ => ∫ p₂, ⟪F p₁, F p₂⟫_ℂ ∂μ) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun p₁ => ?_)
      · have hcont : Continuous (fun p₁ => ⟪F p₁, ∫ p₂, F p₂ ∂μ⟫_ℂ) :=
          ((wisEquiv J b hb).continuous.comp
            (by
              have hc := continuous_pathCoherentParams D τ m
              exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.comp hc))).smul
                (continuous_expVec.comp (continuous_const.smul (continuous_snd.comp hc))))).inner continuous_const
        refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun p₁ => ?_)
        exact ((innerSL ℂ (F p₁)).integral_comp_comm hF_int).symm
      · calc ‖∫ p₂, ⟪F p₁, F p₂⟫_ℂ ∂μ‖ ≤ ∫ p₂, ‖⟪F p₁, F p₂⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _p₂, (1 : ℝ) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const 1) (Eventually.of_forall fun p₂ => ?_)
              calc ‖⟪F p₁, F p₂⟫_ℂ‖ ≤ ‖F p₁‖ * ‖F p₂‖ := norm_inner_le_norm _ _
                _ = ‖Φ p₁‖ * ‖Φ p₂‖ := by rw [(wisEquiv J b hb).norm_map, (wisEquiv J b hb).norm_map]
                _ ≤ 1 * 1 := mul_le_mul (norm_pathCoherentVec_le_one hR τ m p₁)
                    (norm_pathCoherentVec_le_one hR τ m p₂) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = 1 := by simp
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_outer]
    refine integral_congr_ae (Eventually.of_forall fun p₁ => ?_)
    change (∫ p₂, ⟪F p₁, F p₂⟫_ℂ ∂μ).re = _
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_inner p₁)]
    refine integral_congr_ae (Eventually.of_forall fun p₂ => ?_)
    change (⟪F p₁, F p₂⟫_ℂ).re = _
    dsimp only [F, Φ, pathCoherentVec]
    have hII : Complex.I * (-Complex.I * ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ) =
        ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ := by
      linear_combination -⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ * Complex.I_mul_I
    rw [(wisEquiv J b hb).inner_map_map, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_expVec, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg, hII]
    have hα₁_r := (pathCoherentParams_invariant hR τ m p₁).1
    have hα₂_r := (pathCoherentParams_invariant hR τ m p₂).1
    have hin_real : ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ =
        ((⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re : ℂ) := by
      have hconj : starRingEnd ℂ ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ =
          ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ := by
        rw [inner_conj_symm, ← J.inner_map_map, hα₁_r, hα₂_r]
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact Complex.conj_eq_iff_im.mp hconj)
    rw [hin_real, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, ← Real.exp_add, ← Real.exp_add, add_assoc]
  -- Now take `N → ∞` INSIDE the `(p₁, p₂)` double integral via DCT BEFORE taking norms!
  let w : QSpace ι → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re))
  have hw_meas : AEMeasurable w (qMeasure ι) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_re.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (qField b h)).aemeasurable)))
  let wN_fun : ℕ → QSpace ι → ℂ := fun N q => (((min (w q) (N : ℝ≥0∞)).toReal : ℝ) : ℂ)
  have hwN_lp : ∀ N : ℕ, MemLp (wN_fun N) ⊤ (qMeasure ι) := fun N => by
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hw_meas.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable))
      (N : ℝ) (Eventually.of_forall fun q => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (min_le_right (w q) (N : ℝ≥0∞))
  let W : ℕ → (Lp ℂ 2 (qMeasure ι) →L[ℂ] Lp ℂ 2 (qMeasure ι)) := fun N => qMulOp (wN_fun N) (hwN_lp N)
  -- Helper: pointwise a.e. norm of `F p` is `≤ 1` for every `p`.
  have hF_pt_le1 : ∀ p : GaussPath d m, ∀ᵐ q ∂qMeasure ι, ‖(F p : QSpace ι → ℂ) q‖ ≤ 1 := fun p => by
    have ⟨hα_r, hinv⟩ := pathCoherentParams_invariant hR τ m p
    filter_upwards [norm_wisEquiv_exp_smul_expVec_neg_I_ae J b hb (pathCoherentParams D τ m p).1 hα_r]
      with q hq
    change ‖(wisEquiv J b hb (((Real.exp (pathCoherentParams D τ m p).1 : ℝ) : ℂ) •
      expVec (-Complex.I • (pathCoherentParams D τ m p).2)) : QSpace ι → ℂ) q‖ ≤ 1
    rw [hq]
    exact Real.exp_le_one_iff.mpr hinv
  -- Exact integral of `exp(s * (qField b h q).re)` equals `exp(s² * ‖h‖² / 2)`!
  have hint_exp : Integrable (fun q : QSpace ι =>
      Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) (qMeasure ι) :=
    integrable_exp_qField_real J b hb hh s
  have hval_exp : ∫ q : QSpace ι, Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) ∂qMeasure ι =
      Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) := by
    have h0_real : J.IsReal (0 : ℌ) := by change J.toEquiv 0 = 0; exact map_zero _
    have hmgf := integral_exp_qField_mul_wickExp J b hb hh h0_real h0_real s
    have hcongr : (fun q : QSpace ι =>
        ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ) *
          (starRingEnd ℂ ((wisEquiv J b hb (expVec (-Complex.I • (0 : ℌ))) : QSpace ι → ℂ) q) *
            ((wisEquiv J b hb (expVec (-Complex.I • (0 : ℌ))) : QSpace ι → ℂ) q))) =ᵐ[qMeasure ι]
        fun q => ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ) := by
      rw [smul_zero, expVec_zero]
      filter_upwards [wisEquiv_vacuum_coeFn J b hb] with q hq
      rw [hq]; simp
    rw [integral_congr_ae hcongr, integral_complex_ofReal] at hmgf
    have hre := congrArg Complex.re hmgf
    simp only [sub_zero, inner_zero_right, Complex.zero_re, mul_zero, Complex.ofReal_zero, add_zero,
      Complex.ofReal_re, ← Complex.ofReal_exp] at hre
    exact hre
  -- Uniform bound `‖⟪F p₁, W N (F p₂)⟫_ℂ‖ ≤ exp(s² * ‖h‖² / 2)` for ALL `N, p₁, p₂`!
  have hWN_bd : ∀ (N : ℕ) (p₁ p₂ : GaussPath d m),
      ‖⟪F p₁, W N (F p₂)⟫_ℂ‖ ≤ Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) := by
    intro N p₁ p₂
    rw [L2.inner_def]
    calc ‖∫ q : QSpace ι, ⟪(F p₁ : QSpace ι → ℂ) q, (W N (F p₂) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι‖
        ≤ ∫ q : QSpace ι, ‖⟪(F p₁ : QSpace ι → ℂ) q, (W N (F p₂) : QSpace ι → ℂ) q⟫_ℂ‖ ∂qMeasure ι :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : QSpace ι, Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) ∂qMeasure ι := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_exp ?_
          filter_upwards [qMulOp_coeFn (wN_fun N) (hwN_lp N) (F p₂), hF_pt_le1 p₁, hF_pt_le1 p₂]
            with q hq h1 h2
          rw [hq, RCLike.inner_apply, norm_mul, norm_mul, Complex.norm_conj]
          have hw_le : ‖wN_fun N q‖ ≤ Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) := by
            dsimp only [wN_fun]
            rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (w q) (N : ℝ≥0∞))
            rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
          calc ‖wN_fun N q‖ * ‖(F p₂ : QSpace ι → ℂ) q‖ * ‖(F p₁ : QSpace ι → ℂ) q‖
              ≤ Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) * 1 * 1 := by
                gcongr
            _ = Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) := by ring
      _ = Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) := hval_exp
  -- Exact limit kernel `K(p₁, p₂)` as `N → ∞`:
  let K : GaussPath d m → GaussPath d m → ℂ := fun p₁ p₂ =>
    ((Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1) : ℝ) : ℂ) *
      Complex.exp (((s ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) +
        ⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ +
        Complex.I * ((s * (⟪h, (pathCoherentParams D τ m p₁).2 -
          (pathCoherentParams D τ m p₂).2⟫_ℂ).re : ℝ) : ℂ))
  -- Pointwise convergence `⟪F p₁, W N (F p₂)⟫_ℂ → K p₁ p₂` as `N → ∞` (DCT on `QSpace ι`)!
  have hWN_tendsto_K : ∀ p₁ p₂ : GaussPath d m,
      Tendsto (fun N : ℕ => ⟪F p₁, W N (F p₂)⟫_ℂ) atTop (𝓝 (K p₁ p₂)) := by
    intro p₁ p₂
    have ⟨hα₁_r, _⟩ := pathCoherentParams_invariant hR τ m p₁
    have ⟨hα₂_r, _⟩ := pathCoherentParams_invariant hR τ m p₂
    have hK_eq : K p₁ p₂ =
        ∫ q : QSpace ι,
          ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ) *
            (starRingEnd ℂ ((F p₁ : QSpace ι → ℂ) q) * (F p₂ : QSpace ι → ℂ) q) ∂qMeasure ι := by
      dsimp only [K, F, Φ, pathCoherentVec]
      rw [map_smul, map_smul, ← integral_exp_qField_mul_wickExp J b hb hh hα₁_r hα₂_r s,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((Real.exp (pathCoherentParams D τ m p₁).1 : ℝ) : ℂ)
          (wisEquiv J b hb (expVec (-Complex.I • (pathCoherentParams D τ m p₁).2))),
        Lp.coeFn_smul ((Real.exp (pathCoherentParams D τ m p₂).1 : ℝ) : ℂ)
          (wisEquiv J b hb (expVec (-Complex.I • (pathCoherentParams D τ m p₂).2)))] with q h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
        Complex.conj_ofReal, Real.exp_add, Complex.ofReal_mul]
      ring
    rw [hK_eq]
    have hrew : ∀ N : ℕ, ⟪F p₁, W N (F p₂)⟫_ℂ =
        ∫ q : QSpace ι, wN_fun N q *
          (starRingEnd ℂ ((F p₁ : QSpace ι → ℂ) q) * (F p₂ : QSpace ι → ℂ) q) ∂qMeasure ι := fun N => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [qMulOp_coeFn (wN_fun N) (hwN_lp N) (F p₂)] with q hq
      rw [hq, RCLike.inner_apply]; ring
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun q => Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) ?_ hint_exp ?_ ?_
    · intro N
      exact (hwN_lp N).aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (F p₁))).mul
          (Lp.aestronglyMeasurable (F p₂)))
    · intro N
      filter_upwards [hF_pt_le1 p₁, hF_pt_le1 p₂] with q h1 h2
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hw_le : ‖wN_fun N q‖ ≤ Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) := by
        dsimp only [wN_fun]
        rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (w q) (N : ℝ≥0∞))
        rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
      calc ‖wN_fun N q‖ * (‖(F p₁ : QSpace ι → ℂ) q‖ * ‖(F p₂ : QSpace ι → ℂ) q‖)
          ≤ Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) * (1 * 1) := by gcongr
        _ = Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) := by ring
    · refine Eventually.of_forall fun q => ?_
      have hw_lim : Tendsto (fun N : ℕ => wN_fun N q) atTop
          (𝓝 ((Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re) : ℝ) : ℂ)) := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        dsimp only [wN_fun, w]
        have hle : ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast N]
          exact ENNReal.ofReal_le_ofReal (hN₀.trans (Nat.cast_le.mpr hN))
        rw [min_eq_left hle, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact hw_lim.mul tendsto_const_nhds
  -- Pass `N → ∞` across the double path integral via DCT with constant dominating function `exp(s²‖h‖²/2)`!
  have hdouble_lim : Tendsto (fun N : ℕ => ⟪wisEquiv J b hb ψ_m, W N (wisEquiv J b hb ψ_m)⟫_ℂ)
      atTop (𝓝 (∫ p₁, (∫ p₂, K p₁ p₂ ∂μ) ∂μ)) := by
    simp_rw [hbilin (W _)]
    have hmeas_inner : ∀ N : ℕ, ∀ p₁, AEStronglyMeasurable (fun p₂ => ⟪F p₁, W N (F p₂)⟫_ℂ) μ := fun N p₁ => by
      have hc := continuous_pathCoherentParams D τ m
      have hFc : Continuous F :=
        (wisEquiv J b hb).continuous.comp
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.comp hc))).smul
            (continuous_expVec.comp (continuous_const.smul (continuous_snd.comp hc))))
      exact (continuous_const.inner ((W N).continuous.comp hFc)).aestronglyMeasurable
    have hinner_lim : ∀ p₁, Tendsto (fun N : ℕ => ∫ p₂, ⟪F p₁, W N (F p₂)⟫_ℂ ∂μ)
        atTop (𝓝 (∫ p₂, K p₁ p₂ ∂μ)) := fun p₁ =>
      tendsto_integral_of_dominated_convergence (fun _ => Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2))
        (fun N => hmeas_inner N p₁) (integrable_const _)
        (fun N => Eventually.of_forall fun p₂ => hWN_bd N p₁ p₂)
        (Eventually.of_forall fun p₂ => hWN_tendsto_K p₁ p₂)
    have hmeas_outer : ∀ N : ℕ, AEStronglyMeasurable (fun p₁ => ∫ p₂, ⟪F p₁, W N (F p₂)⟫_ℂ ∂μ) μ := fun N => by
      have hc := continuous_pathCoherentParams D τ m
      have hFc : Continuous F :=
        (wisEquiv J b hb).continuous.comp
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.comp hc))).smul
            (continuous_expVec.comp (continuous_const.smul (continuous_snd.comp hc))))
      have hcont : Continuous (fun p₁ => ⟪F p₁, ∫ p₂, W N (F p₂) ∂μ⟫_ℂ) := hFc.inner continuous_const
      refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun p₁ => ?_)
      exact ((innerSL ℂ (F p₁)).integral_comp_comm ((W N).integrable_comp hF_int)).symm
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2))
      hmeas_outer (integrable_const _) (fun N => Eventually.of_forall fun p₁ => ?_)
      (Eventually.of_forall hinner_lim)
    calc ‖∫ p₂, ⟪F p₁, W N (F p₂)⟫_ℂ ∂μ‖
        ≤ ∫ p₂, ‖⟪F p₁, W N (F p₂)⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _p₂, Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
            (Eventually.of_forall fun p₂ => hWN_bd N p₁ p₂)
      _ = Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) := by simp
  -- Bound `Re (∫ p₁, ∫ p₂, K p₁ p₂) ≤ exp(s² ‖h‖² / 2) * ‖ψ_m‖²`!
  have hK_norm : ∀ p₁ p₂ : GaussPath d m,
      ‖K p₁ p₂‖ = Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) *
        Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
          (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) := fun p₁ p₂ => by
    dsimp only [K]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    ring
  have hK_int_inner : ∀ p₁, Integrable (fun p₂ =>
      Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
        (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re)) μ := by
    intro p₁
    have hc := continuous_pathCoherentParams D τ m
    have hcont : Continuous (fun p₂ =>
        Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
          (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re)) :=
      Real.continuous_exp.comp
        ((continuous_const.add (continuous_fst.comp hc)).add
          (Complex.continuous_re.comp (continuous_const.inner (continuous_snd.comp hc))))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p₂ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have ⟨_, hinv1⟩ := pathCoherentParams_invariant hR τ m p₁
    have ⟨_, hinv2⟩ := pathCoherentParams_invariant hR τ m p₂
    have hcs : (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re ≤
        ‖(pathCoherentParams D τ m p₁).2‖ ^ 2 / 2 + ‖(pathCoherentParams D τ m p₂).2‖ ^ 2 / 2 := by
      have h1 : (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re ≤
          ‖(pathCoherentParams D τ m p₁).2‖ * ‖(pathCoherentParams D τ m p₂).2‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      nlinarith [sq_nonneg (‖(pathCoherentParams D τ m p₁).2‖ - ‖(pathCoherentParams D τ m p₂).2‖)]
    linarith
  have hK_int_outer : Integrable (fun p₁ => ∫ p₂,
      Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
        (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) ∂μ) μ := by
    have hc := continuous_pathCoherentParams D τ m
    have hcont_prod : Continuous (fun p : GaussPath d m × GaussPath d m =>
        Real.exp ((pathCoherentParams D τ m p.1).1 + (pathCoherentParams D τ m p.2).1 +
          (⟪(pathCoherentParams D τ m p.1).2, (pathCoherentParams D τ m p.2).2⟫_ℂ).re)) :=
      Real.continuous_exp.comp
        (((continuous_fst.comp (hc.comp continuous_fst)).add
          (continuous_fst.comp (hc.comp continuous_snd))).add
          (Complex.continuous_re.comp
            ((continuous_snd.comp (hc.comp continuous_fst)).inner
              (continuous_snd.comp (hc.comp continuous_snd)))))
    refine (integrable_const (1 : ℝ)).mono'
      hcont_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun p₁ => ?_)
    have hnn : 0 ≤ ∫ p₂, Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
        (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) ∂μ :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    calc ∫ p₂, Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
            (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) ∂μ
        ≤ ∫ _p₂, (1 : ℝ) ∂μ := by
          refine integral_mono (hK_int_inner p₁) (integrable_const 1) fun p₂ => ?_
          rw [Real.exp_le_one_iff]
          have ⟨_, hinv1⟩ := pathCoherentParams_invariant hR τ m p₁
          have ⟨_, hinv2⟩ := pathCoherentParams_invariant hR τ m p₂
          have hcs : (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re ≤
              ‖(pathCoherentParams D τ m p₁).2‖ ^ 2 / 2 + ‖(pathCoherentParams D τ m p₂).2‖ ^ 2 / 2 := by
            have h1 := (Complex.re_le_norm _).trans
              (norm_inner_le_norm (pathCoherentParams D τ m p₁).2 (pathCoherentParams D τ m p₂).2)
            nlinarith [sq_nonneg (‖(pathCoherentParams D τ m p₁).2‖ - ‖(pathCoherentParams D τ m p₂).2‖)]
          linarith
      _ = 1 := by simp
  have hlim_re_le : (∫ p₁, (∫ p₂, K p₁ p₂ ∂μ) ∂μ).re ≤
      Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖ψ_m‖ ^ 2 := by
    rw [hnorm_sq_eq]
    calc (∫ p₁, (∫ p₂, K p₁ p₂ ∂μ) ∂μ).re
        ≤ ‖∫ p₁, (∫ p₂, K p₁ p₂ ∂μ) ∂μ‖ := Complex.re_le_norm _
      _ ≤ ∫ p₁, ‖∫ p₂, K p₁ p₂ ∂μ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ p₁, (∫ p₂, ‖K p₁ p₂‖ ∂μ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (by
              simp_rw [hK_norm, integral_const_mul]
              exact hK_int_outer.const_mul _)
            (Eventually.of_forall fun p₁ => norm_integral_le_integral_norm _)
      _ = Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) *
            ∫ p₁, (∫ p₂, Real.exp ((pathCoherentParams D τ m p₁).1 + (pathCoherentParams D τ m p₂).1 +
              (⟪(pathCoherentParams D τ m p₁).2, (pathCoherentParams D τ m p₂).2⟫_ℂ).re) ∂μ) ∂μ := by
          simp_rw [hK_norm, integral_const_mul]
  -- Monotonicity of `N ↦ (⟪wisEquiv ψ_m, W N (wisEquiv ψ_m)⟫_ℂ).re` yields the bound for EVERY `N`, hence `⨆ N`!
  have hmono_re : Monotone (fun N : ℕ => (⟪wisEquiv J b hb ψ_m, W N (wisEquiv J b hb ψ_m)⟫_ℂ).re) := by
    intro N₁ N₂ hN
    have h1 := lintegral_min_weight_mul_sq_eq_inner hw_meas N₁ (wisEquiv J b hb ψ_m)
    have h2 := lintegral_min_weight_mul_sq_eq_inner hw_meas N₂ (wisEquiv J b hb ψ_m)
    have hle : ∫⁻ q, min (w q) (N₁ : ℝ≥0∞) * ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
        ∫⁻ q, min (w q) (N₂ : ℝ≥0∞) * ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι :=
      lintegral_mono fun q =>
        mul_le_mul_of_nonneg_right (min_le_min_left (w q) (Nat.cast_le.mpr hN)) zero_le
    rw [h1, h2] at hle
    have hnn2 : 0 ≤ (⟪wisEquiv J b hb ψ_m, W N₂ (wisEquiv J b hb ψ_m)⟫_ℂ).re :=
      qMulOp_nonneg_of_real_nonneg (hwN_lp N₂)
        (Eventually.of_forall fun _ => ⟨Complex.ofReal_im _, ENNReal.toReal_nonneg⟩) _
    exact (ENNReal.ofReal_le_ofReal_iff hnn2).mp hle
  have hlim_re : Tendsto (fun N : ℕ => (⟪wisEquiv J b hb ψ_m, W N (wisEquiv J b hb ψ_m)⟫_ℂ).re)
      atTop (𝓝 ((∫ p₁, (∫ p₂, K p₁ p₂ ∂μ) ∂μ).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hdouble_lim
  have hstep_N : ∀ N : ℕ,
      ∫⁻ q : QSpace ι, min (w q) (N : ℝ≥0∞) * ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)
          ∂qMeasure ι ≤
        ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖ψ_m‖ ^ 2) := fun N => by
    rw [lintegral_min_weight_mul_sq_eq_inner hw_meas N (wisEquiv J b hb ψ_m)]
    exact ENNReal.ofReal_le_ofReal ((hmono_re.ge_of_tendsto hlim_re N).trans hlim_re_le)
  have hcongr_sup : (fun q : QSpace ι => w q * ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)) =
      fun q => ⨆ N : ℕ, min (w q) (N : ℝ≥0∞) * ‖(wisEquiv J b hb ψ_m : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) := by
    ext q
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re))
    refine le_trans ?_ (le_iSup (fun n : ℕ => min (w q) (n : ℝ≥0∞)) N)
    refine le_min le_rfl ?_
    dsimp only [w]
    rw [← ENNReal.ofReal_natCast N]
    exact ENNReal.ofReal_le_ofReal hN
  rw [hcongr_sup, lintegral_iSup']
  · exact iSup_le hstep_N
  · intro N
    exact (hw_meas.min aemeasurable_const).mul
      ((Lp.aestronglyMeasurable (wisEquiv J b hb ψ_m)).enorm.pow_const (2 : ℝ))
  · refine Eventually.of_forall fun q n₁ n₂ hn => ?_
    exact mul_le_mul_of_nonneg_right (min_le_min_left (w q) (Nat.cast_le.mpr hn)) zero_le

end ChernoffPathSubGaussian

/-! ### Section 4: Heat Semigroup, Ground State, and Quadratic Tail Bounds -/

section GroundStateSubGaussian

variable {d : ℕ} {ι ℌ : Type*}
variable [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- **Heat-Semigroup Sub-Gaussian Domination**: for any zero-momentum fiber Hamiltonian `H₀`
realized as the Chernoff–Trotter limit of `D.chernoffStep 0`, any `t ≥ 0`, `s : ℝ`, and `J`-real
`h : ℌ`:
`∫⁻ q, exp(s φ_Q(h)(q)) * ‖wisEquiv (e^{-t H₀} Ω)(q)‖ₑ ^ 2 ≤ exp(s² ‖h‖² / 2) * ‖e^{-t H₀} Ω‖²`. -/
theorem subgaussian_domination_expNegSemigroup
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    {h : ℌ} (hh : J.IsReal h) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
          ‖(wisEquiv J b hb (expNegSemigroup H₀ hB t (vacuum ℌ)) : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)
        ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) *
        ‖expNegSemigroup H₀ hB t (vacuum ℌ)‖ ^ 2) := by
  have hw_meas : AEMeasurable
      (fun q : QSpace ι => ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)))
      (qMeasure ι) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_re.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (qField b h)).aemeasurable)))
  have hlim_L2 := (wisEquiv J b hb).continuous.tendsto _ |>.comp (hchernoff t ht)
  have hlim_C : Tendsto (fun n : ℕ => Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) *
      ‖(D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ)‖ ^ 2)
      atTop (𝓝 (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖expNegSemigroup H₀ hB t (vacuum ℌ)‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hchernoff t ht).norm.pow 2)
  exact lintegral_weight_mul_sq_le_of_tendsto_Lp hw_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) hlim_L2 hlim_C
    (Eventually.of_forall fun n => subgaussian_domination_chernoff_pow J b hb hR hh s (t / (n : ℝ)) n)

/-- **Normalized Heat-State Sub-Gaussian Domination**: for every `t ≥ 0`, `s : ℝ`, and `J`-real
`h : ℌ`, the normalized heat state `heatApproxState H₀ hB (vacuum ℌ) t` satisfies
`∫⁻ q, exp(s φ_Q(h)(q)) * ‖wisEquiv (ψ_t)(q)‖ₑ ^ 2 ≤ exp(s² ‖h‖² / 2)`. -/
theorem subgaussian_domination_heatApproxState
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {D : ChernoffFiberData d ℌ} (hR : RealChernoffData D J)
    (H₀ : SelfAdjointOperator (FockSpace ℌ)) (hB : H₀.toPMap.BddBelow)
    (hchernoff : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => (D.chernoffStep 0 (t / (n : ℝ)) ^ n) (vacuum ℌ))
        atTop (𝓝 (expNegSemigroup H₀ hB t (vacuum ℌ))))
    {h : ℌ} (hh : J.IsReal h) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
          ‖(wisEquiv J b hb (heatApproxState H₀ hB (vacuum ℌ) t) : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)
        ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) := by
  set v := expNegSemigroup H₀ hB t (vacuum ℌ)
  have hv_ne : v ≠ 0 := by
    have hnorm := norm_heatApproxState H₀ hB vacuum_ne_zero ht
    intro h0
    have : heatApproxState H₀ hB (vacuum ℌ) t = 0 := by
      change ((‖v‖⁻¹ : ℝ) : ℂ) • v = 0
      rw [h0, smul_zero]
    rw [this, norm_zero] at hnorm
    norm_num at hnorm
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hbound := subgaussian_domination_expNegSemigroup J b hb hR H₀ hB hchernoff hh s ht
  have hscale : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
        ‖(wisEquiv J b hb (heatApproxState H₀ hB (vacuum ℌ) t) : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)
      ∂qMeasure ι =
      ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
        ∫⁻ q : QSpace ι,
          ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
            ‖(wisEquiv J b hb v : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι := by
    rw [← lintegral_const_mul']
    · refine lintegral_congr_ae ?_
      have hmap : wisEquiv J b hb (heatApproxState H₀ hB (vacuum ℌ) t) =
          ((‖v‖⁻¹ : ℝ) : ℂ) • wisEquiv J b hb v := by
        dsimp only [heatApproxState, v]; rw [map_smul]
      rw [hmap]
      filter_upwards [Lp.coeFn_smul ((‖v‖⁻¹ : ℝ) : ℂ) (wisEquiv J b hb v)] with q hq
      rw [hq, Pi.smul_apply, smul_eq_mul, enorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have hc : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le),
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hnv_pos.le) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, inv_pow]
      rw [hc]
      ring
    · exact ENNReal.ofReal_ne_top
  rw [hscale]
  calc ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ∫⁻ q : QSpace ι, ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
            ‖(wisEquiv J b hb v : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι
      ≤ ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖v‖ ^ 2) := by
        gcongr
    _ = ENNReal.ofReal ((‖v‖ ^ 2)⁻¹ * (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2) * ‖v‖ ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) := by
        congr 1; field_simp [hnv_pos.ne']

/-- **Sub-Gaussian Domination for the Unique Ground State**:
for any zero-momentum minimal-coupling fiber Hamiltonian `H₀` realized by `D.chernoffStep 0`
satisfying the Perron–Frobenius uniqueness hypotheses, its normalized ground state `ψ₀` satisfies
`∫⁻ q, exp(s φ_Q(h)(q)) * ‖wisEquiv ψ₀(q)‖ₑ ^ 2 ≤ exp(s² ‖h‖² / 2)` for ALL `J`-real `h : ℌ`
and ALL `s : ℝ`. -/
theorem subgaussian_domination_ground_state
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
    {h : ℌ} (hh : J.IsReal h) (s : ℝ) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
          ‖(wisEquiv J b hb (ψ₀ : FockSpace ℌ) : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) := by
  have hψ₀_ne : (ψ₀ : FockSpace ℌ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
  obtain ⟨ζ, hζ_norm, _, hvac_re, hvac_im⟩ :=
    (fiber_ground_state_unique J b hb H₀ hB hvac hdom hpos).1 ψ₀ hψ₀_eig hψ₀_ne
  let ψ_pos : H₀.toPMap.domain := ⟨ζ • (ψ₀ : FockSpace ℌ), H₀.toPMap.domain.smul_mem ζ ψ₀.2⟩
  have hψ_pos_norm : ‖(ψ_pos : FockSpace ℌ)‖ = 1 := by
    change ‖ζ • (ψ₀ : FockSpace ℌ)‖ = 1
    rw [norm_smul, hζ_norm, hψ₀_norm, one_mul]
  have hψ_pos_eig : H₀.toPMap ψ_pos = (infSpectrum H₀.toPMap : ℂ) • (ψ_pos : FockSpace ℌ) := by
    have hmap := H₀.toPMap.map_smul ζ ψ₀
    change H₀.toPMap ψ_pos = ζ • H₀.toPMap ψ₀ at hmap
    rw [hmap, hψ₀_eig, smul_comm]
  have hlim_pos := tendsto_heatApproxState_groundState J b hb H₀ hB hvac hdom hpos
    ψ_pos hψ_pos_norm hψ_pos_eig hvac_re hvac_im
  have hw_meas : AEMeasurable
      (fun q : QSpace ι => ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)))
      (qMeasure ι) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_re.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (qField b h)).aemeasurable)))
  have hbound_pos : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
        ‖(wisEquiv J b hb (ψ_pos : FockSpace ℌ) : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)) :=
    lintegral_weight_mul_sq_le_of_tendsto_Lp hw_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
      ((wisEquiv J b hb).continuous.tendsto _ |>.comp hlim_pos)
      tendsto_const_nhds
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact subgaussian_domination_heatApproxState J b hb hR H₀ hB hchernoff hh s ht)
  -- Phase rotation `ζ` (`‖ζ‖ = 1`) does not change `‖wisEquiv ψ₀ q‖ₑ`!
  refine le_trans (le_of_eq ?_) hbound_pos
  refine lintegral_congr_ae ?_
  have hmap : wisEquiv J b hb (ψ_pos : FockSpace ℌ) = ζ • wisEquiv J b hb (ψ₀ : FockSpace ℌ) :=
    map_smul _ ζ _
  rw [hmap]
  filter_upwards [Lp.coeFn_smul ζ (wisEquiv J b hb (ψ₀ : FockSpace ℌ))] with q hq
  rw [hq, Pi.smul_apply, smul_eq_mul, enorm_mul, ← ofReal_norm ζ, hζ_norm, ENNReal.ofReal_one, one_mul]

/-- Helper: 1D Gaussian quadratic integral `∫⁻ x, exp(a * x²) dγ₁ = (1 - 2 a)^{-1/2}` for `2 a < 1`. -/
private lemma lintegral_exp_mul_sq_stdGauss1D {a : ℝ} (ha : 2 * a < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x ^ 2)) ∂stdGauss1D =
      ENNReal.ofReal ((1 - 2 * a) ^ (-(1 / 2 : ℝ))) := by
  have hpos : 0 < 1 - 2 * a := by linarith
  let v : ℝ≥0 := ⟨(1 - 2 * a)⁻¹, inv_nonneg.mpr hpos.le⟩
  have hv : v ≠ 0 := by
    intro h0
    have hval : ((1 - 2 * a)⁻¹ : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (inv_pos.mpr hpos).ne' hval
  rw [stdGauss1D, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hcongr : (fun x : ℝ => gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x ^ 2))) =
      fun x => ENNReal.ofReal ((1 - 2 * a) ^ (-(1 / 2 : ℝ))) * gaussianPDF 0 v x := by
    ext x
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    have hv_coe : (v : ℝ) = (1 - 2 * a)⁻¹ := rfl
    rw [hv_coe, sub_zero, NNReal.coe_one]
    have hsqrt : Real.sqrt (2 * Real.pi * (1 - 2 * a)⁻¹) =
        Real.sqrt (2 * Real.pi * 1) * (Real.sqrt (1 - 2 * a))⁻¹ := by
      rw [mul_one, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    rw [hsqrt, mul_inv, inv_inv]
    have hexp_eq : Real.exp (-(x ^ 2) / (2 * 1)) * Real.exp (a * x ^ 2) =
        Real.exp (-(x ^ 2) / (2 * (1 - 2 * a)⁻¹)) := by
      rw [← Real.exp_add]; congr 1
      field_simp [hpos.ne']; ring
    rw [mul_assoc, hexp_eq]
    have hsq_ne : Real.sqrt (1 - 2 * a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsq_ne]
  simp_rw [Pi.mul_apply]
  rw [hcongr, lintegral_const_mul _ (measurable_gaussianPDF 0 v)]
  have hprob : ∫⁻ x : ℝ, gaussianPDF 0 v x ∂volume = 1 := by
    have h := measure_univ (μ := ProbabilityTheory.gaussianReal 0 v)
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h
  rw [hprob, mul_one]

/-- **Multi-Mode Quadratic Field Sub-Gaussian Bound (`lem:tail` Step 2)**:
if `F ∈ Lp ℂ 2 (qMeasure ι)` satisfies the linear sub-Gaussian bound for every `J`-real `h : ℌ`,
then for any finite family `h : Fin M → ℌ` of `J`-real vectors and any `β ≥ 0`:
`∫⁻ q, exp(β ∑_m (φ_Q(h_m)(q))²) |F(q)|² ≤ ∫⁻ ξ, exp(β ‖∑_m ξ_m h_m‖²) d(stdGaussPi M)(ξ)`. -/
theorem subgaussian_multi_quadratic_bound
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    {F : Lp ℂ 2 (qMeasure ι)}
    (hsubg : ∀ (v : ℌ), J.IsReal v → ∀ s : ℝ,
      ∫⁻ q : QSpace ι,
          ENNReal.ofReal (Real.exp (s * ((qField b v : QSpace ι → ℂ) q).re)) *
            ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
        ENNReal.ofReal (Real.exp (s ^ 2 * ‖v‖ ^ 2 / 2)))
    {M : ℕ} (h : Fin M → ℌ) (hh : ∀ m, J.IsReal (h m)) {β : ℝ} (hβ : 0 ≤ β) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (β * ∑ m : Fin M, ((qField b (h m) : QSpace ι → ℂ) q).re ^ 2)) *
          ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ∫⁻ ξ : Fin M → ℝ,
        ENNReal.ofReal (Real.exp (β * ‖∑ m : Fin M, (ξ m : ℂ) • h m‖ ^ 2)) ∂(stdGaussPi M) := by
  -- Helper: Gaussian linearization `exp(β ∑_m x_m²) = ∫⁻ ξ, exp(√(2 β) ∑_m ξ_m x_m) d(stdGaussPi M)`!
  have hlin_pt : ∀ x : Fin M → ℝ,
      ENNReal.ofReal (Real.exp (β * ∑ m : Fin M, x m ^ 2)) =
        ∫⁻ ξ : Fin M → ℝ,
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, ξ m * x m)) ∂(stdGaussPi M) := by
    intro x
    let f : Fin M → ℝ → ℝ := fun m u => Real.exp ((Real.sqrt (2 * β) * x m) * u)
    have hprod : ∀ ξ : Fin M → ℝ,
        Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, ξ m * x m) =
          ∏ m : Fin M, f m (ξ m) := fun ξ => by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun m _ => by dsimp only [f]; congr 1; ring
    have hint_m : ∀ m : Fin M, Integrable (f m) (ProbabilityTheory.gaussianReal 0 1) := fun m =>
      ProbabilityTheory.integrable_exp_mul_gaussianReal _
    have hint_pi : Integrable (fun ξ : Fin M → ℝ => ∏ m : Fin M, f m (ξ m)) (stdGaussPi M) :=
      Integrable.fintype_prod hint_m
    have hval_pi : ∫ ξ : Fin M → ℝ, (∏ m : Fin M, f m (ξ m)) ∂(stdGaussPi M) =
        Real.exp (β * ∑ m : Fin M, x m ^ 2) := by
      dsimp only [stdGaussPi]
      rw [integral_fintype_prod_eq_prod f]
      have h1d : ∀ m : Fin M,
          ∫ u : ℝ, f m u ∂(ProbabilityTheory.gaussianReal 0 1) =
            Real.exp (β * x m ^ 2) := fun m => by
        have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
          (Real.sqrt (2 * β) * x m)
        simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
        dsimp only [f]
        rw [hmgf, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * β)]
        congr 1; ring
      simp_rw [h1d, ← Real.exp_sum, ← Finset.mul_sum]
    simp_rw [hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pi
      (Eventually.of_forall fun ξ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), hval_pi]
  -- Pick strongly measurable representatives of `qField b (h m)` for Tonelli!
  let φ_rep : Fin M → QSpace ι → ℝ := fun m =>
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b (h m)))).mk _
  have hφ_meas : ∀ m, Measurable (φ_rep m) := fun m =>
    (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (qField b (h m)))).measurable_mk
  have hφ_ae : ∀ᵐ q ∂qMeasure ι, ∀ m : Fin M,
      ((qField b (h m) : QSpace ι → ℂ) q).re = φ_rep m q := by
    rw [ae_all_iff]
    intro m
    exact (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (qField b (h m)))).ae_eq_mk
  -- Express LHS via `φ_rep` and apply Tonelli (`lintegral_prod_symm`)!
  let F₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hF₀_meas : Measurable F₀ := (Lp.aestronglyMeasurable F).measurable_mk
  have hF₀_ae : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] F₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
  have hLHS : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (Real.exp (β * ∑ m : Fin M, ((qField b (h m) : QSpace ι → ℂ) q).re ^ 2)) *
        ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι =
      ∫⁻ ξ : Fin M → ℝ, (∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, ξ m * φ_rep m q)) *
          ‖F₀ q‖ₑ ^ (2 : ℝ) ∂qMeasure ι) ∂(stdGaussPi M) := by
    have hcongr1 : (fun q : QSpace ι =>
        ENNReal.ofReal (Real.exp (β * ∑ m : Fin M, ((qField b (h m) : QSpace ι → ℂ) q).re ^ 2)) *
          ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
        fun q => ∫⁻ ξ : Fin M → ℝ,
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, ξ m * φ_rep m q)) *
            ‖F₀ q‖ₑ ^ (2 : ℝ) ∂(stdGaussPi M) := by
      filter_upwards [hφ_ae, hF₀_ae] with q hq hF
      rw [hF, lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hsum_eq : ∑ m : Fin M, ((qField b (h m) : QSpace ι → ℂ) q).re ^ 2 =
          ∑ m : Fin M, φ_rep m q ^ 2 := Finset.sum_congr rfl fun m _ => by rw [hq m]
      rw [hsum_eq]
      exact hlin_pt (fun m => φ_rep m q)
    rw [lintegral_congr_ae hcongr1]
    have hmeas_prod : Measurable (fun p : QSpace ι × (Fin M → ℝ) =>
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, p.2 m * φ_rep m p.1)) *
          ‖F₀ p.1‖ₑ ^ (2 : ℝ)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul ?_))).mul
        ((hF₀_meas.comp measurable_fst).enorm.pow_const (2 : ℝ))
      exact Finset.measurable_sum Finset.univ fun m _ =>
        ((measurable_pi_apply m).comp measurable_snd).mul ((hφ_meas m).comp measurable_fst)
    exact (lintegral_prod_symm _ hmeas_prod.aemeasurable).symm.trans
      (lintegral_prod _ hmeas_prod.aemeasurable) |>.symm
  rw [hLHS]
  refine lintegral_mono fun ξ => ?_
  -- Identify `∑ m, ξ m * φ_rep m q = (qField b (∑ m, (ξ m : ℂ) • h m) q).re` a.e. and apply `hsubg`!
  let v_ξ : ℌ := ∑ m : Fin M, (ξ m : ℂ) • h m
  have hv_real : J.IsReal v_ξ := by
    dsimp only [v_ξ]
    change J.toEquiv (∑ m : Fin M, (ξ m : ℂ) • h m) = ∑ m : Fin M, (ξ m : ℂ) • h m
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smulₛₗ, Complex.conj_ofReal, hh m]
  have hlin_qField : (fun q : QSpace ι => ∑ m : Fin M, ξ m * φ_rep m q) =ᵐ[qMeasure ι]
      fun q => ((qField b v_ξ : QSpace ι → ℂ) q).re := by
    have hsum_lp : qField b v_ξ = ∑ m : Fin M, (ξ m : ℂ) • qField b (h m) := by
      dsimp only [qField, v_ξ]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, map_smul]
    have hsum_ae : ∀ (s : Finset (Fin M)),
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
    filter_upwards [hφ_ae, hsum_lp ▸ hsum_ae Finset.univ] with q hq hqsum
    rw [hqsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_ofReal_mul, hq m]
  have hcongr_ξ : (fun q : QSpace ι =>
      ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ∑ m : Fin M, ξ m * φ_rep m q)) *
        ‖F₀ q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
      fun q => ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ((qField b v_ξ : QSpace ι → ℂ) q).re)) *
        ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hlin_qField, hF₀_ae] with q h1 h2
    rw [h1, h2]
  rw [lintegral_congr_ae hcongr_ξ]
  calc ∫⁻ q : QSpace ι,
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) * ((qField b v_ξ : QSpace ι → ℂ) q).re)) *
            ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι
      ≤ ENNReal.ofReal (Real.exp (Real.sqrt (2 * β) ^ 2 * ‖v_ξ‖ ^ 2 / 2)) :=
        hsubg v_ξ hv_real (Real.sqrt (2 * β))
    _ = ENNReal.ofReal (Real.exp (β * ‖v_ξ‖ ^ 2)) := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * β)]
        congr 2; ring

/-- **Single-Mode Quadratic Sub-Gaussian Bound**:
if `F` satisfies the linear sub-Gaussian bound for a vector `h : ℌ`, then for every
`β ≥ 0` with `2 * β * ‖h‖ ^ 2 < 1`:
`∫⁻ q, exp(β * (φ_Q(h)(q))²) * ‖F(q)‖ₑ ^ 2 ≤ (1 - 2 β ‖h‖²)^{-1/2}`. -/
theorem subgaussian_quadratic_bound
    (b : HilbertBasis ι ℂ ℌ)
    {F : Lp ℂ 2 (qMeasure ι)} {h : ℌ}
    (hsubg : ∀ s : ℝ,
      ∫⁻ q : QSpace ι,
          ENNReal.ofReal (Real.exp (s * ((qField b h : QSpace ι → ℂ) q).re)) *
            ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
        ENNReal.ofReal (Real.exp (s ^ 2 * ‖h‖ ^ 2 / 2)))
    {β : ℝ} (hβ : 0 ≤ β) (hβ_lt : 2 * β * ‖h‖ ^ 2 < 1) :
    ∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp (β * ((qField b h : QSpace ι → ℂ) q).re ^ 2)) *
          ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι ≤
      ENNReal.ofReal ((1 - 2 * β * ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  -- Direct 1D Tonelli linearization over `stdGauss1D` (requiring `hsubg` ONLY on `h` itself)!
  have hlin_1d : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (β * x ^ 2)) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * x)) ∂stdGauss1D := by
    intro x
    have hint : Integrable (fun ξ : ℝ => Real.exp ((Real.sqrt (2 * β) * x) * ξ)) stdGauss1D :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal _
    have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
      (Real.sqrt (2 * β) * x)
    simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    have hval : ∫ ξ : ℝ, Real.exp ((Real.sqrt (2 * β) * x) * ξ) ∂stdGauss1D = Real.exp (β * x ^ 2) := by
      rw [stdGauss1D, hmgf, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * β)]
      congr 1; ring
    have hrew : (fun ξ : ℝ => ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * x))) =
        fun ξ => ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * x) * ξ)) := by
      ext ξ; congr 2; ring
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), hval]
  let φ_rep : QSpace ι → ℝ :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b h))).mk _
  have hφ_meas : Measurable φ_rep :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (qField b h))).measurable_mk
  have hφ_ae : (fun q => ((qField b h : QSpace ι → ℂ) q).re) =ᵐ[qMeasure ι] φ_rep :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (qField b h))).ae_eq_mk
  let F₀ : QSpace ι → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hF₀_meas : Measurable F₀ := (Lp.aestronglyMeasurable F).measurable_mk
  have hF₀_ae : (F : QSpace ι → ℂ) =ᵐ[qMeasure ι] F₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
  have hLHS : ∫⁻ q : QSpace ι,
      ENNReal.ofReal (Real.exp (β * ((qField b h : QSpace ι → ℂ) q).re ^ 2)) *
        ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) ∂qMeasure ι =
      ∫⁻ ξ : ℝ, (∫⁻ q : QSpace ι,
        ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * φ_rep q)) *
          ‖F₀ q‖ₑ ^ (2 : ℝ) ∂qMeasure ι) ∂stdGauss1D := by
    have hcongr1 : (fun q : QSpace ι =>
        ENNReal.ofReal (Real.exp (β * ((qField b h : QSpace ι → ℂ) q).re ^ 2)) *
          ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
        fun q => ∫⁻ ξ : ℝ,
          ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * φ_rep q)) *
            ‖F₀ q‖ₑ ^ (2 : ℝ) ∂stdGauss1D := by
      filter_upwards [hφ_ae, hF₀_ae] with q hq hF
      rw [hF, lintegral_mul_const _ (by fun_prop), hq, hlin_1d]
    rw [lintegral_congr_ae hcongr1]
    have hmeas_prod : Measurable (fun p : QSpace ι × ℝ =>
        ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * p.2) * φ_rep p.1)) *
          ‖F₀ p.1‖ₑ ^ (2 : ℝ)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_snd).mul (hφ_meas.comp measurable_fst)))).mul
        ((hF₀_meas.comp measurable_fst).enorm.pow_const (2 : ℝ))
    exact ((lintegral_prod_symm _ hmeas_prod.aemeasurable).symm.trans
      (lintegral_prod _ hmeas_prod.aemeasurable)).symm
  rw [hLHS]
  calc ∫⁻ ξ : ℝ, (∫⁻ q : QSpace ι,
          ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * φ_rep q)) *
            ‖F₀ q‖ₑ ^ (2 : ℝ) ∂qMeasure ι) ∂stdGauss1D
      ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp ((β * ‖h‖ ^ 2) * ξ ^ 2)) ∂stdGauss1D := by
        refine lintegral_mono fun ξ => ?_
        have hcongr_ξ : (fun q : QSpace ι =>
            ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * φ_rep q)) *
              ‖F₀ q‖ₑ ^ (2 : ℝ)) =ᵐ[qMeasure ι]
            fun q => ENNReal.ofReal (Real.exp ((Real.sqrt (2 * β) * ξ) * ((qField b h : QSpace ι → ℂ) q).re)) *
              ‖(F : QSpace ι → ℂ) q‖ₑ ^ (2 : ℝ) := by
          filter_upwards [hφ_ae, hF₀_ae] with q hq hF
          rw [hq, hF]
        rw [lintegral_congr_ae hcongr_ξ]
        refine (hsubg (Real.sqrt (2 * β) * ξ)).trans_eq ?_
        congr 2
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * β)]
        ring
    _ = ENNReal.ofReal ((1 - 2 * β * ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
        have h1 := lintegral_exp_mul_sq_stdGauss1D (a := β * ‖h‖ ^ 2) (by linarith)
        simpa [mul_assoc] using h1

end GroundStateSubGaussian

end PauliFierzUV.Foundations.Gaussian
