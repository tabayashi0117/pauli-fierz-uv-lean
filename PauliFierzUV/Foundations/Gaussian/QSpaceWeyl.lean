import PauliFierzUV.Foundations.Gaussian.QSpacePositivity
import PauliFierzUV.Foundations.Fock.Weyl

/-!
# Wiener–Itô–Segal Intertwining with Conjugations, Weyl Operators, and Field Operators

This module bridges the Q-space representation (`QSpace`, `QSpacePositivity`) with the Fock-space
Weyl and creation/annihilation calculus (`Fock.Weyl`, `Fock.CreationAnnihilation`):

1. **`wisEquiv J b hb`**: Wiener–Itô–Segal unitary equivalence
   `FockSpace ℌ ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι)` along any `J`-real Hilbert basis `b` of `(ℌ, J)`.
2. **Real-basis conjugation compatibility (`repr_conj_eq_conjLp`)**:
   `b.repr (J.toEquiv f) = conjLp (b.repr f)`.
3. **Weyl / Cameron–Martin intertwining (`wisEquiv_weylOp_eq_cmShiftQ`)**:
   `wisEquiv J b hb (weylOp g ψ) = cmShiftQ (b.repr g) (wisEquiv J b hb ψ)`, yielding positivity
   preservation for `weylOp g` (`J.IsReal g`) and for `ϑ e^{-i t Φ(h)} ϑ⁻¹`
   (`wisEquiv_fourierPhase_expField_positivityPreserving`).
4. **Multiplication-operator realization of `expField t h = e^{i t Φ(h)}`** (`wisEquiv_expField_real_coeFn`):
   `(wisEquiv J b hb (expField t h ψ))(q) = exp(i t φ_Q(h)(q)) * (wisEquiv J b hb ψ)(q)` a.e.
5. **General `L¹(Q)` Fourier uniqueness (`ae_eq_zero_of_forall_integral_mul_cexp_eq_zero`)** via
   `Measure.ext_of_charFunDual` + square-cylinder π-λ induction.
6. **Multiplication-operator realization of `Φ(h)` on the full maximal domain `createDomain h`**
   (`wisEquiv_fieldOp_real_coeFn`):
   `(wisEquiv J b hb (fieldOp h ψ))(q) = φ_Q(h)(q) * (wisEquiv J b hb ψ)(q)` a.e.
7. **Positivity preservation of `secondQuantContraction C hC`** for every `J`-commuting
   contraction `C : ℌ₁ →L[ℂ] ℌ₂` (`wisEquiv_secondQuantContraction_positivityPreserving`).
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Filter Topology PauliFierzUV.Foundations.Fock

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. `wisEquiv` Along a `J`-Real Hilbert Basis -/

/-- Wiener–Itô–Segal unitary isomorphism `FockSpace ℌ ≃ₗᵢ[ℂ] L²(QSpace ι, qMeasure ι)`
along a `J`-real Hilbert basis `b : HilbertBasis ι ℂ ℌ` (`∀ i, J.toEquiv (b i) = b i`). -/
def wisEquiv {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (_J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ)
    (_hb : ∀ i, _J.toEquiv (b i) = b i) :
    FockSpace ℌ ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) :=
  wisEquivOfBasis b

/-- Q-space Gaussian linear field `φ_Q(f) := gaussField ι (b.repr f)` for `f : ℌ`. -/
def qField {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (f : ℌ) : Lp ℂ 2 (qMeasure ι) :=
  gaussField ι (b.repr f)

@[simp]
lemma wisEquiv_expVec {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (f : ℌ) :
    wisEquiv J b hb (expVec f) = wickExp (b.repr f) :=
  wisEquivOfBasis_expVec b f

@[simp]
lemma wisEquiv_vacuum {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) :
    wisEquiv J b hb (vacuum ℌ) = wickExpFin (0 : ι →₀ ℂ) :=
  wisEquivOfBasis_vacuum b

lemma wisEquiv_vacuum_coeFn {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) :
    (wisEquiv J b hb (vacuum ℌ) : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun _ => 1 := by
  rw [wisEquiv_vacuum]
  filter_upwards [wickExpFin_coeFn (0 : ι →₀ ℂ)] with q hq
  simp [hq, wickExpFinFun]

lemma isNonnegQ_wisEquiv_vacuum {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) :
    IsNonnegQ (wisEquiv J b hb (vacuum ℌ)) := by
  constructor
  · filter_upwards [wisEquiv_vacuum_coeFn J b hb] with q hq; rw [hq]; simp
  · filter_upwards [wisEquiv_vacuum_coeFn J b hb] with q hq; rw [hq]; simp

/-- A `J`-real Hilbert basis intertwines `J` with coordinatewise conjugation `conjLp`. -/
lemma repr_conj_eq_conjLp {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i) (f : ℌ) :
    b.repr (J.toEquiv f) = conjLp (b.repr f) := by
  ext i
  rw [conjLp_apply, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  calc ⟪b i, J.toEquiv f⟫_ℂ = ⟪J.toEquiv (b i), J.toEquiv f⟫_ℂ := by rw [hb i]
    _ = ⟪f, b i⟫_ℂ := J.inner_map_map (b i) f
    _ = starRingEnd ℂ ⟪b i, f⟫_ℂ := (inner_conj_symm _ _).symm

lemma conjLp_repr_of_isReal {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b : HilbertBasis ι ℂ ℌ} (hb : ∀ i, J.toEquiv (b i) = b i)
    {f : ℌ} (hf : J.IsReal f) :
    conjLp (b.repr f) = b.repr f := by
  rw [← repr_conj_eq_conjLp J b hb, hf]

lemma qField_real_im_zero {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {J : Conjugation ℌ} {b : HilbertBasis ι ℂ ℌ} (hb : ∀ i, J.toEquiv (b i) = b i)
    {h : ℌ} (hh : J.IsReal h) :
    ∀ᵐ q ∂qMeasure ι, ((qField b h : QSpace ι → ℂ) q).im = 0 :=
  gaussField_real_im_zero (conjLp_repr_of_isReal hb hh)

/-! ### 2. Weyl / Cameron–Martin Intertwining and Positivity Preservation -/

/-- `wisEquiv` intertwines `weylOp g` with `cmShiftQ (b.repr g)` for every `g : ℌ`. -/
theorem wisEquiv_weylOp_eq_cmShiftQ {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (g : ℌ) (ψ : FockSpace ℌ) :
    wisEquiv J b hb (weylOp g ψ) = cmShiftQ (b.repr g) (wisEquiv J b hb ψ) := by
  have hclm :
      (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.comp
        (weylOp g).toLinearIsometry.toContinuousLinearMap =
      (cmShiftQ (b.repr g)).toLinearIsometry.toContinuousLinearMap.comp
        (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap := by
    refine ext_expVec fun f => ?_
    change wisEquiv J b hb (weylOp g (expVec f)) = cmShiftQ (b.repr g) (wisEquiv J b hb (expVec f))
    rw [weylOp_apply_expVec, map_smul, wisEquiv_expVec, wisEquiv_expVec, cmShiftQ_wickExp,
      map_add, b.repr.norm_map, b.repr.inner_map_map]
    push_cast
    rfl
  exact congrArg (fun T => T ψ) hclm

/-- For every `J`-real `g : ℌ`, `weylOp g` preserves `IsNonnegQ` in the Q-space representation. -/
theorem wisEquiv_weylOp_real_positivityPreserving {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {g : ℌ} (hg : J.IsReal g) (F : Lp ℂ 2 (qMeasure ι)) (hF : IsNonnegQ F) :
    IsNonnegQ (wisEquiv J b hb (weylOp g ((wisEquiv J b hb).symm F))) := by
  rw [wisEquiv_weylOp_eq_cmShiftQ, LinearIsometryEquiv.apply_symm_apply]
  exact cmShiftQ_positivityPreserving (conjLp_repr_of_isReal hb hg) F hF

/-- For every `J`-real `h : ℌ` and `t : ℝ`, `ϑ e^{-i t Φ(h)} ϑ⁻¹` preserves `IsNonnegQ`. -/
theorem wisEquiv_fourierPhase_expField_positivityPreserving {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (t : ℝ) {h : ℌ} (hh : J.IsReal h) (F : Lp ℂ 2 (qMeasure ι)) (hF : IsNonnegQ F) :
    IsNonnegQ (wisEquiv J b hb
      (fourierPhaseUnitary ℌ (expField (-t) h
        ((fourierPhaseUnitary ℌ).symm ((wisEquiv J b hb).symm F))))) := by
  rw [fourierPhaseUnitary_expField]
  have hth : J.IsReal ((t : ℂ) • h) := by
    change J.toEquiv ((t : ℂ) • h) = (t : ℂ) • h
    rw [map_smulₛₗ, Complex.conj_ofReal, hh]
  exact wisEquiv_weylOp_real_positivityPreserving J b hb hth F hF

/-- **Contraction positivity preservation on general Hilbert spaces**: for any contraction
`C : ℌ₁ →L[ℂ] ℌ₂` (`‖C‖ ≤ 1`) commuting with conjugations `J₁, J₂`, its second quantization
`secondQuantContraction C hC` preserves `IsNonnegQ` under `wisEquiv`. -/
theorem wisEquiv_secondQuantContraction_positivityPreserving
    {ι₁ ι₂ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (J₁ : Conjugation ℌ₁) (b₁ : HilbertBasis ι₁ ℂ ℌ₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation ℌ₂) (b₂ : HilbertBasis ι₂ ℂ ℌ₂) (hb₂ : ∀ i, J₂.toEquiv (b₂ i) = b₂ i)
    {C : ℌ₁ →L[ℂ] ℌ₂} (hC : ‖C‖ ≤ 1)
    (hC_real : ∀ x, C (J₁.toEquiv x) = J₂.toEquiv (C x))
    (F : Lp ℂ 2 (qMeasure ι₁)) (hF : IsNonnegQ F) :
    IsNonnegQ (wisEquiv J₂ b₂ hb₂ (secondQuantContraction C hC ((wisEquiv J₁ b₁ hb₁).symm F))) := by
  let C_lp : lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2 :=
    b₂.repr.toLinearIsometry.toContinuousLinearMap.comp
      (C.comp b₁.repr.symm.toLinearIsometry.toContinuousLinearMap)
  have hC_lp_norm : ‖C_lp‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    change ‖b₂.repr (C (b₁.repr.symm z))‖ ≤ ‖z‖
    rw [b₂.repr.norm_map]
    calc ‖C (b₁.repr.symm z)‖ ≤ ‖C‖ * ‖b₁.repr.symm z‖ := C.le_opNorm _
      _ ≤ 1 * ‖z‖ := by rw [b₁.repr.symm.norm_map]; gcongr
      _ = ‖z‖ := one_mul _
  have hC_lp_real : ∀ z, C_lp (conjLp z) = conjLp (C_lp z) := fun z => by
    change b₂.repr (C (b₁.repr.symm (conjLp z))) = conjLp (b₂.repr (C (b₁.repr.symm z)))
    have h1 : b₁.repr.symm (conjLp z) = J₁.toEquiv (b₁.repr.symm z) := by
      apply b₁.repr.injective
      rw [LinearIsometryEquiv.apply_symm_apply, repr_conj_eq_conjLp J₁ b₁ hb₁,
        LinearIsometryEquiv.apply_symm_apply]
    rw [h1, hC_real, repr_conj_eq_conjLp J₂ b₂ hb₂]
  have hEq : wisEquiv J₂ b₂ hb₂ (secondQuantContraction C hC ((wisEquiv J₁ b₁ hb₁).symm F)) =
      gammaQContraction C_lp hC_lp_norm F := by
    have hclm :
        (wisEquiv J₂ b₂ hb₂).toLinearIsometry.toContinuousLinearMap.comp
          ((secondQuantContraction C hC).comp (wisEquiv J₁ b₁ hb₁).symm.toLinearIsometry.toContinuousLinearMap) =
        gammaQContraction C_lp hC_lp_norm := by
      have h1 : (wisEquiv J₂ b₂ hb₂).toLinearIsometry.toContinuousLinearMap.comp
            (secondQuantContraction C hC) =
          (gammaQContraction C_lp hC_lp_norm).comp (wisEquiv J₁ b₁ hb₁).toLinearIsometry.toContinuousLinearMap := by
        refine ext_expVec fun f => ?_
        change wisEquiv J₂ b₂ hb₂ (secondQuantContraction C hC (expVec f)) =
          gammaQContraction C_lp hC_lp_norm (wisEquiv J₁ b₁ hb₁ (expVec f))
        rw [expVec_apply_secondQuantContraction, wisEquiv_expVec, wisEquiv_expVec]
        change wickExp (b₂.repr (C f)) =
          wisEquivLp ι₂ (secondQuantContraction C_lp hC_lp_norm ((wisEquivLp ι₁).symm (wickExp (b₁.repr f))))
        dsimp only [wickExp]
        rw [(wisEquivLp ι₁).symm_apply_apply, expVec_apply_secondQuantContraction]
        congr 2
        change b₂.repr (C f) = b₂.repr (C (b₁.repr.symm (b₁.repr f)))
        rw [b₁.repr.symm_apply_apply]
      refine ContinuousLinearMap.ext fun G => ?_
      have := congrArg (fun T => T ((wisEquiv J₁ b₁ hb₁).symm G)) h1
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] using this
    exact congrArg (fun T => T F) hclm
  rw [hEq]
  exact gammaQContraction_positivityPreserving hC_lp_norm hC_lp_real F hF

/-! ### 3. Multiplication-Operator Realization of `expField t h = e^{i t Φ(h)}` -/

/-- For every `J`-real `h : ℌ`, `t : ℝ`, and `ψ : FockSpace ℌ`, `e^{i t Φ(h)}` acts in Q-space
as pointwise multiplication by `q ↦ exp(i t φ_Q(h)(q))`. -/
theorem wisEquiv_expField_real_coeFn {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (t : ℝ) {h : ℌ} (hh : J.IsReal h) (ψ : FockSpace ℌ) :
    (wisEquiv J b hb (expField t h ψ) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => Complex.exp (Complex.I * (t : ℂ) * (qField b h : QSpace ι → ℂ) q) *
        (wisEquiv J b hb ψ : QSpace ι → ℂ) q := by
  let u : QSpace ι → ℂ := fun q => Complex.exp (Complex.I * (t : ℂ) * (qField b h : QSpace ι → ℂ) q)
  have hu_meas : AEStronglyMeasurable u (qMeasure ι) :=
    (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (qField b h))))
  have hu_norm : ∀ᵐ q ∂qMeasure ι, ‖u q‖ = 1 := by
    filter_upwards [qField_real_im_zero hb hh] with q hq
    dsimp only [u]
    rw [Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * (qField b h : QSpace ι → ℂ) q).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im, hq]
    rw [hre, Real.exp_zero]
  have hmul_eLpNorm : ∀ G : Lp ℂ 2 (qMeasure ι),
      eLpNorm (fun q => u q * (G : QSpace ι → ℂ) q) 2 (qMeasure ι) = eLpNorm (G : QSpace ι → ℂ) 2 (qMeasure ι) := by
    intro G
    refine eLpNorm_congr_norm_ae (hu_meas.mul (Lp.aestronglyMeasurable G)) (Lp.aestronglyMeasurable G) ?_
    filter_upwards [hu_norm] with q hq
    rw [norm_mul, hq, one_mul]
  have hmul_memLp : ∀ G : Lp ℂ 2 (qMeasure ι), MemLp (fun q => u q * (G : QSpace ι → ℂ) q) 2 (qMeasure ι) := fun G =>
    (Lp.memLp G).mono (hu_meas.mul (Lp.aestronglyMeasurable G)) (by
      filter_upwards [hu_norm] with q hq; rw [norm_mul, hq, one_mul])
  let M : Lp ℂ 2 (qMeasure ι) →ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι) :=
    { toFun := fun G => (hmul_memLp G).toLp (fun q => u q * (G : QSpace ι → ℂ) q)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmul_memLp (G₁ + G₂)),
          Lp.coeFn_add ((hmul_memLp G₁).toLp _) ((hmul_memLp G₂).toLp _),
          MemLp.coeFn_toLp (hmul_memLp G₁), MemLp.coeFn_toLp (hmul_memLp G₂),
          Lp.coeFn_add G₁ G₂] with q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun α G => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (hmul_memLp (α • G)),
          Lp.coeFn_smul α ((hmul_memLp G).toLp _),
          MemLp.coeFn_toLp (hmul_memLp G), Lp.coeFn_smul α G] with q h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring
      norm_map' := fun G => by
        change ‖(hmul_memLp G).toLp _‖ = ‖G‖
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hmul_memLp G)), hmul_eLpNorm G] }
  have hM_coe : ∀ G : Lp ℂ 2 (qMeasure ι),
      (M G : QSpace ι → ℂ) =ᵐ[qMeasure ι] fun q => u q * (G : QSpace ι → ℂ) q :=
    fun G => MemLp.coeFn_toLp (hmul_memLp G)
  have hEq : wisEquiv J b hb (expField t h ψ) = M (wisEquiv J b hb ψ) := by
    have hclm :
        (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.comp
          (expField t h).toLinearIsometry.toContinuousLinearMap =
        M.toContinuousLinearMap.comp
          (wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap := by
      refine ext_expVec fun f => ?_
      change wisEquiv J b hb (expField t h (expVec f)) = M (wisEquiv J b hb (expVec f))
      rw [expField, wisEquiv_weylOp_eq_cmShiftQ, wisEquiv_expVec, map_smul, cmShiftQ_wickExp]
      apply Lp.ext
      set zh : lp (fun _ : ι => ℂ) 2 := b.repr h
      set zf : lp (fun _ : ι => ℂ) 2 := b.repr f
      have hzh_real : conjLp zh = zh := conjLp_repr_of_isReal hb hh
      have hnorm_ith : ‖(Complex.I * (t : ℂ)) • zh‖ ^ 2 = t ^ 2 * ‖zh‖ ^ 2 := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      have hgauss_add : (gaussField ι (zf + (Complex.I * (t : ℂ)) • zh) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
          fun q => (gaussField ι zf : QSpace ι → ℂ) q +
            Complex.I * (t : ℂ) * (gaussField ι zh : QSpace ι → ℂ) q := by
        rw [map_add, map_smul]
        filter_upwards [Lp.coeFn_add (gaussField ι zf) ((Complex.I * (t : ℂ)) • gaussField ι zh),
          Lp.coeFn_smul (Complex.I * (t : ℂ)) (gaussField ι zh)] with q h1 h2
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
      have hquad : ⟪conjLp (zf + (Complex.I * (t : ℂ)) • zh), zf + (Complex.I * (t : ℂ)) • zh⟫_ℂ =
          ⟪conjLp zf, zf⟫_ℂ + 2 * (Complex.I * (t : ℂ)) * ⟪zh, zf⟫_ℂ -
            ((t ^ 2 * ‖zh‖ ^ 2 : ℝ) : ℂ) := by
        rw [conjLp_add, conjLp_smul, map_mul, Complex.conj_I, Complex.conj_ofReal, hzh_real,
          inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right]
        have hcross : ⟪conjLp zf, zh⟫_ℂ = ⟪zh, zf⟫_ℂ := by
          calc ⟪conjLp zf, zh⟫_ℂ = ⟪conjLp zf, conjLp zh⟫_ℂ := by rw [hzh_real]
            _ = (starRingEnd ℂ) ⟪zf, zh⟫_ℂ := inner_conjLp_conjLp zf zh
            _ = ⟪zh, zf⟫_ℂ := inner_conj_symm zh zf
        have hzh_sq : ⟪zh, zh⟫_ℂ = ((‖zh‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        have hconj_neg : (starRingEnd ℂ) (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
          simp
        rw [hcross, hzh_sq, hconj_neg]
        push_cast
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf
        rw [hI]
        ring
      have hlin_in : ⟪(Complex.I * (t : ℂ)) • zh, zf⟫_ℂ = -(Complex.I * (t : ℂ)) * ⟪zh, zf⟫_ℂ := by
        rw [inner_smul_left]
        simp
      filter_upwards [Lp.coeFn_smul
          (Complex.exp (-((‖(Complex.I * (t : ℂ)) • zh‖ ^ 2 / 2 : ℝ) : ℂ) -
            ⟪(Complex.I * (t : ℂ)) • zh, zf⟫_ℂ))
          (wickExp (zf + (Complex.I * (t : ℂ)) • zh)),
        wickExp_coeFn (zf + (Complex.I * (t : ℂ)) • zh), hgauss_add,
        hM_coe (wickExp zf), wickExp_coeFn zf] with q h1 h2 h3 h4 h5
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, h5, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hnorm_ith, hlin_in, hquad]
      dsimp only [u, qField]
      push_cast
      ring
    exact congrArg (fun T => T ψ) hclm
  rw [hEq]
  exact hM_coe (wisEquiv J b hb ψ)

/-! ### 4. General `L¹(QSpace ι)` Fourier Uniqueness -/

/-- If `D ∈ L¹(QSpace ι, qMeasure ι)` has vanishing imaginary-exponential integrals for all
finitely supported real vectors `c : ι →₀ ℝ`, then `D = 0` a.e. -/
theorem ae_eq_zero_of_forall_integral_mul_cexp_eq_zero {ι : Type*}
    {D : QSpace ι → ℂ} (hD : Integrable D (qMeasure ι))
    (h : ∀ c : ι →₀ ℝ,
      ∫ q : QSpace ι, D q * Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) ∂qMeasure ι = 0) :
    D =ᵐ[qMeasure ι] 0 := by
  classical
  -- Step 1: Real-valued case via positive/negative part decomposition + `Measure.ext_of_charFunDual`.
  have hreal_case : ∀ (f : QSpace ι → ℝ), Integrable f (qMeasure ι) →
      (∀ c : ι →₀ ℝ,
        ∫ q : QSpace ι, (f q : ℂ) *
          Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) ∂qMeasure ι = 0) →
      f =ᵐ[qMeasure ι] 0 := by
    intro f hf hchar
    -- Prove `∫ q in A, f q ∂qMeasure ι = 0` for all square cylinders `A = Set.pi s U`
    have hbox : ∀ A ∈ squareCylinders (fun _ : ι => {S : Set ℝ | MeasurableSet S}),
        ∫ q in A, f q ∂qMeasure ι = 0 := by
      rintro A ⟨s, U, hU, rfl⟩
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hU
      let fp : QSpace ι → ℝ := fun q => max (f q) 0
      let fm : QSpace ι → ℝ := fun q => max (-f q) 0
      have hfp_int : Integrable fp (qMeasure ι) := hf.pos_part
      have hfm_int : Integrable fm (qMeasure ι) := hf.neg.pos_part
      have hf_split : ∀ q, f q = fp q - fm q := fun q => by
        dsimp only [fp, fm]
        rcases le_total 0 (f q) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
        · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
      let μp : Measure (QSpace ι) := (qMeasure ι).withDensity (fun q => ENNReal.ofReal (fp q))
      let μm : Measure (QSpace ι) := (qMeasure ι).withDensity (fun q => ENNReal.ofReal (fm q))
      have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hfp_int.2
      have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hfm_int.2
      have hmap_eq : μp.map s.restrict = μm.map s.restrict := by
        have : IsFiniteMeasure (μp.map s.restrict) := Measure.isFiniteMeasure_map _ _
        have : IsFiniteMeasure (μm.map s.restrict) := Measure.isFiniteMeasure_map _ _
        refine Measure.ext_of_charFunDual (funext fun L => ?_)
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
        let c : ι →₀ ℝ := ∑ i : s, Finsupp.single i.1 (t_vec i)
        have hc_sum : ∀ q : QSpace ι,
            ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ) = (L (s.restrict q) : ℂ) := fun q => by
          have hcs : c.support ⊆ s := by
            refine Finsupp.support_finsetSum.trans ?_
            rw [Finset.biUnion_subset]
            intro i _
            exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr i.2)
          rw [Finset.sum_subset hcs (fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, Complex.ofReal_zero, zero_mul])]
          rw [hL_eval, Complex.ofReal_sum, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hci : c i.1 = t_vec i := by
            simp only [c, Finsupp.finsetSum_apply]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          simp [hci, Finset.restrict]
        have hmeas_char : ∀ ν : Measure ((i : s) → ℝ),
            AEStronglyMeasurable (fun y : (i : s) → ℝ => Complex.exp ((L y : ℂ) * Complex.I)) ν := fun _ =>
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
        have hInt_p : charFunDual (μp.map s.restrict) L =
            ∫ q : QSpace ι, (fp q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I) ∂qMeasure ι := by
          rw [charFunDual_apply, integral_map (Finset.measurable_restrict s).aemeasurable (hmeas_char _)]
          dsimp only [μp]
          rw [integral_withDensity_eq_integral_toReal_smul₀ (hfp_int.aemeasurable.ennreal_ofReal)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (show 0 ≤ fp q from le_max_right _ _), Complex.real_smul]
        have hInt_m : charFunDual (μm.map s.restrict) L =
            ∫ q : QSpace ι, (fm q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I) ∂qMeasure ι := by
          rw [charFunDual_apply, integral_map (Finset.measurable_restrict s).aemeasurable (hmeas_char _)]
          dsimp only [μm]
          rw [integral_withDensity_eq_integral_toReal_smul₀ (hfm_int.aemeasurable.ennreal_ofReal)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (show 0 ≤ fm q from le_max_right _ _), Complex.real_smul]
        rw [hInt_p, hInt_m]
        have hint_p : Integrable (fun q : QSpace ι => (fp q : ℂ) *
            Complex.exp ((L (s.restrict q) : ℂ) * Complex.I)) (qMeasure ι) := by
          refine hfp_int.norm.mono' ?_ (ae_of_all _ fun q => ?_)
          · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hfp_int.aestronglyMeasurable).mul
              ((hmeas_char _).comp_measurable (Finset.measurable_restrict s))
          · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
            have hre : ((L (s.restrict q) : ℂ) * Complex.I).re = 0 := by simp
            rw [hre, Real.exp_zero, mul_one]
        have hint_m : Integrable (fun q : QSpace ι => (fm q : ℂ) *
            Complex.exp ((L (s.restrict q) : ℂ) * Complex.I)) (qMeasure ι) := by
          refine hfm_int.norm.mono' ?_ (ae_of_all _ fun q => ?_)
          · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hfm_int.aestronglyMeasurable).mul
              ((hmeas_char _).comp_measurable (Finset.measurable_restrict s))
          · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
            have hre : ((L (s.restrict q) : ℂ) * Complex.I).re = 0 := by simp
            rw [hre, Real.exp_zero, mul_one]
        have hdiff : (∫ q, (fp q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I) ∂qMeasure ι) -
            (∫ q, (fm q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I) ∂qMeasure ι) = 0 := by
          rw [← integral_sub hint_p hint_m]
          have hcongr : (fun q : QSpace ι =>
              (fp q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I) -
              (fm q : ℂ) * Complex.exp ((L (s.restrict q) : ℂ) * Complex.I)) =
              fun q => (f q : ℂ) * Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) := by
            ext q
            rw [← sub_mul, ← Complex.ofReal_sub, ← hf_split q, hc_sum q, mul_comm Complex.I]
          rw [hcongr]
          exact hchar c
        exact sub_eq_zero.mp hdiff
      -- Evaluate `μp.map s.restrict = μm.map s.restrict` on the box `U`
      have hset_meas : MeasurableSet (Set.univ.pi (fun i : s => U i.1)) :=
        MeasurableSet.univ_pi fun i => hU i.1
      have hpre : (s : Set ι).pi U = s.restrict ⁻¹' Set.univ.pi (fun i : s => U i.1) := by
        ext q; simp [Set.mem_pi, Finset.restrict]
      have hmeq : μp ((s : Set ι).pi U) = μm ((s : Set ι).pi U) := by
        rw [hpre]
        have hp := Measure.map_apply (Finset.measurable_restrict s) hset_meas (μ := μp)
        have hm := Measure.map_apply (Finset.measurable_restrict s) hset_meas (μ := μm)
        rw [← hp, ← hm, hmap_eq]
      have hsetA : MeasurableSet ((s : Set ι).pi U) := MeasurableSet.pi s.countable_toSet fun i _ => hU i
      have hIp : ENNReal.ofReal (∫ q in (s : Set ι).pi U, fp q ∂qMeasure ι) = μp ((s : Set ι).pi U) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfp_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
        exact (withDensity_apply _ hsetA).symm
      have hIm : ENNReal.ofReal (∫ q in (s : Set ι).pi U, fm q ∂qMeasure ι) = μm ((s : Set ι).pi U) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfm_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
        exact (withDensity_apply _ hsetA).symm
      have hIeq : ∫ q in (s : Set ι).pi U, fp q ∂qMeasure ι = ∫ q in (s : Set ι).pi U, fm q ∂qMeasure ι := by
        have h1 : ENNReal.ofReal (∫ q in (s : Set ι).pi U, fp q ∂qMeasure ι) =
            ENNReal.ofReal (∫ q in (s : Set ι).pi U, fm q ∂qMeasure ι) := by
          rw [hIp, hIm, hmeq]
        exact (ENNReal.ofReal_eq_ofReal_iff
          (integral_nonneg fun _ => le_max_right _ _) (integral_nonneg fun _ => le_max_right _ _)).mp h1
      have hsub : ∫ q in (s : Set ι).pi U, f q ∂qMeasure ι =
          (∫ q in (s : Set ι).pi U, fp q ∂qMeasure ι) - ∫ q in (s : Set ι).pi U, fm q ∂qMeasure ι := by
        rw [← integral_sub hfp_int.integrableOn hfm_int.integrableOn]
        exact integral_congr_ae (ae_of_all _ fun q => hf_split q)
      rw [hsub, hIeq, sub_self]
    -- π-λ induction from `squareCylinders` to all measurable sets
    have hall_meas : ∀ A : Set (QSpace ι), MeasurableSet A → ∫ q in A, f q ∂qMeasure ι = 0 := by
      refine MeasurableSpace.induction_on_inter
        (C := fun A _ => ∫ q in A, f q ∂qMeasure ι = 0)
        (generateFrom_squareCylinders (α := fun _ : ι => ℝ)).symm
        (isPiSystem_squareCylinders
          (fun _ => fun s hs t ht _ => Set.mem_ofPred_eq.mpr
            ((Set.mem_ofPred_eq.mp hs).inter (Set.mem_ofPred_eq.mp ht)))
          (fun _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ))
        ?_ ?_ ?_ ?_
      · simp
      · exact fun A hA => hbox A hA
      · intro A hA hIA
        have hcomp : ∫ q in A, f q ∂qMeasure ι + ∫ q in Aᶜ, f q ∂qMeasure ι = ∫ q, f q ∂qMeasure ι :=
          integral_add_compl hA hf
        have huniv : ∫ q, f q ∂qMeasure ι = 0 := by
          have huniv_mem : Set.univ ∈ squareCylinders (fun _ : ι => {S : Set ℝ | MeasurableSet S}) :=
            ⟨∅, fun _ => Set.univ, fun _ _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩
          simpa using hbox Set.univ huniv_mem
        rw [hIA, zero_add, huniv] at hcomp
        exact hcomp
      · intro A hdisj hAm hIA
        rw [integral_iUnion hAm hdisj hf.integrableOn]
        simp [hIA]
    exact Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hf (fun A hA _ => hall_meas A hA)
  -- Step 2: Deduce `Re D = 0` and `Im D = 0` a.e. using `c` and `-c`.
  have hconj : ∀ c : ι →₀ ℝ,
      ∫ q : QSpace ι, starRingEnd ℂ (D q) *
        Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) ∂qMeasure ι = 0 := by
    intro c
    have hneg := h (-c)
    have hmap := congrArg (starRingEnd ℂ) hneg
    rw [map_zero] at hmap
    have hcomm : starRingEnd ℂ (∫ q : QSpace ι, D q *
        Complex.exp (Complex.I * ∑ i ∈ (-c).support, ((-c) i : ℂ) * (q i : ℂ)) ∂qMeasure ι) =
        ∫ q : QSpace ι, starRingEnd ℂ (D q *
        Complex.exp (Complex.I * ∑ i ∈ (-c).support, ((-c) i : ℂ) * (q i : ℂ))) ∂qMeasure ι := by
      simpa [Complex.conjCLE_apply] using (Complex.conjCLE.integral_comp_comm
        (φ := fun q : QSpace ι => D q *
          Complex.exp (Complex.I * ∑ i ∈ (-c).support, ((-c) i : ℂ) * (q i : ℂ)))
        (μ := qMeasure ι)).symm
    rw [hcomm] at hmap
    rw [← hmap]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    rw [Finsupp.support_neg, map_mul, Complex.conj_I, map_sum]
    simp only [Finsupp.neg_apply, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hint_mul : ∀ (g : QSpace ι → ℂ) (c : ι →₀ ℝ), Integrable g (qMeasure ι) →
      Integrable (fun q : QSpace ι => g q *
        Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ))) (qMeasure ι) := by
    intro g c hg
    refine hg.norm.mono' ?_ (ae_of_all _ fun q => ?_)
    · have hexp_meas : Measurable (fun q : QSpace ι =>
          Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Finset.measurable_sum _ fun i _ => measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))))
      exact hg.aestronglyMeasurable.mul hexp_meas.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)).re = 0 := by
        have hsum_real : ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ) =
            ((∑ i ∈ c.support, c i * q i : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
        rw [hsum_real]; simp
      rw [hre, Real.exp_zero, mul_one]
  have hD_conj : Integrable (fun q => starRingEnd ℂ (D q)) (qMeasure ι) :=
    ContinuousLinearMap.integrable_comp Complex.conjCLE.toContinuousLinearMap hD
  have hre_zero : (fun q => (D q).re) =ᵐ[qMeasure ι] 0 := by
    refine hreal_case (fun q => (D q).re) hD.re fun c => ?_
    have hadd := integral_add (hint_mul D c hD) (hint_mul (fun q => starRingEnd ℂ (D q)) c hD_conj)
    rw [h c, hconj c, add_zero] at hadd
    have h2 : (2 : ℂ) * ∫ q, ((D q).re : ℂ) *
        Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) ∂qMeasure ι = 0 := by
      rw [← integral_const_mul, ← hadd]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [← add_mul, Complex.add_conj]; push_cast; ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have him_zero : (fun q => (D q).im) =ᵐ[qMeasure ι] 0 := by
    refine hreal_case (fun q => (D q).im) hD.im fun c => ?_
    have hsub := integral_sub (hint_mul D c hD) (hint_mul (fun q => starRingEnd ℂ (D q)) c hD_conj)
    rw [h c, hconj c, sub_zero] at hsub
    have h2i : (2 * Complex.I) * ∫ q, ((D q).im : ℂ) *
        Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) ∂qMeasure ι = 0 := by
      rw [← integral_const_mul, ← hsub]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [← sub_mul, Complex.sub_conj]; push_cast; ring
    exact (mul_eq_zero.mp h2i).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  filter_upwards [hre_zero, him_zero] with q hre him
  exact Complex.ext hre him

/-! ### 5. Multiplication-Operator Realization of `Φ(h)` on `createDomain h` -/

private lemma norm_cexp_I_mul_sub_one_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ |r| := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I x := by
      simpa using h1.const_mul Complex.I
    simpa [mul_comm] using h2.cexp
  have hbound : ∀ x : ℝ, ‖Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := fun x => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
    (f' := fun u : ℝ => Complex.I * Complex.exp (Complex.I * (u : ℂ)))
    (s := Set.univ) (x := (0 : ℝ)) (y := r) (C := 1)
    (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ trivial trivial
  simpa [Complex.exp_zero, Real.norm_eq_abs] using hlip

/-- **Field operator multiplication theorem**: for every `J`-real `h : ℌ` and every vector
`ψ ∈ createDomain h` (the full maximal domain of `Φ(h)`),
`(wisEquiv J b hb (fieldOp h ψ))(q) = (qField b h)(q) * (wisEquiv J b hb ψ)(q)` for a.e. `q`. -/
theorem wisEquiv_fieldOp_real_coeFn {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {h : ℌ} (hh : J.IsReal h) (ψ : createDomain h) :
    (wisEquiv J b hb (fieldOp h ψ) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => (qField b h : QSpace ι → ℂ) q * (wisEquiv J b hb ψ.1 : QSpace ι → ℂ) q := by
  classical
  -- Step 1: Prove the identity for purely imaginary finitely supported exponential vectors `expVec (imagVec c)`.
  let imagVec (c : ι →₀ ℝ) : ℌ :=
    b.repr.symm (ofFinsuppLp (c.mapRange (fun r : ℝ => Complex.I * (r : ℂ)) (by simp)))
  have himag_coe : ∀ c : ι →₀ ℝ, (wisEquiv J b hb (expVec (imagVec c)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => Complex.exp (((∑ i ∈ c.support, (c i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)) := by
    intro c
    rw [wisEquiv_expVec]
    dsimp only [imagVec]
    rw [b.repr.apply_symm_apply, wickExp_ofFinsuppLp]
    filter_upwards [wickExpFin_coeFn (c.mapRange (fun r : ℝ => Complex.I * (r : ℂ)) (by simp))] with q hq
    rw [hq, wickExpFinFun]
    have hsupp : (c.mapRange (fun r : ℝ => Complex.I * (r : ℂ)) (by simp)).support = c.support := by
      ext i
      simp [Complex.I_ne_zero]
    rw [hsupp]
    simp only [wickExp1DFun, Finsupp.mapRange_apply]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have himag_fieldOp : ∀ c : ι →₀ ℝ,
      (wisEquiv J b hb (fieldOp h ⟨expVec (imagVec c), expVec_mem_createDomain h (imagVec c)⟩) : QSpace ι → ℂ)
        =ᵐ[qMeasure ι]
      fun q => (qField b h : QSpace ι → ℂ) q *
        (wisEquiv J b hb (expVec (imagVec c)) : QSpace ι → ℂ) q := by
    intro c
    let Cc : ℝ := Real.exp ((∑ i ∈ c.support, (c i) ^ 2) / 2)
    have hbound_c : ∀ᵐ q ∂qMeasure ι, ‖(wisEquiv J b hb (expVec (imagVec c)) : QSpace ι → ℂ) q‖ = Cc := by
      filter_upwards [himag_coe c] with q hq
      rw [hq, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re]
      have hre0 : (Complex.I * ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ)).re = 0 := by
        have hsum_real : ∑ i ∈ c.support, (c i : ℂ) * (q i : ℂ) =
            ((∑ i ∈ c.support, c i * q i : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
        rw [hsum_real]; simp
      rw [hre0, Real.exp_zero, mul_one]
    let Dc : QSpace ι → ℂ := fun q =>
      (wisEquiv J b hb (fieldOp h ⟨expVec (imagVec c), expVec_mem_createDomain h (imagVec c)⟩) : QSpace ι → ℂ) q -
      (qField b h : QSpace ι → ℂ) q * (wisEquiv J b hb (expVec (imagVec c)) : QSpace ι → ℂ) q
    have hDc_int : Integrable Dc (qMeasure ι) :=
      ((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp (qField b h)).integrable_mul (Lp.memLp _))
    suffices hDc0 : Dc =ᵐ[qMeasure ι] 0 by
      filter_upwards [hDc0] with q hq; exact sub_eq_zero.mp hq
    refine ae_eq_zero_of_forall_integral_mul_cexp_eq_zero hDc_int fun d => ?_
    -- Compute `⟪expVec (imagVec (-d)), fieldOp h (expVec (imagVec c))⟫` as derivative of `expField t h` at `t = 0`.
    let g := imagVec (-d)
    let f := imagVec c
    have hFock_deriv : HasDerivAt (fun t : ℝ => ⟪expVec g, expField t h (expVec f)⟫_ℂ)
        (Complex.I * ⟪expVec g, fieldOp h ⟨expVec f, expVec_mem_createDomain h f⟩⟫_ℂ) 0 := by
      have hinner_t : ∀ t : ℝ, ⟪expVec g, expField t h (expVec f)⟫_ℂ =
          Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * (t : ℂ) * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ) + ⟪g, f⟫_ℂ) := fun t => by
        rw [expField, weylOp_apply_expVec, inner_smul_right, inner_expVec, ← Complex.exp_add]
        congr 1
        have hn : ‖(Complex.I * (t : ℂ)) • h‖ ^ 2 = t ^ 2 * ‖h‖ ^ 2 := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
        rw [← Complex.ofReal_pow, hn, inner_add_right, inner_smul_left, inner_smul_right]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      have hinner_field : ⟪expVec g, fieldOp h ⟨expVec f, expVec_mem_createDomain h f⟩⟫_ℂ =
          (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ) * Complex.exp ⟪g, f⟫_ℂ := by
        let ef : createDomain h := ⟨expVec f, expVec_mem_createDomain h f⟩
        let eg : createDomain h := ⟨expVec g, expVec_mem_createDomain h g⟩
        have hfa : fieldOp h ef = create h ef + annihilate h ef := rfl
        have ha : annihilate h ef = ⟪h, f⟫_ℂ • expVec f := annihilate_expVec h f
        have hcr : ⟪expVec g, create h ef⟫_ℂ = ⟪g, h⟫_ℂ * Complex.exp ⟪g, f⟫_ℂ := by
          have hadj := inner_create_eq_inner_annihilate h ef eg
          have hag : annihilate h eg = ⟪h, g⟫_ℂ • expVec g := annihilate_expVec h g
          rw [← inner_conj_symm]
          change starRingEnd ℂ ⟪create h ef, eg.1⟫_ℂ = _
          rw [hadj, hag, inner_smul_right, inner_expVec, map_mul, ← Complex.exp_conj,
            inner_conj_symm, inner_conj_symm]
        change ⟪expVec g, fieldOp h ef⟫_ℂ = _
        rw [hfa, inner_add_right, ha, inner_smul_right, inner_expVec, hcr]
        ring
      simp_rw [hinner_t]
      rw [hinner_field]
      have hpoly : HasDerivAt
          (fun t : ℝ => -((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * (t : ℂ) * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ) + ⟪g, f⟫_ℂ)
          (Complex.I * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => -(((t : ℂ) ^ 2) * ((‖h‖ ^ 2 / 2 : ℝ) : ℂ))) 0 0 := by
          have hd := ((h1.pow 2).mul_const ((‖h‖ ^ 2 / 2 : ℝ) : ℂ)).fun_neg
          convert hd using 1
          simp
        have h3 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ))
            (Complex.I * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ)) 0 := by
          simpa using (h1.const_mul Complex.I).mul_const (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ)
        have hsum : HasDerivAt
            (fun t : ℝ => -(((t : ℂ) ^ 2) * ((‖h‖ ^ 2 / 2 : ℝ) : ℂ)) +
              Complex.I * (t : ℂ) * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ) + ⟪g, f⟫_ℂ)
            (Complex.I * (⟪h, f⟫_ℂ + ⟪g, h⟫_ℂ)) 0 := by
          simpa [zero_add] using (h2.fun_add h3).add_const ⟪g, f⟫_ℂ
        refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        push_cast; ring
      have hexp_d := hpoly.cexp
      convert hexp_d using 1
      simp only [Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul, zero_div, neg_zero, mul_zero,
        zero_add]
      ring
    -- Compute the same derivative as `n → ∞` along `t_n = 1 / (n + 1)` via DCT on Q-space!
    let tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have htn_pos : ∀ n, 0 < tn n := fun n => by positivity
    have htn_tend : Tendsto tn atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => (htn_pos n).ne')
    have hlim_Fock : Tendsto (fun n => ((tn n : ℂ)⁻¹) *
        (⟪expVec g, expField (tn n) h (expVec f)⟫_ℂ - ⟪expVec g, expVec f⟫_ℂ))
        atTop (𝓝 (Complex.I * ⟪expVec g, fieldOp h ⟨expVec f, expVec_mem_createDomain h f⟩⟫_ℂ)) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp hFock_deriv
      have hcomp := hslope.comp htn_tend
      refine hcomp.congr fun n => ?_
      have h0 : expField 0 h (expVec f) = expVec f := by
        simp [expField, weylOp_zero]
      simp [slope, h0, Complex.real_smul]
    have hlim_Q : Tendsto (fun n => ((tn n : ℂ)⁻¹) *
        (⟪expVec g, expField (tn n) h (expVec f)⟫_ℂ - ⟪expVec g, expVec f⟫_ℂ))
        atTop (𝓝 (∫ q : QSpace ι,
          ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
            Complex.I * (qField b h : QSpace ι → ℂ) q *
              (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι)) := by
      have hrew : ∀ n, ((tn n : ℂ)⁻¹) *
          (⟪expVec g, expField (tn n) h (expVec f)⟫_ℂ - ⟪expVec g, expVec f⟫_ℂ) =
          ∫ q : QSpace ι, ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
            (((tn n : ℂ)⁻¹) * (Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1)) *
              (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι := fun n => by
        rw [← (wisEquiv J b hb).inner_map_map, ← (wisEquiv J b hb).inner_map_map,
          L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _),
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [wisEquiv_expField_real_coeFn J b hb (tn n) hh (expVec f)] with q hq
        rw [hq, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]
        ring
      simp_rw [hrew]
      let Cd : ℝ := Real.exp ((∑ i ∈ (-d).support, ((-d) i) ^ 2) / 2)
      have hbound_g : ∀ᵐ q ∂qMeasure ι, ‖(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q‖ = Cd := by
        filter_upwards [himag_coe (-d)] with q hq
        rw [hq, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re]
        have hre0 : (Complex.I * ∑ i ∈ (-d).support, (((-d) i : ℝ) : ℂ) * (q i : ℂ)).re = 0 := by
          have hsum_real : ∑ i ∈ (-d).support, (((-d) i : ℝ) : ℂ) * (q i : ℂ) =
              ((∑ i ∈ (-d).support, (-d) i * q i : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
          rw [hsum_real]; simp
        rw [hre0, Real.exp_zero, mul_one]
      let bound : QSpace ι → ℝ := fun q => Cd * Cc * ‖(qField b h : QSpace ι → ℂ) q‖
      have hbound_int : Integrable bound (qMeasure ι) :=
        ((Lp.memLp (qField b h)).integrable one_le_two).norm.const_mul (Cd * Cc)
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        have h1 := Lp.aestronglyMeasurable (wisEquiv J b hb (expVec g))
        have h2 := Lp.aestronglyMeasurable (wisEquiv J b hb (expVec f))
        have h3 := Lp.aestronglyMeasurable (qField b h)
        have hexp : AEStronglyMeasurable
            (fun q : QSpace ι => ((tn n : ℂ)⁻¹) *
              (Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1))
            (qMeasure ι) :=
          aestronglyMeasurable_const.mul
            ((Complex.continuous_exp.comp_aestronglyMeasurable
              (aestronglyMeasurable_const.mul h3)).sub aestronglyMeasurable_const)
        exact h1.inner (hexp.mul h2)
      · intro n
        filter_upwards [hbound_g, hbound_c, qField_real_im_zero hb hh] with q hqg hqc hqim
        rw [RCLike.inner_apply, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hqg, hqc, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (htn_pos n).le]
        have hreal_φ : (qField b h : QSpace ι → ℂ) q = (((qField b h : QSpace ι → ℂ) q).re : ℂ) :=
          Complex.ext rfl (by simp [hqim])
        have hstep : ‖Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1‖ ≤
            tn n * ‖(qField b h : QSpace ι → ℂ) q‖ := by
          rw [hreal_φ, mul_assoc, ← Complex.ofReal_mul]
          calc ‖Complex.exp (Complex.I * ((tn n * ((qField b h : QSpace ι → ℂ) q).re : ℝ) : ℂ)) - 1‖
              ≤ |tn n * ((qField b h : QSpace ι → ℂ) q).re| := norm_cexp_I_mul_sub_one_le _
            _ = tn n * |((qField b h : QSpace ι → ℂ) q).re| := by rw [abs_mul, abs_of_pos (htn_pos n)]
            _ = tn n * ‖(((qField b h : QSpace ι → ℂ) q).re : ℂ)‖ := by
                  rw [Complex.norm_real, Real.norm_eq_abs]
        have hbound_step : (tn n)⁻¹ *
            ‖Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1‖ ≤
            ‖(qField b h : QSpace ι → ℂ) q‖ := by
          calc (tn n)⁻¹ * ‖Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1‖
              ≤ (tn n)⁻¹ * (tn n * ‖(qField b h : QSpace ι → ℂ) q‖) := by gcongr
            _ = ‖(qField b h : QSpace ι → ℂ) q‖ := by rw [← mul_assoc, inv_mul_cancel₀ (htn_pos n).ne', one_mul]
        dsimp only [bound]
        have hCd : 0 ≤ Cd := Real.exp_nonneg _
        have hCc : 0 ≤ Cc := Real.exp_nonneg _
        calc (tn n)⁻¹ * ‖Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1‖ * Cc * Cd
            ≤ ‖(qField b h : QSpace ι → ℂ) q‖ * Cc * Cd := by gcongr
          _ = Cd * Cc * ‖(qField b h : QSpace ι → ℂ) q‖ := by ring
      · filter_upwards [qField_real_im_zero hb hh] with q _
        have hderiv_q : HasDerivAt
            (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (qField b h : QSpace ι → ℂ) q))
            (Complex.I * (qField b h : QSpace ι → ℂ) q) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (qField b h : QSpace ι → ℂ) q)
              (Complex.I * (qField b h : QSpace ι → ℂ) q) 0 := by
            simpa using (h1.const_mul Complex.I).mul_const ((qField b h : QSpace ι → ℂ) q)
          simpa [Complex.exp_zero] using h2.cexp
        have hslope_q := (hasDerivAt_iff_tendsto_slope.mp hderiv_q).comp htn_tend
        have hslope_q' : Tendsto
            (fun n => ((tn n : ℂ)⁻¹) *
              (Complex.exp (Complex.I * (tn n : ℂ) * (qField b h : QSpace ι → ℂ) q) - 1))
            atTop (𝓝 (Complex.I * (qField b h : QSpace ι → ℂ) q)) := by
          refine hslope_q.congr fun n => ?_
          simp [slope, Complex.real_smul]
        exact tendsto_const_nhds.inner (hslope_q'.mul tendsto_const_nhds)
    have heq_lim := tendsto_nhds_unique hlim_Fock hlim_Q
    rw [← (wisEquiv J b hb).inner_map_map, L2.inner_def] at heq_lim
    have hI_eq : Complex.I * ∫ q : QSpace ι,
        ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
          (wisEquiv J b hb (fieldOp h ⟨expVec f, expVec_mem_createDomain h f⟩) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι =
        Complex.I * ∫ q : QSpace ι,
        ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
          (qField b h : QSpace ι → ℂ) q * (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q⟫_ℂ ∂qMeasure ι := by
      rw [heq_lim, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [RCLike.inner_apply, RCLike.inner_apply]; ring
    have hcancel := mul_left_cancel₀ Complex.I_ne_zero hI_eq
    have hsub0 : ∫ q : QSpace ι,
        starRingEnd ℂ ((wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q) * Dc q ∂qMeasure ι = 0 := by
      have hint1 : Integrable (fun q => ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
          (wisEquiv J b hb (fieldOp h ⟨expVec f, expVec_mem_createDomain h f⟩) : QSpace ι → ℂ) q⟫_ℂ) (qMeasure ι) :=
        L2.integrable_inner _ _
      have hint2 : Integrable (fun q => ⟪(wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q,
          (qField b h : QSpace ι → ℂ) q * (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q⟫_ℂ) (qMeasure ι) := by
        have hmem : MemLp (fun q => (qField b h : QSpace ι → ℂ) q *
            (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q) 2 (qMeasure ι) := by
          have hle : ∀ᵐ q ∂qMeasure ι, ‖(qField b h : QSpace ι → ℂ) q *
              (wisEquiv J b hb (expVec f) : QSpace ι → ℂ) q‖ ≤
              ‖(Cc : ℂ) * (qField b h : QSpace ι → ℂ) q‖ := by
            filter_upwards [hbound_c] with q hq
            rw [norm_mul, norm_mul, hq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
          exact ((Lp.memLp (qField b h)).const_mul (Cc : ℂ)).mono
            ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) hle
        exact (L2.integrable_inner (wisEquiv J b hb (expVec g)) (hmem.toLp _)).congr (by
          filter_upwards [hmem.coeFn_toLp] with q hq; rw [hq])
      have hdiff := sub_eq_zero.mpr hcancel
      rw [← integral_sub hint1 hint2] at hdiff
      rw [← hdiff]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only [Dc]
      rw [RCLike.inner_apply, RCLike.inner_apply]; ring
    -- Substitute `himag_coe (-d)` to recover the Fourier integral of `Dc` at `d`!
    have hfactor : ∫ q : QSpace ι,
        starRingEnd ℂ ((wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q) * Dc q ∂qMeasure ι =
        Complex.exp (((∑ i ∈ d.support, (d i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) *
          ∫ q : QSpace ι, Dc q * Complex.exp (Complex.I * ∑ i ∈ d.support, (d i : ℂ) * (q i : ℂ)) ∂qMeasure ι := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [himag_coe (-d)] with q hq
      rw [hq, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      have hexp1 : (starRingEnd ℂ) (((∑ i ∈ (-d).support, ((-d) i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) =
          (((∑ i ∈ d.support, (d i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) := by
        rw [Complex.conj_ofReal, Finsupp.support_neg]
        congr 2
        refine Finset.sum_congr rfl fun i _ => by simp
      have hexp2 : (starRingEnd ℂ) (Complex.I * ∑ i ∈ (-d).support, (((-d) i : ℝ) : ℂ) * (q i : ℂ)) =
          Complex.I * ∑ i ∈ d.support, (d i : ℂ) * (q i : ℂ) := by
        rw [Finsupp.support_neg, map_mul, Complex.conj_I, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hexp1, hexp2]
      ring
    rw [hfactor] at hsub0
    exact (mul_eq_zero.mp hsub0).resolve_left (Complex.exp_ne_zero _)
  -- Step 2: Extend to arbitrary `ψ ∈ createDomain h` by symmetry `fieldOp_isFormalAdjoint`!
  let D : QSpace ι → ℂ := fun q =>
    (wisEquiv J b hb (fieldOp h ψ) : QSpace ι → ℂ) q -
    (qField b h : QSpace ι → ℂ) q * (wisEquiv J b hb ψ.1 : QSpace ι → ℂ) q
  have hD_int : Integrable D (qMeasure ι) :=
    ((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp (qField b h)).integrable_mul (Lp.memLp _))
  suffices hD0 : D =ᵐ[qMeasure ι] 0 by
    filter_upwards [hD0] with q hq; exact sub_eq_zero.mp hq
  refine ae_eq_zero_of_forall_integral_mul_cexp_eq_zero hD_int fun d => ?_
  let g := imagVec (-d)
  have hsymm : ⟪expVec g, fieldOp h ψ⟫_ℂ =
      ⟪fieldOp h ⟨expVec g, expVec_mem_createDomain h g⟩, ψ.1⟫_ℂ :=
    (fieldOp_isFormalAdjoint h ⟨expVec g, expVec_mem_createDomain h g⟩ ψ).symm
  rw [← (wisEquiv J b hb).inner_map_map, ← (wisEquiv J b hb).inner_map_map,
    L2.inner_def, L2.inner_def] at hsymm
  have hsub0 : ∫ q : QSpace ι,
      starRingEnd ℂ ((wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q) * D q ∂qMeasure ι = 0 := by
    have hdiff := sub_eq_zero.mpr hsymm
    rw [← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at hdiff
    rw [← hdiff]
    refine integral_congr_ae ?_
    filter_upwards [himag_fieldOp (-d), qField_real_im_zero hb hh] with q hq hqim
    dsimp only [D]
    rw [hq, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hφ_conj : starRingEnd ℂ ((qField b h : QSpace ι → ℂ) q) = (qField b h : QSpace ι → ℂ) q :=
      Complex.conj_eq_iff_im.mpr hqim
    rw [hφ_conj]
    ring
  have hfactor : ∫ q : QSpace ι,
      starRingEnd ℂ ((wisEquiv J b hb (expVec g) : QSpace ι → ℂ) q) * D q ∂qMeasure ι =
      Complex.exp (((∑ i ∈ d.support, (d i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) *
        ∫ q : QSpace ι, D q * Complex.exp (Complex.I * ∑ i ∈ d.support, (d i : ℂ) * (q i : ℂ)) ∂qMeasure ι := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [himag_coe (-d)] with q hq
    rw [hq, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    have hexp1 : (starRingEnd ℂ) (((∑ i ∈ (-d).support, ((-d) i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) =
        (((∑ i ∈ d.support, (d i) ^ 2 : ℝ) / 2 : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, Finsupp.support_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by simp
    have hexp2 : (starRingEnd ℂ) (Complex.I * ∑ i ∈ (-d).support, (((-d) i : ℝ) : ℂ) * (q i : ℂ)) =
        Complex.I * ∑ i ∈ d.support, (d i : ℂ) * (q i : ℂ) := by
      rw [Finsupp.support_neg, map_mul, Complex.conj_I, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hexp1, hexp2]
    ring
  rw [hfactor] at hsub0
  exact (mul_eq_zero.mp hsub0).resolve_left (Complex.exp_ne_zero _)

end PauliFierzUV.Foundations.Gaussian
