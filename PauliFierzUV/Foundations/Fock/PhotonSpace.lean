import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Fock.Weyl

/-!
# Transverse and Polarized One-Photon Hilbert Spaces

This module constructs the canonical polarization-free transverse one-photon Hilbert space
`TransversePhotonSpace d := { f : L²(ℝ^d; ℂ^d) | k · f(k) = 0 a.e. }`, the polarized
one-photon Hilbert space `PhotonSpace d := L²(ℝ^d × Fin (d - 1); ℂ)`, measurable orthonormal
transverse polarization frames (`PolarizationFrame d`) together with an explicit frame
`standardPolarizationFrame3` in `d = 3`, and the canonical unitary equivalence
`polEquiv : PhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d` (for all `d : ℕ`).

It also provides the pointwise and reflection conjugations (`pointwiseConj d`,
`reflectionConj d`), the orthogonal group representation `rotUnitary R` (`R ∈ O(d)`),
and the momentum dilation unitary group `dilateUnitary ha` (`(D_a f)(k) = a^{d/2} f(a k)`).
-/

noncomputable section

open MeasureTheory Filter Topology ENNReal
open scoped InnerProductSpace ComplexConjugate Matrix
open PauliFierzUV.Foundations.Analysis

namespace PauliFierzUV.Foundations.Fock

/-! ### Transverse projections `transverseProj` and `transverseProjC` -/

section TransverseProj

/-- Real transverse projection `P_⊥(k) v = v - (⟪k, v⟫ / ‖k‖²) k` for `k ≠ 0`, and `0` at `k = 0`. -/
def transverseProj {d : ℕ} (k v : Vec d) : Vec d :=
  if k = 0 then 0 else v - (⟪k, v⟫_ℝ / ‖k‖ ^ 2) • k

/-- Complex transverse projection `P_⊥(k) v = v - (⟪k, v⟫ / ‖k‖²) k` on `VecC d`. -/
def transverseProjC {d : ℕ} (k : Vec d) (v : VecC d) : VecC d :=
  if k = 0 then 0
  else v - (⟪vecToComplex d k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex d k

@[simp]
lemma inner_vecToComplex_left {d : ℕ} (k : Vec d) (v : VecC d) :
    ⟪vecToComplex d k, v⟫_ℂ = ∑ μ : Fin d, (k μ : ℂ) * v μ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [vecToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

@[simp]
lemma inner_vecToComplex_vecToComplex {d : ℕ} (u v : Vec d) :
    ⟪vecToComplex d u, vecToComplex d v⟫_ℂ = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_vecToComplex_left, PiLp.inner_apply]
  simp only [vecToComplex_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun μ _ => mul_comm _ _

@[simp]
lemma transverseProj_zero_left {d : ℕ} (v : Vec d) :
    transverseProj 0 v = 0 := by
  simp [transverseProj]

@[simp]
lemma transverseProj_zero_right {d : ℕ} (k : Vec d) :
    transverseProj k 0 = 0 := by
  by_cases hk : k = 0 <;> simp [transverseProj, hk]

lemma transverseProj_add {d : ℕ} (k u v : Vec d) :
    transverseProj k (u + v) = transverseProj k u + transverseProj k v := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · simp only [transverseProj, hk, ↓reduceIte, inner_add_right, add_div, add_smul]
    abel

lemma transverseProj_smul {d : ℕ} (k : Vec d) (c : ℝ) (v : Vec d) :
    transverseProj k (c • v) = c • transverseProj k v := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · simp only [transverseProj, hk, ↓reduceIte, inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring

@[simp]
lemma transverseProj_self {d : ℕ} (k : Vec d) :
    transverseProj k k = 0 := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    simp only [transverseProj, hk, ↓reduceIte, real_inner_self_eq_norm_sq, div_self hne, one_smul,
      sub_self]

@[simp]
lemma inner_left_transverseProj {d : ℕ} (k v : Vec d) :
    ⟪k, transverseProj k v⟫_ℝ = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    simp only [transverseProj, hk, ↓reduceIte, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hne]
    ring

lemma transverseProj_idempotent {d : ℕ} (k v : Vec d) :
    transverseProj k (transverseProj k v) = transverseProj k v := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · conv_lhs => rw [transverseProj]
    simp [hk, inner_left_transverseProj]

lemma inner_transverseProj_symm {d : ℕ} (k u v : Vec d) :
    ⟪u, transverseProj k v⟫_ℝ = ⟪transverseProj k u, v⟫_ℝ := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · simp only [transverseProj, hk, ↓reduceIte, inner_sub_right, inner_sub_left,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm u k]
    ring

lemma norm_transverseProj_sq {d : ℕ} (k v : Vec d) :
    ‖transverseProj k v‖ ^ 2 = if k = 0 then 0 else ‖v‖ ^ 2 - ⟪k, v⟫_ℝ ^ 2 / ‖k‖ ^ 2 := by
  by_cases hk : k = 0
  · simp [transverseProj, hk]
  · have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    simp only [hk, ↓reduceIte]
    rw [← real_inner_self_eq_norm_sq, ← inner_transverseProj_symm, transverseProj_idempotent]
    simp only [transverseProj, hk, ↓reduceIte, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v k]
    field_simp [hne]

lemma norm_transverseProj_le {d : ℕ} (k v : Vec d) :
    ‖transverseProj k v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_transverseProj_sq]
  split_ifs
  · positivity
  · have h : 0 ≤ ⟪k, v⟫_ℝ ^ 2 / ‖k‖ ^ 2 := by positivity
    linarith

lemma transverseProj_scale {d : ℕ} {c : ℝ} (hc : c ≠ 0) (k v : Vec d) :
    transverseProj (c • k) v = transverseProj k v := by
  by_cases hk : k = 0
  · simp [hk]
  · have hck : c • k ≠ 0 := smul_ne_zero hc hk
    have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    simp only [transverseProj, hk, hck, ↓reduceIte, inner_smul_left, RCLike.conj_to_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
    congr 2
    field_simp [hc, hne]

lemma sum_norm_sq_transverseProj_stdBasis {d : ℕ} {k : Vec d} (hk : k ≠ 0) :
    ∑ μ : Fin d, ‖transverseProj k (stdBasis μ)‖ ^ 2 = (d : ℝ) - 1 := by
  have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hterm : ∀ μ : Fin d,
      ‖transverseProj k (stdBasis μ)‖ ^ 2 = 1 - (k μ) ^ 2 / ‖k‖ ^ 2 := fun μ => by
    rw [norm_transverseProj_sq]
    simp [hk]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_div, ← norm_sq_vec, div_self hne]

lemma vecToComplex_transverseProj {d : ℕ} (k v : Vec d) :
    vecToComplex d (transverseProj k v) = transverseProjC k (vecToComplex d v) := by
  by_cases hk : k = 0
  · simp [transverseProj, transverseProjC, hk]
  · simp only [transverseProj, transverseProjC, hk, ↓reduceIte, inner_vecToComplex_vecToComplex]
    ext μ
    simp

@[simp]
lemma transverseProjC_zero_left {d : ℕ} (v : VecC d) :
    transverseProjC 0 v = 0 := by
  simp [transverseProjC]

@[simp]
lemma transverseProjC_zero_right {d : ℕ} (k : Vec d) :
    transverseProjC k 0 = 0 := by
  by_cases hk : k = 0 <;> simp [transverseProjC, hk]

lemma transverseProjC_add {d : ℕ} (k : Vec d) (u v : VecC d) :
    transverseProjC k (u + v) = transverseProjC k u + transverseProjC k v := by
  by_cases hk : k = 0
  · simp [transverseProjC, hk]
  · simp only [transverseProjC, hk, ↓reduceIte, inner_add_right, add_div, add_smul]
    abel

lemma transverseProjC_smul {d : ℕ} (k : Vec d) (c : ℂ) (v : VecC d) :
    transverseProjC k (c • v) = c • transverseProjC k v := by
  by_cases hk : k = 0
  · simp [transverseProjC, hk]
  · simp only [transverseProjC, hk, ↓reduceIte, inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring

lemma transverseProjC_ortho {d : ℕ} (k : Vec d) (v : VecC d) :
    ∑ μ : Fin d, (k μ : ℂ) * transverseProjC k v μ = 0 := by
  rw [← inner_vecToComplex_left]
  by_cases hk : k = 0
  · simp [hk]
  · have hne : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
    simp only [transverseProjC, hk, ↓reduceIte, inner_sub_right, inner_smul_right,
      inner_vecToComplex_vecToComplex, real_inner_self_eq_norm_sq]
    field_simp [hne]
    ring

lemma transverseProjC_eq_self_of_ortho {d : ℕ} {k : Vec d} {v : VecC d}
    (hk : k ≠ 0) (hv : ∑ μ : Fin d, (k μ : ℂ) * v μ = 0) :
    transverseProjC k v = v := by
  simp only [transverseProjC, hk, ↓reduceIte, inner_vecToComplex_left, hv, zero_div, zero_smul,
    sub_zero]

lemma norm_transverseProjC_sq {d : ℕ} (k : Vec d) (v : VecC d) :
    ‖transverseProjC k v‖ ^ 2 =
      if k = 0 then 0 else ‖v‖ ^ 2 - ‖⟪vecToComplex d k, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by
  by_cases hk : k = 0
  · simp [transverseProjC, hk]
  · have hne : (‖k‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    simp only [transverseProjC, hk, ↓reduceIte]
    have hsub := norm_sub_sq (𝕜 := ℂ) v
      ((⟪vecToComplex d k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex d k)
    have hnorm_sc : ‖(⟪vecToComplex d k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex d k‖ ^ 2 =
        ‖⟪vecToComplex d k, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by
      rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖),
        (vecToComplex d).norm_map]
      field_simp [hne]
    have hre : RCLike.re ⟪v, (⟪vecToComplex d k, v⟫_ℂ / ((‖k‖ ^ 2 : ℝ) : ℂ)) • vecToComplex d k⟫_ℂ =
        ‖⟪vecToComplex d k, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm (vecToComplex d k) v, div_mul_eq_mul_div,
        Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re, Complex.norm_conj]
    linarith

lemma norm_transverseProjC_le {d : ℕ} (k : Vec d) (v : VecC d) :
    ‖transverseProjC k v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_transverseProjC_sq]
  split_ifs
  · positivity
  · have h : 0 ≤ ‖⟪vecToComplex d k, v⟫_ℂ‖ ^ 2 / ‖k‖ ^ 2 := by positivity
    linarith

lemma measurable_transverseProjC (d : ℕ) :
    Measurable (fun p : Vec d × VecC d => transverseProjC p.1 p.2) := by
  have hset : MeasurableSet {p : Vec d × VecC d | p.1 = 0} :=
    (isClosed_eq continuous_fst continuous_const).measurableSet
  refine Measurable.ite hset measurable_const ?_
  have h1 : Measurable (fun p : Vec d × VecC d => ⟪vecToComplex d p.1, p.2⟫_ℂ) :=
    (continuous_inner.comp (((vecToComplex d).continuous.comp continuous_fst).prodMk
      continuous_snd)).measurable
  have h2 : Measurable (fun p : Vec d × VecC d => ((‖p.1‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_fst).pow 2)).measurable
  exact measurable_snd.sub
    ((h1.div h2).smul ((vecToComplex d).continuous.comp continuous_fst).measurable)

end TransverseProj

/-! ### Canonical polarization-free transverse photon space `TransversePhotonSpace d` -/

section TransversePhotonSpace

/-- The closed subspace of transverse square-integrable vector fields `L²_⊥(ℝ^d; ℂ^d)`. -/
def transverseSubmodule (d : ℕ) :
    Submodule ℂ (Lp (VecC d) 2 (volume : Measure (Vec d))) where
  carrier := { f | ∀ᵐ k ∂volume, ∑ μ : Fin d, (k μ : ℂ) * f k μ = 0 }
  zero_mem' := by
    show ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (0 : Lp (VecC d) 2 volume) k μ = 0
    filter_upwards [Lp.coeFn_zero (VecC d) 2 (volume : Measure (Vec d))] with k _
    simp
  add_mem' := by
    intro f g hf hg
    show ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (f + g) k μ = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with k hadd hfk hgk
    simp only [hadd, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib, hfk, hgk,
      add_zero]
  smul_mem' := by
    intro c f hf
    show ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (c • f) k μ = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with k hsm hfk
    have h : ∑ μ : Fin d, (k μ : ℂ) * (c • f k) μ =
        c * ∑ μ : Fin d, (k μ : ℂ) * f k μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [PiLp.smul_apply]; ring
    simp only [hsm, Pi.smul_apply, h, hfk, mul_zero]

/-- `transverseSubmodule d` is closed in `L²(ℝ^d; ℂ^d)`. -/
theorem isClosed_transverseSubmodule (d : ℕ) :
    IsClosed (transverseSubmodule d : Set (Lp (VecC d) 2 (volume : Measure (Vec d)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  have hmeas : TendstoInMeasure (volume : Measure (Vec d))
      (fun n => (u n : Vec d → VecC d)) atTop (g : Vec d → VecC d) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨φ, _, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hu_all : ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∀ n : ℕ, ∑ μ : Fin d, (k μ : ℂ) * u (φ n) k μ = 0 :=
    ae_all_iff.mpr fun n => hu (φ n)
  filter_upwards [hφ_ae, hu_all] with k hkt hku
  have hcont : Continuous (fun v : VecC d => ∑ μ : Fin d, (k μ : ℂ) * v μ) :=
    continuous_finsetSum _ fun μ _ =>
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) μ))
  have htend : Tendsto (fun n => ∑ μ : Fin d, (k μ : ℂ) * u (φ n) k μ) atTop
      (𝓝 (∑ μ : Fin d, (k μ : ℂ) * g k μ)) :=
    (hcont.tendsto (g k)).comp hkt
  have htend0 : Tendsto (fun n => ∑ μ : Fin d, (k μ : ℂ) * u (φ n) k μ) atTop (𝓝 0) := by
    simp only [hku]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend htend0

/-- Canonical polarization-free transverse 1-photon Hilbert space `L²_⊥(ℝ^d; ℂ^d)`. -/
def TransversePhotonSpace (d : ℕ) : Type :=
  { f : Lp (VecC d) 2 (volume : Measure (Vec d)) //
      ∀ᵐ k ∂volume, ∑ μ : Fin d, (k μ : ℂ) * f k μ = 0 }

namespace TransversePhotonSpace

instance (d : ℕ) : NormedAddCommGroup (TransversePhotonSpace d) :=
  inferInstanceAs (NormedAddCommGroup (transverseSubmodule d))

instance (d : ℕ) : InnerProductSpace ℂ (TransversePhotonSpace d) :=
  inferInstanceAs (InnerProductSpace ℂ (transverseSubmodule d))

instance (d : ℕ) : CompleteSpace (TransversePhotonSpace d) :=
  (isClosed_transverseSubmodule d).completeSpace_coe

/-- Underlying `L²(ℝ^d; ℂ^d)` vector of a transverse photon state. -/
def toLp {d : ℕ} (f : TransversePhotonSpace d) : Lp (VecC d) 2 (volume : Measure (Vec d)) :=
  f.1

/-- Construct a `TransversePhotonSpace d` element from an `L²` function and a.e. transversality. -/
def mk {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d)))
    (hf : ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * f k μ = 0) :
    TransversePhotonSpace d :=
  ⟨f, hf⟩

@[simp]
lemma toLp_mk {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d)))
    (hf : ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * f k μ = 0) :
    (mk f hf).toLp = f := rfl

@[simp]
lemma toLp_zero (d : ℕ) : (0 : TransversePhotonSpace d).toLp = 0 := rfl

@[simp]
lemma toLp_add {d : ℕ} (f g : TransversePhotonSpace d) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp]
lemma toLp_smul {d : ℕ} (c : ℂ) (f : TransversePhotonSpace d) :
    (c • f).toLp = c • f.toLp := rfl

/-- Pointwise a.e. transversality `k · f(k) = 0`. -/
lemma ae_transverse {d : ℕ} (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * f.toLp k μ = 0 :=
  f.2

/-- Canonical isometric inclusion `TransversePhotonSpace d →ₗᵢ[ℂ] L²(ℝ^d; ℂ^d)`. -/
def incl (d : ℕ) :
    TransversePhotonSpace d →ₗᵢ[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) :=
  (transverseSubmodule d).subtypeₗᵢ

@[simp]
lemma incl_apply {d : ℕ} (f : TransversePhotonSpace d) :
    incl d f = f.toLp := rfl

@[simp]
lemma norm_toLp {d : ℕ} (f : TransversePhotonSpace d) :
    ‖f.toLp‖ = ‖f‖ := rfl

@[simp]
lemma inner_toLp {d : ℕ} (f g : TransversePhotonSpace d) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

@[ext]
lemma ext {d : ℕ} {f g : TransversePhotonSpace d} (h : f.toLp = g.toLp) : f = g :=
  Subtype.ext h

lemma ext_ae {d : ℕ} {f g : TransversePhotonSpace d}
    (h : (f.toLp : Vec d → VecC d) =ᵐ[volume] (g.toLp : Vec d → VecC d)) : f = g :=
  ext (Lp.ext h)

end TransversePhotonSpace

private lemma memLp_transverseProjC {d : ℕ}
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    MemLp (fun k : Vec d => transverseProjC k (f k)) 2 (volume : Measure (Vec d)) := by
  have hmeas : AEStronglyMeasurable (fun k : Vec d => transverseProjC k (f k))
      (volume : Measure (Vec d)) :=
    ((measurable_transverseProjC d).comp_aemeasurable
      (aemeasurable_id.prodMk (Lp.aestronglyMeasurable f).aemeasurable)).aestronglyMeasurable
  exact (Lp.memLp f).mono hmeas (Eventually.of_forall fun k => norm_transverseProjC_le k (f k))

private def transverseProjLpFun (d : ℕ)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) : TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((memLp_transverseProjC f).toLp (fun k => transverseProjC k (f k)))
    (by
      filter_upwards [(memLp_transverseProjC f).coeFn_toLp] with k hk
      rw [hk]
      exact transverseProjC_ortho k (f k))

private lemma transverseProjLpFun_toLp {d : ℕ}
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (transverseProjLpFun d f).toLp =
      (memLp_transverseProjC f).toLp (fun k => transverseProjC k (f k)) := rfl

/-- Pointwise transverse projection `f ↦ P_⊥(·) f(·)` as a contraction onto
`TransversePhotonSpace d`. -/
def transverseProjLp (d : ℕ) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) →L[ℂ] TransversePhotonSpace d := by
  let lin : Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗ[ℂ] TransversePhotonSpace d :=
    { toFun := transverseProjLpFun d
      map_add' := fun f g => by
        apply TransversePhotonSpace.ext_ae
        rw [TransversePhotonSpace.toLp_add, transverseProjLpFun_toLp,
          transverseProjLpFun_toLp, transverseProjLpFun_toLp]
        filter_upwards [(memLp_transverseProjC (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_transverseProjC f).toLp _) ((memLp_transverseProjC g).toLp _),
          (memLp_transverseProjC f).coeFn_toLp, (memLp_transverseProjC g).coeFn_toLp,
          Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, transverseProjC_add]
      map_smul' := fun c f => by
        apply TransversePhotonSpace.ext_ae
        rw [RingHom.id_apply, TransversePhotonSpace.toLp_smul,
          transverseProjLpFun_toLp, transverseProjLpFun_toLp]
        filter_upwards [(memLp_transverseProjC (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_transverseProjC f).toLp _),
          (memLp_transverseProjC f).coeFn_toLp, Lp.coeFn_smul c f] with k h1 h2 h3 h4
        simp only [Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, transverseProjC_smul] }
  refine lin.mkContinuous 1 fun f => ?_
  rw [one_mul, ← TransversePhotonSpace.norm_toLp]
  change ‖(transverseProjLpFun d f).toLp‖ ≤ ‖f‖
  rw [transverseProjLpFun_toLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (memLp_transverseProjC f).aestronglyMeasurable
      (Eventually.of_forall fun k => norm_transverseProjC_le k (f k)))

lemma transverseProjLp_coeFn_ae {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    ((transverseProjLp d f).toLp : Vec d → VecC d) =ᵐ[volume] fun k => transverseProjC k (f k) := by
  have h : (transverseProjLp d f).toLp =
      (memLp_transverseProjC f).toLp (fun k => transverseProjC k (f k)) := rfl
  rw [h]
  exact (memLp_transverseProjC f).coeFn_toLp

lemma norm_transverseProjLp_le (d : ℕ) : ‖transverseProjLp d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ← TransversePhotonSpace.norm_toLp]
  have h : (transverseProjLp d f).toLp =
      (memLp_transverseProjC f).toLp (fun k => transverseProjC k (f k)) := rfl
  rw [h, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae (memLp_transverseProjC f).aestronglyMeasurable
      (Eventually.of_forall fun k => norm_transverseProjC_le k (f k)))

end TransversePhotonSpace

/-! ### Polarized photon space `PhotonSpace d`, `PolarizationFrame d`, and `polEquiv` -/

section Polarization

/-- Polarized 1-photon Hilbert space `L²(ℝ^d × Fin (d - 1); ℂ)`. -/
abbrev PhotonSpace (d : ℕ) :=
  Lp ℂ 2 ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1))))

/-- Measurable orthonormal transverse polarization frame on `ℝ^d \ {0}` (radial-invariant). -/
structure PolarizationFrame (d : ℕ) where
  ε : Fin (d - 1) → Vec d → Vec d
  measurable : ∀ r, Measurable (ε r)
  orthonormal : ∀ k, k ≠ 0 → Orthonormal ℝ (fun r => ε r k)
  ortho_k : ∀ r k, ⟪k, ε r k⟫_ℝ = 0
  radial_inv : ∀ r (c : ℝ) k, 0 < c → ε r (c • k) = ε r k

/-- Explicit measurable radial-invariant orthonormal transverse polarization frame in `ℝ³`. -/
def standardPolarizationFrame3 : PolarizationFrame 3 where
  ε r k :=
    if k = 0 then 0
    else if k 0 = 0 ∧ k 1 = 0 then
      if r.1 = 0 then stdBasis (0 : Fin 3) else stdBasis (1 : Fin 3)
    else
      let ρ := Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2)
      let n := ‖k‖
      if r.1 = 0 then
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-(k 1) / ρ, k 0 / ρ, 0]
      else
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![k 0 * k 2 / (ρ * n), k 1 * k 2 / (ρ * n), -ρ / n]
  measurable r := by
    have hset0 : MeasurableSet {k : Vec 3 | k = 0} :=
      (isClosed_eq continuous_id continuous_const).measurableSet
    have hsetz : MeasurableSet {k : Vec 3 | k 0 = 0 ∧ k 1 = 0} :=
      ((isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
          continuous_const)).measurableSet
    refine Measurable.ite hset0 measurable_const ?_
    refine Measurable.ite hsetz measurable_const ?_
    have hk0 : Measurable (fun k : Vec 3 => k 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
    have hk1 : Measurable (fun k : Vec 3 => k 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
    have hk2 : Measurable (fun k : Vec 3 => k 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
    have hρ : Measurable (fun k : Vec 3 => Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2)) :=
      ((hk0.pow_const 2).add (hk1.pow_const 2)).sqrt
    have hn : Measurable (fun k : Vec 3 => ‖k‖) := continuous_norm.measurable
    have htoLp : Measurable (WithLp.equiv 2 (Fin 3 → ℝ)).symm :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte]
      refine htoLp.comp (measurable_pi_iff.mpr fun i => ?_)
      fin_cases i
      · exact hk1.neg.div hρ
      · exact hk0.div hρ
      · exact measurable_const
    · simp only [hr, ↓reduceIte]
      refine htoLp.comp (measurable_pi_iff.mpr fun i => ?_)
      fin_cases i
      · exact (hk0.mul hk2).div (hρ.mul hn)
      · exact (hk1.mul hk2).div (hρ.mul hn)
      · exact hρ.neg.div hn
  orthonormal k hk := by
    by_cases hz : k 0 = 0 ∧ k 1 = 0
    · rw [orthonormal_iff_ite]
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp [hk, hz, PiLp.inner_apply]
    · have hρ_sq_pos : 0 < (k 0) ^ 2 + (k 1) ^ 2 := by
        rcases not_and_or.mp hz with h0 | h1
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have hρ_pos : 0 < Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) := Real.sqrt_pos.mpr hρ_sq_pos
      have hn_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hρ_sq : (Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2)) ^ 2 = (k 0) ^ 2 + (k 1) ^ 2 :=
        Real.sq_sqrt hρ_sq_pos.le
      have hn_sq : ‖k‖ ^ 2 = (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
        rw [norm_sq_vec, Fin.sum_univ_three]
      have hρne : Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) ≠ 0 := hρ_pos.ne'
      have hnne : ‖k‖ ≠ 0 := hn_pos.ne'
      rw [orthonormal_iff_ite]
      intro r s
      fin_cases r <;> fin_cases s
      · simp only [hk, hz, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_three,
          WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hρne]
        nlinarith [hρ_sq]
      · simp only [hk, hz, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
          one_ne_zero, PiLp.inner_apply, Fin.sum_univ_three,
          WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hρne, hnne]
        ring
      · simp only [hk, hz, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          one_ne_zero, PiLp.inner_apply, Fin.sum_univ_three,
          WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hρne, hnne]
        ring
      · simp only [hk, hz, ↓reduceIte, Fin.mk_one, one_ne_zero,
          PiLp.inner_apply, Fin.sum_univ_three, WithLp.equiv_symm_apply,
          RCLike.inner_apply, conj_trivial]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hρne, hnne]
        nlinarith [hρ_sq, hn_sq]
  ortho_k r k := by
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hz : k 0 = 0 ∧ k 1 = 0
      · fin_cases r <;> simp [hk, hz, PiLp.inner_apply]
      · have hρ_sq_pos : 0 < (k 0) ^ 2 + (k 1) ^ 2 := by
          rcases not_and_or.mp hz with h0 | h1
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
        have hρ_pos : 0 < Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) := Real.sqrt_pos.mpr hρ_sq_pos
        have hn_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
        have hρ_sq : (Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2)) ^ 2 = (k 0) ^ 2 + (k 1) ^ 2 :=
          Real.sq_sqrt hρ_sq_pos.le
        have hρne : Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) ≠ 0 := hρ_pos.ne'
        have hnne : ‖k‖ ≠ 0 := hn_pos.ne'
        fin_cases r
        · simp only [hk, hz, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_three,
            WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hρne]
          ring
        · simp only [hk, hz, ↓reduceIte, one_ne_zero,
            PiLp.inner_apply, Fin.sum_univ_three, WithLp.equiv_symm_apply,
            RCLike.inner_apply, conj_trivial]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hρne, hnne]
          linear_combination -k 2 * hρ_sq
  radial_inv r c k hc := by
    by_cases hk : k = 0
    · simp [hk]
    · have hck : c • k ≠ 0 := smul_ne_zero hc.ne' hk
      have hz_iff : ((c • k) 0 = 0 ∧ (c • k) 1 = 0) ↔ (k 0 = 0 ∧ k 1 = 0) := by
        simp [PiLp.smul_apply, hc.ne']
      by_cases hz : k 0 = 0 ∧ k 1 = 0
      · have hcz : (c • k) 0 = 0 ∧ (c • k) 1 = 0 := hz_iff.mpr hz
        simp [hk, hck, hz, hcz]
      · have hcz : ¬ ((c • k) 0 = 0 ∧ (c • k) 1 = 0) := fun h => hz (hz_iff.mp h)
        have hρ_sq_pos : 0 < (k 0) ^ 2 + (k 1) ^ 2 := by
          rcases not_and_or.mp hz with h0 | h1
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
        have hρ_pos : 0 < Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) := Real.sqrt_pos.mpr hρ_sq_pos
        have hn_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
        have hρ_scale : Real.sqrt (((c • k) 0) ^ 2 + ((c • k) 1) ^ 2) =
            c * Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) := by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
            Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
        have hn_scale : ‖c • k‖ = c * ‖k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc.le]
        have hcne : c ≠ 0 := hc.ne'
        have hρne : Real.sqrt ((k 0) ^ 2 + (k 1) ^ 2) ≠ 0 := hρ_pos.ne'
        have hnne : ‖k‖ ≠ 0 := hn_pos.ne'
        fin_cases r
        · ext i
          simp only [hk, hck, hz, hcz, ↓reduceIte, hρ_scale]
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
          fin_cases i
          · simp; field_simp [hcne, hρne]
          · simp; field_simp [hcne, hρne]
          · simp
        · ext i
          simp only [hk, hck, hz, hcz, ↓reduceIte, hρ_scale, hn_scale, one_ne_zero]
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
          fin_cases i
          · simp; field_simp [hcne, hρne, hnne]
          · simp; field_simp [hcne, hρne, hnne]
          · simp; field_simp [hcne, hρne, hnne]

/-! #### Pointwise linear-algebra Parseval identities for a polarization frame -/

private lemma polFrame_orthonormal_complex {d : ℕ} (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) :
    Orthonormal ℂ (fun r : Fin (d - 1) => vecToComplex d (pol.ε r k)) := by
  rw [orthonormal_iff_ite]
  intro r s
  rw [inner_vecToComplex_vecToComplex, (orthonormal_iff_ite.mp (pol.orthonormal k hk)) r s]
  split_ifs <;> simp

private lemma polFrame_full_orthonormalBasis {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (VecC d),
      (∀ r : Fin (d - 1), b ⟨r.1, by omega⟩ = vecToComplex d (pol.ε r k)) ∧
      b ⟨d - 1, by omega⟩ = vecToComplex d (‖k‖⁻¹ • k) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let v : Fin d → VecC d := fun i =>
    if hi : i.1 < d - 1 then vecToComplex d (pol.ε ⟨i.1, hi⟩ k)
    else vecToComplex d (‖k‖⁻¹ • k)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 < d - 1 <;> by_cases hj : j.1 < d - 1
    · simp only [v, hi, hj, ↓reduceDIte, inner_vecToComplex_vecToComplex,
        (orthonormal_iff_ite.mp (pol.orthonormal k hk))]
      have hiff : (⟨i.1, hi⟩ : Fin (d - 1)) = ⟨j.1, hj⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simp only [hiff]
      split_ifs <;> simp
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte, inner_vecToComplex_vecToComplex,
        inner_smul_right]
      rw [real_inner_comm, pol.ortho_k]
      simp
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte, inner_vecToComplex_vecToComplex,
        inner_smul_left, RCLike.conj_to_real, pol.ortho_k, mul_zero, Complex.ofReal_zero]
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      have hne : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      simp only [v, hi, ↓reduceDIte, ↓reduceIte, inner_vecToComplex_vecToComplex,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      norm_cast
      field_simp [hne]
  have hcard : Fintype.card (Fin d) = Module.finrank ℂ (VecC d) := by
    simp [finrank_euclideanSpace]
  let bas : Module.Basis (Fin d) ℂ (VecC d) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  let ob : OrthonormalBasis (Fin d) ℂ (VecC d) :=
    bas.toOrthonormalBasis (by
      have hcoe : (⇑bas : Fin d → VecC d) = v := by
        ext i μ
        simp [bas]
      simpa only [hcoe] using horth)
  refine ⟨ob, fun r => ?_, ?_⟩
  · have hcoe : ob ⟨r.1, by omega⟩ = v ⟨r.1, by omega⟩ := by
      simp [ob, bas]
    rw [hcoe]
    simp [v, r.2]
  · have hcoe : ob ⟨d - 1, by omega⟩ = v ⟨d - 1, by omega⟩ := by
      simp [ob, bas]
    rw [hcoe]
    simp [v]

private lemma polFrame_parseval_expand {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) {v : VecC d} (hv : ∑ μ : Fin d, (k μ : ℂ) * v μ = 0) :
    v = ∑ r : Fin (d - 1), ⟪vecToComplex d (pol.ε r k), v⟫_ℂ • vecToComplex d (pol.ε r k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨b, hb_pol, hb_last⟩ := polFrame_full_orthonormalBasis hd pol hk
  have hexp := (b.sum_repr' v).symm
  have hlast : ⟪b (Fin.last m), v⟫_ℂ = 0 := by
    have hidx : (Fin.last m : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := Fin.ext (by simp)
    rw [hidx, hb_last, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      inner_vecToComplex_left, hv, mul_zero]
  rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hexp
  refine hexp.trans (Finset.sum_congr rfl fun r _ => ?_)
  have hidx : r.castSucc = (⟨r.1, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
  rw [hidx, hb_pol r]

private lemma vecC_norm_sq_eq_inner {d : ℕ} (u : VecC d) :
    ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
  rw [norm_sq_vecC, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma polFrame_parseval_norm_sq {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) {v : VecC d} (hv : ∑ μ : Fin d, (k μ : ℂ) * v μ = 0) :
    ‖v‖ ^ 2 = ∑ r : Fin (d - 1), ‖⟪vecToComplex d (pol.ε r k), v⟫_ℂ‖ ^ 2 := by
  have horth := polFrame_orthonormal_complex pol hk
  conv_lhs => rw [polFrame_parseval_expand hd pol hk hv]
  rw [← Complex.ofReal_inj, vecC_norm_sq_eq_inner, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp horth), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

private lemma polFrame_synth_ortho {d : ℕ} (pol : PolarizationFrame d)
    (k : Vec d) (c : Fin (d - 1) → ℂ) :
    ∑ μ : Fin d, (k μ : ℂ) * (∑ r : Fin (d - 1), c r • vecToComplex d (pol.ε r k)) μ = 0 := by
  rw [← inner_vecToComplex_left, inner_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [inner_smul_right, inner_vecToComplex_vecToComplex, pol.ortho_k, Complex.ofReal_zero, mul_zero]

private lemma polFrame_synth_inner {d : ℕ} (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) (c : Fin (d - 1) → ℂ) (r : Fin (d - 1)) :
    ⟪vecToComplex d (pol.ε r k), ∑ s : Fin (d - 1), c s • vecToComplex d (pol.ε s k)⟫_ℂ = c r := by
  have horth := polFrame_orthonormal_complex pol hk
  rw [inner_sum]
  simp only [inner_smul_right, (orthonormal_iff_ite.mp horth), mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma polFrame_synth_norm_sq {d : ℕ} (pol : PolarizationFrame d)
    {k : Vec d} (hk : k ≠ 0) (c : Fin (d - 1) → ℂ) :
    ‖∑ r : Fin (d - 1), c r • vecToComplex d (pol.ε r k)‖ ^ 2 = ∑ r : Fin (d - 1), ‖c r‖ ^ 2 := by
  have horth := polFrame_orthonormal_complex pol hk
  rw [← Complex.ofReal_inj, vecC_norm_sq_eq_inner, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp horth), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

/-! #### Product-measure a.e. characterization for `volume.prod Measure.count` -/

private lemma ae_prod_count_iff {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] {μ : Measure α} [SFinite μ]
    {P : α × ι → Prop} :
    (∀ᵐ p ∂(μ.prod (Measure.count : Measure ι)), P p) ↔
      ∀ r : ι, ∀ᵐ k ∂μ, P (k, r) := by
  have : Countable ι := Finite.to_countable
  constructor
  · intro h r
    rw [ae_iff] at h ⊢
    obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null h
    rw [Measure.prod_apply_symm hs_meas, lintegral_count] at hs_zero
    have hr0 : μ ((fun k => (k, r)) ⁻¹' s) = 0 := (ENNReal.tsum_eq_zero.mp hs_zero) r
    exact measure_mono_null (fun k hk => hs_sub hk) hr0
  · intro hall
    rw [ae_iff]
    have hex : ∀ r : ι, ∃ s : Set α, {k | ¬ P (k, r)} ⊆ s ∧ MeasurableSet s ∧ μ s = 0 :=
      fun r => exists_measurable_superset_of_null (ae_iff.mp (hall r))
    choose s hs_sub hs_meas hs_zero using hex
    refine measure_mono_null (μ := μ.prod (Measure.count : Measure ι))
      (t := ⋃ r : ι, s r ×ˢ ({r} : Set ι)) ?_ ?_
    · rintro ⟨k, r⟩ hk
      exact Set.mem_iUnion.mpr ⟨r, hs_sub r hk, rfl⟩
    · refine measure_iUnion_null fun r => ?_
      rw [Measure.prod_prod, hs_zero r, zero_mul]

private lemma ae_ne_zero_vec {d : ℕ} (hd : 0 < d) :
    ∀ᵐ k : Vec d ∂volume, k ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Vec d) := ⟨⟨stdBasis ⟨0, hd⟩, 0, fun h => by
    have h0 := congrArg (fun v : Vec d => v ⟨0, hd⟩) h
    simp at h0⟩⟩
  rw [ae_iff]
  have hset : {a : Vec d | ¬ a ≠ 0} = ({0} : Set (Vec d)) := by ext x; simp
  rw [hset]
  exact measure_singleton 0

private lemma polToTransverse_aestronglyMeasurable {d : ℕ} (pol : PolarizationFrame d)
    (g : PhotonSpace d) :
    AEStronglyMeasurable
      (fun k : Vec d => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k))
      (volume : Measure (Vec d)) := by
  have hsec_meas : ∀ r : Fin (d - 1),
      AEStronglyMeasurable (fun k : Vec d => g (k, r)) (volume : Measure (Vec d)) := fun r => by
    let h := (Lp.aestronglyMeasurable g).mk g
    have hmeas : StronglyMeasurable fun k : Vec d => h (k, r) :=
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk measurable_const)
    have hae : (fun k : Vec d => g (k, r)) =ᵐ[volume] fun k : Vec d => h (k, r) :=
      (ae_prod_count_iff.mp (Lp.aestronglyMeasurable g).ae_eq_mk) r
    exact hmeas.aestronglyMeasurable.congr hae.symm
  exact Finset.aestronglyMeasurable_fun_sum _ fun r _ =>
    (hsec_meas r).smul
      ((vecToComplex d).continuous.measurable.comp (pol.measurable r)).aestronglyMeasurable

private lemma polToTransverse_eLpNorm_eq {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (g : PhotonSpace d) :
    eLpNorm (fun k : Vec d => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k))
      2 (volume : Measure (Vec d)) =
      eLpNorm g 2 ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
  rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop (polToTransverse_aestronglyMeasurable pol g),
    eLpNorm_eq_eLpNorm' h2ne0 h2netop (Lp.aestronglyMeasurable g),
    eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  congr 1
  have hprod : ∫⁻ p : Vec d × Fin (d - 1), ‖g p‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) =
      ∫⁻ k : Vec d, ∑ r : Fin (d - 1), ‖g (k, r)‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂(volume : Measure (Vec d)) := by
    rw [lintegral_prod _ ((Lp.aestronglyMeasurable g).enorm.pow_const _)]
    refine lintegral_congr fun k => ?_
    rw [lintegral_count, tsum_fintype]
  rw [hprod]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero_vec hd] with k hk
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  have hsq := polFrame_synth_norm_sq pol hk (fun r => g (k, r))
  have h1 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.rpow_two]
  simp_rw [← ofReal_norm, h1 _ (norm_nonneg _), ← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => sq_nonneg _), hsq]

private lemma polToTransverse_memLp {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (g : PhotonSpace d) :
    MemLp (fun k : Vec d => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k))
      2 (volume : Measure (Vec d)) := by
  rw [MemLp, polToTransverse_eLpNorm_eq hd pol g]
  exact Lp.eLpNorm_lt_top g

private lemma transverseToPol_aestronglyMeasurable {d : ℕ} (pol : PolarizationFrame d)
    (f : TransversePhotonSpace d) :
    AEStronglyMeasurable
      (fun p : Vec d × Fin (d - 1) => ⟪vecToComplex d (pol.ε p.2 p.1), f.toLp p.1⟫_ℂ)
      ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) := by
  have hmeas_ε : Measurable (fun p : Vec d × Fin (d - 1) => vecToComplex d (pol.ε p.2 p.1)) := by
    intro s hs
    have hpre : (fun p : Vec d × Fin (d - 1) => vecToComplex d (pol.ε p.2 p.1)) ⁻¹' s =
        ⋃ r : Fin (d - 1),
          ((fun k => vecToComplex d (pol.ε r k)) ⁻¹' s) ×ˢ ({r} : Set (Fin (d - 1))) := by
      ext ⟨k, r⟩
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun r =>
      (((vecToComplex d).continuous.measurable.comp (pol.measurable r)) hs).prod
        (measurableSet_singleton r)
  have hmeas_f : AEStronglyMeasurable (fun p : Vec d × Fin (d - 1) => f.toLp p.1)
      ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) := by
    let h := (Lp.aestronglyMeasurable f.toLp).mk f.toLp
    have hsm : StronglyMeasurable (fun p : Vec d × Fin (d - 1) => h p.1) :=
      (Lp.aestronglyMeasurable f.toLp).stronglyMeasurable_mk.comp_measurable measurable_fst
    have hae : (fun p : Vec d × Fin (d - 1) => f.toLp p.1) =ᵐ[volume.prod Measure.count]
        fun p : Vec d × Fin (d - 1) => h p.1 :=
      ae_prod_count_iff.mpr fun _ => (Lp.aestronglyMeasurable f.toLp).ae_eq_mk
    exact hsm.aestronglyMeasurable.congr hae.symm
  exact continuous_inner.comp_aestronglyMeasurable (hmeas_ε.aestronglyMeasurable.prodMk hmeas_f)

private lemma transverseToPol_memLp {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (f : TransversePhotonSpace d) :
    MemLp (fun p : Vec d × Fin (d - 1) => ⟪vecToComplex d (pol.ε p.2 p.1), f.toLp p.1⟫_ℂ) 2
      ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) := by
  have hmeas_in := transverseToPol_aestronglyMeasurable pol f
  have hel : eLpNorm (fun p : Vec d × Fin (d - 1) => ⟪vecToComplex d (pol.ε p.2 p.1), f.toLp p.1⟫_ℂ)
      2 ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) =
      eLpNorm f.toLp 2 (volume : Measure (Vec d)) := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
    rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hmeas_in,
      eLpNorm_eq_eLpNorm' h2ne0 h2netop (Lp.aestronglyMeasurable f.toLp),
      eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
    congr 1
    rw [lintegral_prod _ (hmeas_in.enorm.pow_const _)]
    have hinner_sum : ∀ k : Vec d,
        ∫⁻ r : Fin (d - 1), ‖⟪vecToComplex d (pol.ε r k), f.toLp k⟫_ℂ‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂(Measure.count : Measure (Fin (d - 1))) =
        ∑ r : Fin (d - 1), ‖⟪vecToComplex d (pol.ε r k), f.toLp k⟫_ℂ‖ₑ ^ (2 : ℝ≥0∞).toReal := by
      intro k; rw [lintegral_count, tsum_fintype]
    simp_rw [hinner_sum]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero_vec hd, f.ae_transverse] with k hk hfk
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    have hsq := polFrame_parseval_norm_sq hd pol hk hfk
    have h1 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := fun x hx => by
      rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.rpow_two]
    simp_rw [← ofReal_norm, h1 _ (norm_nonneg _), ← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => sq_nonneg _), hsq]
  rw [MemLp, hel]
  exact Lp.eLpNorm_lt_top f.toLp

private def polToTransverseFun {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (g : PhotonSpace d) : TransversePhotonSpace d :=
  TransversePhotonSpace.mk
    ((polToTransverse_memLp hd pol g).toLp
      (fun k => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k)))
    (by
      filter_upwards [(polToTransverse_memLp hd pol g).coeFn_toLp] with k hk
      rw [hk]
      exact polFrame_synth_ortho pol k (fun r => g (k, r)))

private lemma polToTransverseFun_toLp {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (g : PhotonSpace d) :
    (polToTransverseFun hd pol g).toLp =
      (polToTransverse_memLp hd pol g).toLp
        (fun k => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k)) := rfl

private def transverseToPolFun {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d)
    (f : TransversePhotonSpace d) : PhotonSpace d :=
  (transverseToPol_memLp hd pol f).toLp
    (fun p => ⟪vecToComplex d (pol.ε p.2 p.1), f.toLp p.1⟫_ℂ)

/-- Auxiliary `polEquiv` for `0 < d`. -/
private def polEquivPos {d : ℕ} (hd : 0 < d) (pol : PolarizationFrame d) :
    PhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d where
  toFun := polToTransverseFun hd pol
  invFun := transverseToPolFun hd pol
  map_add' g₁ g₂ := by
    apply TransversePhotonSpace.ext_ae
    rw [TransversePhotonSpace.toLp_add, polToTransverseFun_toLp,
      polToTransverseFun_toLp, polToTransverseFun_toLp]
    have hadd_all : ∀ r : Fin (d - 1),
        ∀ᵐ k ∂(volume : Measure (Vec d)), (g₁ + g₂) (k, r) = g₁ (k, r) + g₂ (k, r) :=
      ae_prod_count_iff.mp (Lp.coeFn_add g₁ g₂)
    have hadd_fin : ∀ᵐ k ∂(volume : Measure (Vec d)),
        ∀ r : Fin (d - 1), (g₁ + g₂) (k, r) = g₁ (k, r) + g₂ (k, r) :=
      ae_all_iff.mpr hadd_all
    filter_upwards [(polToTransverse_memLp hd pol (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((polToTransverse_memLp hd pol g₁).toLp _)
        ((polToTransverse_memLp hd pol g₂).toLp _),
      (polToTransverse_memLp hd pol g₁).coeFn_toLp,
      (polToTransverse_memLp hd pol g₂).coeFn_toLp, hadd_fin] with k h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 ⊢
    rw [h1, h2, h3, h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [h5 r, add_smul]
  map_smul' c g := by
    apply TransversePhotonSpace.ext_ae
    rw [RingHom.id_apply, TransversePhotonSpace.toLp_smul,
      polToTransverseFun_toLp, polToTransverseFun_toLp]
    have hsm_all : ∀ r : Fin (d - 1),
        ∀ᵐ k ∂(volume : Measure (Vec d)), (c • g) (k, r) = c • g (k, r) :=
      ae_prod_count_iff.mp (Lp.coeFn_smul c g)
    have hsm_fin : ∀ᵐ k ∂(volume : Measure (Vec d)),
        ∀ r : Fin (d - 1), (c • g) (k, r) = c • g (k, r) :=
      ae_all_iff.mpr hsm_all
    filter_upwards [(polToTransverse_memLp hd pol (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((polToTransverse_memLp hd pol g).toLp _),
      (polToTransverse_memLp hd pol g).coeFn_toLp, hsm_fin] with k h1 h2 h3 h4
    simp only [Pi.smul_apply] at h2 ⊢
    rw [h1, h2, h3, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [h4 r, smul_eq_mul, mul_smul]
  left_inv g := by
    apply Lp.ext
    show ∀ᵐ p ∂((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))),
      transverseToPolFun hd pol (polToTransverseFun hd pol g) p = g p
    rw [ae_prod_count_iff]
    intro r
    have hinv_r : ∀ᵐ k ∂(volume : Measure (Vec d)),
        transverseToPolFun hd pol (polToTransverseFun hd pol g) (k, r) =
          ⟪vecToComplex d (pol.ε r k), (polToTransverseFun hd pol g).toLp k⟫_ℂ :=
      (ae_prod_count_iff.mp (transverseToPol_memLp hd pol (polToTransverseFun hd pol g)).coeFn_toLp) r
    filter_upwards [hinv_r, (polToTransverse_memLp hd pol g).coeFn_toLp, ae_ne_zero_vec hd]
      with k h1 h2 hk
    rw [h1, polToTransverseFun_toLp, h2, polFrame_synth_inner pol hk]
  right_inv f := by
    apply TransversePhotonSpace.ext_ae
    rw [polToTransverseFun_toLp]
    have hinv_all : ∀ᵐ k ∂(volume : Measure (Vec d)),
        ∀ r : Fin (d - 1), transverseToPolFun hd pol f (k, r) =
          ⟪vecToComplex d (pol.ε r k), f.toLp k⟫_ℂ :=
      ae_all_iff.mpr (ae_prod_count_iff.mp (transverseToPol_memLp hd pol f).coeFn_toLp)
    filter_upwards [(polToTransverse_memLp hd pol (transverseToPolFun hd pol f)).coeFn_toLp,
      hinv_all, ae_ne_zero_vec hd, f.ae_transverse] with k h1 h2 hk hfk
    rw [h1]
    have hsum : ∑ r : Fin (d - 1), transverseToPolFun hd pol f (k, r) • vecToComplex d (pol.ε r k) =
        ∑ r : Fin (d - 1), ⟪vecToComplex d (pol.ε r k), f.toLp k⟫_ℂ • vecToComplex d (pol.ε r k) :=
      Finset.sum_congr rfl fun r _ => by rw [h2 r]
    rw [hsum, ← polFrame_parseval_expand hd pol hk hfk]
  norm_map' g := by
    change ‖polToTransverseFun hd pol g‖ = ‖g‖
    rw [← TransversePhotonSpace.norm_toLp, polToTransverseFun_toLp,
      Lp.norm_toLp, Lp.norm_def, polToTransverse_eLpNorm_eq hd pol g]

/-- Canonical unitary equivalence `L²(ℝ^d × Fin (d - 1); ℂ) ≃ₗᵢ[ℂ] L²_⊥(ℝ^d; ℂ^d)`. -/
def polEquiv {d : ℕ} (pol : PolarizationFrame d) :
    PhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d :=
  if hd : 0 < d then polEquivPos hd pol
  else by
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    refine
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        left_inv := fun g => by
          apply Lp.ext
          show ∀ᵐ p ∂((volume : Measure (Vec 0)).prod (Measure.count : Measure (Fin 0))), _
          rw [ae_prod_count_iff]
          intro r
          exact Fin.elim0 r
        right_inv := fun f => by
          apply TransversePhotonSpace.ext_ae
          filter_upwards [Lp.coeFn_zero (VecC 0) 2 (volume : Measure (Vec 0))] with k _
          ext μ
          exact Fin.elim0 μ
        norm_map' := fun g => by
          have hg0 : g = 0 := by
            apply Lp.ext
            show ∀ᵐ p ∂((volume : Measure (Vec 0)).prod (Measure.count : Measure (Fin 0))), _
            rw [ae_prod_count_iff]
            intro r
            exact Fin.elim0 r
          simp [hg0] }

lemma polEquiv_coeFn_ae {d : ℕ} (pol : PolarizationFrame d) (g : PhotonSpace d) :
    ((polEquiv pol g).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ∑ r : Fin (d - 1), g (k, r) • vecToComplex d (pol.ε r k) := by
  by_cases hd : 0 < d
  · simp only [polEquiv, hd, ↓reduceDIte]
    exact (polToTransverse_memLp hd pol g).coeFn_toLp
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    filter_upwards [Lp.coeFn_zero (VecC 0) 2 (volume : Measure (Vec 0))] with k _
    ext μ
    exact Fin.elim0 μ

lemma polEquiv_symm_coeFn_ae {d : ℕ} (pol : PolarizationFrame d) (f : TransversePhotonSpace d) :
    ((polEquiv pol).symm f : Vec d × Fin (d - 1) → ℂ) =ᵐ[volume.prod Measure.count]
      fun p => ⟪vecToComplex d (pol.ε p.2 p.1), f.toLp p.1⟫_ℂ := by
  by_cases hd : 0 < d
  · simp only [polEquiv, hd, ↓reduceDIte]
    exact (transverseToPol_memLp hd pol f).coeFn_toLp
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    show ∀ᵐ p ∂((volume : Measure (Vec 0)).prod (Measure.count : Measure (Fin 0))), _
    rw [ae_prod_count_iff]
    intro r
    exact Fin.elim0 r

end Polarization

/-! ### Conjugations `pointwiseConj d` and `reflectionConj d` -/

section PhotonConjugations

/-- Componentwise complex conjugation on `VecC d` as an antiunitary involution. -/
def vecCConj (d : ℕ) : VecC d ≃ₗᵢ⋆[ℂ] VecC d where
  toFun v := (WithLp.equiv 2 (Fin d → ℂ)).symm (fun μ => starRingEnd ℂ (v μ))
  invFun v := (WithLp.equiv 2 (Fin d → ℂ)).symm (fun μ => starRingEnd ℂ (v μ))
  left_inv v := by ext μ; simp
  right_inv v := by ext μ; simp
  map_add' u v := by ext μ; simp
  map_smul' c v := by ext μ; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => by simp

@[simp]
lemma vecCConj_apply {d : ℕ} (v : VecC d) (μ : Fin d) :
    vecCConj d v μ = starRingEnd ℂ (v μ) := rfl

/-- Pointwise complex conjugation on `Lp (VecC d) 2 volume`. -/
private def lpPointwiseConj (d : ℕ) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) ≃ₗᵢ⋆[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) := by
  let L : VecC d →SL[starRingEnd ℂ] VecC d := (vecCConj d).toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : ∀ f : Lp (VecC d) 2 (volume : Measure (Vec d)), ‖L.compLp f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine (eLpNorm_congr_ae (L.coeFn_compLp f)).trans ?_
    refine eLpNorm_congr_norm_ae
      (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f)
      (Eventually.of_forall fun k => (vecCConj d).norm_map (f k))
  refine
    { toFun := L.compLp
      invFun := L.compLp
      map_add' := fun f g => (L.compLpₗ 2 (volume : Measure (Vec d))).map_add f g
      map_smul' := fun c f => map_smulₛₗ (L.compLpₗ 2 (volume : Measure (Vec d))) c f
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with k h1 h2
        rw [h1, h2]
        exact (vecCConj d).left_inv (f k)
      right_inv := fun f => by
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with k h1 h2
        rw [h1, h2]
        exact (vecCConj d).left_inv (f k)
      norm_map' := hnorm }

private lemma lpPointwiseConj_coeFn_ae {d : ℕ}
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (lpPointwiseConj d f : Vec d → VecC d) =ᵐ[volume] fun k => vecCConj d (f k) := by
  let L : VecC d →SL[starRingEnd ℂ] VecC d := (vecCConj d).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.coeFn_compLp f

private lemma lpPointwiseConj_invol {d : ℕ}
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    lpPointwiseConj d (lpPointwiseConj d f) = f := by
  apply Lp.ext
  filter_upwards [lpPointwiseConj_coeFn_ae (lpPointwiseConj d f),
    lpPointwiseConj_coeFn_ae f] with k h1 h2
  rw [h1, h2]
  exact (vecCConj d).left_inv (f k)

/-- Pointwise complex conjugation `(J f)(k) = conj(f(k))` on `TransversePhotonSpace d`. -/
def pointwiseConj (d : ℕ) : Conjugation (TransversePhotonSpace d) where
  toEquiv :=
    have hmem : ∀ f : TransversePhotonSpace d,
        ∀ᵐ k ∂(volume : Measure (Vec d)),
          ∑ μ : Fin d, (k μ : ℂ) * (lpPointwiseConj d f.toLp) k μ = 0 := fun f => by
      filter_upwards [lpPointwiseConj_coeFn_ae f.toLp, f.ae_transverse] with k hk hfk
      have hconj := congrArg (starRingEnd ℂ) hfk
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at hconj
      rw [hk]
      simpa only [vecCConj_apply] using hconj
    { toFun := fun f => TransversePhotonSpace.mk (lpPointwiseConj d f.toLp) (hmem f)
      invFun := fun f => TransversePhotonSpace.mk (lpPointwiseConj d f.toLp) (hmem f)
      map_add' := fun f g => TransversePhotonSpace.ext (by
        simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_mk, map_add])
      map_smul' := fun c f => TransversePhotonSpace.ext (by
        simp only [TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_mk, map_smulₛₗ])
      left_inv := fun f => TransversePhotonSpace.ext (lpPointwiseConj_invol f.toLp)
      right_inv := fun f => TransversePhotonSpace.ext (lpPointwiseConj_invol f.toLp)
      norm_map' := fun f => (lpPointwiseConj d).norm_map f.toLp }
  involutive f := TransversePhotonSpace.ext (lpPointwiseConj_invol f.toLp)

lemma pointwiseConj_coeFn_ae {d : ℕ} (f : TransversePhotonSpace d) :
    (((pointwiseConj d).toEquiv f).toLp : Vec d → VecC d) =ᵐ[volume] fun k => vecCConj d (f.toLp k) :=
  lpPointwiseConj_coeFn_ae f.toLp

/-- Momentum negation `k ↦ -k` as a real linear isometry equivalence on `Vec d`. -/
private def negVecEquiv (d : ℕ) : Vec d ≃ₗᵢ[ℝ] Vec d where
  toFun k := -k
  invFun k := -k
  left_inv k := neg_neg k
  right_inv k := neg_neg k
  map_add' x y := neg_add x y
  map_smul' c x := (smul_neg c x).symm
  norm_map' x := norm_neg x

private lemma measurePreserving_neg_vec (d : ℕ) :
    MeasurePreserving (fun k : Vec d => -k) volume volume :=
  (negVecEquiv d).measurePreserving

/-- Momentum reflection `f ↦ (k ↦ f(-k))` on `Lp (VecC d) 2 volume`. -/
private def lpNeg (d : ℕ) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗᵢ[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun k : Vec d => -k) (measurePreserving_neg_vec d)

private lemma lpNeg_coeFn_ae {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (lpNeg d f : Vec d → VecC d) =ᵐ[volume] fun k => f (-k) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_neg_vec d)

private lemma lpNeg_invol {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    lpNeg d (lpNeg d f) = f := by
  apply Lp.ext
  have h1 := lpNeg_coeFn_ae (lpNeg d f)
  have h2 := (measurePreserving_neg_vec d).quasiMeasurePreserving.ae_eq_comp (lpNeg_coeFn_ae f)
  filter_upwards [h1, h2] with k hk1 hk2
  simpa only [Function.comp_apply, neg_neg] using hk1.trans hk2

private lemma lpPointwiseConj_lpNeg_comm {d : ℕ} (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    lpPointwiseConj d (lpNeg d f) = lpNeg d (lpPointwiseConj d f) := by
  apply Lp.ext
  have h1 := lpPointwiseConj_coeFn_ae (lpNeg d f)
  have h2 := lpNeg_coeFn_ae f
  have h3 := lpNeg_coeFn_ae (lpPointwiseConj d f)
  have h4 := (measurePreserving_neg_vec d).quasiMeasurePreserving.ae_eq_comp
    (lpPointwiseConj_coeFn_ae f)
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  simp only [Function.comp_apply] at hk4
  rw [hk1, hk2, hk3, hk4]

private lemma lpReflection_mem_transverse {d : ℕ} (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * (lpPointwiseConj d (lpNeg d f.toLp)) k μ = 0 := by
  have hneg_tr : ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, ((-k) μ : ℂ) * f.toLp (-k) μ = 0 :=
    (measurePreserving_neg_vec d).quasiMeasurePreserving.ae f.ae_transverse
  filter_upwards [lpPointwiseConj_coeFn_ae (lpNeg d f.toLp), lpNeg_coeFn_ae f.toLp, hneg_tr]
    with k h1 h2 h3
  rw [h1, h2]
  have hconj := congrArg (starRingEnd ℂ) h3
  simp only [map_sum, map_mul, PiLp.neg_apply, Complex.ofReal_neg, map_neg,
    Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib, map_zero, neg_eq_zero] at hconj
  simpa only [vecCConj_apply] using hconj

private def reflectionConjEquiv (d : ℕ) :
    TransversePhotonSpace d ≃ₗᵢ⋆[ℂ] TransversePhotonSpace d where
  toFun f :=
    TransversePhotonSpace.mk (lpPointwiseConj d (lpNeg d f.toLp)) (lpReflection_mem_transverse f)
  invFun f :=
    TransversePhotonSpace.mk (lpPointwiseConj d (lpNeg d f.toLp)) (lpReflection_mem_transverse f)
  map_add' f g := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_mk, map_add])
  map_smul' c f := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_mk,
      map_smul, map_smulₛₗ])
  left_inv f := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_mk,
      ← lpPointwiseConj_lpNeg_comm, lpPointwiseConj_invol, lpNeg_invol])
  right_inv f := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_mk,
      ← lpPointwiseConj_lpNeg_comm, lpPointwiseConj_invol, lpNeg_invol])
  norm_map' f := by
    change ‖TransversePhotonSpace.mk (lpPointwiseConj d (lpNeg d f.toLp))
      (lpReflection_mem_transverse f)‖ = ‖f‖
    rw [← TransversePhotonSpace.norm_toLp, TransversePhotonSpace.toLp_mk,
      (lpPointwiseConj d).norm_map, (lpNeg d).norm_map, TransversePhotonSpace.norm_toLp]

/-- Reflection conjugation `(J f)(k) = conj(f(-k))` on `TransversePhotonSpace d`. -/
def reflectionConj (d : ℕ) : Conjugation (TransversePhotonSpace d) where
  toEquiv := reflectionConjEquiv d
  involutive f := TransversePhotonSpace.ext (by
    change lpPointwiseConj d (lpNeg d (lpPointwiseConj d (lpNeg d f.toLp))) = f.toLp
    rw [← lpPointwiseConj_lpNeg_comm, lpPointwiseConj_invol, lpNeg_invol])

lemma reflectionConj_coeFn_ae {d : ℕ} (f : TransversePhotonSpace d) :
    (((reflectionConj d).toEquiv f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => vecCConj d (f.toLp (-k)) := by
  filter_upwards [lpPointwiseConj_coeFn_ae (lpNeg d f.toLp), lpNeg_coeFn_ae f.toLp] with k h1 h2
  exact h1.trans (congrArg (vecCConj d) h2)

end PhotonConjugations

/-! ### Orthogonal group representation `rotUnitary` and dilation group `dilateUnitary` -/

section Symmetries

private lemma toEuclideanLin_mul_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) (x : EuclideanSpace 𝕜 (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B).mulVec (WithLp.ofLp x)) i = (A.mulVec (B.mulVec (WithLp.ofLp x))) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x : EuclideanSpace 𝕜 (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) 𝕜) x = x := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) 𝕜).mulVec (WithLp.ofLp x)) i = x i
  rw [Matrix.one_mulVec]

private lemma orthGroup_transpose_mul {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    R.1ᵀ * R.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1

private lemma orthGroup_mul_transpose {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    R.1 * R.1ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.2

/-- Action of an orthogonal matrix `R ∈ O(d)` on `Vec d` as a real linear isometry equivalence. -/
def orthVecEquiv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) : Vec d ≃ₗᵢ[ℝ] Vec d where
  toFun := Matrix.toEuclideanLin R.1
  invFun := Matrix.toEuclideanLin R.1ᵀ
  map_add' x y := map_add (Matrix.toEuclideanLin R.1) x y
  map_smul' c x := map_smul (Matrix.toEuclideanLin R.1) c x
  left_inv x := by
    rw [← toEuclideanLin_mul_apply, orthGroup_transpose_mul, toEuclideanLin_one_apply]
  right_inv x := by
    rw [← toEuclideanLin_mul_apply, orthGroup_mul_transpose, toEuclideanLin_one_apply]
  norm_map' x := by
    change ‖Matrix.toEuclideanLin R.1 x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec, norm_sq_vec]
    have hdot : ∀ u : Vec d, ∑ i : Fin d, (u i) ^ 2 = dotProduct (WithLp.ofLp u) (WithLp.ofLp u) :=
      fun u => by simp [dotProduct, sq]
    rw [hdot, hdot]
    change dotProduct (R.1.mulVec (WithLp.ofLp x)) (R.1.mulVec (WithLp.ofLp x)) =
      dotProduct (WithLp.ofLp x) (WithLp.ofLp x)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, orthGroup_transpose_mul, Matrix.vecMul_one]

@[simp]
lemma orthVecEquiv_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    orthVecEquiv R x = Matrix.toEuclideanLin R.1 x := rfl

private lemma orthGroup_map_transpose_mul {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (R.1.map Complex.ofReal)ᵀ * (R.1.map Complex.ofReal) = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => (M i j : ℂ)) (orthGroup_transpose_mul R)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply,
    Complex.ofReal_sum, Complex.ofReal_mul] at hij ⊢
  rw [hij]
  split_ifs <;> simp

private lemma orthGroup_map_mul_transpose {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (R.1.map Complex.ofReal) * (R.1.map Complex.ofReal)ᵀ = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => (M i j : ℂ)) (orthGroup_mul_transpose R)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply,
    Complex.ofReal_sum, Complex.ofReal_mul] at hij ⊢
  rw [hij]
  split_ifs <;> simp

/-- Complexified action of `R ∈ O(d)` on `VecC d` as a unitary equivalence. -/
def orthVecCEquiv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) : VecC d ≃ₗᵢ[ℂ] VecC d where
  toFun := Matrix.toEuclideanLin (R.1.map Complex.ofReal)
  invFun := Matrix.toEuclideanLin (R.1.map Complex.ofReal)ᵀ
  map_add' x y := map_add (Matrix.toEuclideanLin (R.1.map Complex.ofReal)) x y
  map_smul' c x := map_smul (Matrix.toEuclideanLin (R.1.map Complex.ofReal)) c x
  left_inv x := by
    rw [← toEuclideanLin_mul_apply, orthGroup_map_transpose_mul, toEuclideanLin_one_apply]
  right_inv x := by
    rw [← toEuclideanLin_mul_apply, orthGroup_map_mul_transpose, toEuclideanLin_one_apply]
  norm_map' x := by
    change ‖Matrix.toEuclideanLin (R.1.map Complex.ofReal) x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
      vecC_norm_sq_eq_inner, vecC_norm_sq_eq_inner,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    let RC : Matrix (Fin d) (Fin d) ℂ := R.1.map Complex.ofReal
    change dotProduct (RC.mulVec (WithLp.ofLp x)) (star (RC.mulVec (WithLp.ofLp x))) =
      dotProduct (WithLp.ofLp x) (star (WithLp.ofLp x))
    rw [dotProduct_comm, dotProduct_comm (WithLp.ofLp x)]
    have hconj : RCᴴ = RCᵀ := by
      ext i j; simp [RC, Matrix.conjTranspose_apply]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hconj,
      orthGroup_map_transpose_mul, Matrix.vecMul_one]

@[simp]
lemma orthVecCEquiv_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : VecC d) :
    orthVecCEquiv R x = Matrix.toEuclideanLin (R.1.map Complex.ofReal) x := rfl

private lemma orthGroup_inv_val {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    R⁻¹.1 = R.1ᵀ := by
  have h1 : R⁻¹.1 * R.1 = 1 := congrArg Subtype.val (inv_mul_cancel R)
  have h2 : R.1 * R.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.2
  calc R⁻¹.1 = R⁻¹.1 * 1 := (Matrix.mul_one _).symm
    _ = R⁻¹.1 * (R.1 * R.1ᵀ) := by rw [h2]
    _ = (R⁻¹.1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * R.1ᵀ := by rw [h1]
    _ = R.1ᵀ := Matrix.one_mul _

private lemma orthVecEquiv_inv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthVecEquiv R⁻¹ = (orthVecEquiv R).symm := by
  ext x μ
  change (R⁻¹.1.mulVec (WithLp.ofLp x)) μ = (R.1ᵀ.mulVec (WithLp.ofLp x)) μ
  rw [orthGroup_inv_val]

private lemma orthVecCEquiv_inv {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthVecCEquiv R⁻¹ = (orthVecCEquiv R).symm := by
  ext x μ
  change ((R⁻¹.1.map Complex.ofReal).mulVec (WithLp.ofLp x)) μ =
    ((R.1.map Complex.ofReal)ᵀ.mulVec (WithLp.ofLp x)) μ
  rw [orthGroup_inv_val]
  rfl

private lemma orthVecCEquiv_vecToComplex {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) (k : Vec d) :
    orthVecCEquiv R (vecToComplex d k) = vecToComplex d (orthVecEquiv R k) := by
  ext μ
  change ((R.1.map Complex.ofReal).mulVec (fun j => (k j : ℂ))) μ =
    ((R.1.mulVec (WithLp.ofLp k)) μ : ℂ)
  simp [Matrix.mulVec, dotProduct]

private lemma orthVecEquiv_mul {d : ℕ} (R₁ R₂ : Matrix.orthogonalGroup (Fin d) ℝ) (k : Vec d) :
    orthVecEquiv (R₁ * R₂) k = orthVecEquiv R₁ (orthVecEquiv R₂ k) := by
  simp only [orthVecEquiv_apply]
  change Matrix.toEuclideanLin (R₁.1 * R₂.1) k = _
  exact toEuclideanLin_mul_apply R₁.1 R₂.1 k

private lemma orthVecCEquiv_mul {d : ℕ} (R₁ R₂ : Matrix.orthogonalGroup (Fin d) ℝ) (v : VecC d) :
    orthVecCEquiv (R₁ * R₂) v = orthVecCEquiv R₁ (orthVecCEquiv R₂ v) := by
  simp only [orthVecCEquiv_apply]
  have hmap : (R₁ * R₂).1.map Complex.ofReal =
      R₁.1.map Complex.ofReal * R₂.1.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmap]
  exact toEuclideanLin_mul_apply (R₁.1.map Complex.ofReal) (R₂.1.map Complex.ofReal) v

/-- Raw rotation unitary `(U_R f)(k) = R (f (R⁻¹ k))` on `Lp (VecC d) 2 volume`. -/
private def rotLp {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗᵢ[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) :=
  let L : VecC d →L[ℂ] VecC d := (orthVecCEquiv R).toContinuousLinearEquiv.toContinuousLinearMap
  let T : Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗᵢ[ℂ]
      Lp (VecC d) 2 (volume : Measure (Vec d)) :=
    Lp.compMeasurePreservingₗᵢ ℂ (orthVecEquiv R⁻¹) (orthVecEquiv R⁻¹).measurePreserving
  { toFun := fun f => L.compLp (T f)
    map_add' := fun f g => by
      rw [map_add]
      exact (L.compLpₗ 2 (volume : Measure (Vec d))).map_add (T f) (T g)
    map_smul' := fun c f => by
      rw [map_smul]
      exact (L.compLpₗ 2 (volume : Measure (Vec d))).map_smul c (T f)
    norm_map' := fun f => by
      change ‖L.compLp (T f)‖ = ‖f‖
      have h1 : ‖L.compLp (T f)‖ = ‖T f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine (eLpNorm_congr_ae (L.coeFn_compLp (T f))).trans ?_
        exact eLpNorm_congr_norm_ae
          (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (T f)))
          (Lp.aestronglyMeasurable (T f))
          (Eventually.of_forall fun k => (orthVecCEquiv R).norm_map _)
      rw [h1, T.norm_map] }

private lemma rotLp_coeFn_ae {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (rotLp R f : Vec d → VecC d) =ᵐ[volume] fun k => orthVecCEquiv R (f (orthVecEquiv R⁻¹ k)) := by
  let L : VecC d →L[ℂ] VecC d := (orthVecCEquiv R).toContinuousLinearEquiv.toContinuousLinearMap
  let T := Lp.compMeasurePreservingₗᵢ ℂ (E := VecC d) (p := 2)
    (orthVecEquiv R⁻¹) (orthVecEquiv R⁻¹).measurePreserving
  filter_upwards [L.coeFn_compLp (T f),
    Lp.coeFn_compMeasurePreserving f (orthVecEquiv R⁻¹).measurePreserving] with k h1 h2
  simp only [Function.comp_apply] at h1 h2
  exact h1.trans (congrArg (orthVecCEquiv R) h2)

private lemma rotLp_mem_transverse {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (rotLp R f.toLp) k μ = 0 := by
  have htr : ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, ((orthVecEquiv R⁻¹ k) μ : ℂ) * f.toLp (orthVecEquiv R⁻¹ k) μ = 0 :=
    (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving.ae f.ae_transverse
  filter_upwards [rotLp_coeFn_ae R f.toLp, htr] with k hk hfk
  rw [hk, ← inner_vecToComplex_left]
  have h1 : vecToComplex d k = orthVecCEquiv R (vecToComplex d (orthVecEquiv R⁻¹ k)) := by
    rw [orthVecCEquiv_vecToComplex, orthVecEquiv_inv, LinearIsometryEquiv.apply_symm_apply]
  rw [h1, (orthVecCEquiv R).inner_map_map, inner_vecToComplex_left, hfk]

/-- Orthogonal group unitary representation `(U_R f)(k) = R (f (R⁻¹ k))` on
`TransversePhotonSpace d`. -/
def rotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    TransversePhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d where
  toFun f := TransversePhotonSpace.mk (rotLp R f.toLp) (rotLp_mem_transverse R f)
  invFun f := TransversePhotonSpace.mk (rotLp R⁻¹ f.toLp) (rotLp_mem_transverse R⁻¹ f)
  map_add' f g := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_mk, map_add])
  map_smul' c f := TransversePhotonSpace.ext (by
    simp only [RingHom.id_apply, TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_mk,
      map_smul])
  left_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    have h1 := rotLp_coeFn_ae R⁻¹ (rotLp R f.toLp)
    have h2 := (orthVecEquiv (R⁻¹)⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rotLp_coeFn_ae R f.toLp)
    filter_upwards [h1, h2] with k hk1 hk2
    simp only [Function.comp_apply, inv_inv] at hk1 hk2
    rw [hk1, hk2, orthVecCEquiv_inv, LinearIsometryEquiv.symm_apply_apply,
      orthVecEquiv_inv, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    have h1 := rotLp_coeFn_ae R (rotLp R⁻¹ f.toLp)
    have h2 := (orthVecEquiv R⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rotLp_coeFn_ae R⁻¹ f.toLp)
    filter_upwards [h1, h2] with k hk1 hk2
    simp only [Function.comp_apply, inv_inv] at hk1 hk2
    rw [hk1, hk2, orthVecCEquiv_inv, LinearIsometryEquiv.apply_symm_apply,
      orthVecEquiv_inv, LinearIsometryEquiv.apply_symm_apply]
  norm_map' f := (rotLp R).norm_map f.toLp

lemma rotUnitary_coeFn_ae {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : TransversePhotonSpace d) :
    ((rotUnitary R f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => orthVecCEquiv R (f.toLp (orthVecEquiv R⁻¹ k)) :=
  rotLp_coeFn_ae R f.toLp

lemma rotUnitary_one (d : ℕ) :
    rotUnitary (1 : Matrix.orthogonalGroup (Fin d) ℝ) = LinearIsometryEquiv.refl ℂ _ := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [rotUnitary_coeFn_ae 1 f] with k hk
  rw [hk, inv_one]
  have h1 : orthVecEquiv (1 : Matrix.orthogonalGroup (Fin d) ℝ) k = k := by
    rw [orthVecEquiv_apply]
    change Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) k = k
    simp
  have h2 : orthVecCEquiv (1 : Matrix.orthogonalGroup (Fin d) ℝ) (f.toLp k) = f.toLp k := by
    rw [orthVecCEquiv_apply]
    have hm : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    change Matrix.toEuclideanLin ((1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal) (f.toLp k) = _
    rw [hm]; simp
  rw [h1, h2]
  rfl

lemma rotUnitary_mul {d : ℕ} (R₁ R₂ : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : TransversePhotonSpace d) :
    rotUnitary (R₁ * R₂) f = rotUnitary R₁ (rotUnitary R₂ f) := by
  apply TransversePhotonSpace.ext_ae
  have h1 := rotUnitary_coeFn_ae (R₁ * R₂) f
  have h2 := rotUnitary_coeFn_ae R₁ (rotUnitary R₂ f)
  have h3 := (orthVecEquiv R₁⁻¹).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (rotUnitary_coeFn_ae R₂ f)
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  simp only [Function.comp_apply] at hk3
  rw [hk1, hk2, hk3, mul_inv_rev, orthVecEquiv_mul, orthVecCEquiv_mul]

lemma rotUnitary_symm {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (rotUnitary R).symm = rotUnitary R⁻¹ := rfl

/-! #### Momentum dilation unitary `(D_a f)(k) = a^{d/2} f(a k)` -/

private lemma dilateLp_eLpNorm_eq {d : ℕ} {a : ℝ} (ha : 0 < a)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    eLpNorm (fun k : Vec d => ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (a • k)) 2
      (volume : Measure (Vec d)) =
      eLpNorm f 2 (volume : Measure (Vec d)) := by
  let c : ℝ := a ^ ((d : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  have hc_sq : c ^ 2 = a ^ d := by
    dsimp only [c]
    rw [← Real.rpow_natCast (a ^ ((d : ℝ) / 2)) 2, ← Real.rpow_natCast a d,
      ← Real.rpow_mul ha.le]
    congr 1
    push_cast
    ring
  have hqmp : QuasiMeasurePreserving (fun k : Vec d => a • k) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha.ne'
  have hmeas : AEStronglyMeasurable (fun k : Vec d => (c : ℂ) • f (a • k))
      (volume : Measure (Vec d)) :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp).const_smul (c : ℂ)
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
  rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hmeas,
    eLpNorm_eq_eLpNorm' h2ne0 h2netop (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  congr 1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  have hpt : ∀ k : Vec d,
      ‖(c : ℂ) • f (a • k)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (a ^ d) * ‖f (a • k)‖ₑ ^ (2 : ℝ) := fun k => by
    rw [enorm_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hc_pos.le (by norm_num), Real.rpow_two, hc_sq]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmap : ∫⁻ k : Vec d, ‖f (a • k)‖ₑ ^ (2 : ℝ) ∂(volume : Measure (Vec d)) =
      ∫⁻ u : Vec d, ‖f u‖ₑ ^ (2 : ℝ) ∂(Measure.map (a • ·) (volume : Measure (Vec d))) := by
    have hae : AEMeasurable (fun u : Vec d => ‖f u‖ₑ ^ (2 : ℝ))
        (Measure.map (a • ·) (volume : Measure (Vec d))) :=
      ((Lp.aestronglyMeasurable f).mono_ac hqmp.absolutelyContinuous).enorm.pow_const _
    exact (lintegral_map' hae (measurable_const_smul a).aemeasurable).symm
  rw [hmap, Measure.map_addHaar_smul (volume : Measure (Vec d)) ha.ne',
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (inv_pos.mpr (pow_pos ha d)),
    ← ENNReal.ofReal_mul (pow_pos ha d).le, mul_inv_cancel₀ (pow_pos ha d).ne',
    ENNReal.ofReal_one, one_mul]

private lemma dilateLp_memLp {d : ℕ} {a : ℝ} (ha : 0 < a)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    MemLp (fun k : Vec d => ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (a • k)) 2
      (volume : Measure (Vec d)) := by
  rw [MemLp, dilateLp_eLpNorm_eq ha f]
  exact Lp.eLpNorm_lt_top f

/-- Raw momentum dilation `(D_a f)(k) = a^{d/2} f(a k)` on `Lp (VecC d) 2 volume`. -/
private def dilateLp {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Lp (VecC d) 2 (volume : Measure (Vec d)) →ₗᵢ[ℂ] Lp (VecC d) 2 (volume : Measure (Vec d)) where
  toFun f := (dilateLp_memLp ha f).toLp (fun k => ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (a • k))
  map_add' f g := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hadd := hqmp.ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [(dilateLp_memLp ha (f + g)).coeFn_toLp,
      Lp.coeFn_add ((dilateLp_memLp ha f).toLp _) ((dilateLp_memLp ha g).toLp _),
      (dilateLp_memLp ha f).coeFn_toLp, (dilateLp_memLp ha g).coeFn_toLp, hadd]
      with k h1 h2 h3 h4 h5
    simp only [Function.comp_apply, Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, smul_add]
  map_smul' r f := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    have hsm := hqmp.ae_eq_comp (Lp.coeFn_smul r f)
    filter_upwards [(dilateLp_memLp ha (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((dilateLp_memLp ha f).toLp _),
      (dilateLp_memLp ha f).coeFn_toLp, hsm] with k h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4, smul_comm]
  norm_map' f := by
    change ‖(dilateLp_memLp ha f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, dilateLp_eLpNorm_eq ha f]

private lemma dilateLp_coeFn_ae {d : ℕ} {a : ℝ} (ha : 0 < a)
    (f : Lp (VecC d) 2 (volume : Measure (Vec d))) :
    (dilateLp ha f : Vec d → VecC d) =ᵐ[volume]
      fun k => ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f (a • k) :=
  (dilateLp_memLp ha f).coeFn_toLp

private lemma dilateLp_mem_transverse {d : ℕ} {a : ℝ} (ha : 0 < a)
    (f : TransversePhotonSpace d) :
    ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * (dilateLp ha f.toLp) k μ = 0 := by
  have hqmp : QuasiMeasurePreserving (fun k : Vec d => a • k) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha.ne'
  filter_upwards [dilateLp_coeFn_ae ha f.toLp, hqmp.ae f.ae_transverse] with k h1 h2
  rw [h1]
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsum : ∑ μ : Fin d, (k μ : ℂ) * f.toLp (a • k) μ = 0 := by
    have hfactor : (a : ℂ) * ∑ μ : Fin d, (k μ : ℂ) * f.toLp (a • k) μ = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun μ _ => ?_).trans h2
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    exact (mul_eq_zero.mp hfactor).resolve_left hne
  have hpull : ∑ μ : Fin d, (k μ : ℂ) * (((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f.toLp (a • k)) μ =
      ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∑ μ : Fin d, (k μ : ℂ) * f.toLp (a • k) μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [PiLp.smul_apply]; ring
  rw [hpull, hsum, mul_zero]

/-- Momentum dilation unitary `(D_a f)(k) = a^{d/2} f(a k)` on `TransversePhotonSpace d`. -/
def dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    TransversePhotonSpace d ≃ₗᵢ[ℂ] TransversePhotonSpace d where
  toFun f := TransversePhotonSpace.mk (dilateLp ha f.toLp) (dilateLp_mem_transverse ha f)
  invFun f :=
    TransversePhotonSpace.mk (dilateLp (inv_pos.mpr ha) f.toLp)
      (dilateLp_mem_transverse (inv_pos.mpr ha) f)
  map_add' f g := TransversePhotonSpace.ext (by
    simp only [TransversePhotonSpace.toLp_add, TransversePhotonSpace.toLp_mk, map_add])
  map_smul' c f := TransversePhotonSpace.ext (by
    simp only [RingHom.id_apply, TransversePhotonSpace.toLp_smul, TransversePhotonSpace.toLp_mk,
      map_smul])
  left_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_pos.mpr ha).ne'
    filter_upwards [dilateLp_coeFn_ae (inv_pos.mpr ha) (dilateLp ha f.toLp),
      hqmp.ae_eq_comp (dilateLp_coeFn_ae ha f.toLp)] with k h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2, smul_smul, smul_smul, mul_inv_cancel₀ ha.ne',
      one_smul, ← Complex.ofReal_mul, ← Real.mul_rpow (inv_pos.mpr ha).le ha.le,
      inv_mul_cancel₀ ha.ne', Real.one_rpow, Complex.ofReal_one, one_smul]
  right_inv f := by
    apply TransversePhotonSpace.ext_ae
    simp only [TransversePhotonSpace.toLp_mk]
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
    filter_upwards [dilateLp_coeFn_ae ha (dilateLp (inv_pos.mpr ha) f.toLp),
      hqmp.ae_eq_comp (dilateLp_coeFn_ae (inv_pos.mpr ha) f.toLp)] with k h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne',
      one_smul, ← Complex.ofReal_mul, ← Real.mul_rpow ha.le (inv_pos.mpr ha).le,
      mul_inv_cancel₀ ha.ne', Real.one_rpow, Complex.ofReal_one, one_smul]
  norm_map' f := (dilateLp ha).norm_map f.toLp

lemma dilateUnitary_coeFn_ae {d : ℕ} {a : ℝ} (ha : 0 < a) (f : TransversePhotonSpace d) :
    ((dilateUnitary ha f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => ((a ^ ((d : ℝ) / 2) : ℝ) : ℂ) • f.toLp (a • k) :=
  dilateLp_coeFn_ae ha f.toLp

lemma dilateUnitary_one (d : ℕ) :
    dilateUnitary (d := d) (a := 1) zero_lt_one = LinearIsometryEquiv.refl ℂ _ := by
  ext1 f
  apply TransversePhotonSpace.ext_ae
  filter_upwards [dilateUnitary_coeFn_ae zero_lt_one f] with k hk
  simp [hk]

lemma dilateUnitary_mul {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : TransversePhotonSpace d) :
    dilateUnitary (mul_pos ha hb) f = dilateUnitary ha (dilateUnitary hb f) := by
  apply TransversePhotonSpace.ext_ae
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) ha.ne'
  filter_upwards [dilateUnitary_coeFn_ae (mul_pos ha hb) f,
    dilateUnitary_coeFn_ae ha (dilateUnitary hb f),
    hqmp.ae_eq_comp (dilateUnitary_coeFn_ae hb f)] with k h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, smul_smul, smul_smul, mul_comm b a, ← Complex.ofReal_mul,
    ← Real.mul_rpow ha.le hb.le]

lemma dilateUnitary_symm {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (dilateUnitary (d := d) ha).symm = dilateUnitary (inv_pos.mpr ha) := by
  ext1 f
  rfl

end Symmetries

end PauliFierzUV.Foundations.Fock
