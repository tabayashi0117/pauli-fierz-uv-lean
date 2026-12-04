import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Fock.PhotonSpace
import PauliFierzUV.Foundations.Gaussian.FiniteSchrodinger
import PauliFierzUV.PaperII.PartII.FieldKernels

/-!
# Paper II, Part II: External Subspace, Leray Projection, and Surgery Operator Bounds

This file formalizes the concrete Hilbert-space and Fourier-analytic constructions of
Section 8 (`sec5_surgery`) and Appendix B (`appB_cited`) of Paper II (`arXiv:2610.34125`):

1. **Projection-intersection inequality (`set:box`)**:
   for any two closed subspaces `U, V` of a complex Hilbert space `H`, the orthogonal
   projections satisfy `0 ≤ P_{U ⊓ V} ≤ P_U P_V P_U ≤ 1`.
2. **Vector physics Fourier transform on `FieldL2C := L²(ℝ³; ℂ³)`**:
   unitary equivalence `vecPhysFourierₗᵢ : FieldL2C ≃ₗᵢ[ℂ] FieldL2C`, a.e. Fourier-integral
   representation on `L¹ ∩ L²`, inverse Fourier-integral representation on band-limited fields,
   and sharp finite-volume `L¹ ∩ L²` Fourier bound `‖(vecPhysFourierₗᵢ f) k‖² ≤ (2π)⁻³ vol(ℰ) ‖f‖²`.
3. **Setting 8.1 (`set:box`)**:
   transverse projections `transverseProjInf` (`Π_∞`) and `transverseProjBand` (`Π`),
   smooth radial band multiplier `smoothBandOp S` (`S`), spatial restriction `regionProj ℰ` (`1_ℰ`),
   exact identity `S Π_∞ = S Π`, Leray subspace `leraySubspace ℰ` (`L²_σ(ℰ)`), Leray projection
   `lerayProj ℰ` (`P_σ`), and external operator `externalOp S ℰ := S P_σ S` (`X`), with
   `0 ≤ X ≤ S Π 1_ℰ Π S ≤ 1`.
4. **Theorem 8.4(0) (`thm:gauge(0)`) & Lemma 8.2 (`lem:Xin`) infrared regularity**:
   for any eigenvector `v` of `X` with `X v = μ v` (`μ ≥ t₀ > 0`), `f := μ⁻¹ P_σ S v ∈ L²_σ(ℰ)`
   satisfies `v = S f`, `‖f‖² = μ⁻¹ ‖v‖²`, orthonormality of `{μ_m^{-1/2} P_σ S v_m}`, and the
   exact infrared `|k|⁻²` integrability bound `∫_{|k|≤π} ‖v̂(k)‖² |k|⁻² dk ≤ (2π t₀)⁻¹ vol(ℰ) ‖v‖²`
   (i.e. `4π² t₀⁻¹ vol(ℰ) ‖v‖²` in unnormalized Fourier convention).
5. **Lemma 8.3 (`lem:trace`), first claim (`dim W_ext ≤ (π / (3 t₀)) vol(ℰ)`)**:
   for every finite orthonormal system `{v_m}_{m < M}` with `⟪v_m, X v_m⟫ ≥ t₀ > 0`,
   `M ≤ (π / (3 t₀)) vol(ℰ)`.
6. **Lemma 8.1 (`lem:607N`), full operator norm bound (`‖T_ℰ φ‖² ≤ N_ℰ ‖φ‖²`)**:
   exact 3D radial Fourier identity `(2π)⁻³ ∫_{|k|≤π} S(‖k‖)² ‖k‖⁻¹ e^{i⟪k,z⟫} dk = κ_S(‖z‖)`
   and Schur-test operator bound
   `∫_{|k|≤π} S(‖k‖)² ‖k‖⁻¹ ‖Π(k) (vecPhysFourierₗᵢ φ)(k)‖² dk ≤ (2 (1 + V_S) / π) D ‖φ‖²`
   for all `φ ∈ L²(ℰ; ℂ³)` with `diam(ℰ) ≤ D`.
7. **Lemma 8.2 (`lem:Xin`) & Theorem 8.4(i) Step 2**:
   direct form lower bounds `X_in ≥ -E_0` and `Y_0 ≥ E_box - E_0 - c^{(r)}` via
   `Foundations.Gaussian.factor_form_lower_bound`.
8. **Lemma 8.6(iii) (`lem:hardy(iii)`) scalar core inequality**:
   `√(1 - x) ≥ 1 - x/2 - x²/2` on `[0, 1]` and harmonic-oscillator kinetic localization
   for commuting spectral/eigenmode data.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### 1. Projection-Intersection Inequality (`P_{U ⊓ V} ≤ P_U P_V P_U`, Setting 8.1) -/

/-- Orthogonal projection onto a closed complex subspace viewed as a bounded operator on `H`. -/
def projCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Submodule ℂ H) [CompleteSpace U] : H →L[ℂ] H :=
  U.subtypeL.comp U.orthogonalProjectionOnto

lemma projCLM_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Submodule ℂ H) [CompleteSpace U] (x : H) : projCLM U x ∈ U :=
  (U.orthogonalProjectionOnto x).2

lemma projCLM_sub_mem_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [CompleteSpace U] (x : H) :
    x - projCLM U x ∈ Uᗮ :=
  Submodule.sub_starProjection_mem_orthogonal x

lemma projCLM_eq_of_mem_of_sub_mem_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : Submodule ℂ H} [CompleteSpace U]
    {x u : H} (hu : u ∈ U) (hsub : x - u ∈ Uᗮ) :
    projCLM U x = u := by
  have hdiff : projCLM U x - u ∈ U := U.sub_mem (projCLM_mem U x) hu
  have horth : projCLM U x - u ∈ Uᗮ := by
    have heq : projCLM U x - u = (x - u) - (x - projCLM U x) := by abel
    rw [heq]
    exact Uᗮ.sub_mem hsub (projCLM_sub_mem_orthogonal U x)
  have h0 : ⟪projCLM U x - u, projCLM U x - u⟫_ℂ = 0 := horth _ hdiff
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

lemma projCLM_eq_self_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : Submodule ℂ H} [CompleteSpace U] {x : H} (hx : x ∈ U) :
    projCLM U x = x := by
  dsimp only [projCLM, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)

lemma projCLM_idempotent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [CompleteSpace U] (x : H) :
    projCLM U (projCLM U x) = projCLM U x :=
  projCLM_eq_self_of_mem (projCLM_mem U x)

lemma projCLM_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [CompleteSpace U] (x : H) :
    ⟪x, projCLM U x⟫_ℂ = ((‖projCLM U x‖ ^ 2 : ℝ) : ℂ) := by
  have hsub : x - projCLM U x ∈ Uᗮ := projCLM_sub_mem_orthogonal U x
  have horth : ⟪x - projCLM U x, projCLM U x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hsub (projCLM U x) (projCLM_mem U x), map_zero]
  rw [inner_sub_left] at horth
  have heq : ⟪x, projCLM U x⟫_ℂ = ⟪projCLM U x, projCLM U x⟫_ℂ := sub_eq_zero.1 horth
  rw [heq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  norm_cast

lemma projCLM_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [CompleteSpace U] (x y : H) :
    ⟪projCLM U x, y⟫_ℂ = ⟪x, projCLM U y⟫_ℂ := by
  have h1 : ⟪projCLM U x, y - projCLM U y⟫_ℂ = 0 :=
    (projCLM_sub_mem_orthogonal U y) (projCLM U x) (projCLM_mem U x)
  have h2 : ⟪x - projCLM U x, projCLM U y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (projCLM_sub_mem_orthogonal U x) (projCLM U y)
      (projCLM_mem U y), map_zero]
  rw [inner_sub_right] at h1
  rw [inner_sub_left] at h2
  have e1 := sub_eq_zero.1 h1
  have e2 := sub_eq_zero.1 h2
  exact e1.trans e2.symm

lemma projCLM_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [CompleteSpace U] (x : H) :
    ‖projCLM U x‖ ≤ ‖x‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le U x

lemma projCLM_mono_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U V : Submodule ℂ H} [CompleteSpace U] [CompleteSpace V]
    (hUV : U ≤ V) (x : H) :
    ‖projCLM U x‖ ≤ ‖projCLM V x‖ := by
  have hmem : projCLM U x ∈ V := hUV (projCLM_mem U x)
  have hsub : x - projCLM V x ∈ Vᗮ := projCLM_sub_mem_orthogonal V x
  have hperp : ⟪projCLM U x, projCLM V x - projCLM U x⟫_ℂ = 0 := by
    have h1 : projCLM V x - projCLM U x = (x - projCLM U x) - (x - projCLM V x) := by abel
    rw [h1, inner_sub_right,
      (projCLM_sub_mem_orthogonal U x) (projCLM U x) (projCLM_mem U x),
      hsub (projCLM U x) hmem, sub_self]
  have hpyth : ‖projCLM V x‖ ^ 2 = ‖projCLM U x‖ ^ 2 + ‖projCLM V x - projCLM U x‖ ^ 2 := by
    have hsplit : projCLM V x = projCLM U x + (projCLM V x - projCLM U x) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq (𝕜 := ℂ), hperp]
    simp
  nlinarith [sq_nonneg ‖projCLM V x - projCLM U x‖, norm_nonneg (projCLM U x),
    norm_nonneg (projCLM V x)]

/-- **Paper II, Setting 8.1 (`set:box`), projection-intersection inequality**:
for any two closed subspaces `U, V ⊆ H`, the orthogonal projection `P_{U ⊓ V}` satisfies
`0 ≤ ⟪x, P_{U ⊓ V} x⟫.re = ‖P_{U ⊓ V} x‖² ≤ ‖P_V (P_U x)‖² = ⟪x, P_U P_V P_U x⟫.re ≤ ‖x‖²`. -/
theorem proj_inf_le_sandwich {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U V : Submodule ℂ H) [CompleteSpace U] [CompleteSpace V]
    [CompleteSpace (U ⊓ V : Submodule ℂ H)] (x : H) :
    0 ≤ (⟪x, projCLM (U ⊓ V) x⟫_ℂ).re ∧
    (⟪x, projCLM (U ⊓ V) x⟫_ℂ).re ≤ (⟪x, projCLM U (projCLM V (projCLM U x))⟫_ℂ).re ∧
    (⟪x, projCLM U (projCLM V (projCLM U x))⟫_ℂ).re = ‖projCLM V (projCLM U x)‖ ^ 2 ∧
    ‖projCLM V (projCLM U x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hPUV_eq : projCLM (U ⊓ V) (projCLM U x) = projCLM (U ⊓ V) x := by
    have hdiff : x - projCLM U x ∈ Uᗮ := projCLM_sub_mem_orthogonal U x
    have horth : x - projCLM U x ∈ (U ⊓ V : Submodule ℂ H)ᗮ := fun y hy => hdiff y hy.1
    have hzero : projCLM (U ⊓ V) (x - projCLM U x) = 0 := by
      have hin : ⟪projCLM (U ⊓ V) (x - projCLM U x), projCLM (U ⊓ V) (x - projCLM U x)⟫_ℂ = 0 := by
        rw [← projCLM_symmetric, projCLM_idempotent]
        exact horth (projCLM (U ⊓ V) (x - projCLM U x)) (projCLM_mem (U ⊓ V) _)
      exact inner_self_eq_zero.1 hin
    rw [map_sub] at hzero
    exact (sub_eq_zero.1 hzero).symm
  have hLHS : (⟪x, projCLM (U ⊓ V) x⟫_ℂ).re = ‖projCLM (U ⊓ V) x‖ ^ 2 := by
    rw [projCLM_inner_self, Complex.ofReal_re]
  have hRHS : (⟪x, projCLM U (projCLM V (projCLM U x))⟫_ℂ).re = ‖projCLM V (projCLM U x)‖ ^ 2 := by
    rw [← projCLM_symmetric U x _, projCLM_inner_self V (projCLM U x), Complex.ofReal_re]
  have hmono : ‖projCLM (U ⊓ V) x‖ ≤ ‖projCLM V (projCLM U x)‖ := by
    rw [← hPUV_eq]
    exact projCLM_mono_norm inf_le_right (projCLM U x)
  refine ⟨by rw [hLHS]; positivity, ?_, hRHS, ?_⟩
  · rw [hLHS, hRHS]
    exact pow_le_pow_left₀ (norm_nonneg _) hmono 2
  · have hle : ‖projCLM V (projCLM U x)‖ ≤ ‖x‖ :=
      (projCLM_norm_le V _).trans (projCLM_norm_le U x)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-! ### 2. Complex Vector Field Space `L²(ℝ³; ℂ³)` and Unitary Physics Fourier Transform -/

/-- Complex vector-field Hilbert space `L²(ℝ³; ℂ³)`. -/
abbrev FieldL2C := Lp Vec3C 2 (volume : Measure Vec3)

/-- Extract the `i`-th scalar component `L²(ℝ³; ℂ³) →L[ℂ] L²(ℝ³; ℂ)`. -/
def fieldCompLp (i : Fin 3) : FieldL2C →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 volume

lemma fieldCompLp_coeFn_ae (i : Fin 3) (f : FieldL2C) :
    (fieldCompLp i f : Vec3 → ℂ) =ᵐ[volume] fun x => f x i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLp f

private lemma rpow_neg_three_halves_sq : ((2 * π) ^ (-(3 : ℝ) / 2)) ^ 2 = ((2 * π) ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.two_pi_pos.le]
  have hexp : (-(3 : ℝ) / 2) * (2 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast]

private lemma memLp_indicator_one_two {s : Set Vec3} (hs : MeasurableSet s)
    (hs_fin : volume s < ⊤) :
    MemLp (s.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
  have hmeas : AEStronglyMeasurable (s.indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
    aestronglyMeasurable_const.indicator hs
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have heq : (fun x : Vec3 => ‖s.indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
      s.indicator (fun _ : Vec3 => (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [heq, integrable_indicator_iff hs]
  exact integrableOn_const hs_fin.ne

private lemma ofFieldComp_memLp (g : Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => (g i : Vec3 → ℂ) x))
      2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => (g i : Vec3 → ℂ) x)) volume := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp_aestronglyMeasurable ?_
    exact (aemeasurable_pi_iff.2 fun i => (Lp.memLp (g i)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hsum : (fun x : Vec3 =>
      ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => (g i : Vec3 → ℂ) x)‖ ^ 2) =
      fun x => ∑ i : Fin 3, ‖(g i : Vec3 → ℂ) x‖ ^ 2 := by
    ext x; exact norm_sq_vecC _
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ => (Lp.memLp (g i)).norm.integrable_sq

/-- Assemble 3 scalar `L²(ℝ³; ℂ)` components into a `FieldL2C` vector field. -/
def ofFieldCompLp (g : Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) : FieldL2C :=
  (ofFieldComp_memLp g).toLp _

lemma ofFieldCompLp_coeFn_ae (g : Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) :
    (ofFieldCompLp g : Vec3 → Vec3C) =ᵐ[volume]
      fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun i => (g i : Vec3 → ℂ) x) :=
  (ofFieldComp_memLp g).coeFn_toLp

lemma fieldCompLp_ofFieldCompLp (g : Fin 3 → Lp ℂ 2 (volume : Measure Vec3)) (i : Fin 3) :
    fieldCompLp i (ofFieldCompLp g) = g i := by
  apply Lp.ext
  filter_upwards [fieldCompLp_coeFn_ae i (ofFieldCompLp g), ofFieldCompLp_coeFn_ae g] with x h1 h2
  rw [h1, h2]
  rfl

lemma ofFieldCompLp_fieldCompLp (f : FieldL2C) :
    ofFieldCompLp (fun i => fieldCompLp i f) = f := by
  apply Lp.ext
  have hall : ∀ᵐ x : Vec3, ∀ i : Fin 3, (fieldCompLp i f : Vec3 → ℂ) x = f x i :=
    ae_all_iff.2 fun i => fieldCompLp_coeFn_ae i f
  filter_upwards [ofFieldCompLp_coeFn_ae (fun i => fieldCompLp i f), hall] with x h1 h2
  rw [h1]
  ext i
  exact h2 i

lemma norm_sq_fieldL2C_eq_sum_comp (f : FieldL2C) :
    ‖f‖ ^ 2 = ∑ i : Fin 3, ‖fieldCompLp i f‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = ∫ x : Vec3, ‖f x‖ ^ 2 := by
    have hin : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    have hL2 : ⟪f, f⟫_ℂ = ((∫ x : Vec3, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hae : (fun x : Vec3 => ⟪f x, f x⟫_ℂ) =ᵐ[volume] fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
        ae_of_all _ fun x => by dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [integral_congr_ae hae]
      exact integral_ofReal
    exact Complex.ofReal_injective (hin.trans hL2)
  have hcomp : ∀ i : Fin 3, ‖fieldCompLp i f‖ ^ 2 = ∫ x : Vec3, ‖f x i‖ ^ 2 := fun i => by
    have hin : ((‖fieldCompLp i f‖ ^ 2 : ℝ) : ℂ) = ⟪fieldCompLp i f, fieldCompLp i f⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fieldCompLp i f)).symm
    have hL2 : ⟪fieldCompLp i f, fieldCompLp i f⟫_ℂ = ((∫ x : Vec3, ‖f x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hae : (fun x : Vec3 => ⟪(fieldCompLp i f : Vec3 → ℂ) x, (fieldCompLp i f : Vec3 → ℂ) x⟫_ℂ)
          =ᵐ[volume] fun x => ((‖f x i‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [fieldCompLp_coeFn_ae i f] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [integral_congr_ae hae]
      exact integral_ofReal
    exact Complex.ofReal_injective (hin.trans hL2)
  simp_rw [hcomp]
  rw [h1, ← integral_finsetSum Finset.univ fun i _ =>
    ((Lp.memLp (fieldCompLp i f)).norm.integrable_sq).congr (by
      filter_upwards [fieldCompLp_coeFn_ae i f] with x hx; rw [hx])]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_vecC (f x))

/-- Unitary componentwise physics-convention Fourier transform on `FieldL2C = L²(ℝ³; ℂ³)`. -/
def vecPhysFourierₗᵢ : FieldL2C ≃ₗᵢ[ℂ] FieldL2C :=
  { toLinearEquiv :=
      { toFun := fun f => ofFieldCompLp (fun i => physFourierₗᵢ 3 (fieldCompLp i f))
        invFun := fun g => ofFieldCompLp (fun i => (physFourierₗᵢ 3).symm (fieldCompLp i g))
        map_add' := fun f₁ f₂ => by
          apply Lp.ext
          have hall : ∀ᵐ k : Vec3, ∀ i : Fin 3,
              (physFourierₗᵢ 3 (fieldCompLp i (f₁ + f₂)) : Vec3 → ℂ) k =
              (physFourierₗᵢ 3 (fieldCompLp i f₁) : Vec3 → ℂ) k +
              (physFourierₗᵢ 3 (fieldCompLp i f₂) : Vec3 → ℂ) k := by
            refine ae_all_iff.2 fun i => ?_
            rw [map_add, map_add]
            filter_upwards [Lp.coeFn_add (physFourierₗᵢ 3 (fieldCompLp i f₁))
              (physFourierₗᵢ 3 (fieldCompLp i f₂))] with k hk
            exact hk
          filter_upwards [
            ofFieldCompLp_coeFn_ae (fun i => physFourierₗᵢ 3 (fieldCompLp i (f₁ + f₂))),
            ofFieldCompLp_coeFn_ae (fun i => physFourierₗᵢ 3 (fieldCompLp i f₁)),
            ofFieldCompLp_coeFn_ae (fun i => physFourierₗᵢ 3 (fieldCompLp i f₂)),
            Lp.coeFn_add (ofFieldCompLp fun i => physFourierₗᵢ 3 (fieldCompLp i f₁))
              (ofFieldCompLp fun i => physFourierₗᵢ 3 (fieldCompLp i f₂)),
            hall] with k h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3]
          ext i; exact h5 i
        map_smul' := fun c f => by
          apply Lp.ext
          have hall : ∀ᵐ k : Vec3, ∀ i : Fin 3,
              (physFourierₗᵢ 3 (fieldCompLp i (c • f)) : Vec3 → ℂ) k =
              c • (physFourierₗᵢ 3 (fieldCompLp i f) : Vec3 → ℂ) k := by
            refine ae_all_iff.2 fun i => ?_
            rw [map_smul, map_smul]
            filter_upwards [Lp.coeFn_smul c (physFourierₗᵢ 3 (fieldCompLp i f))] with k hk
            exact hk
          filter_upwards [
            ofFieldCompLp_coeFn_ae (fun i => physFourierₗᵢ 3 (fieldCompLp i (c • f))),
            ofFieldCompLp_coeFn_ae (fun i => physFourierₗᵢ 3 (fieldCompLp i f)),
            Lp.coeFn_smul c (ofFieldCompLp fun i => physFourierₗᵢ 3 (fieldCompLp i f)),
            hall] with k h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h3, Pi.smul_apply, h2]
          ext i; exact h4 i
        left_inv := fun f => by
          have hcomp : (fun i => (physFourierₗᵢ 3).symm
              (fieldCompLp i (ofFieldCompLp fun j => physFourierₗᵢ 3 (fieldCompLp j f)))) =
              fun i => fieldCompLp i f := by
            ext i : 1
            rw [fieldCompLp_ofFieldCompLp, (physFourierₗᵢ 3).symm_apply_apply]
          dsimp only
          rw [hcomp, ofFieldCompLp_fieldCompLp]
        right_inv := fun g => by
          have hcomp : (fun i => physFourierₗᵢ 3
              (fieldCompLp i (ofFieldCompLp fun j => (physFourierₗᵢ 3).symm (fieldCompLp j g)))) =
              fun i => fieldCompLp i g := by
            ext i : 1
            rw [fieldCompLp_ofFieldCompLp, (physFourierₗᵢ 3).apply_symm_apply]
          dsimp only
          rw [hcomp, ofFieldCompLp_fieldCompLp] }
    norm_map' := fun f => by
      change ‖ofFieldCompLp (fun i => physFourierₗᵢ 3 (fieldCompLp i f))‖ = ‖f‖
      have hsq : ‖ofFieldCompLp (fun i => physFourierₗᵢ 3 (fieldCompLp i f))‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [norm_sq_fieldL2C_eq_sum_comp, norm_sq_fieldL2C_eq_sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fieldCompLp_ofFieldCompLp, norm_physFourierₗᵢ]
      nlinarith [norm_nonneg (ofFieldCompLp (fun i => physFourierₗᵢ 3 (fieldCompLp i f))),
        norm_nonneg f] }

lemma vecPhysFourierₗᵢ_comp_ae (f : FieldL2C) (i : Fin 3) :
    (fun k : Vec3 => (vecPhysFourierₗᵢ f) k i) =ᵐ[volume]
      (physFourierₗᵢ 3 (fieldCompLp i f) : Vec3 → ℂ) := by
  filter_upwards [ofFieldCompLp_coeFn_ae (fun j => physFourierₗᵢ 3 (fieldCompLp j f))] with k hk
  change (ofFieldCompLp (fun j => physFourierₗᵢ 3 (fieldCompLp j f)) : Vec3 → Vec3C) k i = _
  rw [hk]; rfl

/-- On `L¹ ∩ L²`, each component of `vecPhysFourierₗᵢ f` equals a.e.
`(2π)^{-3/2} physFourierInt (fun x => f x i)`. -/
theorem vecPhysFourierₗᵢ_eq_physFourierInt_ae {f : FieldL2C}
    (hf1 : Integrable (fun x : Vec3 => f x) volume) (i : Fin 3) :
    (fun k : Vec3 => (vecPhysFourierₗᵢ f) k i) =ᵐ[volume]
      fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (fun x => f x i) k) := by
  have hcomp_int : Integrable (fun x : Vec3 => f x i) volume :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).integrable_comp hf1
  have hcomp_mem : MemLp (fun x : Vec3 => f x i) 2 volume :=
    (Lp.memLp (fieldCompLp i f)).ae_eq (fieldCompLp_coeFn_ae i f)
  have htoLp : hcomp_mem.toLp (fun x : Vec3 => f x i) = fieldCompLp i f := by
    apply Lp.ext
    filter_upwards [hcomp_mem.coeFn_toLp, fieldCompLp_coeFn_ae i f] with x h1 h2
    exact h1.trans h2.symm
  have hpf := physFourierₗᵢ_eq_physFourierInt_ae hcomp_int hcomp_mem
  rw [htoLp] at hpf
  filter_upwards [vecPhysFourierₗᵢ_comp_ae f i, hpf] with k h1 h2
  rw [h1, h2]
  norm_num

/-- Inverse physics-convention Fourier transform on `L¹ ∩ L²` scalar functions:
`((physFourierₗᵢ d).symm g) y =ᵐ[volume] (2π)^{-d/2} ∫ k, exp(i ⟪k, y⟫) g(k) dk`. -/
theorem physFourierₗᵢ_symm_eq_ae {d : ℕ} {g : Lp ℂ 2 (volume : Measure (Vec d))}
    (hg1 : Integrable (fun k : Vec d => (g : Vec d → ℂ) k) volume) :
    (((physFourierₗᵢ d).symm g : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun y => ((((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ k : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (g : Vec d → ℂ) k) := by
  let F : Vec d → ℂ := ((physFourierₗᵢ d).symm g : Vec d → ℂ)
  let G : Vec d → ℂ := fun y => ((((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∫ k : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (g : Vec d → ℂ) k)
  have hF_loc : LocallyIntegrable F volume := (Lp.memLp ((physFourierₗᵢ d).symm g)).locallyIntegrable one_le_two
  have hG_cont : Continuous G := by
    have hrew : G = fun y => ((((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        physFourierInt (fun k => (g : Vec d → ℂ) k) (-y)) := by
      ext y; dsimp only [G]; unfold physFourierInt
      congr 1; refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      rw [inner_neg_left, real_inner_comm k y]; push_cast; ring_nf
    rw [hrew]
    exact continuous_const.mul ((continuous_physFourierInt hg1).comp continuous_neg)
  have hG_loc : LocallyIntegrable G volume := hG_cont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hF_loc hG_loc fun φ hφ hc => ?_
  let φC : Vec d → ℂ := fun y => (φ y : ℂ)
  have hφC_int : Integrable φC volume :=
    (Complex.continuous_ofReal.comp hφ.continuous).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hφC_mem : MemLp φC 2 volume :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hL : ∫ y : Vec d, φ y • F y = ⟪hφC_mem.toLp φC, (physFourierₗᵢ d).symm g⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφC_mem.coeFn_toLp] with y hy
    rw [RCLike.inner_apply, hy]
    simp only [φC, F, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have hadj : ⟪hφC_mem.toLp φC, (physFourierₗᵢ d).symm g⟫_ℂ =
      ⟪physFourierₗᵢ d (hφC_mem.toLp φC), g⟫_ℂ := by
    have h := (physFourierₗᵢ d).inner_map_map (hφC_mem.toLp φC) ((physFourierₗᵢ d).symm g)
    rw [(physFourierₗᵢ d).apply_symm_apply] at h
    exact h.symm
  have hR : ⟪physFourierₗᵢ d (hφC_mem.toLp φC), g⟫_ℂ = ∫ y : Vec d, φ y • G y := by
    rw [L2.inner_def]
    have hae := physFourierₗᵢ_eq_physFourierInt_ae hφC_int hφC_mem
    have h1 : ∫ k : Vec d, ⟪(physFourierₗᵢ d (hφC_mem.toLp φC) : Vec d → ℂ) k, (g : Vec d → ℂ) k⟫_ℂ =
        ((((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          ∫ k : Vec d, (∫ y : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (φ y : ℂ)) *
            (g : Vec d → ℂ) k) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with k hk
      rw [hk, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hconj_pf : (starRingEnd ℂ) (physFourierInt φC k) =
          ∫ y : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (φ y : ℂ) := by
        unfold physFourierInt
        rw [← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]
        simp
      rw [hconj_pf]
      ring
    rw [h1]
    have hprod_int : Integrable (fun p : Vec d × Vec d =>
        Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * (φ p.2 : ℂ) * (g : Vec d → ℂ) p.1)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
          Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * (φ p.2 : ℂ) * (g : Vec d → ℂ) p.1)
          (volume.prod volume) := by
        have hm1 : Continuous (fun p : Vec d × Vec d =>
            Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * (φ p.2 : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))).mul
            (Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_snd))
        exact hm1.aestronglyMeasurable.mul hg1.aestronglyMeasurable.comp_fst
      have hdom : Integrable (fun p : Vec d × Vec d => ‖(g : Vec d → ℂ) p.1‖ * ‖φC p.2‖)
          (volume.prod volume) := hg1.norm.mul_prod hφC_int.norm
      refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, mul_comm]
    have hfub : ∫ k : Vec d,
          (∫ y : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (φ y : ℂ)) * (g : Vec d → ℂ) k =
        ∫ y : Vec d, (φ y : ℂ) *
          ∫ k : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (g : Vec d → ℂ) k := by
      have hL2 : (fun k : Vec d =>
          (∫ y : Vec d, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (φ y : ℂ)) * (g : Vec d → ℂ) k) =
          fun k => ∫ y : Vec d,
            Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (φ y : ℂ) * (g : Vec d → ℂ) k := by
        ext k; rw [integral_mul_const]
      rw [hL2, integral_integral_swap hprod_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => by ring)
    rw [hfub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [G]
    rw [Complex.real_smul]
    ring
  rw [hL, hadj, hR]

/-- **Sharp finite-volume `L¹ ∩ L²` Fourier bound** (`sec5_surgery` proof of `lem:Xin`):
if `f ∈ FieldL2C` vanishes a.e. outside a measurable set `ℰ` of finite volume, then
`f ∈ L¹` and `‖(vecPhysFourierₗᵢ f) k‖² ≤ (2π)⁻³ vol(ℰ) ‖f‖²` for a.e. `k`. -/
theorem norm_sq_vecPhysFourierₗᵢ_le_of_support {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    (hℰ_fin : volume ℰ < ⊤) {f : FieldL2C}
    (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → f x = 0) :
    Integrable (fun x : Vec3 => f x) volume ∧
    ∀ᵐ k : Vec3, ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 ≤
      ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖f‖ ^ 2 := by
  have h1_mem : MemLp (ℰ.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
    memLp_indicator_one_two hℰ hℰ_fin
  have hf_int : Integrable (fun x : Vec3 => f x) volume := by
    have hprod := h1_mem.integrable_mul (Lp.memLp f).norm
    refine hprod.mono' (Lp.memLp f).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    by_cases hmem : x ∈ ℰ
    · simp [Set.indicator_of_mem hmem]
    · simp [hx hmem, Set.indicator_of_notMem hmem]
  refine ⟨hf_int, ?_⟩
  have hae : ∀ᵐ k : Vec3, ∀ i : Fin 3,
      (vecPhysFourierₗᵢ f) k i =
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (fun x => f x i) k) :=
    ae_all_iff.2 fun i => vecPhysFourierₗᵢ_eq_physFourierInt_ae hf_int i
  filter_upwards [hae] with k hk
  rw [norm_sq_vecC]
  have hcomp_bd : ∀ i : Fin 3,
      ‖(vecPhysFourierₗᵢ f) k i‖ ^ 2 ≤
        ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖fieldCompLp i f‖ ^ 2 := fun i => by
    rw [hk i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
      mul_pow, rpow_neg_three_halves_sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Cauchy–Schwarz on `ℰ`: `‖physFourierInt (f_i) k‖² ≤ vol(ℰ) ‖f_i‖₂²`.
    have hint_norm : ‖physFourierInt (fun x => f x i) k‖ ≤ ∫ x in ℰ, ‖f x i‖ := by
      have h1 := norm_physFourierInt_le (fun x => f x i) k
      have hind : (fun x : Vec3 => ‖f x i‖) =ᵐ[volume] ℰ.indicator (fun x => ‖f x i‖) := by
        filter_upwards [hsupp] with x hx
        by_cases hm : x ∈ ℰ
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hx hm]; simp
      rw [integral_congr_ae hind, integral_indicator hℰ] at h1
      exact h1
    have : IsFiniteMeasure (volume.restrict ℰ) := ⟨by rw [Measure.restrict_apply_univ]; exact hℰ_fin⟩
    have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have h1_rest : MemLp (fun _ : Vec3 => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict ℰ) := by
      rw [h2_eq]; exact memLp_const (1 : ℝ)
    have hcomp_mem : MemLp (fun x : Vec3 => ‖f x i‖) (ENNReal.ofReal 2) (volume.restrict ℰ) := by
      rw [h2_eq]
      exact ((Lp.memLp (fieldCompLp i f)).ae_eq (fieldCompLp_coeFn_ae i f)).norm.restrict ℰ
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (ae_of_all _ fun _ => zero_le_one)
      (ae_of_all _ fun x => norm_nonneg (f x i))
      h1_rest hcomp_mem
    have h1_int : (∫ _x in ℰ, (1 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = Real.sqrt (volume ℰ).toReal := by
      simp only [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        ← Real.sqrt_eq_rpow]
    have h2_int : (∫ x in ℰ, ‖f x i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ‖fieldCompLp i f‖ := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      have hsq_eq : ‖fieldCompLp i f‖ ^ 2 = ∫ x : Vec3, ‖f x i‖ ^ 2 := by
        have hin : ((‖fieldCompLp i f‖ ^ 2 : ℝ) : ℂ) = ⟪fieldCompLp i f, fieldCompLp i f⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fieldCompLp i f)).symm
        have hL2 : ⟪fieldCompLp i f, fieldCompLp i f⟫_ℂ = ((∫ x : Vec3, ‖f x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [L2.inner_def]
          have hae_i : (fun x : Vec3 => ⟪(fieldCompLp i f : Vec3 → ℂ) x, (fieldCompLp i f : Vec3 → ℂ) x⟫_ℂ)
              =ᵐ[volume] fun x => ((‖f x i‖ ^ 2 : ℝ) : ℂ) := by
            filter_upwards [fieldCompLp_coeFn_ae i f] with x hx
            rw [hx, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
          rw [integral_congr_ae hae_i]; exact integral_ofReal
        exact Complex.ofReal_injective (hin.trans hL2)
      rw [hsq_eq]
      have hr2 : (fun x : Vec3 => ‖f x i‖ ^ (2 : ℝ)) = fun x => ‖f x i‖ ^ 2 := by
        ext x; exact Real.rpow_two _
      rw [hr2]
      exact setIntegral_le_integral
        (((Lp.memLp (fieldCompLp i f)).ae_eq (fieldCompLp_coeFn_ae i f)).norm.integrable_sq)
        (ae_of_all _ fun _ => sq_nonneg _)
    have hcomb : ‖physFourierInt (fun x => f x i) k‖ ≤
        Real.sqrt (volume ℰ).toReal * ‖fieldCompLp i f‖ := by
      calc ‖physFourierInt (fun x => f x i) k‖
          ≤ ∫ x in ℰ, ‖f x i‖ := hint_norm
        _ = ∫ x in ℰ, (1 : ℝ) * ‖f x i‖ := by simp
        _ ≤ (∫ _x in ℰ, (1 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
              (∫ x in ℰ, ‖f x i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hcs
        _ ≤ Real.sqrt (volume ℰ).toReal * ‖fieldCompLp i f‖ := by
              rw [h1_int]
              exact mul_le_mul_of_nonneg_left h2_int (Real.sqrt_nonneg _)
    calc ‖physFourierInt (fun x => f x i) k‖ ^ 2
        ≤ (Real.sqrt (volume ℰ).toReal * ‖fieldCompLp i f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcomb 2
      _ = (volume ℰ).toReal * ‖fieldCompLp i f‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  calc
    ∑ i : Fin 3, ‖(vecPhysFourierₗᵢ f) k i‖ ^ 2
        ≤ ∑ i : Fin 3, ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖fieldCompLp i f‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hcomp_bd i
    _ = ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ∑ i : Fin 3, ‖fieldCompLp i f‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖f‖ ^ 2 := by
          rw [norm_sq_fieldL2C_eq_sum_comp]

/-! ### 3. Setting 8.1 (`set:box`): Fourier Multipliers `Π_∞`, `Π`, `S`, Leray Projection `P_σ`, and `X = S P_σ S` -/

/-- Pointwise transverse projection `k ↦ transverseProjC k (g k)` on `FieldL2C` (momentum space). -/
private lemma transverseMul_memLp (g : FieldL2C) :
    MemLp (fun k : Vec3 => transverseProjC k (g k)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => transverseProjC k (g k)) volume :=
    (measurable_transverseProjC 3).comp_aemeasurable
      (measurable_id.aemeasurable.prodMk (Lp.memLp g).aestronglyMeasurable.aemeasurable)
      |>.aestronglyMeasurable
  exact (Lp.memLp g).norm.mono' hmeas (ae_of_all _ fun k => norm_transverseProjC_le k (g k))

/-- Momentum-space transverse projection `Π̂_∞ : FieldL2C →L[ℂ] FieldL2C`. -/
def momTransverseProjInf : FieldL2C →L[ℂ] FieldL2C :=
  LinearMap.mkContinuous
    { toFun := fun g => (transverseMul_memLp g).toLp (fun k => transverseProjC k (g k))
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(transverseMul_memLp (g₁ + g₂)).coeFn_toLp,
          (transverseMul_memLp g₁).coeFn_toLp, (transverseMul_memLp g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((transverseMul_memLp g₁).toLp (fun k => transverseProjC k (g₁ k)))
            ((transverseMul_memLp g₂).toLp (fun k => transverseProjC k (g₂ k)))]
          with k h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, transverseProjC_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(transverseMul_memLp (c • g)).coeFn_toLp,
          (transverseMul_memLp g).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((transverseMul_memLp g).toLp (fun k => transverseProjC k (g k)))]
          with k h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, transverseProjC_smul, h4, Pi.smul_apply, h2] }
    1 (fun g => by
      change ‖(transverseMul_memLp g).toLp (fun k => transverseProjC k (g k))‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      rw [eLpNorm_congr_ae (transverseMul_memLp g).coeFn_toLp]
      exact eLpNorm_mono (transverseMul_memLp g).aestronglyMeasurable
        fun k => norm_transverseProjC_le k (g k))

lemma momTransverseProjInf_coeFn_ae (g : FieldL2C) :
    (momTransverseProjInf g : Vec3 → Vec3C) =ᵐ[volume] fun k => transverseProjC k (g k) :=
  (transverseMul_memLp g).coeFn_toLp

lemma momTransverseProjInf_idempotent (g : FieldL2C) :
    momTransverseProjInf (momTransverseProjInf g) = momTransverseProjInf g := by
  apply Lp.ext
  filter_upwards [momTransverseProjInf_coeFn_ae (momTransverseProjInf g),
    momTransverseProjInf_coeFn_ae g] with k h1 h2
  rw [h1, h2]
  by_cases hk : k = 0
  · simp [hk]
  · exact transverseProjC_eq_self_of_ortho hk (transverseProjC_ortho k (g k))

lemma inner_transverseProjC_symm (k : Vec3) (u v : Vec3C) :
    ⟪transverseProjC k u, v⟫_ℂ = ⟪u, transverseProjC k v⟫_ℂ := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [transverseProjC, hk, ↓reduceIte, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, map_div₀, Complex.conj_ofReal]
    rw [← inner_conj_symm (vecToComplex 3 k) u, starRingEnd_self_apply]
    ring

lemma momTransverseProjInf_symmetric (f g : FieldL2C) :
    ⟪momTransverseProjInf f, g⟫_ℂ = ⟪f, momTransverseProjInf g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [momTransverseProjInf_coeFn_ae f, momTransverseProjInf_coeFn_ae g] with k hf hg
  rw [hf, hg, inner_transverseProjC_symm]

/-- Position-space transverse projection without band cutoff: `Π_∞ = 𝓕⁻¹ Π̂_∞ 𝓕`. -/
def transverseProjInf : FieldL2C →L[ℂ] FieldL2C :=
  vecPhysFourierₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    (momTransverseProjInf.comp vecPhysFourierₗᵢ.toLinearIsometry.toContinuousLinearMap)

lemma transverseProjInf_idempotent (f : FieldL2C) :
    transverseProjInf (transverseProjInf f) = transverseProjInf f := by
  simp only [transverseProjInf, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
    momTransverseProjInf_idempotent]

lemma transverseProjInf_symmetric (f g : FieldL2C) :
    ⟪transverseProjInf f, g⟫_ℂ = ⟪f, transverseProjInf g⟫_ℂ := by
  simp only [transverseProjInf, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have h1 := vecPhysFourierₗᵢ.inner_map_map (vecPhysFourierₗᵢ.symm (momTransverseProjInf (vecPhysFourierₗᵢ f))) g
  rw [vecPhysFourierₗᵢ.apply_symm_apply, momTransverseProjInf_symmetric] at h1
  have h2 := vecPhysFourierₗᵢ.inner_map_map f (vecPhysFourierₗᵢ.symm (momTransverseProjInf (vecPhysFourierₗᵢ g)))
  rw [vecPhysFourierₗᵢ.apply_symm_apply] at h2
  exact h1.symm.trans h2

/-- Range of `Π_∞` as a closed subspace of `FieldL2C` (divergence-free `L²` vector fields). -/
def transverseSubspaceInf : Submodule ℂ FieldL2C :=
  LinearMap.range transverseProjInf.toLinearMap

lemma mem_transverseSubspaceInf_iff {f : FieldL2C} :
    f ∈ transverseSubspaceInf ↔ transverseProjInf f = f := by
  constructor
  · rintro ⟨g, rfl⟩; exact transverseProjInf_idempotent g
  · intro hf; exact ⟨f, hf⟩

lemma isClosed_transverseSubspaceInf : IsClosed (transverseSubspaceInf : Set FieldL2C) := by
  have heq : (transverseSubspaceInf : Set FieldL2C) =
      {f : FieldL2C | transverseProjInf f = f} := by
    ext f; exact mem_transverseSubspaceInf_iff
  rw [heq]
  exact isClosed_eq transverseProjInf.continuous continuous_id

instance instCompleteTransverseSubspaceInf : CompleteSpace transverseSubspaceInf :=
  isClosed_transverseSubspaceInf.completeSpace_coe

lemma projCLM_transverseSubspaceInf_eq (f : FieldL2C) :
    projCLM transverseSubspaceInf f = transverseProjInf f := by
  have hsub : f - transverseProjInf f ∈ transverseSubspaceInfᗮ := by
    intro y hy
    rw [mem_transverseSubspaceInf_iff] at hy
    rw [inner_sub_right, ← transverseProjInf_symmetric, hy, sub_self]
  have hmem : transverseProjInf f ∈ transverseSubspaceInf := ⟨f, rfl⟩
  exact projCLM_eq_of_mem_of_sub_mem_orthogonal hmem hsub

/-- Momentum-space radial multiplier `k ↦ (S ‖k‖ : ℂ) • g k` for `0 ≤ S ≤ 1`. -/
private lemma radialMul_memLp {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (g : FieldL2C) :
    MemLp (fun k : Vec3 => ((S ‖k‖ : ℝ) : ℂ) • g k) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => ((S ‖k‖ : ℝ) : ℂ) • g k) volume :=
    (Complex.continuous_ofReal.measurable.comp (hS_m.comp continuous_norm.measurable)).aestronglyMeasurable.smul
      (Lp.memLp g).aestronglyMeasurable
  refine (Lp.memLp g).norm.mono' hmeas (ae_of_all _ fun k => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hS_bd ‖k‖).2

/-- Smooth radial band multiplier `S` in momentum space. -/
def momRadialMul {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) :
    FieldL2C →L[ℂ] FieldL2C :=
  LinearMap.mkContinuous
    { toFun := fun g => (radialMul_memLp hS_m hS_bd g).toLp (fun k => ((S ‖k‖ : ℝ) : ℂ) • g k)
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(radialMul_memLp hS_m hS_bd (g₁ + g₂)).coeFn_toLp,
          (radialMul_memLp hS_m hS_bd g₁).coeFn_toLp, (radialMul_memLp hS_m hS_bd g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((radialMul_memLp hS_m hS_bd g₁).toLp (fun k => ((S ‖k‖ : ℝ) : ℂ) • g₁ k))
            ((radialMul_memLp hS_m hS_bd g₂).toLp (fun k => ((S ‖k‖ : ℝ) : ℂ) • g₂ k))]
          with k h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, smul_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(radialMul_memLp hS_m hS_bd (c • g)).coeFn_toLp,
          (radialMul_memLp hS_m hS_bd g).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((radialMul_memLp hS_m hS_bd g).toLp (fun k => ((S ‖k‖ : ℝ) : ℂ) • g k))]
          with k h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_comm, h4, Pi.smul_apply, h2] }
    1 (fun g => by
      change ‖(radialMul_memLp hS_m hS_bd g).toLp (fun k => ((S ‖k‖ : ℝ) : ℂ) • g k)‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      rw [eLpNorm_congr_ae (radialMul_memLp hS_m hS_bd g).coeFn_toLp]
      refine eLpNorm_mono (radialMul_memLp hS_m hS_bd g).aestronglyMeasurable fun k => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hS_bd ‖k‖).2)

lemma momRadialMul_coeFn_ae {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (g : FieldL2C) :
    (momRadialMul hS_m hS_bd g : Vec3 → Vec3C) =ᵐ[volume]
      fun k => ((S ‖k‖ : ℝ) : ℂ) • g k :=
  (radialMul_memLp hS_m hS_bd g).coeFn_toLp

/-- Position-space radial Fourier multiplier `S = 𝓕⁻¹ M_S 𝓕`. -/
def smoothBandOp {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) :
    FieldL2C →L[ℂ] FieldL2C :=
  vecPhysFourierₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momRadialMul hS_m hS_bd).comp vecPhysFourierₗᵢ.toLinearIsometry.toContinuousLinearMap)

lemma smoothBandOp_symmetric {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (f g : FieldL2C) :
    ⟪smoothBandOp hS_m hS_bd f, g⟫_ℂ = ⟪f, smoothBandOp hS_m hS_bd g⟫_ℂ := by
  simp only [smoothBandOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have h1 := vecPhysFourierₗᵢ.inner_map_map
    (vecPhysFourierₗᵢ.symm (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f))) g
  rw [vecPhysFourierₗᵢ.apply_symm_apply] at h1
  have h2 := vecPhysFourierₗᵢ.inner_map_map f
    (vecPhysFourierₗᵢ.symm (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ g)))
  rw [vecPhysFourierₗᵢ.apply_symm_apply] at h2
  have hmom : ⟪momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f), vecPhysFourierₗᵢ g⟫_ℂ =
      ⟪vecPhysFourierₗᵢ f, momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ g)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f),
      momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ g)] with k hf hg
    rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact h1.symm.trans (hmom.trans h2)

lemma smoothBandOp_norm_le {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (f : FieldL2C) :
    ‖smoothBandOp hS_m hS_bd f‖ ≤ ‖f‖ := by
  simp only [smoothBandOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, vecPhysFourierₗᵢ.symm.norm_map]
  have h1 := (momRadialMul hS_m hS_bd).le_opNorm (vecPhysFourierₗᵢ f)
  have h2 : ‖momRadialMul hS_m hS_bd‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f)‖
      ≤ ‖momRadialMul hS_m hS_bd‖ * ‖vecPhysFourierₗᵢ f‖ := h1
    _ ≤ 1 * ‖vecPhysFourierₗᵢ f‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, vecPhysFourierₗᵢ.norm_map]

/-- Band indicator `1_{|k| ≤ π}` radial profile. -/
def bandIndicator (r : ℝ) : ℝ := if r ≤ π then 1 else 0

lemma measurable_bandIndicator : Measurable bandIndicator :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma bandIndicator_bounds (r : ℝ) : 0 ≤ bandIndicator r ∧ bandIndicator r ≤ 1 := by
  unfold bandIndicator; split_ifs <;> norm_num

/-- Band-limited transverse projection `Π := 1_{|k| ≤ π} Π_∞` (`set:box`). -/
def transverseProjBand : FieldL2C →L[ℂ] FieldL2C :=
  (smoothBandOp measurable_bandIndicator bandIndicator_bounds).comp transverseProjInf

/-- Exact identity `Π_∞ S = Π S` (and `S Π_∞ = S Π`) when `supp S ⊆ {|k| ≤ π}` (`set:box`). -/
theorem transverseProjInf_smoothBandOp_eq_band {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0) (f : FieldL2C) :
    transverseProjInf (smoothBandOp hS_m hS_bd f) =
      transverseProjBand (smoothBandOp hS_m hS_bd f) := by
  simp only [transverseProjBand, transverseProjInf, smoothBandOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply Lp.ext
  filter_upwards [momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
    momTransverseProjInf_coeFn_ae _, momRadialMul_coeFn_ae hS_m hS_bd _] with k h1 h2 h3
  rw [h1, h2, h3]
  by_cases hle : ‖k‖ ≤ π
  · simp [bandIndicator, hle]
  · rw [hS_supp ‖k‖ (not_le.1 hle)]
    simp [bandIndicator, hle]

/-- Spatial support subspace `L²(ℰ; ℂ³) ⊆ FieldL2C` of fields vanishing a.e. outside `ℰ`. -/
def regionSubspace (ℰ : Set Vec3) : Submodule ℂ FieldL2C where
  carrier := {g : FieldL2C | ∀ᵐ x : Vec3, x ∉ ℰ → g x = 0}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3)] with x hx _
    exact hx
  add_mem' := fun {f g} hf hg => by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd h1 h2 hx
    rw [hadd, Pi.add_apply, h1 hx, h2 hx, add_zero]
  smul_mem' := fun c {f} hf => by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul h1 hx
    rw [hsmul, Pi.smul_apply, h1 hx, smul_zero]

/-- Spatial restriction projection `1_ℰ : FieldL2C →L[ℂ] FieldL2C`. -/
def regionProj (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) : FieldL2C →L[ℂ] FieldL2C :=
  LinearMap.mkContinuous
    { toFun := fun g => ((Lp.memLp g).indicator hℰ.nullMeasurableSet).toLp (ℰ.indicator (g : Vec3 → Vec3C))
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (g₁ + g₂)).indicator hℰ.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g₁).indicator hℰ.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g₂).indicator hℰ.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add (((Lp.memLp g₁).indicator hℰ.nullMeasurableSet).toLp (ℰ.indicator (g₁ : Vec3 → Vec3C)))
            (((Lp.memLp g₂).indicator hℰ.nullMeasurableSet).toLp (ℰ.indicator (g₂ : Vec3 → Vec3C)))]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ ℰ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.add_apply]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • g)).indicator hℰ.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hℰ.nullMeasurableSet).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c (((Lp.memLp g).indicator hℰ.nullMeasurableSet).toLp (ℰ.indicator (g : Vec3 → Vec3C)))]
          with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2]
        by_cases hx : x ∈ ℰ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hx] }
    1 (fun g => by
      change ‖((Lp.memLp g).indicator hℰ.nullMeasurableSet).toLp (ℰ.indicator (g : Vec3 → Vec3C))‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      rw [eLpNorm_congr_ae ((Lp.memLp g).indicator hℰ.nullMeasurableSet).coeFn_toLp]
      refine eLpNorm_mono ((Lp.memLp g).indicator hℰ.nullMeasurableSet).aestronglyMeasurable fun x => ?_
      by_cases hx : x ∈ ℰ
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])

lemma regionProj_coeFn_ae (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (g : FieldL2C) :
    (regionProj ℰ hℰ g : Vec3 → Vec3C) =ᵐ[volume] ℰ.indicator (g : Vec3 → Vec3C) :=
  ((Lp.memLp g).indicator hℰ.nullMeasurableSet).coeFn_toLp

lemma regionProj_mem (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (g : FieldL2C) :
    regionProj ℰ hℰ g ∈ regionSubspace ℰ := by
  filter_upwards [regionProj_coeFn_ae ℰ hℰ g] with x hx hnot
  rw [hx, Set.indicator_of_notMem hnot]

lemma mem_regionSubspace_iff (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) {g : FieldL2C} :
    g ∈ regionSubspace ℰ ↔ regionProj ℰ hℰ g = g := by
  constructor
  · intro hg
    apply Lp.ext
    filter_upwards [regionProj_coeFn_ae ℰ hℰ g, hg] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ ℰ
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, h2 hx]
  · intro hg
    rw [← hg]
    exact regionProj_mem ℰ hℰ g

lemma isClosed_regionSubspace (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    IsClosed (regionSubspace ℰ : Set FieldL2C) := by
  have heq : (regionSubspace ℰ : Set FieldL2C) = {g : FieldL2C | regionProj ℰ hℰ g = g} := by
    ext g; exact mem_regionSubspace_iff ℰ hℰ
  rw [heq]
  exact isClosed_eq (regionProj ℰ hℰ).continuous continuous_id

lemma completeSpace_regionSubspace (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    CompleteSpace (regionSubspace ℰ) :=
  (isClosed_regionSubspace ℰ hℰ).completeSpace_coe

lemma projCLM_regionSubspace_eq (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ)
    [CompleteSpace (regionSubspace ℰ)] (g : FieldL2C) :
    projCLM (regionSubspace ℰ) g = regionProj ℰ hℰ g := by
  have hsub : g - regionProj ℰ hℰ g ∈ (regionSubspace ℰ)ᗮ := by
    intro y hy
    rw [L2.inner_def]
    have hzero : (fun x : Vec3 => ⟪y x, (g - regionProj ℰ hℰ g) x⟫_ℂ) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [Lp.coeFn_sub g (regionProj ℰ hℰ g), regionProj_coeFn_ae ℰ hℰ g, hy]
        with x hsub_x h1 h2
      rw [hsub_x, Pi.sub_apply, h1]
      by_cases hx : x ∈ ℰ
      · rw [Set.indicator_of_mem hx, sub_self, inner_zero_right]
      · rw [h2 hx, inner_zero_left]
    rw [integral_congr_ae hzero, integral_zero]
  exact projCLM_eq_of_mem_of_sub_mem_orthogonal (regionProj_mem ℰ hℰ g) hsub

/-- **Paper II, Setting 8.1 (`set:box`), Leray subspace `L²_σ(ℰ)`**:
intersection of divergence-free `L²` fields (`ran Π_∞`) and fields supported in `ℰ`. -/
def leraySubspace (ℰ : Set Vec3) : Submodule ℂ FieldL2C :=
  transverseSubspaceInf ⊓ regionSubspace ℰ

lemma isClosed_leraySubspace (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    IsClosed (leraySubspace ℰ : Set FieldL2C) :=
  isClosed_transverseSubspaceInf.inter (isClosed_regionSubspace ℰ hℰ)

lemma completeSpace_leraySubspace (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    CompleteSpace (leraySubspace ℰ) :=
  (isClosed_leraySubspace ℰ hℰ).completeSpace_coe

/-- Leray orthogonal projection `P_σ` onto `L²_σ(ℰ)` (`set:box`). -/
def lerayProj (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) : FieldL2C →L[ℂ] FieldL2C :=
  letI := completeSpace_leraySubspace ℰ hℰ
  projCLM (leraySubspace ℰ)

/-- **Paper II, Setting 8.1 (`set:box`), external operator `X := S P_σ S`**. -/
def externalOp {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) : FieldL2C →L[ℂ] FieldL2C :=
  (smoothBandOp hS_m hS_bd).comp ((lerayProj ℰ hℰ).comp (smoothBandOp hS_m hS_bd))

lemma externalOp_symmetric {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f g : FieldL2C) :
    ⟪externalOp hS_m hS_bd ℰ hℰ f, g⟫_ℂ = ⟪f, externalOp hS_m hS_bd ℰ hℰ g⟫_ℂ := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  simp only [externalOp, lerayProj, ContinuousLinearMap.comp_apply]
  rw [smoothBandOp_symmetric, projCLM_symmetric, smoothBandOp_symmetric]

/-- **Paper II, Setting 8.1 (`set:box`), operator sandwich `0 ≤ X ≤ S Π 1_ℰ Π S ≤ 1`**:
for every `f ∈ FieldL2C`,
`0 ≤ (⟪f, X f⟫_ℂ).re ≤ ‖1_ℰ Π S f‖² ≤ ‖f‖²`. -/
theorem externalOp_sandwich {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    0 ≤ (⟪f, externalOp hS_m hS_bd ℰ hℰ f⟫_ℂ).re ∧
    (⟪f, externalOp hS_m hS_bd ℰ hℰ f⟫_ℂ).re ≤
      ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd f))‖ ^ 2 ∧
    ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd f))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let _ : CompleteSpace (regionSubspace ℰ) := completeSpace_regionSubspace ℰ hℰ
  let _ : CompleteSpace (transverseSubspaceInf ⊓ regionSubspace ℰ : Submodule ℂ FieldL2C) :=
    completeSpace_leraySubspace ℰ hℰ
  have hrew : ⟪f, externalOp hS_m hS_bd ℰ hℰ f⟫_ℂ =
      ⟪smoothBandOp hS_m hS_bd f, lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd f)⟫_ℂ := by
    simp only [externalOp, ContinuousLinearMap.comp_apply]
    rw [← smoothBandOp_symmetric]
  rw [hrew]
  have hs := proj_inf_le_sandwich transverseSubspaceInf (regionSubspace ℰ) (smoothBandOp hS_m hS_bd f)
  simp_rw [projCLM_transverseSubspaceInf_eq, projCLM_regionSubspace_eq ℰ hℰ,
    transverseProjInf_smoothBandOp_eq_band hS_m hS_bd hS_supp] at hs
  refine ⟨hs.1, by rw [← hs.2.2.1]; exact hs.2.1, ?_⟩
  exact hs.2.2.2.trans (pow_le_pow_left₀ (norm_nonneg _) (smoothBandOp_norm_le hS_m hS_bd f) 2)

/-! ### 4. Theorem 8.4(0) (`thm:gauge(0)`) & Lemma 8.2 (`lem:Xin`) Infrared Integrability -/

/-- **Paper II, Theorem 8.4(0) (`thm:gauge(0)`) & Lemma 8.2 (`lem:Xin`)**:
if `v` is an eigenvector of `X = S P_σ S` with eigenvalue `μ ≥ t₀ > 0`, then
`f := (μ⁻¹ : ℂ) • P_σ (S v)` belongs to `L²_σ(ℰ)`, satisfies `v = S f`, `‖f‖² = μ⁻¹ ‖v‖²`,
and (when `volume ℰ < ∞`) its unitary Fourier transform satisfies the infrared `|k|⁻²` bound
`∫_{|k| < π} ‖(vecPhysFourierₗᵢ v) k‖² / ‖k‖² dk ≤ (2 π t₀)⁻¹ vol(ℰ) ‖v‖²`
(i.e. `4 π² t₀⁻¹ vol(ℰ) ‖v‖²` after multiplying by `(2π)³`). -/
theorem thm_gauge_part0_and_infrared {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {v : FieldL2C} {μ t₀ : ℝ} (ht₀ : 0 < t₀) (hμ : t₀ ≤ μ)
    (heig : externalOp hS_m hS_bd ℰ hℰ v = (μ : ℂ) • v) :
    let f : FieldL2C := ((μ⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd v)
    f ∈ leraySubspace ℰ ∧
    smoothBandOp hS_m hS_bd f = v ∧
    ‖f‖ ^ 2 = μ⁻¹ * ‖v‖ ^ 2 ∧
    ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ v) k‖ ^ 2 / ‖k‖ ^ 2 ≤
      (1 / (2 * π * t₀)) * (volume ℰ).toReal * ‖v‖ ^ 2 := by
  intro f
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  have hμ_pos : 0 < μ := lt_of_lt_of_le ht₀ hμ
  have hf_mem : f ∈ leraySubspace ℰ :=
    (leraySubspace ℰ).smul_mem _ (projCLM_mem (leraySubspace ℰ) _)
  have hSf : smoothBandOp hS_m hS_bd f = v := by
    dsimp only [f]
    rw [map_smul]
    change ((μ⁻¹ : ℝ) : ℂ) • externalOp hS_m hS_bd ℰ hℰ v = v
    rw [heig, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ_pos.ne', Complex.ofReal_one, one_smul]
  have hf_norm : ‖f‖ ^ 2 = μ⁻¹ * ‖v‖ ^ 2 := by
    have hP_norm : ‖lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd v)‖ ^ 2 = μ * ‖v‖ ^ 2 := by
      have hin : ((‖lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd v)‖ ^ 2 : ℝ) : ℂ) =
          ⟪v, externalOp hS_m hS_bd ℰ hℰ v⟫_ℂ := by
        dsimp only [lerayProj]
        rw [← projCLM_inner_self (leraySubspace ℰ) (smoothBandOp hS_m hS_bd v)]
        simp only [externalOp, lerayProj, ContinuousLinearMap.comp_apply]
        rw [smoothBandOp_symmetric]
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v] at hin
      have hin' : ((‖lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd v)‖ ^ 2 : ℝ) : ℂ) =
          ((μ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow ‖v‖ 2]
        exact hin
      exact Complex.ofReal_injective hin'
    dsimp only [f]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hμ_pos.le), mul_pow,
      hP_norm]
    field_simp [hμ_pos.ne']
  refine ⟨hf_mem, hSf, hf_norm, ?_⟩
  have hfb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hf_mem.2
  have hv_ae : (fun k : Vec3 => ‖(vecPhysFourierₗᵢ v) k‖ ^ 2 / ‖k‖ ^ 2) =ᵐ[volume.restrict (Metric.ball 0 π)]
      fun k => (S ‖k‖) ^ 2 * ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 / ‖k‖ ^ 2 := by
    have hv_eq : vecPhysFourierₗᵢ v = momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f) := by
      rw [← hSf]
      simp only [smoothBandOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [ae_restrict_of_ae (momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f))] with k hk
    rw [hv_eq, hk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hS_bd ‖k‖).1, mul_pow]
  have hdom : ∀ᵐ k ∂(volume.restrict (Metric.ball 0 π)),
      (S ‖k‖) ^ 2 * ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 / ‖k‖ ^ 2 ≤
        (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2)) * (1 / ‖k‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hfb.2] with k hk
    have hS2 : (S ‖k‖) ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
    have hf_le : ‖f‖ ^ 2 ≤ t₀⁻¹ * ‖v‖ ^ 2 := by
      rw [hf_norm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ht₀ hμ) (sq_nonneg _)
    have hnum : (S ‖k‖) ^ 2 * ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 ≤
        ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2) := by
      calc (S ‖k‖) ^ 2 * ‖(vecPhysFourierₗᵢ f) k‖ ^ 2
          ≤ 1 * ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg _)
        _ = ‖(vecPhysFourierₗᵢ f) k‖ ^ 2 := one_mul _
        _ ≤ ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖f‖ ^ 2 := hk
        _ ≤ ((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖ ^ 2) (Metric.ball 0 π) volume := by
    have hval := integral_ball_inv_norm_sq Real.pi_pos
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < 4 * π * π := by positivity
    linarith
  have hmeas_lhs : AEStronglyMeasurable (fun k : Vec3 => ‖(vecPhysFourierₗᵢ v) k‖ ^ 2 / ‖k‖ ^ 2)
      (volume.restrict (Metric.ball 0 π)) :=
    (((Lp.memLp (vecPhysFourierₗᵢ v)).aestronglyMeasurable.aemeasurable.norm.pow_const 2).div
      (continuous_norm.measurable.pow_const 2).aemeasurable).aestronglyMeasurable.restrict
  have hint_lhs : IntegrableOn (fun k : Vec3 => ‖(vecPhysFourierₗᵢ v) k‖ ^ 2 / ‖k‖ ^ 2)
      (Metric.ball 0 π) volume := by
    refine (hint_inv.const_mul (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2))).mono'
      hmeas_lhs ?_
    filter_upwards [hv_ae, hdom] with k h1 h2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), h1]
    exact h2
  have hle_int : ∫ k in Metric.ball (0 : Vec3) π, ‖(vecPhysFourierₗᵢ v) k‖ ^ 2 / ‖k‖ ^ 2 ≤
      ∫ k in Metric.ball (0 : Vec3) π,
        (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2)) * (1 / ‖k‖ ^ 2) := by
    refine integral_mono_ae hint_lhs (hint_inv.const_mul _) ?_
    filter_upwards [hv_ae, hdom] with k h1 h2; rw [h1]; exact h2
  rw [integral_const_mul, integral_ball_inv_norm_sq Real.pi_pos] at hle_int
  have hrhs : (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * (t₀⁻¹ * ‖v‖ ^ 2)) * (4 * π * π) =
      1 / (2 * π * t₀) * (volume ℰ).toReal * ‖v‖ ^ 2 := by
    field_simp [Real.pi_pos.ne', ht₀.ne']
    ring
  linarith

/-- Orthonormality of the Leray preimages `{μ_m^{-1/2} P_σ S v_m}` for orthonormal eigenvectors
`{v_m}` of `X = S P_σ S` (`thm:gauge` Step 3). -/
theorem externalOp_preimages_orthonormal {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {M : ℕ} {v : Fin M → FieldL2C} {μ : Fin M → ℝ}
    (hv : Orthonormal ℂ v) (hμ_pos : ∀ m, 0 < μ m)
    (heig : ∀ m, externalOp hS_m hS_bd ℰ hℰ (v m) = (μ m : ℂ) • v m) :
    Orthonormal ℂ (fun m : Fin M =>
      (((Real.sqrt (μ m))⁻¹ : ℝ) : ℂ) • lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd (v m))) := by
  rw [orthonormal_iff_ite]
  intro m n
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  dsimp only [lerayProj]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    projCLM_symmetric, projCLM_idempotent]
  have hX : ⟪smoothBandOp hS_m hS_bd (v m), projCLM (leraySubspace ℰ) (smoothBandOp hS_m hS_bd (v n))⟫_ℂ =
      ⟪v m, externalOp hS_m hS_bd ℰ hℰ (v n)⟫_ℂ := by
    simp only [externalOp, lerayProj, ContinuousLinearMap.comp_apply]
    exact smoothBandOp_symmetric hS_m hS_bd _ _
  rw [hX, heig n, inner_smul_right, orthonormal_iff_ite.1 hv m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, mul_one]
    have hsne : (Real.sqrt (μ m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hμ_pos m)).ne'
    have hμc : (μ m : ℂ) = (Real.sqrt (μ m) : ℂ) * (Real.sqrt (μ m) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_pos m).le]
    rw [hμc]
    push_cast
    field_simp [hsne]
  · simp [hmn]

/-! ### 5. Lemma 8.3 (`lem:trace`), First Claim: `dim W_ext ≤ (π / (3 t₀)) vol(ℰ)` -/

/-- Explicit momentum-space kernel vector `g_{y, l}` representing point evaluation of `(Π S w)(y)_l`
for any `w ∈ FieldL2C`: `(Π S w) y l = ⟪g_{y, l}, w⟫_ℂ` a.e. -/
private lemma evalKernel_memLp {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (y : Vec3) (l : Fin 3) :
    MemLp (fun k : Vec3 =>
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)) k) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)) k) volume := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.indicator ?_ measurableSet_ball
    have hm1 : Measurable (fun k : Vec3 =>
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (S ‖k‖ : ℂ))) :=
      (measurable_const.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable)))).mul
        (Complex.continuous_ofReal.measurable.comp (hS_m.comp continuous_norm.measurable))
    have hm2 : Measurable (fun k : Vec3 => transverseProjC k (stdBasisC l)) :=
      (measurable_transverseProjC 3).comp (measurable_id.prodMk measurable_const)
    exact hm1.smul hm2
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hdom : Integrable ((Metric.ball (0 : Vec3) π).indicator
      (fun _ : Vec3 => ((2 * π) ^ 3)⁻¹)) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hk : k ∈ Metric.ball (0 : Vec3) π
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, norm_smul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
      Real.norm_of_nonneg (hS_bd ‖k‖).1]
    have hexp : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
      have harg : -Complex.I * (⟪k, y⟫_ℝ : ℂ) = (((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, mul_pow, mul_pow, rpow_neg_three_halves_sq]
    have hS2 : S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
    have hstd_norm : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
    have hp : ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 1 := by
      have := (norm_transverseProjC_le k (stdBasisC l)).trans_eq hstd_norm
      nlinarith [norm_nonneg (transverseProjC k (stdBasisC l))]
    calc ((2 * π) ^ 3)⁻¹ * S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2
        ≤ ((2 * π) ^ 3)⁻¹ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by positivity)) hp (sq_nonneg _) (by positivity)
      _ = ((2 * π) ^ 3)⁻¹ := by ring
  · simp [Set.indicator_of_notMem hk]

/-- Exact volume of the 3D ball of radius `R > 0`: `(volume (Metric.ball (0 : Vec3) R)).toReal = (4/3) π R³`. -/
lemma volume_ball_vec3 {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball (0 : Vec3) R)).toReal = 4 / 3 * π * R ^ 3 := by
  have hval := radialFourier3D_ball_zero hR (g := fun _ => (1 : ℂ)) continuousOn_const
  rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real] at hval
  have hrhs : ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) * 1 = (((R ^ 3 / 3 : ℝ)) : ℂ) := by
    simp only [mul_one]
    have h1 : (∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ)) =
        (((∫ ρ in (0 : ℝ)..R, ρ ^ 2 : ℝ)) : ℂ) := intervalIntegral.integral_ofReal
    rw [h1, integral_pow]
    norm_num
  rw [hrhs] at hval
  have hre := congrArg Complex.re hval
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

/-- **Paper II, Lemma 8.3 (`lem:trace`), first claim (`dim W_ext ≤ (π / (3 t₀)) vol(ℰ)`)**:
for any finite orthonormal family `v : Fin M → FieldL2C` satisfying
`⟪v m, X (v m)⟫.re ≥ t₀ > 0` for all `m`, one has `(M : ℝ) ≤ (π / (3 t₀)) vol(ℰ)`. -/
theorem lemma_trace_dim_bound {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {M : ℕ} {v : Fin M → FieldL2C} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hv : Orthonormal ℂ v)
    (heig : ∀ m : Fin M, t₀ ≤ (⟪v m, externalOp hS_m hS_bd ℰ hℰ (v m)⟫_ℂ).re) :
    (M : ℝ) ≤ (π / (3 * t₀)) * (volume ℰ).toReal := by
  -- Step 1: `M * t₀ ≤ ∑ m, ‖1_ℰ Π S (v m)‖²`.
  have hsum_ge : (M : ℝ) * t₀ ≤
      ∑ m : Fin M, ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd (v m)))‖ ^ 2 := by
    calc (M : ℝ) * t₀ = ∑ _m : Fin M, t₀ := by simp
      _ ≤ ∑ m : Fin M, (⟪v m, externalOp hS_m hS_bd ℰ hℰ (v m)⟫_ℂ).re :=
          Finset.sum_le_sum fun m _ => heig m
      _ ≤ ∑ m : Fin M, ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd (v m)))‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => (externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ (v m)).2.1
  -- Step 2: Pointwise evaluation `(Π S w) y l = ⟪g_{y, l}, w⟫_ℂ` for a.e. `y`.
  let g_hat (y : Vec3) (l : Fin 3) : FieldL2C := (evalKernel_memLp hS_m hS_bd y l).toLp _
  let g_ker (y : Vec3) (l : Fin 3) : FieldL2C := vecPhysFourierₗᵢ.symm (g_hat y l)
  have hpointwise : ∀ (w : FieldL2C) (l : Fin 3),
      ∀ᵐ y : Vec3, (transverseProjBand (smoothBandOp hS_m hS_bd w)) y l = ⟪g_ker y l, w⟫_ℂ := by
    intro w l
    let ψ : FieldL2C := transverseProjBand (smoothBandOp hS_m hS_bd w)
    have hψ_hat : ∀ᵐ k : Vec3, (vecPhysFourierₗᵢ ψ) k =
        (Metric.ball (0 : Vec3) π).indicator
          (fun k => (S ‖k‖ : ℂ) • transverseProjC k ((vecPhysFourierₗᵢ w) k)) k := by
      have hψ_eq : vecPhysFourierₗᵢ ψ =
          momRadialMul measurable_bandIndicator bandIndicator_bounds
            (momTransverseProjInf (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ w))) := by
        simp only [ψ, transverseProjBand, transverseProjInf, smoothBandOp,
          ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
      have hsphere : (Metric.sphere (0 : Vec3) π)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact Measure.addHaar_sphere volume (0 : Vec3) π
      filter_upwards [hsphere,
        momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
        momTransverseProjInf_coeFn_ae _,
        momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ w)] with k hk_sph h1 h2 h3
      rw [hψ_eq, h1, h2, h3, transverseProjC_smul]
      by_cases hlt : ‖k‖ < π
      · have hm : k ∈ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hlt
        rw [Set.indicator_of_mem hm]
        simp [bandIndicator, hlt.le]
      · have hne : ‖k‖ ≠ π := by
          intro heq
          exact hk_sph (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
        have hgt : π < ‖k‖ := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
        have hm : k ∉ Metric.ball (0 : Vec3) π := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        rw [Set.indicator_of_notMem hm, hS_supp ‖k‖ hgt]
        simp [bandIndicator, not_le.2 hgt]
    have hcomp_int : Integrable (fun k : Vec3 => (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) k) volume := by
      have hae_l : (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) =ᵐ[volume]
          (Metric.ball (0 : Vec3) π).indicator (fun k => (vecPhysFourierₗᵢ ψ) k l) := by
        filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat] with k h1 h2
        rw [h1]
        by_cases hm : k ∈ Metric.ball (0 : Vec3) π
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, h2, Set.indicator_of_notMem hm]; rfl
      have h1_ball : MemLp ((Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume :=
        memLp_indicator_one_two measurableSet_ball measure_ball_lt_top
      have hprod := h1_ball.integrable_mul (Lp.memLp (fieldCompLp l (vecPhysFourierₗᵢ ψ))).norm
      refine hprod.mono' (Lp.memLp _).aestronglyMeasurable ?_
      filter_upwards [hae_l, fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ)] with k h1 h2
      by_cases hm : k ∈ Metric.ball (0 : Vec3) π
      · simp [Set.indicator_of_mem hm]
      · simp [h1, Set.indicator_of_notMem hm]
    have hinv := physFourierₗᵢ_symm_eq_ae (d := 3) hcomp_int
    have hψ_comp : (fun y : Vec3 => ψ y l) =ᵐ[volume]
        (((physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) : Lp ℂ 2 volume) : Vec3 → ℂ) := by
      have heq : (physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) = fieldCompLp l ψ := by
        have hc : fieldCompLp l (vecPhysFourierₗᵢ ψ) = physFourierₗᵢ 3 (fieldCompLp l ψ) := by
          apply Lp.ext
          filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ),
            vecPhysFourierₗᵢ_comp_ae ψ l] with k h1 h2
          exact h1.trans h2
        rw [hc, (physFourierₗᵢ 3).symm_apply_apply]
      rw [heq]
      exact (fieldCompLp_coeFn_ae l ψ).symm
    filter_upwards [hψ_comp, hinv] with y h1 h2
    rw [h1, h2]
    have hinner : ⟪g_ker y l, w⟫_ℂ = ⟪g_hat y l, vecPhysFourierₗᵢ w⟫_ℂ := by
      dsimp only [g_ker]
      have h := vecPhysFourierₗᵢ.inner_map_map (vecPhysFourierₗᵢ.symm (g_hat y l)) w
      rw [vecPhysFourierₗᵢ.apply_symm_apply] at h
      exact h.symm
    rw [hinner, L2.inner_def, ← integral_const_mul]
    refine (integral_congr_ae ?_).symm
    filter_upwards [(evalKernel_memLp hS_m hS_bd y l).coeFn_toLp,
      fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat] with k hk1 hk2 hk3
    rw [hk1, hk2, hk3]
    by_cases hm : k ∈ Metric.ball (0 : Vec3) π
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left,
        inner_transverseProjC_symm]
      have hstd : ⟪stdBasisC l, transverseProjC k ((vecPhysFourierₗᵢ w) k)⟫_ℂ =
          (transverseProjC k ((vecPhysFourierₗᵢ w) k)) l := by
        simp [stdBasisC, PiLp.inner_apply]
      rw [hstd, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      simp only [neg_neg, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
      ring
    · simp [Set.indicator_of_notMem hm]
  -- Step 3: For every `y`, Bessel's inequality gives `∑_l ∑_m ‖⟪g_{y, l}, v m⟫‖² ≤ π / 3`.
  have hbessel_y : ∀ y : Vec3,
      ∑ l : Fin 3, ∑ m : Fin M, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2 ≤ π / 3 := fun y => by
    have hsum_l : ∀ l : Fin 3, ∑ m : Fin M, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2 ≤ ‖g_ker y l‖ ^ 2 := fun l => by
      have hconj : ∀ m : Fin M, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2 = ‖⟪v m, g_ker y l⟫_ℂ‖ ^ 2 := fun m => by
        rw [← inner_conj_symm, Complex.norm_conj]
      simp_rw [hconj]
      exact hv.sum_inner_products_le (g_ker y l)
    have hnorm_l : ∀ l : Fin 3, ‖g_ker y l‖ ^ 2 =
        ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
          (S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2 := fun l => by
      have hn : ‖g_ker y l‖ ^ 2 = ‖g_hat y l‖ ^ 2 := by
        dsimp only [g_ker]; rw [vecPhysFourierₗᵢ.symm.norm_map]
      rw [hn]
      have hsq : ((‖g_hat y l‖ ^ 2 : ℝ) : ℂ) = ⟪g_hat y l, g_hat y l⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g_hat y l)).symm
      have hL2 : ⟪g_hat y l, g_hat y l⟫_ℂ =
          ((((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
            (S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hae : (fun k : Vec3 => ⟪(g_hat y l : Vec3 → Vec3C) k, (g_hat y l : Vec3 → Vec3C) k⟫_ℂ) =ᵐ[volume]
            fun k => (((Metric.ball (0 : Vec3) π).indicator
              (fun k => ((2 * π) ^ 3)⁻¹ * ((S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)) k : ℝ) : ℂ) := by
          filter_upwards [(evalKernel_memLp hS_m hS_bd y l).coeFn_toLp] with k hk
          rw [hk, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          have hreal : ‖(Metric.ball (0 : Vec3) π).indicator
              (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (S ‖k‖ : ℂ)) •
                transverseProjC k (stdBasisC l)) k‖ ^ 2 =
              (Metric.ball (0 : Vec3) π).indicator
                (fun k => ((2 * π) ^ 3)⁻¹ * ((S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)) k := by
            by_cases hm : k ∈ Metric.ball (0 : Vec3) π
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_smul, norm_mul, norm_mul,
                Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
                Real.norm_of_nonneg (hS_bd ‖k‖).1]
              have hexp : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
                have harg : -Complex.I * (⟪k, y⟫_ℝ : ℂ) = (((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hexp, mul_one, mul_pow, mul_pow, rpow_neg_three_halves_sq]
              ring
            · simp [Set.indicator_of_notMem hm]
          rw [← hreal, Complex.ofReal_pow]
          rfl
        rw [integral_congr_ae hae]
        have hof : (∫ k : Vec3, (((Metric.ball (0 : Vec3) π).indicator
            (fun k => ((2 * π) ^ 3)⁻¹ * ((S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)) k : ℝ) : ℂ)) =
          ((∫ k : Vec3, (Metric.ball (0 : Vec3) π).indicator
            (fun k => ((2 * π) ^ 3)⁻¹ * ((S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)) k : ℝ) : ℂ) :=
          integral_ofReal
        rw [hof, integral_indicator measurableSet_ball, integral_const_mul]
      exact Complex.ofReal_injective (hsq.trans hL2)
    have hint_l : ∀ l : Fin 3, IntegrableOn
        (fun k : Vec3 => (S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)
        (Metric.ball 0 π) volume := fun l => by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact (((hS_m.comp continuous_norm.measurable).pow_const 2).mul
          (((measurable_transverseProjC 3).comp (measurable_id.prodMk measurable_const)).norm.pow_const 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hS2 : S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
        have hstd_norm : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
        have hp : ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 1 := by
          have := (norm_transverseProjC_le k (stdBasisC l)).trans_eq hstd_norm
          nlinarith [norm_nonneg (transverseProjC k (stdBasisC l))]
        calc S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2
            ≤ 1 * 1 := mul_le_mul hS2 hp (sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    calc
      ∑ l : Fin 3, ∑ m : Fin M, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2
          ≤ ∑ l : Fin 3, ‖g_ker y l‖ ^ 2 := Finset.sum_le_sum fun l _ => hsum_l l
      _ = ((2 * π) ^ 3)⁻¹ * ∑ l : Fin 3, ∫ k in Metric.ball (0 : Vec3) π,
            (S ‖k‖) ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2 := by
            simp_rw [hnorm_l, ← Finset.mul_sum]
      _ = ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
            (S ‖k‖) ^ 2 * ∑ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2 := by
            congr 1
            rw [← integral_finsetSum Finset.univ fun l _ => hint_l l]
            exact integral_congr_ae (ae_of_all _ fun k => (Finset.mul_sum _ _ _).symm)
      _ ≤ ((2 * π) ^ 3)⁻¹ * ∫ _k in Metric.ball (0 : Vec3) π, (2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine setIntegral_mono_on
              ((integrable_finsetSum Finset.univ fun l _ => hint_l l).congr (ae_of_all _ fun k => (Finset.mul_sum _ _ _).symm))
              (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun k _ => ?_
            have hS2 : (S ‖k‖) ^ 2 ≤ 1 := by nlinarith [(hS_bd ‖k‖).1, (hS_bd ‖k‖).2]
            have hsum_proj : ∑ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 2 := by
              by_cases hk0 : k = 0
              · simp [hk0]
              · have heq_real : ∀ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2 =
                    ‖transverseProj k (stdBasis l)‖ ^ 2 := fun l => by
                  have hvc : stdBasisC l = vecToComplex 3 (stdBasis l) := by
                    ext i
                    change stdBasisC l i = ((stdBasis l i : ℝ) : ℂ)
                    rw [stdBasisC_apply, stdBasis_apply]
                    split_ifs <;> simp
                  rw [hvc, ← vecToComplex_transverseProj, (vecToComplex 3).norm_map]
                simp_rw [heq_real]
                rw [sum_norm_sq_transverseProj_stdBasis hk0]
                norm_num
            calc (S ‖k‖) ^ 2 * ∑ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2
                ≤ 1 * 2 := mul_le_mul hS2 hsum_proj
                  (Finset.sum_nonneg fun l _ => sq_nonneg _) zero_le_one
              _ = 2 := one_mul 2
      _ = π / 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_vec3 Real.pi_pos]
            field_simp [Real.pi_pos.ne']
            ring
  -- Step 4: Integrate over `ℰ` and divide by `t₀`.
  have hsum_le : ∑ m : Fin M,
      ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd (v m)))‖ ^ 2 ≤
      (π / 3) * (volume ℰ).toReal := by
    have hnorm_m : ∀ m : Fin M,
        ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd (v m)))‖ ^ 2 =
        ∫ y in ℰ, ∑ l : Fin 3, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2 := fun m => by
      let ψm := transverseProjBand (smoothBandOp hS_m hS_bd (v m))
      have h1 : ‖regionProj ℰ hℰ ψm‖ ^ 2 = ∫ y in ℰ, ‖ψm y‖ ^ 2 := by
        have hin : ((‖regionProj ℰ hℰ ψm‖ ^ 2 : ℝ) : ℂ) = ⟪regionProj ℰ hℰ ψm, regionProj ℰ hℰ ψm⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (regionProj ℰ hℰ ψm)).symm
        have hL2 : ⟪regionProj ℰ hℰ ψm, regionProj ℰ hℰ ψm⟫_ℂ = ((∫ y in ℰ, ‖ψm y‖ ^ 2 : ℝ) : ℂ) := by
          rw [L2.inner_def]
          have hae : (fun y : Vec3 => ⟪(regionProj ℰ hℰ ψm : Vec3 → Vec3C) y, (regionProj ℰ hℰ ψm : Vec3 → Vec3C) y⟫_ℂ)
              =ᵐ[volume] fun y => ((ℰ.indicator (fun y => ‖ψm y‖ ^ 2) y : ℝ) : ℂ) := by
            filter_upwards [regionProj_coeFn_ae ℰ hℰ ψm] with y hy
            rw [hy, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
            norm_cast
            by_cases hm : y ∈ ℰ <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hm]
          rw [integral_congr_ae hae]
          have hof : (∫ y : Vec3, ((ℰ.indicator (fun y => ‖ψm y‖ ^ 2) y : ℝ) : ℂ)) =
              ((∫ y : Vec3, ℰ.indicator (fun y => ‖ψm y‖ ^ 2) y : ℝ) : ℂ) := integral_ofReal
          rw [hof, integral_indicator hℰ]
        exact Complex.ofReal_injective (hin.trans hL2)
      rw [h1]
      refine setIntegral_congr_ae hℰ ?_
      have hall : ∀ᵐ y : Vec3, ∀ l : Fin 3, ψm y l = ⟪g_ker y l, v m⟫_ℂ :=
        ae_all_iff.2 fun l => hpointwise (v m) l
      filter_upwards [hall] with y hy _
      rw [norm_sq_vecC]
      exact Finset.sum_congr rfl fun l _ => by rw [hy l]
    have hint_m : ∀ m : Fin M,
        IntegrableOn (fun y : Vec3 => ∑ l : Fin 3, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2) ℰ volume := fun m => by
      let ψm := transverseProjBand (smoothBandOp hS_m hS_bd (v m))
      have hae : (fun y : Vec3 => ‖ψm y‖ ^ 2) =ᵐ[volume.restrict ℰ]
          fun y => ∑ l : Fin 3, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2 := by
        have hall : ∀ᵐ y : Vec3, ∀ l : Fin 3, ψm y l = ⟪g_ker y l, v m⟫_ℂ :=
          ae_all_iff.2 fun l => hpointwise (v m) l
        filter_upwards [ae_restrict_of_ae hall] with y hy
        rw [norm_sq_vecC]
        exact Finset.sum_congr rfl fun l _ => by rw [hy l]
      exact ((Lp.memLp ψm).norm.integrable_sq.integrableOn).congr hae
    simp_rw [hnorm_m]
    rw [← integral_finsetSum Finset.univ fun m _ => hint_m m]
    calc
      ∫ y in ℰ, ∑ m : Fin M, ∑ l : Fin 3, ‖⟪g_ker y l, v m⟫_ℂ‖ ^ 2
          ≤ ∫ _y in ℰ, (π / 3 : ℝ) := by
            refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun m _ => hint_m m)
              (integrableOn_const hℰ_fin.ne) hℰ fun y _ => ?_
            rw [Finset.sum_comm]
            exact hbessel_y y
      _ = (π / 3) * (volume ℰ).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hcomb : (M : ℝ) * t₀ ≤ (π / 3) * (volume ℰ).toReal := le_trans hsum_ge hsum_le
  have hdiv := (le_div_iff₀ ht₀).2 hcomb
  calc (M : ℝ) ≤ (π / 3) * (volume ℰ).toReal / t₀ := hdiv
    _ = π / (3 * t₀) * (volume ℰ).toReal := by ring

/-! ### 6. Lemma 8.1 (`lem:607N`): Full 3D Radial Fourier Identity & Operator Bound `‖T_ℰ‖² ≤ N_ℰ` -/

/-- **Paper II, Appendix B (`lem:607N`), exact 3D radial Fourier identity**:
for `S` continuous on `[0, π]` and any `z ≠ 0`,
`(2π)⁻³ ∫_{‖k‖ < π} (S ‖k‖)² ‖k‖⁻¹ e^{i ⟪k, z⟫} dk = kappaS S ‖z‖`. -/
theorem radialFourier3D_kappaS {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Icc 0 π))
    {z : Vec3} (hz : z ≠ 0) :
    (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ k in Metric.ball (0 : Vec3) π,
        (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      (kappaS S ‖z‖ : ℂ) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  -- Regularize `1 / ‖k‖` by `1 / (‖k‖ + ε)` and take `ε ↓ 0` via dominated convergence.
  have hS_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) π, (S r) ^ 2 ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS_cont.pow 2)
    refine ⟨max C 0, le_max_right _ _, fun r hr => ?_⟩
    have hCr : ‖S r ^ 2‖ ≤ C := hC r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hCr
    exact hCr.trans (le_max_left _ _)
  obtain ⟨C, hC_nn, hC_bd⟩ := hS_bdd
  have hreg : ∀ ε : ℝ, 0 < ε →
      ∫ k in Metric.ball (0 : Vec3) π,
        (((S ‖k‖) ^ 2 / (‖k‖ + ε) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      (((4 * π / ‖z‖ : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..π, ((ρ / (ρ + ε) * (S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ) := fun ε hε => by
    have hg_cont : ContinuousOn (fun ρ : ℝ => (((S ρ) ^ 2 / (ρ + ε) : ℝ) : ℂ)) (Icc 0 π) := by
      refine Complex.continuous_ofReal.continuousOn.comp ((hS_cont.pow 2).div
        (continuous_id.add continuous_const).continuousOn fun ρ hρ => by linarith [hρ.1])
        (Set.mapsTo_univ _ _)
    have hrad := radialFourier3D_ball Real.pi_pos hg_cont hz
    rw [hrad]
    congr 1
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    push_cast; ring
  -- Limit of LHS as `ε ↓ 0`.
  have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball 0 π) volume := by
    have hval := integral_ball_inv_norm Real.pi_pos
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < 2 * π * π ^ 2 := by positivity
    linarith
  have hlim_L : Tendsto (fun ε : ℝ => ∫ k in Metric.ball (0 : Vec3) π,
        (((S ‖k‖) ^ 2 / (‖k‖ + ε) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ k in Metric.ball (0 : Vec3) π,
        (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => C * (1 / ‖k‖)) ?_ ?_
      (hint_inv.const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hcont : ContinuousOn (fun k : Vec3 =>
          (((S ‖k‖) ^ 2 / (‖k‖ + ε) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
          (Metric.ball 0 π) :=
        (Complex.continuous_ofReal.continuousOn.comp
          (((hS_cont.pow 2).comp continuous_norm.continuousOn fun k hk =>
              ⟨norm_nonneg k, (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < π).le⟩).div
            (continuous_norm.add continuous_const).continuousOn fun k _ => by
              dsimp only [Pi.add_apply]; linarith [norm_nonneg k]) (Set.mapsTo_univ _ _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_ball
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with k hk hk0
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      have hS_le : (S ‖k‖) ^ 2 ≤ C := hC_bd ‖k‖ ⟨norm_nonneg k, hk_lt.le⟩
      have hdiv_le : (S ‖k‖) ^ 2 / (‖k‖ + ε) ≤ C / ‖k‖ :=
        (div_le_div_of_nonneg_right hS_le (by linarith)).trans
          (div_le_div_of_nonneg_left hC_nn hk_pos (by linarith))
      rwa [mul_one_div]
    · have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [ae_restrict_of_ae h0] with k hk0
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have hden : Tendsto (fun ε : ℝ => ‖k‖ + ε) (𝓝[>] 0) (𝓝 (‖k‖ + 0)) :=
        tendsto_const_nhds.add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
      have hq : Tendsto (fun ε : ℝ => (S ‖k‖) ^ 2 / (‖k‖ + ε)) (𝓝[>] 0) (𝓝 ((S ‖k‖) ^ 2 / ‖k‖)) := by
        have h := (tendsto_const_nhds (x := (S ‖k‖) ^ 2)).div hden (by linarith)
        rw [add_zero] at h
        exact h
      exact (Complex.continuous_ofReal.tendsto _ |>.comp hq).mul tendsto_const_nhds
  -- Limit of RHS as `ε ↓ 0`.
  have hlim_R : Tendsto (fun ε : ℝ => (((4 * π / ‖z‖ : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..π, ((ρ / (ρ + ε) * (S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((((4 * π / ‖z‖ : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..π, (((S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => C) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hcont : ContinuousOn (fun ρ : ℝ => ((ρ / (ρ + ε) * (S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ))
          (Ioc 0 π) :=
        Complex.continuous_ofReal.continuousOn.comp
          ((((continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
              fun ρ hρ => by dsimp only [Pi.add_apply, id_eq]; linarith [hρ.1]).mul
            (hS_cont.mono Ioc_subset_Icc_self |>.pow 2)).mul
            (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn))
          (Set.mapsTo_univ _ _)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hρ.1.le (by linarith [hρ.1])), abs_of_nonneg (sq_nonneg _)]
      have hfrac : ρ / (ρ + ε) ≤ 1 := (div_le_one (by linarith [hρ.1])).2 (by linarith)
      have hS_le : (S ρ) ^ 2 ≤ C := hC_bd ρ ⟨hρ.1.le, hρ.2⟩
      have hsin : |Real.sin (ρ * ‖z‖)| ≤ 1 := Real.abs_sin_le_one _
      calc ρ / (ρ + ε) * (S ρ) ^ 2 * |Real.sin (ρ * ‖z‖)|
          ≤ (1 * C) * 1 :=
            mul_le_mul (mul_le_mul hfrac hS_le (sq_nonneg _) zero_le_one) hsin (abs_nonneg _) (by positivity)
        _ = C := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hden : Tendsto (fun ε : ℝ => ρ + ε) (𝓝[>] 0) (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
      have hq : Tendsto (fun ε : ℝ => ρ / (ρ + ε)) (𝓝[>] 0) (𝓝 1) := by
        have h := (tendsto_const_nhds (x := ρ)).div hden (by linarith [hρ.1])
        rw [add_zero, div_self hρ.1.ne'] at h
        exact h
      have hprod : Tendsto (fun ε : ℝ => ρ / (ρ + ε) * (S ρ) ^ 2 * Real.sin (ρ * ‖z‖))
          (𝓝[>] 0) (𝓝 ((S ρ) ^ 2 * Real.sin (ρ * ‖z‖))) := by
        have h := (hq.mul (tendsto_const_nhds (x := (S ρ) ^ 2))).mul
          (tendsto_const_nhds (x := Real.sin (ρ * ‖z‖)))
        rw [one_mul] at h
        exact h
      exact Complex.continuous_ofReal.tendsto _ |>.comp hprod
  have hlim_eq := tendsto_nhds_unique (hlim_L.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact hreg ε hε)) hlim_R
  rw [hlim_eq]
  have hof : (∫ ρ in (0 : ℝ)..π, (((S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ)) =
      ((∫ ρ in (0 : ℝ)..π, (S ρ) ^ 2 * Real.sin (ρ * ‖z‖) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
  have hsin_comm : (∫ ρ in (0 : ℝ)..π, (S ρ) ^ 2 * Real.sin (ρ * ‖z‖)) =
      ∫ ρ in (0 : ℝ)..π, (S ρ) ^ 2 * Real.sin (‖z‖ * ρ) :=
    intervalIntegral.integral_congr fun ρ _ => by rw [mul_comm ρ ‖z‖]
  rw [hof, hsin_comm]
  unfold kappaS
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 Real.pi_pos.ne', Complex.ofReal_ne_zero.2 hz_pos.ne']
  ring

/-- **Paper II, Lemma 8.1 (`lem:607N`), full operator norm bound `‖T_ℰ φ‖² ≤ N_ℰ ‖φ‖²`**:
for `S` differentiable on `[0, π]` with `S 0 = 1`, `S π = 0`, `|S| ≤ 1`,
`V_S = ∫₀^π |(S²)'|`, and any `φ ∈ L²(ℰ; ℂ³)` supported in a measurable bounded set `ℰ` of
diameter `≤ D` (`D > 0`),
`∫_{‖k‖ < π} S(‖k‖)² ‖k‖⁻¹ ‖Π(k) (vecPhysFourierₗᵢ φ)(k)‖² dk ≤ (2 (1 + V_S) / π) D ‖φ‖²`. -/
theorem lemma_607N_operator_bound {S S2' : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Icc 0 π))
    (hS0 : S 0 = 1) (hSπ : S π = 0)
    (hS_le : ∀ k ∈ Icc (0 : ℝ) π, |S k| ≤ 1)
    (hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun t => S t ^ 2) (S2' k) k)
    (hS2'_int : IntervalIntegrable S2' volume 0 π)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ ℰ, ∀ y ∈ ℰ, ‖x - y‖ ≤ D)
    {φ : FieldL2C} (hsupp : ∀ᵐ x : Vec3, x ∉ ℰ → φ x = 0) :
    ∫ k in Metric.ball (0 : Vec3) π,
      (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ φ) k)‖ ^ 2 ≤
      (2 * (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / π) * D * ‖φ‖ ^ 2 := by
  set V_S : ℝ := ∫ k in (0 : ℝ)..π, |S2' k|
  have hVS_nn : 0 ≤ V_S := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  have hφ_fb := norm_sq_vecPhysFourierₗᵢ_le_of_support hℰ hℰ_fin hsupp
  have hφ_int : Integrable (fun x : Vec3 => φ x) volume := hφ_fb.1
  have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball 0 π) volume := by
    have hval := integral_ball_inv_norm Real.pi_pos
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < 2 * π * π ^ 2 := by positivity
    linarith
  -- Step 0: Measurability of `r ↦ kappaS S r` (proved once and reused throughout).
  have hc_kappa_int : Continuous (fun r : ℝ => ∫ k in (0 : ℝ)..π, S k ^ 2 * Real.sin (k * r)) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · exact fun r => ((hS_cont.mono Ioc_subset_Icc_self |>.pow 2).mul
        (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn).aestronglyMeasurable
        measurableSet_Ioc
    · intro r; filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hS2 : S k ^ 2 ≤ 1 := by
        have := hS_le k ⟨hk.1.le, hk.2⟩; rw [← sq_abs]; nlinarith [abs_nonneg (S k)]
      calc S k ^ 2 * |Real.sin (k * r)|
          ≤ 1 * 1 := mul_le_mul hS2 (Real.abs_sin_le_one (k * r)) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · exact ae_of_all _ fun k => continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hκ_meas : Measurable (fun r : ℝ => kappaS S r) := by
    unfold kappaS
    exact (measurable_const.div (measurable_const.mul measurable_id)).mul hc_kappa_int.measurable
  have hκ_abs_meas : Measurable (fun r : ℝ => |kappaS S r|) :=
    continuous_abs.measurable.comp hκ_meas
  have hκC_meas : Measurable (fun r : ℝ => (kappaS S r : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hκ_meas
  -- Step 1: Drop `transverseProjC` (`‖Π(k) v‖ ≤ ‖v‖`) and split into 3 components `c : Fin 3`.
  have hS2_aemeas : AEMeasurable (fun k : Vec3 => (S ‖k‖) ^ 2 / ‖k‖) (volume.restrict (Metric.ball 0 π)) :=
    (((hS_cont.pow 2).comp continuous_norm.continuousOn fun k hk =>
        ⟨norm_nonneg k, (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < π).le⟩).aestronglyMeasurable
        measurableSet_ball).aemeasurable.div continuous_norm.measurable.aemeasurable
  have hcomp_int_ball : ∀ c : Fin 3, IntegrableOn
      (fun k : Vec3 => (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2)
      (Metric.ball 0 π) volume := fun c => by
    have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
        (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2) (volume.restrict (Metric.ball 0 π)) :=
      hS2_aemeas.aestronglyMeasurable.mul
        (((Lp.memLp (fieldCompLp c (vecPhysFourierₗᵢ φ))).ae_eq
          (fieldCompLp_coeFn_ae c (vecPhysFourierₗᵢ φ))).aestronglyMeasurable.restrict.norm.pow 2)
    refine (hint_inv.const_mul (((2 * π) ^ 3)⁻¹ * (volume ℰ).toReal * ‖φ‖ ^ 2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hφ_fb.2] with k hk hkb
    have hk_lt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
    have hS2 : (S ‖k‖) ^ 2 ≤ 1 := by
      have := hS_le ‖k‖ ⟨norm_nonneg k, hk_lt.le⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (S ‖k‖)]
    have hc_le : ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 ≤ ‖(vecPhysFourierₗᵢ φ) k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ c) 2
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (S ‖k‖), sq_nonneg ‖(vecPhysFourierₗᵢ φ) k c‖])
      (norm_nonneg k)
  have hstep1 : ∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ φ) k)‖ ^ 2 ≤
      ∑ c : Fin 3, ∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ fun c _ => hcomp_int_ball c]
    have hmeas_lhs : AEStronglyMeasurable (fun k : Vec3 =>
        (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ φ) k)‖ ^ 2)
        (volume.restrict (Metric.ball 0 π)) :=
      hS2_aemeas.aestronglyMeasurable.mul
        (((measurable_transverseProjC 3).comp_aemeasurable
          (measurable_id.aemeasurable.prodMk (Lp.memLp (vecPhysFourierₗᵢ φ)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable.restrict.norm.pow 2)
    have hint_lhs : IntegrableOn (fun k : Vec3 =>
        (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ φ) k)‖ ^ 2) (Metric.ball 0 π) volume := by
      refine (integrable_finsetSum Finset.univ fun c _ => hcomp_int_ball c).mono' hmeas_lhs
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum, ← norm_sq_vecC]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2) (by positivity)
    refine setIntegral_mono_on hint_lhs
      (integrable_finsetSum Finset.univ fun c _ => hcomp_int_ball c) measurableSet_ball fun k _ => ?_
    rw [← Finset.mul_sum, ← norm_sq_vecC]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2) (by positivity)
  -- Step 2: For each component `c`, Fubini + `radialFourier3D_kappaS` + Schur's test on `ℰ`.
  have hcomp_bound : ∀ c : Fin 3,
      ∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 ≤
      (2 * (1 + V_S) / π) * D * ‖fieldCompLp c φ‖ ^ 2 := fun c => by
    let fc : Vec3 → ℂ := fun x => φ x c
    have hfc_int : Integrable fc volume := (EuclideanSpace.proj (𝕜 := ℂ) c).integrable_comp hφ_int
    have hfc_mem : MemLp fc 2 volume :=
      (Lp.memLp (fieldCompLp c φ)).ae_eq (fieldCompLp_coeFn_ae c φ)
    have hfc_supp : ∀ᵐ x : Vec3, x ∉ ℰ → fc x = 0 := by
      filter_upwards [hsupp] with x hx hnot; simp [fc, hx hnot]
    -- Rewrite the Fourier integral as a triple integral in `(k, y, y')` and swap `k` inside.
    have hC_eq : ((∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 : ℝ) : ℂ) =
        ∫ y in ℰ, ∫ y' in ℰ,
          (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ) := by
      have hae_k := vecPhysFourierₗᵢ_eq_physFourierInt_ae hφ_int c
      have hL : ((∫ k in Metric.ball (0 : Vec3) π,
            (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 : ℝ) : ℂ) =
          (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ k in Metric.ball (0 : Vec3) π,
              (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
                ((starRingEnd ℂ (physFourierInt fc k)) * physFourierInt fc k) := by
        have hof : (∫ k in Metric.ball (0 : Vec3) π,
              (((S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ k in Metric.ball (0 : Vec3) π,
              (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 : ℝ) : ℂ) :=
          integral_ofReal
        rw [← hof, ← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_ball ?_
        filter_upwards [hae_k] with k hk _
        rw [hk, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), mul_pow,
          rpow_neg_three_halves_sq, Complex.conj_mul']
        push_cast; ring
      rw [hL]
      have hpf_prod : ∀ k : Vec3,
          (starRingEnd ℂ (physFourierInt fc k)) * physFourierInt fc k =
          ∫ p : Vec3 × Vec3,
            (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂((volume.restrict ℰ).prod (volume.restrict ℰ)) := by
        intro k
        have hpf_E : physFourierInt fc k =
            ∫ y' in ℰ, Complex.exp (-Complex.I * (⟪k, y'⟫_ℝ : ℂ)) * fc y' := by
          unfold physFourierInt
          have hind : (fun y' : Vec3 => Complex.exp (-Complex.I * (⟪k, y'⟫_ℝ : ℂ)) * fc y') =ᵐ[volume]
              ℰ.indicator (fun y' => Complex.exp (-Complex.I * (⟪k, y'⟫_ℝ : ℂ)) * fc y') := by
            filter_upwards [hfc_supp] with y' hy'
            by_cases hm : y' ∈ ℰ
            · rw [Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, hy' hm, mul_zero]
          rw [integral_congr_ae hind, integral_indicator hℰ]
        have hconj_E : starRingEnd ℂ (physFourierInt fc k) =
            ∫ y in ℰ, Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * starRingEnd ℂ (fc y) := by
          rw [hpf_E, ← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
            Complex.conj_ofReal]
          simp
        rw [hconj_E, hpf_E, ← integral_prod_mul]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        have hexp : Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) =
            Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add, inner_sub_right]
          congr 1; push_cast; ring
        calc (Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) * (starRingEnd ℂ) (fc p.1)) *
              (Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) * fc p.2)
            = (starRingEnd ℂ) (fc p.1) * fc p.2 *
                (Complex.exp (Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) *
                  Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ))) := by ring
          _ = (starRingEnd ℂ) (fc p.1) * fc p.2 *
                Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) := by rw [hexp]
      simp_rw [hpf_prod]
      let μB := volume.restrict (Metric.ball (0 : Vec3) π)
      let μE := volume.restrict ℰ
      have hF_int : Integrable (fun q : Vec3 × (Vec3 × Vec3) =>
          (((S ‖q.1‖) ^ 2 / ‖q.1‖ : ℝ) : ℂ) *
            ((starRingEnd ℂ (fc q.2.1)) * fc q.2.2 *
              Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))))
          (μB.prod (μE.prod μE)) := by
        have hdom1 : Integrable (fun k : Vec3 => (1 : ℝ) / ‖k‖) μB := hint_inv
        have hdom2 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ * ‖fc p.2‖) (μE.prod μE) :=
          hfc_int.integrableOn.norm.mul_prod hfc_int.integrableOn.norm
        have hmeas : AEStronglyMeasurable (fun q : Vec3 × (Vec3 × Vec3) =>
            (((S ‖q.1‖) ^ 2 / ‖q.1‖ : ℝ) : ℂ) *
              ((starRingEnd ℂ (fc q.2.1)) * fc q.2.2 *
                Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))))
            (μB.prod (μE.prod μE)) := by
          have hm1 : AEStronglyMeasurable (fun k : Vec3 => (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ)) μB :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable hS2_aemeas.aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (starRingEnd ℂ (fc p.1)) * fc p.2) (μE.prod μE) :=
            (Complex.continuous_conj.comp_aestronglyMeasurable hfc_int.integrableOn.aestronglyMeasurable).comp_fst.mul
              hfc_int.integrableOn.aestronglyMeasurable.comp_snd
          have hm3 : Continuous (fun q : Vec3 × (Vec3 × Vec3) =>
              Complex.exp (Complex.I * (⟪q.1, q.2.1 - q.2.2⟫_ℝ : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub
                (continuous_snd.comp continuous_snd)))))
          exact hm1.comp_fst.mul (hm2.comp_snd.mul hm3.aestronglyMeasurable)
        refine (hdom1.mul_prod hdom2).mono' hmeas ?_
        have hball_ae : ∀ᵐ q : Vec3 × (Vec3 × Vec3) ∂(μB.prod (μE.prod μE)), q.1 ∈ Metric.ball (0 : Vec3) π :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball)
        filter_upwards [hball_ae] with q hq1
        have hk_lt : ‖q.1‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hq1
        have hS2 : (S ‖q.1‖) ^ 2 ≤ 1 := by
          have := hS_le ‖q.1‖ ⟨norm_nonneg q.1, hk_lt.le⟩
          rw [← sq_abs]; nlinarith [abs_nonneg (S ‖q.1‖)]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
          Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _))]
        have hdiv : (S ‖q.1‖) ^ 2 / ‖q.1‖ ≤ 1 / ‖q.1‖ := div_le_div_of_nonneg_right hS2 (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hswap : ∫ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
            (∫ p, (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂(μE.prod μE)) ∂μB =
          ∫ p, ((starRingEnd ℂ (fc p.1)) * fc p.2) *
            (∫ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB) ∂(μE.prod μE) := by
        have h1 : ∀ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
            (∫ p, (starRingEnd ℂ (fc p.1)) * fc p.2 *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂(μE.prod μE)) =
            ∫ p, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              ((starRingEnd ℂ (fc p.1)) * fc p.2 *
                Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ))) ∂(μE.prod μE) := fun k =>
          (integral_const_mul _ _).symm
        simp_rw [h1]
        rw [integral_integral_swap hF_int]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun k => by ring)
      rw [hswap, ← integral_const_mul]
      have hdiag_null : ∀ᵐ p : Vec3 × Vec3 ∂(μE.prod μE), p.1 ≠ p.2 := by
        have h0 : ∀ y : Vec3, ∀ᵐ y' : Vec3 ∂μE, y ≠ y' := fun y =>
          ae_restrict_of_ae (by
            have hs : ∀ᵐ y' : Vec3, y' ≠ y := by
              rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton y
            filter_upwards [hs] with y' hy'; exact hy'.symm)
        exact Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
          |>.2 (ae_of_all _ h0)
      have hkappa_ae : (fun p : Vec3 × Vec3 =>
          (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) * (((starRingEnd ℂ (fc p.1)) * fc p.2) *
            ∫ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB)) =ᵐ[μE.prod μE]
          fun p => (starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS S ‖p.1 - p.2‖ : ℂ) := by
        filter_upwards [hdiag_null] with p hp
        have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
        have hr := radialFourier3D_kappaS hS_cont hne
        calc (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) * (((starRingEnd ℂ (fc p.1)) * fc p.2) *
              ∫ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB)
            = (starRingEnd ℂ (fc p.1)) * fc p.2 *
                ((((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
                  ∫ k, (((S ‖k‖) ^ 2 / ‖k‖ : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (⟪k, p.1 - p.2⟫_ℝ : ℂ)) ∂μB) := by ring
          _ = (starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS S ‖p.1 - p.2‖ : ℂ) := by rw [hr]
      have hprod_kappa_int : Integrable
          (fun p : Vec3 × Vec3 => (starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS S ‖p.1 - p.2‖ : ℂ))
          (μE.prod μE) := by
        have hdom : Integrable (fun p : Vec3 × Vec3 => (1 / 4 : ℝ) * (‖fc p.1‖ * ‖fc p.2‖)) (μE.prod μE) :=
          ((hfc_int.integrableOn (s := ℰ)).norm.mul_prod (hfc_int.integrableOn (s := ℰ)).norm).const_mul (1 / 4 : ℝ)
        have hmeas : AEStronglyMeasurable
            (fun p : Vec3 × Vec3 => (starRingEnd ℂ (fc p.1)) * fc p.2 * (kappaS S ‖p.1 - p.2‖ : ℂ))
            (μE.prod μE) :=
          ((Complex.continuous_conj.comp_aestronglyMeasurable hfc_int.integrableOn.aestronglyMeasurable).comp_fst.mul
            hfc_int.integrableOn.aestronglyMeasurable.comp_snd).mul
            (hκC_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        filter_upwards [hdiag_null] with p hp
        have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
        have hq := abs_kappaS_le_quarter hS_cont hS_le hpos
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left hq (mul_nonneg (norm_nonneg (fc p.1)) (norm_nonneg (fc p.2)))
        linarith
      rw [integral_congr_ae hkappa_ae, integral_prod _ hprod_kappa_int]
    -- Take real parts and apply symmetric Schur's test using `|κ_S(r)| ≤ (1 + V_S) / (2 π² r²)`.
    set M : ℝ := 2 * (1 + V_S) / π * D
    have hM_nn : 0 ≤ M := by positivity
    have hK_bound : ∀ y ∈ ℰ, ∫ y' in ℰ, |kappaS S ‖y - y'‖| ≤ M := fun y hy => by
      have hmp_sub : MeasurePreserving (fun y' : Vec3 => y - y') volume volume := by
        have hcomp := (MeasureTheory.measurePreserving_sub_right (volume : Measure Vec3) (-y)).comp
          (Measure.measurePreserving_neg (volume : Measure Vec3))
        have hfun : ((fun w : Vec3 => w - -y) ∘ fun y' : Vec3 => -y') = fun y' => y - y' := by
          funext y'; simp only [Function.comp_apply, sub_neg_eq_add]; abel
        rwa [hfun] at hcomp
      have hdom : IntegrableOn (fun y' : Vec3 => (1 + V_S) / (2 * π ^ 2 * ‖y - y'‖ ^ 2)) ℰ volume := by
        have hsub2 : ℰ ⊆ (fun y' : Vec3 => y - y') ⁻¹' Metric.ball (0 : Vec3) (D + 1) := fun y' hy' => by
          simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt (hdiam y hy y' hy') (by linarith)
        have hint_b : IntegrableOn (fun w : Vec3 => (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2))
            (Metric.ball 0 (D + 1)) volume := by
          have h1 := lemma_607N_ball_integral V_S (show 0 < D + 1 by linarith)
          by_contra hnot
          have h0 := integral_undef hnot
          rw [h0] at h1
          have hpos : 0 < 2 * (1 + V_S) / π * (D + 1) := by positivity
          linarith
        have hemb : MeasurableEmbedding (fun y' : Vec3 => y - y') :=
          (Homeomorph.subLeft y).measurableEmbedding
        have hpre := (hmp_sub.integrableOn_comp_preimage hemb).2 hint_b
        exact hpre.mono_set hsub2
      have hpt : ∀ᵐ y' ∂(volume.restrict ℰ),
          |kappaS S ‖y - y'‖| ≤ (1 + V_S) / (2 * π ^ 2 * ‖y - y'‖ ^ 2) := by
        have h0 : ∀ᵐ y' : Vec3, y' ≠ y := by
          rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton y
        filter_upwards [ae_restrict_of_ae h0] with y' hy'
        exact abs_kappaS_le_inv_sq hS0 hSπ hderiv hS2'_int (norm_pos_iff.2 (sub_ne_zero.2 hy'.symm))
      have hmeas_k : AEStronglyMeasurable (fun y' : Vec3 => |kappaS S ‖y - y'‖|) (volume.restrict ℰ) :=
        (hκ_abs_meas.comp (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
      have hint_k : IntegrableOn (fun y' : Vec3 => |kappaS S ‖y - y'‖|) ℰ volume :=
        hdom.mono' hmeas_k (by filter_upwards [hpt] with y' hy'; rwa [Real.norm_of_nonneg (abs_nonneg _)])
      calc
        ∫ y' in ℰ, |kappaS S ‖y - y'‖|
            ≤ ∫ y' in ℰ, (1 + V_S) / (2 * π ^ 2 * ‖y - y'‖ ^ 2) :=
              integral_mono_ae hint_k hdom hpt
        _ ≤ ∫ w in Metric.ball (0 : Vec3) D, (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2) := by
              have hemb : MeasurableEmbedding (fun y' : Vec3 => y - y') :=
                (Homeomorph.subLeft y).measurableEmbedding
              have hset := hmp_sub.setIntegral_image_emb hemb
                (fun w : Vec3 => (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2)) ℰ
              rw [← hset]
              have hint_ball : IntegrableOn (fun w : Vec3 => (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2))
                  (Metric.ball 0 D) volume := by
                have h1 := lemma_607N_ball_integral V_S hD
                by_contra hnot
                have h0 := integral_undef hnot
                rw [h0] at h1
                have hpos : 0 < 2 * (1 + V_S) / π * D := by positivity
                linarith
              have hae_ball : Metric.closedBall (0 : Vec3) D =ᵐ[volume] Metric.ball (0 : Vec3) D :=
                MeasureTheory.ae_eq_set.2 ⟨
                  by rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 D,
                  by rw [Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall, measure_empty]⟩
              have hclosed_eq : ∫ w in Metric.closedBall (0 : Vec3) D,
                    (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2) =
                  ∫ w in Metric.ball (0 : Vec3) D, (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2) :=
                setIntegral_congr_set hae_ball
              rw [← hclosed_eq]
              refine setIntegral_mono_set (hint_ball.congr_set_ae hae_ball)
                (ae_of_all _ fun _ => by positivity) ?_
              exact Eventually.of_forall (by
                rintro _ ⟨y', hy', rfl⟩
                simpa [Metric.mem_closedBall, dist_zero_right] using hdiam y hy y' hy')
        _ = M := lemma_607N_ball_integral V_S hD
    -- Apply Schur's AM-GM bound directly on `ℰ × ℰ`.
    have hre_le : ∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 ≤
        ∫ y in ℰ, ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖| := by
      have hre := congrArg Complex.re hC_eq
      rw [Complex.ofReal_re] at hre
      rw [hre]
      have h1 : (∫ y in ℰ, ∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)).re ≤
          ‖∫ y in ℰ, ∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ :=
        Complex.re_le_norm _
      have h2 : ‖∫ y in ℰ, ∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ ≤
          ∫ y in ℰ, ‖∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ :=
        norm_integral_le_integral_norm _
      have h3 : ∫ y in ℰ, ‖∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ ≤
          ∫ y in ℰ, ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖| := by
        have hdom_y : IntegrableOn (fun y : Vec3 => ‖fc y‖ * ((1 / 4 : ℝ) * ∫ y' in ℰ, ‖fc y'‖)) ℰ volume :=
          hfc_int.integrableOn.norm.mul_const _
        have hint_rhs : IntegrableOn (fun y : Vec3 => ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖|) ℰ volume := by
          have hmeas_y : AEStronglyMeasurable (fun y : Vec3 =>
              ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖|) (volume.restrict ℰ) :=
            ((hfc_int.integrableOn.norm.aestronglyMeasurable.comp_fst.mul
              hfc_int.integrableOn.norm.aestronglyMeasurable.comp_snd).mul
              (hκ_abs_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable).integral_prod_right'
          refine hdom_y.mono' hmeas_y (ae_of_all _ fun y => ?_)
          rw [Real.norm_of_nonneg (setIntegral_nonneg hℰ fun _ _ => by positivity)]
          have h0 : ∀ᵐ y' : Vec3 ∂(volume.restrict ℰ), y' ≠ y :=
            ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton y)
          calc ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖|
              ≤ ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * (1 / 4 : ℝ) := by
                refine integral_mono_ae ?_ ((hfc_int.integrableOn.norm.const_mul ‖fc y‖).mul_const _) ?_
                · refine ((hfc_int.integrableOn.norm.const_mul ‖fc y‖).mul_const (1 / 4 : ℝ)).mono' ?_ ?_
                  · exact (hfc_int.integrableOn.norm.aestronglyMeasurable.const_mul ‖fc y‖).mul
                      (hκ_abs_meas.comp (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
                  · filter_upwards [h0] with y' hy'
                    rw [Real.norm_of_nonneg (by positivity)]
                    exact mul_le_mul_of_nonneg_left
                      (abs_kappaS_le_quarter hS_cont hS_le (norm_pos_iff.2 (sub_ne_zero.2 hy'.symm)))
                      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                · filter_upwards [h0] with y' hy'
                  exact mul_le_mul_of_nonneg_left
                    (abs_kappaS_le_quarter hS_cont hS_le (norm_pos_iff.2 (sub_ne_zero.2 hy'.symm)))
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖fc y‖ * ((1 / 4 : ℝ) * ∫ y' in ℰ, ‖fc y'‖) := by
                  rw [integral_mul_const, integral_const_mul]; ring
        have hint_lhs3 : IntegrableOn (fun y : Vec3 =>
            ‖∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖) ℰ volume := by
          refine hint_rhs.mono' ?_ (ae_of_all _ fun y => ?_)
          · exact (((Complex.continuous_conj.comp_aestronglyMeasurable hfc_int.integrableOn.aestronglyMeasurable).comp_fst.mul
              hfc_int.integrableOn.aestronglyMeasurable.comp_snd).mul
              (hκC_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable).integral_prod_right'.norm
          · rw [Real.norm_of_nonneg (norm_nonneg _)]
            calc ‖∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖
                ≤ ∫ y' in ℰ, ‖(starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ :=
                  norm_integral_le_integral_norm _
              _ = ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖| := by
                  refine integral_congr_ae (ae_of_all _ fun y' => ?_)
                  dsimp only
                  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        refine integral_mono hint_lhs3 hint_rhs fun y => ?_
        calc ‖∫ y' in ℰ, (starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖
            ≤ ∫ y' in ℰ, ‖(starRingEnd ℂ (fc y)) * fc y' * (kappaS S ‖y - y'‖ : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖| := by
              refine integral_congr_ae (ae_of_all _ fun y' => ?_)
              dsimp only
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact (h1.trans h2).trans h3
    -- Finish symmetric Schur's test using AM-GM `‖fc y‖ ‖fc y'‖ ≤ (‖fc y‖² + ‖fc y'‖²)/2`.
    let μE := volume.restrict ℰ
    have hfc2_int : Integrable (fun y : Vec3 => ‖fc y‖ ^ 2) μE :=
      hfc_mem.norm.integrable_sq.integrableOn
    have hsq1 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ ^ 2 * |kappaS S ‖p.1 - p.2‖|) (μE.prod μE) := by
      have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 => ‖fc p.1‖ ^ 2 * |kappaS S ‖p.1 - p.2‖|)
          (μE.prod μE) :=
        hfc2_int.aestronglyMeasurable.comp_fst.mul
          (hκ_abs_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable
      rw [MeasureTheory.integrable_prod_iff hm]
      constructor
      · filter_upwards [ae_restrict_mem hℰ] with y _
        have h0 : ∀ᵐ y' : Vec3 ∂μE, y' ≠ y :=
          ae_restrict_of_ae (by rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton y)
        refine (integrableOn_const (C := ‖fc y‖ ^ 2 * (1 / 4 : ℝ)) hℰ_fin.ne).mono'
          ((hκ_abs_meas.comp (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable.const_mul _) ?_
        filter_upwards [h0] with y' hy'
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (abs_kappaS_le_quarter hS_cont hS_le (norm_pos_iff.2 (sub_ne_zero.2 hy'.symm))) (sq_nonneg _)
      · refine (hfc2_int.const_mul M).mono' hm.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem hℰ] with y hy
        have h1 : ∀ y', ‖‖fc y‖ ^ 2 * |kappaS S ‖y - y'‖|‖ = ‖fc y‖ ^ 2 * |kappaS S ‖y - y'‖| := fun _ =>
          Real.norm_of_nonneg (by positivity)
        simp_rw [h1, integral_const_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _))]
        have := mul_le_mul_of_nonneg_left (hK_bound y hy) (sq_nonneg ‖fc y‖)
        linarith
    have hsq2 : Integrable (fun p : Vec3 × Vec3 => ‖fc p.2‖ ^ 2 * |kappaS S ‖p.1 - p.2‖|) (μE.prod μE) := by
      have hswap := ((Measure.measurePreserving_swap (μ := μE) (ν := μE)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).2 hsq1
      refine hswap.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, Prod.swap, norm_sub_rev]
    have hprod_am : Integrable (fun p : Vec3 × Vec3 => ‖fc p.1‖ * ‖fc p.2‖ * |kappaS S ‖p.1 - p.2‖|)
        (μE.prod μE) := by
      refine ((hsq1.add hsq2).div_const 2).mono'
        ((hfc_int.integrableOn.norm.aestronglyMeasurable.comp_fst.mul
          hfc_int.integrableOn.norm.aestronglyMeasurable.comp_snd).mul
          (hκ_abs_meas.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have ham : ‖fc p.1‖ * ‖fc p.2‖ ≤ (‖fc p.1‖ ^ 2 + ‖fc p.2‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖fc p.1‖ - ‖fc p.2‖)]
      have := mul_le_mul_of_nonneg_right ham (abs_nonneg (kappaS S ‖p.1 - p.2‖))
      linarith
    have hbound_sq1 : ∫ p, ‖fc p.1‖ ^ 2 * |kappaS S ‖p.1 - p.2‖| ∂(μE.prod μE) ≤
        M * ‖fieldCompLp c φ‖ ^ 2 := by
      rw [integral_prod _ hsq1]
      have hle_y : ∫ y, ∫ y', ‖fc y‖ ^ 2 * |kappaS S ‖y - y'‖| ∂μE ∂μE ≤
          ∫ y, M * ‖fc y‖ ^ 2 ∂μE := by
        refine integral_mono_ae hsq1.integral_prod_left (hfc2_int.const_mul M) ?_
        filter_upwards [ae_restrict_mem hℰ] with y hy
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left (hK_bound y hy) (sq_nonneg ‖fc y‖)
        linarith
      rw [integral_const_mul] at hle_y
      have hL2_c : ∫ y in ℰ, ‖fc y‖ ^ 2 ≤ ‖fieldCompLp c φ‖ ^ 2 := by
        have hfull : ‖fieldCompLp c φ‖ ^ 2 = ∫ y : Vec3, ‖fc y‖ ^ 2 := by
          have hin : ((‖fieldCompLp c φ‖ ^ 2 : ℝ) : ℂ) = ⟪fieldCompLp c φ, fieldCompLp c φ⟫_ℂ := by
            rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fieldCompLp c φ)).symm
          have hL2 : ⟪fieldCompLp c φ, fieldCompLp c φ⟫_ℂ = ((∫ y : Vec3, ‖fc y‖ ^ 2 : ℝ) : ℂ) := by
            rw [L2.inner_def]
            have hae_c : (fun y : Vec3 => ⟪(fieldCompLp c φ : Vec3 → ℂ) y, (fieldCompLp c φ : Vec3 → ℂ) y⟫_ℂ)
                =ᵐ[volume] fun y => ((‖fc y‖ ^ 2 : ℝ) : ℂ) := by
              filter_upwards [fieldCompLp_coeFn_ae c φ] with y hy
              rw [hy, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
            rw [integral_congr_ae hae_c]; exact integral_ofReal
          exact Complex.ofReal_injective (hin.trans hL2)
        rw [hfull]
        exact setIntegral_le_integral hfc_mem.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      exact hle_y.trans (mul_le_mul_of_nonneg_left hL2_c hM_nn)
    have hbound_sq2 : ∫ p, ‖fc p.2‖ ^ 2 * |kappaS S ‖p.1 - p.2‖| ∂(μE.prod μE) =
        ∫ p, ‖fc p.1‖ ^ 2 * |kappaS S ‖p.1 - p.2‖| ∂(μE.prod μE) := by
      rw [integral_prod_symm _ hsq2, integral_prod _ hsq1]
      refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun y' => ?_))
      dsimp only; rw [norm_sub_rev]
    have hschur : ∫ y in ℰ, ∫ y' in ℰ, ‖fc y‖ * ‖fc y'‖ * |kappaS S ‖y - y'‖| ≤
        M * ‖fieldCompLp c φ‖ ^ 2 := by
      rw [← integral_prod _ hprod_am]
      have hle := integral_mono hprod_am ((hsq1.add hsq2).div_const 2) fun p => by
        simp only [Pi.add_apply]
        have ham : ‖fc p.1‖ * ‖fc p.2‖ ≤ (‖fc p.1‖ ^ 2 + ‖fc p.2‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖fc p.1‖ - ‖fc p.2‖)]
        have := mul_le_mul_of_nonneg_right ham (abs_nonneg (kappaS S ‖p.1 - p.2‖))
        linarith
      simp only [Pi.add_apply] at hle
      rw [integral_div, integral_add hsq1 hsq2, hbound_sq2] at hle
      linarith
    exact hre_le.trans hschur
  -- Step 3: Sum over the 3 components `c : Fin 3`.
  calc
    ∫ k in Metric.ball (0 : Vec3) π,
        (S ‖k‖) ^ 2 / ‖k‖ * ‖transverseProjC k ((vecPhysFourierₗᵢ φ) k)‖ ^ 2
        ≤ ∑ c : Fin 3, ∫ k in Metric.ball (0 : Vec3) π,
            (S ‖k‖) ^ 2 / ‖k‖ * ‖(vecPhysFourierₗᵢ φ) k c‖ ^ 2 := hstep1
    _ ≤ ∑ c : Fin 3, (2 * (1 + V_S) / π) * D * ‖fieldCompLp c φ‖ ^ 2 :=
          Finset.sum_le_sum fun c _ => hcomp_bound c
    _ = (2 * (1 + V_S) / π) * D * ∑ c : Fin 3, ‖fieldCompLp c φ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = (2 * (1 + V_S) / π) * D * ‖φ‖ ^ 2 := by rw [norm_sq_fieldL2C_eq_sum_comp]

/-! ### 7. Lemma 8.2 (`lem:Xin`) & Theorem 8.4(i) Step 2 via `factor_form_lower_bound` -/

/-- **Paper II, Lemma 8.2 (`lem:Xin`)**, form lower bound `X_in ≥ -E_0` on `Q(H_f)`:
given a tensor factorization `HilbertTensor L₁ L₂` (representing `L²(ℝ^{dim W_ext}) ⊗ 𝒦`)
with a normalized external ground state `Ω_ee ∈ D₁` (`‖Ω_ee‖ = 1`), algebraic tensor form core
`algTensorSpan D₁ D₂` of `H_f`, and a form-bounded splitting `H_f = X_in + H_ee + H_ie` where
- `H_f ≥ 0` on `Q(H_f)`,
- `X_in` acts solely in `L₂` on `D₁ ⊗_alg D₂` (`X_in(e₁ ⊗ ξ₁, e₂ ⊗ ξ₂) = ⟪e₁, e₂⟫ X̃_in(ξ₁, ξ₂)`),
- `⟨Ω_ee ⊗ ξ, H_ee (Ω_ee ⊗ ξ)⟩ = E_0 ‖ξ‖²` and `⟨Ω_ee ⊗ ξ, H_ie (Ω_ee ⊗ ξ)⟩ = 0` for all `ξ ∈ D₂`,
it follows that `(X_in Ψ Ψ).re ≥ -E_0 ‖Ψ‖²` for every `Ψ ∈ Q(H_f)`. -/
theorem lem_Xin_form_lower_bound
    {L₁ L₂ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (q_Hf : SemiboundedForm (HilbertTensor L₁ L₂))
    {D₁ : Submodule ℂ L₁} {D₂ : Submodule ℂ L₂}
    (hcore : q_Hf.HasFormCore (algTensorSpan D₁ D₂))
    (X_in H_ee H_ie : q_Hf.domain →ₗ⋆[ℂ] q_Hf.domain →ₗ[ℂ] ℂ)
    {γ : ℝ} (hγ : q_Hf.IsCoerciveShift γ)
    (hXin_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : q_Hf.domain,
      ‖X_in u v‖ ≤ C * ‖(⟨u⟩ : SemiboundedForm.FormSpace q_Hf γ hγ)‖ *
        ‖(⟨v⟩ : SemiboundedForm.FormSpace q_Hf γ hγ)‖)
    (X_tilde : D₂ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ)
    (hfactor : ∀ (e₁ e₂ : D₁) (ξ₁ ξ₂ : D₂)
      (h₁ : tmulHilbert e₁.1 ξ₁.1 ∈ q_Hf.domain) (h₂ : tmulHilbert e₂.1 ξ₂.1 ∈ q_Hf.domain),
      X_in ⟨tmulHilbert e₁.1 ξ₁.1, h₁⟩ ⟨tmulHilbert e₂.1 ξ₂.1, h₂⟩ =
        ⟪e₁.1, e₂.1⟫_ℂ * X_tilde ξ₁ ξ₂)
    (hsplit : ∀ Ψ : q_Hf.domain,
      q_Hf.eval Ψ = (X_in Ψ Ψ).re + (H_ee Ψ Ψ).re + (H_ie Ψ Ψ).re)
    (hHf_nn : ∀ Ψ : q_Hf.domain, 0 ≤ q_Hf.eval Ψ)
    {Ω_ee : D₁} (hΩ : ‖Ω_ee.1‖ = 1) {E_0 : ℝ}
    (hHee_gs : ∀ (ξ : D₂) (hξ : tmulHilbert Ω_ee.1 ξ.1 ∈ q_Hf.domain),
      (H_ee ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩ ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩).re = E_0 * ‖ξ.1‖ ^ 2)
    (hHie_zero : ∀ (ξ : D₂) (hξ : tmulHilbert Ω_ee.1 ξ.1 ∈ q_Hf.domain),
      (H_ie ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩ ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩).re = 0)
    (Ψ : q_Hf.domain) :
    (-E_0) * ‖(Ψ : HilbertTensor L₁ L₂)‖ ^ 2 ≤ (X_in Ψ Ψ).re := by
  refine factor_form_lower_bound hcore X_in hγ hXin_bdd X_tilde hfactor hΩ ?_ Ψ
  intro ξ hξ
  have h1 := hHf_nn ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩
  rw [hsplit, hHee_gs ξ hξ, hHie_zero ξ hξ] at h1
  linarith

/-- **Paper II, Theorem 8.4(i) (`thm:gauge`) Step 2 (`Y_0 ≥ E_box - E_0 - c^{(r)}`)**:
if `H_box` has spectral infimum `≥ E_box` on `Q(H_box)`, splits as `H_box = Y_0 + H_ee + H_ie + K_r`
on `Ω_ee ⊗ φ` with `H_ee = E_0`, `H_ie = 0`, `K_r ≤ c^{(r)} ‖φ‖²`, and `Y_0` acts solely on the
second factor `L₂` (electron + internal modes), then `Y_0[Ψ] ≥ (E_box - E_0 - c^{(r)}) ‖Ψ‖²`
on all of `Q(H_box)`. -/
theorem thm_gauge_step2_Y0_lower_bound
    {L₁ L₂ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (q_box : SemiboundedForm (HilbertTensor L₁ L₂))
    {D₁ : Submodule ℂ L₁} {D₂ : Submodule ℂ L₂}
    (hcore : q_box.HasFormCore (algTensorSpan D₁ D₂))
    (Y_0 : q_box.domain →ₗ⋆[ℂ] q_box.domain →ₗ[ℂ] ℂ)
    {γ : ℝ} (hγ : q_box.IsCoerciveShift γ)
    (hY0_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : q_box.domain,
      ‖Y_0 u v‖ ≤ C * ‖(⟨u⟩ : SemiboundedForm.FormSpace q_box γ hγ)‖ *
        ‖(⟨v⟩ : SemiboundedForm.FormSpace q_box γ hγ)‖)
    (Y0_tilde : D₂ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ)
    (hfactor : ∀ (e₁ e₂ : D₁) (ξ₁ ξ₂ : D₂)
      (h₁ : tmulHilbert e₁.1 ξ₁.1 ∈ q_box.domain) (h₂ : tmulHilbert e₂.1 ξ₂.1 ∈ q_box.domain),
      Y_0 ⟨tmulHilbert e₁.1 ξ₁.1, h₁⟩ ⟨tmulHilbert e₂.1 ξ₂.1, h₂⟩ =
        ⟪e₁.1, e₂.1⟫_ℂ * Y0_tilde ξ₁ ξ₂)
    {Ω_ee : D₁} (hΩ : ‖Ω_ee.1‖ = 1) {E_box E_0 c_r : ℝ}
    (hEbox : ∀ Ψ : q_box.domain, E_box * ‖(Ψ : HilbertTensor L₁ L₂)‖ ^ 2 ≤ q_box.eval Ψ)
    (htrial : ∀ (ξ : D₂) (hξ : tmulHilbert Ω_ee.1 ξ.1 ∈ q_box.domain),
      q_box.eval ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩ ≤
        (Y_0 ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩ ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩).re +
          (E_0 + c_r) * ‖ξ.1‖ ^ 2)
    (Ψ : q_box.domain) :
    (E_box - E_0 - c_r) * ‖(Ψ : HilbertTensor L₁ L₂)‖ ^ 2 ≤ (Y_0 Ψ Ψ).re := by
  refine factor_form_lower_bound hcore Y_0 hγ hY0_bdd Y0_tilde hfactor hΩ ?_ Ψ
  intro ξ hξ
  have h1 := hEbox ⟨tmulHilbert Ω_ee.1 ξ.1, hξ⟩
  have hnorm : ‖tmulHilbert Ω_ee.1 ξ.1‖ = ‖ξ.1‖ := by
    rw [norm_tmulHilbert, hΩ, one_mul]
  rw [hnorm] at h1
  have h2 := htrial ξ hξ
  linarith

/-! ### 8. Lemma 8.6(iii) (`lem:hardy(iii)`): Scalar Core Inequality `√(1 - x) ≥ 1 - x/2 - x²/2` -/

/-- **Paper II, Appendix B Proof of Lemma 8.6(iii) (`lem:hardy(iii)`)**:
for every `x ∈ [0, 1]`, `1 - x / 2 - x ^ 2 / 2 ≤ √(1 - x)`. -/
theorem sqrt_one_sub_ge_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x / 2 - x ^ 2 / 2 ≤ Real.sqrt (1 - x) := by
  by_cases hneg : 1 - x / 2 - x ^ 2 / 2 ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · push Not at hneg
    rw [Real.le_sqrt hneg.le (by linarith)]
    have hpoly : (1 - x) - (1 - x / 2 - x ^ 2 / 2) ^ 2 = x ^ 2 * (3 - 2 * x - x ^ 2) / 4 := by ring
    have hfac : 3 - 2 * x - x ^ 2 = (1 - x) * (3 + x) := by ring
    have hnn : 0 ≤ x ^ 2 * ((1 - x) * (3 + x)) / 4 := by
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : 0 ≤ 3 + x := by linarith
      positivity
    linarith

/-- Matrix/operator-valued version of the scalar inequality in `lem:hardy(iii)` on `[0, 1]`:
if `0 ≤ ε_H ≤ 1` and `0 ≤ m ≤ 1` (eigenvalue of `0 ≤ M ≤ 1`), then
`√(1 - ε_H m) ≥ 1 - (ε_H / 2) (1 + ε_H) m`. -/
theorem lem_hardy_iii_scalar {ε_H m : ℝ} (hε0 : 0 ≤ ε_H) (hε1 : ε_H ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    1 - (ε_H / 2) * (1 + ε_H) * m ≤ Real.sqrt (1 - ε_H * m) := by
  have hx0 : 0 ≤ ε_H * m := mul_nonneg hε0 hm0
  have hx1 : ε_H * m ≤ 1 := by nlinarith
  have h1 := sqrt_one_sub_ge_quad hx0 hx1
  have hm2 : m ^ 2 ≤ m := by nlinarith
  have h2 : (ε_H * m) ^ 2 / 2 ≤ (ε_H ^ 2 / 2) * m := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hm2 (sq_nonneg ε_H)
    linarith
  linarith

end PauliFierzUV.PaperII
